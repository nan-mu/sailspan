"""Verify every image in the pinned libbpf-mcu v0.1.3 release (Python 3.11+)."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
import gzip
import hashlib
import json
from pathlib import Path
import re
import struct
import shutil
import subprocess
import tempfile
import tomllib

from exb2_witness_pairs import CASES, logical_input


ROOT = Path(__file__).resolve().parents[1]
ASSETS = ROOT / "tests/fixtures/xdp/v0.1.3/assets.tsv"
JIT_OFFSETS = ROOT / ".audit/taskbook/mcp/sailspan/pr4/exb2-jit-refinement/offsets"
PR4_MODELS = {"ebpf": "xdp.ir", "rv32": "xdp.ir"}
UPSTREAM_MODELS = {"ebpf": "ebpf-xdp.ir", "rv32": "rv32-xdp.ir"}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(test, detail):
    if not test:
        raise ValueError(detail)


def write_json(path, data):
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")


def check_object(package, mode, layout):
    """Reconstruct the base-zero AOT release image from independent ELF inputs."""
    obj = package / mode["object"]["path"]
    image = bytearray(mode["image"]["size_bytes"])
    sections = {".xdp": "xdp", ".rodata": "license", ".maps": ".maps"}
    with tempfile.TemporaryDirectory() as tmp:
        section = Path(tmp) / "section"
        for region in layout["regions"]:
            source = sections[region["name"]]
            subprocess.run(["llvm-objcopy", "--dump-section", f"{source}={section}",
                            obj, Path(tmp) / "obj"], check=True)
            data = section.read_bytes()
            require(len(data) == region["size"], (obj, region))
            offset = region["offset"]
            image[offset:offset + len(data)] = data

    readelf = subprocess.check_output(["llvm-readelf", "-rW", obj], text=True)
    kinds = {"R_RISCV_HI20": "hi20", "R_RISCV_LO12_I": "lo12-i",
             "R_RISCV_CALL_PLT": "call-pcrel"}
    block = re.search(r"Relocation section '\.relaxdp'[^\n]*\n(.*?)(?:\n\n|\Z)", readelf, re.S)
    relocs = []
    for line in block[1].splitlines()[1:] if block else []:
        offset, _, kind, _, symbol, sign, addend = line.split()
        relocs.append(dict(offset=int(offset, 16), kind=kinds[kind], target=symbol,
                           addend=int(sign + addend, 16)))
    require(relocs == layout["fixups"], f"ELF relocations disagree with AOT layout for {obj}")
    targets = {m["name"]: m["offset"] for m in layout["maps"]}
    targets["helper_dispatcher"] = 0
    for fixup in relocs:
        pc = fixup["offset"]
        value = targets[fixup["target"]] + fixup["addend"]
        if fixup["kind"] == "call-pcrel":
            value -= pc
        high = (value + 0x800) & 0xfffff000
        low = (value & 0xfff) << 20
        if fixup["kind"] in ("hi20", "call-pcrel"):
            word = struct.unpack_from("<I", image, pc)[0]
            struct.pack_into("<I", image, pc, (word & 0xfff) | high)
        if fixup["kind"] in ("lo12-i", "call-pcrel"):
            pc += 4 if fixup["kind"] == "call-pcrel" else 0
            word = struct.unpack_from("<I", image, pc)[0]
            struct.pack_into("<I", image, pc, (word & 0xfffff) | low)
    require(image == (package / mode["image"]["path"]).read_bytes(), f"RV32 object mismatch: {obj}")


def check_interpreter_image(package, index, mode, layout):
    """Pack the ELF XDP section and translate its named map relocations."""
    obj = package / index["bpf"]["path"]
    with tempfile.TemporaryDirectory() as tmp:
        section = Path(tmp) / "xdp"
        subprocess.run(["llvm-objcopy", "--dump-section", f"xdp={section}",
                        obj, Path(tmp) / "obj"], check=True)
        image = bytearray(section.read_bytes())
    maps = [m["name"] for m in layout["maps"]]
    readelf = subprocess.check_output(["llvm-readelf", "-rW", obj], text=True)
    block = re.search(r"Relocation section '\.relxdp'[^\n]*\n(.*?)(?:\n\n|\Z)", readelf, re.S)
    for line in block[1].splitlines()[1:] if block else []:
        offset, _info, kind, _value, symbol = line.split()
        pc = int(offset, 16)
        require(kind == "R_BPF_64_64" and pc % 8 == 0 and image[pc] == 0x18, line)
        require(image[pc + 1] < 16 and image[pc + 2:pc + 16] == bytes(14), line)
        image[pc + 1] |= 0x10
        struct.pack_into("<I", image, pc + 4, maps.index(symbol))
    require(image == (package / mode["image"]["path"]).read_bytes(), f"interpreter mismatch: {obj}")


def prepare(archive, size, sha, output, models, *, packet_delivery=False):
    require(archive.stat().st_size == size and digest(archive) == sha, str(archive))
    name = archive.stem
    package = output / "artifacts" / name
    package.mkdir(parents=True)
    subprocess.run(["7z", "x", "-bd", "-y", f"-o{package}", archive],
                   check=True, stdout=subprocess.DEVNULL)
    index = tomllib.loads((package / "index.toml").read_text())
    require(index["program"] == name and index["schema"] == "libbpf-mcu.program-index.v3", name)
    modes = index["mode"]
    require(sorted(m["name"] for m in modes) == ["ebpf", "jit", "llvm-aot"], name)
    indexed = [index["source"], index["bpf"]]
    for mode in modes:
        indexed += [mode[k] for k in ("object", "layout", "image") if k in mode]
    files = {p.relative_to(package).as_posix(): digest(p) for p in package.rglob("*") if p.is_file()}
    require(set(files) == {f["path"] for f in indexed} | {"report.md", "index.toml"}, name)
    for file in indexed:
        require(files[file["path"]] == file["sha256"] and
                (package / file["path"]).stat().st_size == file["size_bytes"], file)
    source = (package / index["source"]["path"]).read_text()
    capacity = re.search(r"#define EB_CONTEXT_BYTES (\d+)u", source)
    contract = {"max_packet_length": int(capacity[1]) if capacity else 1518}
    prefix = f"artifacts/{name}/"
    pairs = []
    for mode in modes:
        path = mode["layout"]["path"]
        layout = json.loads((package / path).read_text())
        require(layout["program"] == name and layout["mode"] == mode["name"], layout)
        if "object" in mode:
            check_object(package, mode, layout)
        is_ebpf = mode["name"] == "ebpf"
        if is_ebpf:
            check_interpreter_image(package, index, mode, layout)
        right_isa = "ebpf" if is_ebpf else "rv32"
        left = {"program": prefix + index["bpf"]["path"], "model": models["ebpf"],
                "binding": {"isa": "ebpf", "entry": "xdp"}}
        right = {"program": prefix + mode["image"]["path"], "layout": prefix + path,
                 "model": models[right_isa], "binding": {"isa": right_isa,
                                                       "entry": str(layout["entry_offset"])}}
        if capacity:
            # Leave enough disjoint address space for the entire EXB2 packet.
            left["binding"]["packet_base"] = right["binding"]["packet_base"] = 0x20000
        if not is_ebpf:
            if models == UPSTREAM_MODELS:
                right["binding"].update(code_base=0, ctx_base=0x30000, stack_top=0x40000)
                if any(fixup["target"] == "helper_dispatcher" for fixup in layout["fixups"]):
                    right["binding"]["lookup_target"] = 0
            else:
                right["binding"]["code_base"] = 0x10000
        if layout["maps"]:
            m, = layout["maps"]
            require(m["value_layout"] == [32], m)
            contract["map"] = {"id": 1, "kind": {1: "hash", 2: "array"}[m["map_type"]],
                               "entries": m["len"], "value_bytes": 4}
            binding = {"symbol": m["name"], "handle": 0x5000, "values_base": 0x6000}
            left["binding"]["map"] = binding
            right["binding"]["map"] = binding
            if not is_ebpf:
                code_base = right["binding"]["code_base"]
                right["binding"]["map"] = {**binding, "handle": code_base + m["offset"]}
                if models == PR4_MODELS:
                    right["binding"]["lookup_target"] = 0x8000
        pair = output / f"{name}-{mode['name']}.pair.json"
        manifest = {"contract": contract, "left": left, "right": right,
                    "max_steps": 2048, "max_paths": 16384}
        if packet_delivery:
            manifest["observation"] = "packet_delivery"
        proof_inputs = {}
        if capacity and mode["name"] == "llvm-aot" and not packet_delivery:
            proof_inputs["witness_inputs"] = f"{name}.input.json"
            write_json(output / proof_inputs["witness_inputs"], logical_input(CASES[name]))
        ranked_name = f"{name}-ranked.json"
        allow_ranked = mode["name"] == "ebpf" or (mode["name"] == "jit" and not packet_delivery)
        if name == "noop" and allow_ranked:
            if models == UPSTREAM_MODELS:
                ranked_name = "noop-upstream-ranked.json"
            else:
                proof_inputs["loop_invariant"] = {
                    "header_pc": 1368, "counter_register": 6, "limit_register": 5,
                    "max_iterations": 65536, "packet_length": 8258, "packet_register": 2,
                }
        ranked = ASSETS.parent / ranked_name
        if allow_ranked and ranked.is_file():
            proof_inputs["ranked_certificate"] = ranked.name
            shutil.copyfile(ranked, output / ranked.name)
        if mode["name"] == "jit" and proof_inputs:
            proof_inputs["jit_boundaries"] = f"{name}-jit.boundaries.json"
            shutil.copyfile(JIT_OFFSETS / f"{name}.json", output / proof_inputs["jit_boundaries"])
        write_json(pair, {**manifest, **proof_inputs})
        pairs.append(pair)
        if capacity:
            # This supplemental domain reaches only the EXB2 length rejection.
            short = output / f"{name}-{mode['name']}-short.pair.json"
            write_json(short, {**manifest, "contract": {"max_packet_length": 0}})
            pairs.append(short)
    return {"archive_sha256": sha, "files": files, "rv32_object_reconstructed": True,
            "interpreter_image_reconstructed": True}, pairs


def recheck_queries(pair, queries):
    for query in queries:
        solved = subprocess.check_output(["z3", "-in", "-smt2"], text=True, input=query["smtlib"])
        require(solved.splitlines()[0] == query["result"].splitlines()[0], (pair, query["purpose"]))


def proof_queries(data):
    """Return the induction and reachable JIT queries represented in the summary."""
    termination_queries = []
    jit_queries = []
    if data["result"]["verdict"] == "equivalent" and "termination" in data:
        termination = data["termination"]
        source = termination["left"]["established"]
        termination_queries.extend(source["queries"])
        if termination["right"].get("derived_from") == "jit_composition":
            require(data["jit_composition"]["established"], "JIT composition is not established")
            jit_queries.extend(source["jit_memory"]["queries"])
            validation = data["jit_steps"]["validation"]
            jit_queries.extend(validation["access_lemma"]["Ok"]["queries"])
            jit_queries.extend(validation["entry_queries"])
            reached = set(source["modeled_pcs"])
            for rule in validation["rules"]:
                if rule["ebpf_pc"] in reached:
                    jit_queries.extend(rule["queries"])
        else:
            termination_queries.extend(termination["right"]["established"]["queries"])
    return termination_queries, jit_queries


def verification_summary(data, certificate):
    """Summarize verified evidence after successful solver checks and replay."""
    result = data["result"]
    termination_queries, jit_queries = proof_queries(data)
    summary = {
        "verdict": result["verdict"],
        "standalone_replay": certificate is not None,
        "independently_rechecked_queries": len(result["queries"]),
        "obligations": [obligation["detail"] for obligation in result["obligations"]],
    }
    if termination_queries:
        summary["termination_queries"] = len(termination_queries)
    if jit_queries:
        summary["jit_queries"] = len(jit_queries)
    if certificate is not None:
        summary["certificate_queries"] = len(certificate["queries"])
        summary["first_difference"] = result["counterexample"]["first_difference"]
    return summary


def verify(binary, pair, timeout=None):
    try:
        report = subprocess.check_output([binary, "verify", pair], timeout=timeout)
    except subprocess.TimeoutExpired:
        name = pair.name.removesuffix(".pair.json")
        print(f"{name}: verify timed out after {timeout}s", flush=True)
        return name, {"verdict": "undecided", "verify_timeout_seconds": timeout,
                      "obligations": ["verify did not produce a complete report"]}
    destination = pair.with_suffix("").with_suffix(".json.gz")
    destination.write_bytes(gzip.compress(report, mtime=0))
    data = json.loads(report)
    result = data["result"]
    recheck_queries(pair, result["queries"])
    for queries in proof_queries(data):
        recheck_queries(pair, queries)
    certificate = None
    if result["verdict"] == "different":
        with tempfile.NamedTemporaryFile() as file:
            file.write(report)
            file.flush()
            replay = json.loads(subprocess.check_output([binary, "replay", pair, file.name]))
            checked = subprocess.check_output([binary, "check-certificate", pair, file.name])
            certificate = json.loads(checked)
            require(certificate["checked"] is True, pair)
            recheck_queries(pair, certificate["queries"])
            certificate_path = destination.with_suffix("").with_suffix(".certificate.json.gz")
            certificate_path.write_bytes(gzip.compress(checked, mtime=0))
        require(replay["result"]["counterexample"] == result["counterexample"], pair)
    summary = verification_summary(data, certificate)
    stem = pair.name.removesuffix(".pair.json")
    print(f"{stem}: {summary['verdict']}", flush=True)
    return stem, summary


def runtime_identity(binary, directory, pairs):
    models = set()
    for pair in pairs:
        manifest = json.loads(pair.read_text())
        models.update(manifest[side]["model"] for side in ("left", "right"))
    identity = {"binary_sha256": digest(binary)}
    if models == {"xdp.ir"}:
        identity["model_sha256"] = digest(directory / "xdp.ir")
    else:
        require(models == set(UPSTREAM_MODELS.values()), "unexpected release model set")
        identity["models"] = {name: digest(directory / name) for name in sorted(models)}
    return identity


def add_model_arguments(parser):
    parser.add_argument("--model-dir", type=Path, default=ROOT / "model",
                        help="directory with the two trusted upstream XDP Jib models")
    parser.add_argument("--pr4-baseline", action="store_true",
                        help="reproduce the historical PR4 dual-ISA model")
    parser.add_argument("--packet-delivery", action="store_true",
                        help="select the upstream packet-delivery profile for original-domain checks")


def required_model_files(models, model_dir):
    require(models in (PR4_MODELS, UPSTREAM_MODELS), "unknown release model set")
    sources = [model_dir / name for name in sorted(set(models.values()))]
    for source in sources:
        require(source.is_file(), f"missing required release model: {source}")
    identities = {source: digest(source) for source in sources}
    if models == UPSTREAM_MODELS:
        trusted = ROOT / "model"
        excluded = {digest(trusted / name) for name in ("xdp.ir", "rv32-xdp-probe.ir")}
        model_hashes = set()
        for source, identity in identities.items():
            require(identity not in excluded, f"historical or diagnostic model: {source}")
            reference = trusted / source.name
            require(reference.is_file() and digest(reference) == identity,
                    f"upstream model differs from trusted release build: {source}")
            model_hashes.add(identity)
        require(len(model_hashes) == len(sources), "release ISA models must be distinct")
    return identities


def prepare_matrix(archives, output, *, models=UPSTREAM_MODELS, model_dir=ROOT / "model",
                   packet_delivery=False):
    """Recover the pinned inputs without using a report or matrix summary."""
    require(not packet_delivery or models == UPSTREAM_MODELS,
            "packet delivery requires the upstream model set")
    for source, identity in required_model_files(models, model_dir).items():
        saved = output / source.name
        shutil.copyfile(source, saved)
        require(digest(saved) == identity, f"release model changed during copy: {source}")
    index, pairs = {}, []
    with ASSETS.open() as file:
        for archive, size, sha, _asset_id in csv.reader(file, delimiter="\t"):
            require(archive not in index, f"duplicate pinned archive: {archive}")
            info, batch = prepare(archives / archive, int(size), sha.removeprefix("sha256:"),
                                  output, models, packet_delivery=packet_delivery)
            index[archive] = info
            pairs.extend(batch)
    write_json(output / "inventory.json", index)
    return pairs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archives", type=Path, help="directory containing the pinned .7z files")
    parser.add_argument("output", type=Path, help="new output directory")
    parser.add_argument("--binary", type=Path, default=ROOT / "target/debug/sailspan")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--timeout", type=int, help="seconds per verify invocation; timed-out rows stay undecided")
    add_model_arguments(parser)
    args = parser.parse_args()
    if args.timeout is not None and args.timeout <= 0:
        parser.error("--timeout must be positive")
    models = PR4_MODELS if args.pr4_baseline else UPSTREAM_MODELS
    try:
        required_model_files(models, args.model_dir)
        args.output.mkdir(parents=True, exist_ok=False)
        pairs = prepare_matrix(args.archives, args.output, models=models, model_dir=args.model_dir,
                               packet_delivery=args.packet_delivery)
    except (OSError, ValueError) as error:
        parser.exit(1, f"{error}\n")
    binary = (args.output / "sailspan").resolve()
    shutil.copy2(args.binary, binary)
    write_json(args.output / "runtime.json", runtime_identity(binary, args.output, pairs))
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        results = dict(pool.map(lambda p: verify(binary, p, args.timeout), pairs))
    write_json(args.output / "results.json", results)


if __name__ == "__main__":
    main()
