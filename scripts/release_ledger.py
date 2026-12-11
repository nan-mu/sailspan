"""Checkpoint and independently audit the pinned packet-delivery release matrix (Python 3.11+)."""
import argparse
import hashlib
from concurrent.futures import ThreadPoolExecutor, as_completed
from contextlib import contextmanager, nullcontext
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import tomllib

import check_release_matrix as strict
import release_matrix as matrix
from release_checks import ledger_run
from release_checks.ledger_proof import check_saved_proof, source_proof
from release_matrix import ASSETS, ROOT, digest, require


ASSETS_SHA256 = "ee382a2c563a4a90818d8d72dc589860bd286c2decd80e53eb9a38d08e016bed"
EXB2 = {"bsort", "copy", "fletcher32", "log2", "matmul", "noop", "prime", "strcmp"}
NETWORK = {"case_mark", "case_swap", "firewall", "just_drop", "just_tx"}
GROUPS = ("original", "short_controls")
SCHEMA = "sailspan.release-ledger.v1"


def original_contract(workload, short):
    if short:
        return {"max_packet_length": 0}
    contract = {"max_packet_length": 8258 if workload in EXB2 else 1518}
    if workload in ("firewall", "just_tx"):
        contract["map"] = {"id": 1, "entries": 256, "value_bytes": 4,
                           "kind": "hash" if workload == "firewall" else "array"}
    return contract


def release_bindings(archives, rebuilt, binary):
    require(digest(ASSETS) == ASSETS_SHA256, "v0.1.3 archive pins changed")
    pairs = matrix.prepare_matrix(archives, rebuilt, packet_delivery=True)
    runtime = matrix.runtime_identity(binary, rebuilt, pairs)
    runtime["elf_checker_sha256"] = digest(ROOT / "model/checker.ir")
    result = {"runtime": runtime, "assets_sha256": ASSETS_SHA256,
              "original": {}, "short_controls": {}}
    inventory = strict.load(rebuilt / "inventory.json")
    for workload in sorted(EXB2 | NETWORK):
        archive = workload + ".7z"
        files = inventory[archive]["files"]
        package = rebuilt / "artifacts" / workload
        index = tomllib.loads((package / "index.toml").read_text())
        # The complete ELF binds map and CO-RE relocations, metadata and symbols.
        # Record its raw xdp bytes separately from the map-indexed interpreter image.
        elf = package / index["bpf"]["path"]
        sections, = json.loads(subprocess.check_output(
            ["llvm-readelf", "--elf-output-style=JSON", "--sections", elf]))
        section, = [s["Section"] for s in sections["Sections"] if s["Section"]["Name"]["Name"] == "xdp"]
        offset, size = section["Offset"], section["Size"]
        data = elf.read_bytes()
        require(0 <= offset < offset + size <= len(data), f"{workload}: invalid xdp section")
        section_hash = hashlib.sha256(data[offset:offset + size]).hexdigest()
        for mode in index["mode"]:
            name = mode["name"]
            for short in ([False, True] if workload in EXB2 else [False]):
                key = f"{workload}-{name}" + ("-short" if short else "")
                pair = rebuilt / f"{key}.pair.json"
                manifest = strict.load(pair)
                strict.compare(manifest["contract"], original_contract(workload, short), key)
                required_observation = "in_place_response" if workload in EXB2 else "packet_delivery"
                require(manifest["observation"] in ("packet_delivery", required_observation)
                        and "witness_inputs" not in manifest, f"{key}: narrowed input or observation")
                row = {"archive": archive, "archive_sha256": inventory[archive]["archive_sha256"],
                       "manifest_sha256": digest(pair), "contract": manifest["contract"],
                       "left_xdp_sha256": section_hash, "left_xdp_file_offset": offset,
                       "required_observation": required_observation,
                       "verifier_observation": manifest["observation"]}
                if "map" in row["contract"]:
                    row["map_observation"] = {
                        "host": "nan-mu/xpost", "revision": "9cb03b795c8d45c5d107cf8e63b90dca6f1dcb56",
                        "profile": "exclusive_ingress_lease",
                        "state_at": ["visible_helper", "termination", "fault"],
                        "control_plane_reads": "after_release",
                        "preserve": ["map_identity", "boundary_order", "committed_contents"],
                    }
                for side in ("left", "right"):
                    source = manifest[side]
                    program = source["program"]
                    row[side] = {"path": program, "sha256": digest(rebuilt / program),
                                 "model": source["model"], "binding": source["binding"]}
                layout = manifest["right"]["layout"]
                row["layout"] = {"path": layout, "sha256": digest(rebuilt / layout)}
                if "object" in mode:
                    obj = mode["object"]["path"]
                    row["right_object"] = {"path": f"artifacts/{workload}/{obj}", "sha256": files[obj]}
                row["proof_inputs"] = {manifest[field]: digest(rebuilt / manifest[field])
                                       for field in ("ranked_certificate", "jit_boundaries")
                                       if field in manifest}
                result["short_controls" if short else "original"][key] = row
    expected = {strict.pair_name(pair) for pair in pairs}
    require(len(pairs) == len(expected) == 63 and len(result["original"]) == 39 and
            len(result["short_controls"]) == 24 and expected == result["original"].keys()
            | result["short_controls"].keys(), "unexpected original or short row set")
    return result


def new_ledger(bindings):
    ledger = {"schema": SCHEMA, **bindings}
    for group in GROUPS:
        ledger[group] = {name: {"input": value, "attempt": None, "status": "pending"}
                         for name, value in bindings[group].items()}
    return ledger


def check_bindings(saved, bindings):
    # Immutable pins are mandatory even for repair. A damaged attempt or
    # certificate is local to its row and must not block other rows' recovery.
    fixed = dict(saved)
    strict.compare(fixed.pop("schema"), SCHEMA, "ledger.schema")
    for group in GROUPS:
        fixed[group] = {name: row["input"] for name, row in saved[group].items()}
    strict.compare(fixed, bindings, "ledger")


def save(path, data):
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as tmp:
        tmp.write((json.dumps(data, ensure_ascii=False, indent=2, sort_keys=True) + "\n").encode())
    Path(tmp.name).replace(path)


@contextmanager
def writer(directory):
    # Serialize writers across CLI processes. OS releases the lock on interruption.
    # An existing ledger can always be read independently via atomic replacement.
    if os.name == "nt":
        import msvcrt
        with (directory / ".writer.lock").open("a+b") as handle:
            handle.seek(0)
            msvcrt.locking(handle.fileno(), msvcrt.LK_NBLCK, 1)
            yield
    else:
        import fcntl
        with (directory / ".writer.lock").open("a+b") as handle:
            fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
            yield


def evidence_file(directory, sha):
    require(isinstance(sha, str) and len(sha) == 64 and
            all(c in "0123456789abcdef" for c in sha), "invalid evidence digest")
    return directory / "evidence" / (sha + ".json.gz")


def run_row(binary, pair, timeout, directory, solver_timeout, row_timeout):
    name, summary = ledger_run.verify(binary, pair, timeout, solver_timeout, row_timeout)
    attempt = {"verify_timeout_seconds": timeout, "solver_timeout_seconds": solver_timeout,
               "row_timeout_seconds": row_timeout, "summary": summary, "files": {}}
    if summary.get("verify_timeout_seconds") is None:
        for suffix in ([".json.gz", ".certificate.json.gz"]
                       if summary["verdict"] == "different" else [".json.gz"]):
            source = pair.parent / (name + suffix)
            sha = digest(source)
            destination = evidence_file(directory, sha)
            destination.parent.mkdir(exist_ok=True)
            # Rebuild and ledger directories can be on different volumes.
            with tempfile.NamedTemporaryFile(dir=destination.parent, delete=False) as tmp:
                with source.open("rb") as report:
                    shutil.copyfileobj(report, tmp)
            Path(tmp.name).replace(destination)
            attempt["files"][name + suffix] = sha
    return attempt


def check_report_input(report, inputs, runtime, name):
    contract = {"min_packet_length": 0, "fixed_inputs": {}, "fixed_bytes": {}, "parameters": {},
                "map": None, **inputs["contract"]}
    strict.compare(report["contract"], contract, name + ".contract")
    require(report["observation"] == inputs["verifier_observation"], f"{name}: incorrect observation")
    for side in ("left", "right"):
        spec = inputs[side]
        layout = inputs["layout"] if side == "right" else {}
        binding = {"packet_base": 4096, "ctx_base": 8192, "stack_top": 16384, "code_base": 0,
                   **spec["binding"]}
        source = {"binding": binding, "program": spec["path"], "layout": layout.get("path"),
                  "model": spec["model"], "checker": None}
        expected = {"program_sha256": spec["sha256"], "source": source,
                    "checker_sha256": runtime["elf_checker_sha256"] if side == "left" else None,
                    "layout_sha256": layout.get("sha256"), "model_sha256": runtime["models"][spec["model"]]}
        strict.compare(report[side], expected, f"{name}.{side}")


def check_attempt(directory, name, row, runtime, *, validate_stored_proof=True):
    require(not (row.keys() - {"input", "attempt", "status", "source_proof", "proof_error"}),
            f"{name}: unexpected row fields")
    status = row["status"]
    require(status in ("pending", "equivalent") and ("source_proof" in row) == (status == "equivalent"),
            f"{name}: inconsistent proof status")
    if "proof_error" in row:
        require(status == "pending" and isinstance(row["proof_error"], str) and row["proof_error"],
                f"{name}: inconsistent failed proof")
    attempt = row["attempt"]
    terminal = row["status"] == "equivalent" and validate_stored_proof
    if terminal:
        require(isinstance(row.get("source_proof"), dict) and isinstance(attempt, dict)
                and attempt.get("summary", {}).get("verdict") == "equivalent",
                f"{name}: incomplete recorded equivalence")
    if attempt is None:
        return
    fields = {"verify_timeout_seconds", "summary", "files"}
    budgets = {"solver_timeout_seconds", "row_timeout_seconds"}
    require(set(attempt) in (fields, fields | budgets), f"{name}: malformed attempt")
    for key in budgets & attempt.keys():
        require(type(attempt[key]) is int and attempt[key] > 0, f"{name}: invalid {key}")
    timeout = attempt["verify_timeout_seconds"]
    require(type(timeout) is int and timeout > 0, f"{name}: invalid time budget")
    summary = attempt["summary"]
    if "run_error" in summary:
        require(set(summary) == {"verdict", "run_error"} and summary["verdict"] == "undecided"
                and isinstance(summary["run_error"], str) and summary["run_error"]
                and attempt["files"] == {}, f"{name}: malformed failed run")
        return
    if "verify_timeout_seconds" in summary:
        strict.compare(summary, {"verdict": "undecided", "verify_timeout_seconds": timeout,
                                 "obligations": ["verify did not produce a complete report"]}, name)
        expected = set()
    else:
        require(summary["verdict"] in ("undecided", "equivalent", "different"),
                f"{name}: unknown verdict")
        expected = {name + ".json.gz"}
        if summary["verdict"] == "different":
            expected.add(name + ".certificate.json.gz")
    require(set(attempt["files"]) == expected, f"{name}: missing or unexpected evidence")
    for filename, sha in attempt["files"].items():
        require(digest(evidence_file(directory, sha)) == sha, f"{filename}: evidence digest differs")
    if expected:
        report = strict.load(evidence_file(directory, attempt["files"][name + ".json.gz"]))
        check_report_input(report, row["input"], runtime, name)
        if terminal:
            check_saved_proof(row["source_proof"], report, row["input"])
            require(row["source_proof"]["receipt"]["rocq"]["checker_binary_sha256"]
                    == runtime["binary_sha256"], f"{name}: source checker differs from verifier")
        sha = attempt["files"].get(name + ".certificate.json.gz")
        cert = strict.load(evidence_file(directory, sha)) if sha else None
        strict.compare(summary, matrix.verification_summary(report, cert), name + ".summary")


def check_program(binary, pair, row, directory, args):
    name = strict.pair_name(pair)
    inputs, attempt = row["input"], row["attempt"]
    require(inputs["verifier_observation"] == inputs["required_observation"],
            "EXB2 requires in-place readback after every normal return, including ABORTED")
    require(attempt and attempt["files"], "no complete verification report")
    require(attempt["summary"]["verdict"] == "equivalent",
            "requires a whole-program theorem or a validated independent difference replay")
    report = strict.load(evidence_file(directory, attempt["files"][name + ".json.gz"]))
    # The kernel consumer authenticates all its sources and builds a fresh
    # instance over the reconstructed manifest. A component receipt fails here
    # before the ordinary SMT verifier is allowed to contribute to a verdict.
    proof = source_proof(binary, pair, report, inputs, args.support, args.generated,
                         args.proof_timeout, args.solver_timeout)
    with tempfile.TemporaryDirectory() as tmp:
        reports = Path(tmp)
        for filename, sha in attempt["files"].items():
            shutil.copyfile(evidence_file(directory, sha), reports / filename)
        verdict = strict.check_row(binary, pair, reports, attempt["summary"], args.timeout,
                                   args.solver_timeout)
    require(verdict == "equivalent", "source and symbolic verdicts disagree")
    return proof


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=["init", "run", "prove", "inspect", "check"])
    parser.add_argument("archives", type=Path)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--binary", type=Path, default=ROOT / "target/release/sailspan")
    parser.add_argument("--row", action="append", help="select a row to run (repeatable)")
    parser.add_argument("--retry", action="store_true", help="rerun previously attempted rows")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--timeout", type=int, default=60)
    parser.add_argument("--row-timeout", type=int, default=900, help="combined external command budget per run row")
    parser.add_argument("--solver-timeout", type=int, default=30)
    parser.add_argument("--support", type=Path, help="pinned Rocq support source tree")
    parser.add_argument("--generated", type=Path, help="generated Sail Rocq source tree")
    parser.add_argument("--proof-timeout", type=int, default=900)
    args = parser.parse_args()
    require(min(args.jobs, args.timeout, args.solver_timeout, args.proof_timeout, args.row_timeout) > 0, "expected positive budgets")
    require(args.command in ("run", "prove") or not args.row, "row selection requires run or prove")
    require(args.command == "run" or not args.retry, "--retry requires run")
    binary = args.binary.resolve()
    directory = args.directory
    directory.mkdir(parents=True, exist_ok=True)
    ledger_file = directory / "ledger.json"
    with tempfile.TemporaryDirectory(prefix="sailspan-ledger-") as tmp:
        rebuilt = Path(tmp)
        bindings = release_bindings(args.archives, rebuilt, binary)
        if args.command == "init":
            with writer(directory):
                require(not ledger_file.exists(), "ledger already exists")
                save(ledger_file, new_ledger(bindings))
            print("39 original rows and 24 short controls initialized")
            return 0
        with writer(directory) if args.command in ("run", "prove") else nullcontext():
            ledger = strict.load(ledger_file)
            check_bindings(ledger, bindings)
            rows = {name: row for group in GROUPS for name, row in ledger[group].items()}
            selected = set(args.row) if args.row else rows.keys()
            require(not selected - rows.keys(), "unknown row selection")
            if args.command == "inspect" or (args.command == "run" and not args.retry):
                for name in selected:
                    check_attempt(directory, name, rows[name], ledger["runtime"])
            if args.command == "run":
                with ThreadPoolExecutor(max_workers=args.jobs) as pool:
                    futures = {pool.submit(run_row, binary, rebuilt / f"{name}.pair.json",
                                           args.timeout, directory, args.solver_timeout, args.row_timeout): name
                               for name in sorted(selected)
                               if args.retry or rows[name]["attempt"] is None}
                    for future in as_completed(futures):
                        name = futures[future]
                        row = rows[name]
                        row.pop("source_proof", None)
                        row.pop("proof_error", None)
                        row["status"] = "pending"
                        try:
                            row["attempt"] = future.result()
                            check_attempt(directory, name, row, ledger["runtime"])
                        except (ValueError, OSError, KeyError, TypeError, subprocess.SubprocessError) as error:
                            row["attempt"] = {"verify_timeout_seconds": args.timeout,
                                              "row_timeout_seconds": args.row_timeout,
                                              "solver_timeout_seconds": args.solver_timeout, "files": {},
                                              "summary": {"verdict": "undecided", "run_error": str(error)}}
                            print(f"{name}: failed: {error}", flush=True)
                        save(ledger_file, ledger)
            counts = {}
            for group in GROUPS:
                counts[group] = {"total": len(ledger[group]), "attempted": 0, "accepted": 0}
                for name, row in ledger[group].items():
                    counts[group]["attempted"] += int(row["attempt"] is not None)
                    if args.command not in ("prove", "check") or name not in selected:
                        continue
                    try:
                        check_attempt(directory, name, row, ledger["runtime"],
                                      validate_stored_proof=args.command == "check")
                        if args.command == "check":
                            require("source_proof" in row, "no independently checkable terminal proof")
                        proof = check_program(binary, rebuilt / f"{name}.pair.json", row,
                                              directory, args)
                        if args.command == "check":
                            strict.compare(row["source_proof"], proof, name + ".source_proof")
                        else:
                            row.update(status="equivalent", source_proof=proof)
                            row.pop("proof_error", None)
                            save(ledger_file, ledger)
                        counts[group]["accepted"] += 1
                    except (ValueError, OSError, KeyError, TypeError, subprocess.SubprocessError) as error:
                        if args.command == "prove":
                            row.update(status="pending", proof_error=str(error))
                            row.pop("source_proof", None)
                            save(ledger_file, ledger)
                        print(f"{name}: pending: {error}", flush=True)
            print(json.dumps(counts, sort_keys=True))
            return int(args.command in ("prove", "check") and
                       sum(c["accepted"] for c in counts.values()) != len(selected))


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (ValueError, KeyError, TypeError, OSError, subprocess.SubprocessError) as error:
        raise SystemExit(str(error)) from error
