"""Independently check the 13 archived v0.1.3 difference witnesses.

Run with MATRIX, a release-matrix directory containing manifests and artifacts.
The historical second positional libbpf-mcu checkout argument is accepted for
compatibility. The oracle now executes the release eBPF ELF directly.
Requires LLVM tools (llvm-readelf, llvm-mc and llvm-objdump) on PATH.
"""

import argparse
import gzip
import hashlib
import json
import re
import struct
import subprocess
from dataclasses import asdict
from pathlib import Path

from raw_machine import Event, Memory, disassemble, require, run_bpf, run_rv

AUDIT = Path(__file__).resolve().parents[2] / ".audit/taskbook/mcp/sailspan/pr4"
EXB2 = ("noop", "prime", "log2", "copy", "fletcher32", "bsort", "strcmp", "matmul")
PREFIXES = {
    ("case_mark", "llvm-aot"): 1,
    ("case_swap", "llvm-aot"): 1,
    ("just_tx", "llvm-aot"): 5,
    ("just_tx", "jit"): 3,
    ("firewall", "jit"): 3,
}
MAPS = {"just_tx": ("rxcnt", "array"), "firewall": ("blacklist", "hash")}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def reported_integer(text):
    if re.fullmatch(r"#x[0-9a-fA-F]+", text):
        return int(text[2:], 16)
    if re.fullmatch(r"#b[01]+", text):
        return int(text[2:], 2)
    raise ValueError(f"unsupported witness field {text!r}")


def read_state(inputs, capacity, map_contract):
    remaining = dict(inputs)

    def take(name, bits):
        value = reported_integer(remaining.pop(name))
        require(0 <= value < 1 << bits, f"out-of-range input {name}")
        return value

    length = take("packet_length", 64)
    require(length <= capacity, "packet length outside release contract")
    packet = bytes(take(f"packet_{i}", 8) for i in range(capacity))[:length]
    ctx = bytes(take(f"ctx_{i}", 8) for i in range(8, 16))
    slots = []
    if map_contract:
        for i in range(map_contract["entries"]):
            hash_map = map_contract["kind"] == "hash"
            key = take(f"map_key_{i}", 32) if hash_map else i
            present = take(f"map_present_{i}", 1) if hash_map else True
            value = take(f"map_value_{i}", 32)
            slots.append((present, key, value.to_bytes(4, "little")))
    require(not remaining, f"unexpected witness inputs: {list(remaining)}")
    return packet, ctx, slots


def elf_sections(path, raw, machine, elf_class):
    listing, = json.loads(subprocess.check_output(
        ["llvm-readelf", "--elf-output-style=JSON", "--sections", "--relocations", "--file-header",
         path], text=True,
    ))
    header = listing["ElfHeader"]
    require(header["Machine"]["Value"] == machine
            and header["Ident"]["Class"]["Value"] == elf_class
            and header["Ident"]["DataEncoding"]["Value"] == 1
            and header["Type"] == "Relocatable (0x1)", f"wrong ELF format for {path}")
    sections = {s["Section"]["Index"]: s["Section"] for s in listing["Sections"]}

    def section(name):
        match, = (s for s in sections.values() if s["Name"]["Name"] == name)
        offset, size = match["Offset"], match["Size"]
        require(0 <= offset <= offset + size <= len(raw), f"invalid ELF section {name}")
        return match["Index"], offset, raw[offset:offset + size]

    index, offset, code = section("xdp")
    require(not any(s["Size"] and s["Flags"]["Value"] & 4 and s["Index"] != index
                    for s in sections.values()), f"additional executable code in {path}")
    relocations = [
        item["Relocation"] for group in listing["Relocations"]
        if sections[group["SectionIndex"]]["Info"] == index for item in group["Relocs"]
    ]
    return offset, code, relocations


def ebpf_code(path, raw, binding):
    offset, code, relocs = elf_sections(path, raw, 247, 2)
    map_binding = binding.get("map")
    if not map_binding:
        require(not relocs, "unexpected eBPF relocation")
        return offset, code, {}
    relocation, = relocs
    pc = relocation["Offset"]
    require(relocation["Type"]["Name"] == "R_BPF_64_64"
            and relocation["Symbol"]["Name"] == map_binding["symbol"]
            and pc % 8 == 0 and 0 <= pc <= len(code) - 16 and code[pc] == 0x18
            and "Addend" not in relocation, "unsupported eBPF map relocation")
    return offset, code, {pc: map_binding["handle"]}


def bind_rv32(code, layout, binding, mode, map_contract):
    fixups = layout["fixups"]
    if not map_contract:
        require(not fixups and not layout["maps"], "unexpected portable map or fixup")
        return code, code

    map_binding = binding["map"]
    map_layout, = layout["maps"]
    region, = (r for r in layout["regions"] if r["kind"] == "maps")
    require(map_layout["name"] == map_binding["symbol"]
            and map_layout["map_type"] == (1 if map_contract["kind"] == "hash" else 2)
            and map_layout["len"] == map_contract["entries"]
            and map_layout["value_layout"] == [32]
            and map_layout["key_layout"] == ([32] if map_contract["kind"] == "hash" else None)
            and map_layout["offset"] == region["offset"]
            and map_layout["placeholder_bytes"] == region["size"]
            and map_binding["handle"] == binding["code_base"] + map_layout["offset"],
            "inconsistent portable map binding")
    kinds = {"hi20", "lo12-i", "call-pcrel"} if mode == "llvm-aot" else {"map-lddw", "call-abs"}
    require(len(fixups) == len(kinds) and {f["kind"] for f in fixups} == kinds,
            "unsupported RV32 relocation set")

    patched = bytearray(code)
    unrelocated = bytearray(code)
    used = set()
    for fixup in fixups:
        at, kind = fixup["offset"], fixup["kind"]
        words = {"hi20": 1, "lo12-i": 1, "call-pcrel": 2, "call-abs": 2, "map-lddw": 4}[kind]
        span = set(range(at, at + 4 * words))
        require(fixup["addend"] == 0 and at % 2 == 0 and 0 <= at <= len(code) - 4 * words
                and not used.intersection(span), f"invalid RV32 relocation at {at:#x}")
        used.update(span)
        published = struct.unpack_from("<" + "I" * words, code, at)
        shell = list(published)
        if kind in ("hi20", "call-pcrel", "call-abs", "map-lddw"):
            shell[0] &= 0xfff
        if kind == "lo12-i":
            shell[0] &= 0xfffff
        if words >= 2:
            shell[1] &= 0xfffff
        if kind.startswith("call-"):
            require(fixup["target"] == "helper_dispatcher", "unbound dispatcher fixup")
            value = binding["lookup_target"]
            canonical = 0
            if kind == "call-pcrel":
                value -= binding["code_base"] + at
                canonical = -at
        else:
            require(fixup["target"] == map_layout["name"], "unbound map fixup")
            value = map_binding["handle"]
            canonical = map_layout["offset"]

        if kind == "hi20":
            require(shell[0] & 0x7f == 0x37, "invalid LUI map placeholder")
        elif kind == "lo12-i":
            require(shell[0] & 0x707f == 0x13, "invalid ADDI map placeholder")
        elif kind.startswith("call-"):
            expected = [0x97, 0x80e7] if kind == "call-pcrel" else [0x337, 0x300e7]
            require(shell == expected, "invalid RV32 dispatcher placeholder")
        else:
            low, high = (shell[i] >> 7 & 31 for i in (0, 2))
            require(low and high and low != high
                    and shell == [low << 7 | 0x37, low << 15 | low << 7 | 0x13,
                                  high << 7 | 0x37, high << 15 | high << 7 | 0x13],
                    "invalid JIT LDDW placeholder")

        def encode(target):
            encoded = shell.copy()
            if kind != "lo12-i":
                encoded[0] |= (target + 0x800) & 0xfffff000
            if kind != "hi20":
                encoded[0 if kind == "lo12-i" else 1] |= (target & 0xfff) << 20
            return tuple(encoded)

        require(encode(canonical) == published, f"noncanonical RV32 relocation at {at:#x}")
        fmt = "<" + "I" * words
        struct.pack_into(fmt, unrelocated, at, *shell)
        struct.pack_into(fmt, patched, at, *encode(value))
    return patched, unrelocated


def rv_image(name, mode, layout, raw, binding, map_contract):
    require(layout["schema"] == "libbpf-mcu.portable-image.v1"
            and layout["program"] == name and layout["mode"] == mode
            and layout["base"] == 0 and layout["entry_offset"] == 0
            and layout["alignment"] == 4, "unsupported portable RV32 layout")
    regions = {}
    end = 0
    for region in sorted(layout["regions"], key=lambda r: r["offset"]):
        kind, start, size = (region[k] for k in ("kind", "offset", "size"))
        require(kind in ("code", "data", "maps") and kind not in regions
                and end <= start < start + size <= len(raw)
                and region["alignment"] == 4 and start % 4 == 0
                and not any(raw[end:start]), "unbound region or padding in RV32 image")
        regions[kind] = (start, raw[start:start + size])
        end = start + size
    require(end == len(raw) and regions["code"][0] == 0
            and ("maps" in regions) == bool(map_contract), "unsupported RV32 image placement")
    code, unrelocated = bind_rv32(regions["code"][1], layout, binding, mode, map_contract)
    rodata = regions.get("data")
    if rodata:
        start, data = rodata
        rodata = (binding["code_base"] + start, bytearray(data))
    return code, rodata, unrelocated


def comparison_key(event):
    return event.kind, event.fields


def compare_trace(actual, reported, side):
    wanted = [Event(e["pc"], e["kind"], {k: reported_integer(v) for k, v in e["fields"].items()})
              for e in reported]
    if actual != wanted:
        for i, (seen, claim) in enumerate(zip(actual, wanted), start=1):
            if seen != claim:
                raise ValueError(f"{side} event {i} differs: executed {seen}, archived {claim}")
        raise ValueError(f"{side} trace length differs: executed {len(actual)}, archived {len(wanted)}")


def verify_row(matrix, reports, inventory, name, mode, prefix, decimal):
    row_name = f"{name}-{mode}"
    files = inventory[f"{name}.7z"]["files"]
    package = matrix / "artifacts" / name

    def read(relative, expected=None):
        data = (package / relative).read_bytes()
        identity = digest(data)
        require(identity == files[relative] and (expected is None or identity == expected),
                f"published asset digest differs for {relative}")
        return data

    report_path = reports / f"{row_name}.json.gz"
    with gzip.open(report_path, "rt") as stream:
        report = json.load(stream)
    claim = report["result"]["counterexample"]
    manifest = json.loads((matrix / f"{row_name}.pair.json").read_text())
    capacity = 8258 if name in EXB2 else 1518
    required_contract = {"max_packet_length": capacity}
    map_contract = None
    if name in MAPS:
        symbol, kind = MAPS[name]
        map_contract = {"id": 1, "entries": 256, "kind": kind, "value_bytes": 4}
        required_contract["map"] = map_contract
    require(manifest["contract"] == required_contract
            and report["contract"] == {"max_packet_length": capacity, "min_packet_length": 0,
                                       "map": map_contract, "fixed_bytes": {}, "fixed_inputs": {},
                                       "parameters": {}}, "unexpected release contract")

    bindings = {}
    for side in ("left", "right"):
        is_bpf = side == "left"
        binding = {"isa": "ebpf" if is_bpf else "rv32", "entry": "xdp" if is_bpf else "0",
                   "packet_base": 131072 if name in EXB2 else 4096,
                   "ctx_base": 8192, "stack_top": 16384, "code_base": 0 if is_bpf else 65536}
        binding.update(manifest[side]["binding"])
        require(binding == report[side]["source"]["binding"]
                and set(binding) <= {"isa", "entry", "packet_base", "ctx_base", "stack_top",
                                     "code_base", "map", "lookup_target"}
                and (binding["isa"], binding["entry"]) == (("ebpf", "xdp") if is_bpf else ("rv32", "0"))
                and (binding["code_base"] == 0 if is_bpf else 0 <= binding["code_base"] < 1 << 32)
                and ("map" in binding) == bool(map_contract)
                and ("lookup_target" in binding) == (bool(map_contract) and not is_bpf),
                f"unsupported or inconsistent {side} binding")
        if map_contract:
            require(binding["map"]["symbol"] == symbol, f"unexpected {side} map symbol")
        bindings[side] = binding

    for side, relative in (("left", f"objects/{name}_bpf.o"), ("right", f"images/{mode}.bin")):
        require(manifest[side]["program"] == f"artifacts/{name}/{relative}",
                f"unexpected {side} program path")
    require(manifest["right"]["layout"] == f"artifacts/{name}/images/{mode}.json",
            "unexpected RV32 layout path")
    packet, ctx, slots = read_state(claim["input"], capacity, map_contract)
    if name in EXB2:
        require(len(packet) == capacity, "expected a full EXB2 witness")
    obj = f"objects/{name}_bpf.o"
    file_base, bpf, bpf_relocs = ebpf_code(
        package / obj, read(obj, report["left"]["program_sha256"]), bindings["left"],
    )
    packed_bpf = bytearray(bpf)
    for pc in bpf_relocs:
        require(packed_bpf[pc + 1] >> 4 == 0, "unexpected eBPF ELF map marker")
        packed_bpf[pc + 1] |= 0x10
    require(packed_bpf == read("images/ebpf.bin"),
            "eBPF ELF code differs from release image after applying map marker")
    layout = json.loads(read(f"images/{mode}.json", report["right"]["layout_sha256"]))
    raw = read(f"images/{mode}.bin", report["right"]["program_sha256"])
    code, rodata, unrelocated = rv_image(name, mode, layout, raw, bindings["right"], map_contract)
    if mode == "llvm-aot":
        obj = f"objects/{name}_rv32.o"
        _, aot, relocations = elf_sections(package / obj, read(obj), 243, 1)
        require(aot == unrelocated, "AOT ELF text differs from published image before relocation")
        kinds = {"R_RISCV_HI20": "hi20", "R_RISCV_LO12_I": "lo12-i",
                 "R_RISCV_CALL_PLT": "call-pcrel"}
        elf_fixups = [(r["Offset"], kinds[r["Type"]["Name"]], r["Symbol"]["Name"], r["Addend"])
                      for r in relocations]
        layout_fixups = [(r["offset"], r["kind"], r["target"], r["addend"]) for r in layout["fixups"]]
        require(sorted(elf_fixups) == sorted(layout_fixups), "AOT ELF relocations differ from layout")
    left_mem = Memory(bindings["left"], packet, ctx, map_contract=map_contract, slots=slots)
    right_mem = Memory(bindings["right"], packet, ctx, rodata, map_contract, slots)
    left = run_bpf(bpf, file_base, bpf_relocs, left_mem, prefix)
    right = run_rv(disassemble(code, decimal), right_mem, bindings["right"]["code_base"],
                   layout["entry_offset"], bindings["right"].get("lookup_target"), prefix)
    if prefix is None:
        require(left[-1].kind == right[-1].kind == "finish", "unfinished EXB2 execution")
        require(left_mem.packet == right_mem.packet, "EXB2 final packet differs")
    else:
        require(len(left) == len(right) == prefix, "expected complete first-difference prefix")

    first = next((i for i, (a, b) in enumerate(zip(left, right))
                  if comparison_key(a) != comparison_key(b)), None)
    require(first is not None and first == (0 if prefix is None else prefix - 1)
            and claim["first_difference"] == first, "first differing observation disagrees")
    compare_trace(left, claim["left"][:prefix], "left")
    compare_trace(right, claim["right"][:prefix], "right")
    return {
        "row": row_name, "packet_length": len(packet), "packet_sha256": digest(packet),
        "ctx_extra": ctx.hex(), "first_difference_1_based": first + 1,
        "bindings": bindings, "witness_report_sha256": digest(report_path.read_bytes()),
        "map_slot_state_sha256": digest(json.dumps([
            (present, key, value.hex()) for present, key, value in slots
        ]).encode()) if map_contract else None,
        "left_program_sha256": report["left"]["program_sha256"],
        "right_program_sha256": digest(raw), "bound_rv32_code_sha256": digest(code),
        "left": [asdict(event) for event in left], "right": [asdict(event) for event in right],
        "final_packet_sha256": digest(left_mem.packet) if prefix is None else None,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("matrix", type=Path)
    parser.add_argument("libbpf_mcu", nargs="?", type=Path, help="legacy compatibility argument")
    parser.add_argument("--reports", type=Path, default=AUDIT / "full-domain/reports",
                        help="directory containing verification reports for the witnesses")
    parser.add_argument("--decimal", action="store_true", help="decode immediates in decimal")
    parser.add_argument("--json", action="store_true", help="emit validated traces and asset digests")
    args = parser.parse_args()
    inventory = json.loads((AUDIT / "complete-v0.1.3/inventory.json").read_text())
    rows = {(name, "llvm-aot"): None for name in EXB2}
    rows.update(PREFIXES)
    results = []
    for (name, mode), prefix in rows.items():
        try:
            result = verify_row(args.matrix, args.reports, inventory, name, mode, prefix, args.decimal)
        except (ValueError, KeyError) as error:
            parser.exit(1, f"{name}-{mode}: {error}\n")
        if args.json:
            results.append(result)
        else:
            left, right = result["left"], result["right"]
            first = result["first_difference_1_based"]
            print(f'{result["row"]} packet={result["packet_length"]} '
                  f'events={len(left)}/{len(right)} first={first} '
                  f'left={left[first-1]} right={right[first-1]}', flush=True)
    if args.json:
        print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
