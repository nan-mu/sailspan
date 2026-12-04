"""Cross-check the four release witnesses' critical accesses against raw bytes.

Usage: python3 scripts/check_release_access.py PAIR REPORT
The report must also pass sailspan check-certificate. This extra check uses
the release ABI and the base registers identified in the release listings.
"""
import hashlib
import json
import sys
from pathlib import Path


def checked(condition, detail):
    if not condition:
        raise ValueError(detail)


def critical_access(isa, raw):
    if isa == "ebpf":
        opcode, registers = raw[:2]
        direction, base = {
            0x61: ("read", registers >> 4),
            0x73: ("write", registers & 15),
        }[opcode]
        return direction, base, int.from_bytes(raw[2:4], "little", signed=True), (
            4 if opcode == 0x61 else 1
        )
    word = int.from_bytes(raw[:4], "little")
    op, width_code, base = word & 127, (word >> 12) & 7, (word >> 15) & 31
    if op == 0x23:
        direction, immediate = "write", ((word >> 25) << 5) | ((word >> 7) & 31)
    elif op == 0x03:
        direction, immediate = "read", word >> 20
    else:
        raise ValueError(f"unexpected RV32 memory opcode {op:#x}")
    return direction, base, (immediate ^ 2048) - 2048, {0: 1, 1: 2, 2: 4, 4: 1}[width_code]


def main(manifest, report):
    pair = json.loads(manifest.read_text())
    evidence = json.loads(report.read_text())
    claim = evidence["result"]["counterexample"]
    index = claim["first_difference"]
    # The base is relative to the relevant object. For just_tx JIT the
    # base is the return from lookup, as it is in the eBPF map read.
    bases = {
        "case_mark-llvm-aot": (0, "packet", 1, 11),
        "case_swap-llvm-aot": (0, "packet", 1, 11),
        "just_tx-llvm-aot": (4, "packet", 6, 10),
        "just_tx-jit": (2, "map", 1, 5),
    }
    expected_index, obj, left_base, right_base = bases[manifest.name.removesuffix(".pair.json")]
    checked(index == expected_index, "unexpected first observation index")
    for side, base in (("left", left_base), ("right", right_base)):
        source = pair[side]
        code = (manifest.parent / source["program"]).read_bytes()
        checked(hashlib.sha256(code).hexdigest() == evidence[side]["program_sha256"],
                f"{side}: wrong program")
        event = claim[side][index]
        offset = event["pc"]
        raw = code[offset:offset + (8 if side == "left" else 4)]
        direction, register, displacement, width = critical_access(source["binding"]["isa"], raw)
        fields = event["fields"]
        checked(register == base and event["kind"] == f"{obj}_{direction}"
                and int(fields["offset"].replace("#x", "0x"), 16) == displacement
                and int(fields["width"].replace("#x", "0x"), 16) == width,
                f"{side}: raw instruction disagrees with the claimed access")
        print(f"{side} file offset {offset}: {raw.hex()} {obj}_{direction} {displacement=} {width=}")


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:]))
