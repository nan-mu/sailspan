"""Check the two published site inventories, optionally against extracted images."""

import csv
import hashlib
import sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent


def read(name):
    with (HERE / name).open(encoding="utf-8", newline="") as stream:
        yield from csv.DictReader(stream)


def image(row):
    return row["program"], row["mode"]


def key(row, pc, ordinal):
    return (*image(row), int(row["packet_bytes"]), row["kind"], int(pc), int(ordinal))


def check_artifacts(root, images, sites):
    binaries = {}
    for r in images:
        p, m = image(r)
        folder = root / p
        for column, path in (
            ("source", folder / (p + ".c")),
            ("image", folder / "images" / (m + ".bin")),
            ("layout", folder / "images" / (m + ".json")),
        ):
            data = path.read_bytes()
            if hashlib.sha256(data).hexdigest() != r[column + "_sha256"]:
                raise SystemExit(f"SHA-256 mismatch at {path}")
            if column == "image":
                binaries[p, m] = data
    for r in sites:
        pc = int(r["pc"])
        raw = bytes.fromhex(r["encoding"])
        if not raw or binaries[image(r)][pc:pc + len(raw)] != raw:
            raise SystemExit(f"Instruction mismatch at {image(r)} {pc}")


def main():
    images = list(read("inputs.csv"))
    sites = list(read("sites.csv"))
    trees = list(read("trees.csv"))
    programs = {r["program"] for r in images}
    matrix = {(p, m) for p in programs for m in ("ebpf", "jit", "llvm-aot")}
    if len(images) != 39 or len(programs) != 13 or any(
        {image(r) for r in rows} != matrix for rows in (images, sites, trees)
    ):
        raise SystemExit("Expected 13 programs and all three modes for each")
    expected = Counter()
    actual = Counter()
    for r in sites:
        if int(r["pc_hex"], 16) != int(r["pc"]):
            raise SystemExit(f"PC mismatch in {r}")
        expected[key(r, r["pc"], r["ordinal"])] += 1
    for r in trees:
        pairs = r["pc_ordinal"].split()
        shapes = r["leaves_cases"].split()
        if len(pairs) != int(r["count"]) or len(shapes) != len(pairs):
            raise SystemExit(f"Count mismatch in {r}")
        for pair, shape in zip(pairs, shapes):
            leaves, cases = map(int, shape.split(":"))
            if not 1 <= leaves <= cases:
                raise SystemExit(f"Invalid leaf or case count in {r}")
            pc, ordinal = pair.split(":")
            actual[key(r, pc, ordinal)] += 1
    if any(n != 1 for n in expected.values()):
        raise SystemExit("Duplicate expected site")
    if expected != actual:
        raise SystemExit(f"Missing {expected - actual}\nUnexpected {actual - expected}")
    if len(sys.argv) == 2:
        check_artifacts(Path(sys.argv[1]), images, sites)
    elif len(sys.argv) > 2:
        raise SystemExit("Usage: python3 check.py [artifacts-directory]")
    print(f"{len(matrix)} images, {len(actual)} sites matched")
    for mode in ("ebpf", "jit", "llvm-aot"):
        keys = [key for key in actual if key[1] == mode]
        instructions = {(program, pc) for program, _, _, _, pc, _ in keys}
        print(mode, len(instructions), "instruction PCs,", len(keys), "sites")


if __name__ == "__main__":
    main()
