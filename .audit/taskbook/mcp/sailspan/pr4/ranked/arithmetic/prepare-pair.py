#!/usr/bin/env python3
"""Add a ranked certificate to an unchanged release interpreter manifest."""

import argparse
import json
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("release", type=Path, help="revision-integrated directory")
    parser.add_argument("workload", choices=("log2", "prime"))
    parser.add_argument("certificate", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()

    source = args.release / f"{args.workload}-ebpf.pair.json"
    pair = json.loads(source.read_text())
    for side in ("left", "right"):
        for field in ("program", "model", "layout"):
            if field in pair[side]:
                pair[side][field] = str((source.parent / pair[side][field]).resolve())
    pair["ranked_certificate"] = str(args.certificate.resolve(strict=True))
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(pair, indent=2) + "\n")


if __name__ == "__main__":
    main()
