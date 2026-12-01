"""Prepare EXB2 AOT witness manifests from an existing release matrix.

The original comparison contract and program/layout bindings come from the
matrix. Input candidates use the published synthetic workload protocol.
"""

import argparse
import json
from pathlib import Path

from exb2_concrete import CASES, SIZE, request


def logical_input(case):
    packet = request(case)
    pins = {f"packet_{offset}": byte for offset, byte in enumerate(packet)}
    pins.update({f"ctx_{offset}": 0 for offset in range(8, 16)}, packet_length=len(packet))
    return pins


def prepare(matrix, model, output):
    output.mkdir(parents=True, exist_ok=True)
    for name, case in CASES.items():
        pair = json.loads((matrix / f"{name}-llvm-aot.pair.json").read_text())
        if pair["contract"] != {"max_packet_length": SIZE}:
            raise ValueError(f"{name}: expected original mapless EXB2 packet contract")
        for side in ("left", "right"):
            artifact = pair[side]
            artifact["model"] = str(model.resolve(strict=True))
            for key in ("program", "layout", "checker"):
                if artifact.get(key):
                    artifact[key] = str((matrix / artifact[key]).resolve(strict=True))
        pins = logical_input(case)
        pair["witness_inputs"] = f"{name}.input.json"
        (output / pair["witness_inputs"]).write_text(json.dumps(pins) + "\n")
        (output / f"{name}.pair.json").write_text(json.dumps(pair, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("matrix", type=Path)
    parser.add_argument("model", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    prepare(args.matrix, args.model, args.output)
