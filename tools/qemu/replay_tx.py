"""Re-solve just_tx with only the archived eBPF input, then run three fresh guests."""

import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

from check import check


def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def replay(root, archive, out):
    out.mkdir(parents=True, exist_ok=False)
    source = archive / "just_tx-ebpf.json"
    inputs = json.loads(source.read_bytes())["paths"][18]["inputs"]
    assignment = out / "inputs.json"
    assignment.write_text(json.dumps(inputs, sort_keys=True, separators=(",", ":")))
    guest = out / "guest.elf"
    shutil.copyfile(archive / "guest.elf", guest)
    pairs = ["just_tx-" + mode for mode in ("ebpf", "jit", "llvm-aot")]
    report = dict(
        source=str(source),
        source_sha256=digest(source),
        path=18,
        inputs_sha256=digest(assignment),
        guest_sha256=digest(guest),
        modes={},
    )
    for pair in pairs:
        dest = out / (pair + ".json")
        with (out / (pair + ".log")).open("w") as log:
            subprocess.run(
                [
                    "target/release/examples/qemu_paths",
                    root,
                    pair,
                    "82",
                    dest,
                    "--inputs",
                    assignment,
                ],
                stdout=log,
                stderr=subprocess.STDOUT,
                check=True,
            )
        doc = json.loads(dest.read_bytes())
        (path,) = doc["paths"]
        assert path["inputs"] == inputs
        report["modes"][pair] = dict(
            image=doc["image"],
            leaf=path["leaf"],
            case=path["case"],
            instance=path["instance"],
            model_sha256=digest(dest),
        )
        print(pair, "SAT", path["leaf"], path["case"], flush=True)
    (out / "models.json").write_text(json.dumps(report, indent=2))
    container = "sailspan-tx-" + str(os.getpid())
    env = dict(
        os.environ,
        SAILSPAN_QEMU_OUT=str(out.resolve()),
        SAILSPAN_QEMU_CONTAINER=container,
    )
    try:
        subprocess.run(["sh", "tools/qemu/setup.sh"], env=env, check=True)
        for pair in pairs:
            subprocess.run(
                ["sh", "tools/qemu/run.sh", root, pair, "0"], env=env, check=True
            )
            check(out / pair, 0)
            file = out / (pair + "-0.actual.json")
            actual = json.loads(file.read_bytes())
            assert actual["guest"] == report["guest_sha256"]
            trace = actual["trace"]
            (call,) = [i for i, row in enumerate(trace) if "helper" in row]
            first = trace[call].get("post") or trace[call + 1]
            final = actual["final"]
            key = trace[call]["helper"]["key"]
            before = int.from_bytes(bytes.fromhex(first["value"]), "little")
            after = int.from_bytes(bytes.fromhex(final["value"]), "little")
            assert (
                before == inputs[f"map_value_{key}"] and after == (before + 1) % 2**32
            )
            assert actual["action"] == 3
            outcome = dict(
                action=actual["action"],
                packet=final["packet"],
                ctx_extra=final["ctx"][16:],
                length=inputs["packet_length"],
                key=key,
                before=before,
                after=after,
            )
            assert report.setdefault("outcome", outcome) == outcome
            report["modes"][pair].update(
                actual_sha256=digest(file),
                steps=len(trace),
                helper_pc=trace[call]["pc"],
                finish_pc=trace[-1]["pc"],
            )
    finally:
        subprocess.run(["docker", "rm", "-f", container], check=True)
    (out / "comparison.json").write_text(json.dumps(report, indent=2))


if __name__ == "__main__":
    replay(*map(Path, sys.argv[1:]))
