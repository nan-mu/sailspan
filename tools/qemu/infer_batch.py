"""Generate the exact sweep inputs, with bounded concurrency and fail-fast cancellation."""

import csv
from pathlib import Path
import subprocess
import sys
import time

root, inventory, seed, *names = sys.argv[1:]
rows = {r["pair"]: r for r in csv.DictReader(open(inventory))}
pending = names or sorted(
    (
        n
        for n in rows
        if n.endswith("-short") and not Path(f".work/qemu/{n}.json").exists()
    ),
    key=lambda n: int(rows[n]["right_ms"]),
)
active = {}
try:
    while pending or active:
        while len(active) < 3 and pending:
            n = pending.pop()
            f = Path(".work/qemu") / n
            assert not f.with_suffix(".json").exists()
            with f.with_suffix(".log").open("w") as log:
                active[n] = subprocess.Popen(
                    [
                        "target/release/examples/qemu_paths",
                        root,
                        n,
                        rows[n]["packet_length"],
                        f.with_suffix(".json"),
                        seed,
                    ],
                    stdout=log,
                    stderr=subprocess.STDOUT,
                )
        for n, proc in list(active.items()):
            if proc.poll() is not None:
                print(n, proc.returncode, flush=True)
                if proc.returncode:
                    raise SystemExit(proc.returncode)
                del active[n]
        time.sleep(0.5)
finally:
    for proc in active.values():
        if proc.poll() is None:
            proc.terminate()
            proc.wait()
