"""Generate and replay cases until every static observation site is checked."""

import csv
import json
from pathlib import Path
import subprocess
import sys
from check import check
from coverage import key


def run(root, row, seed):
    pair = row["pair"]
    prefix = Path(".work/qemu") / pair
    dest = prefix.with_suffix(".json")
    if not dest.exists():
        with prefix.with_suffix(".log").open("w") as log:
            subprocess.run(
                [
                    "target/release/examples/qemu_paths",
                    root,
                    pair,
                    row["packet_length"],
                    dest,
                    seed,
                ],
                stdout=log,
                stderr=subprocess.STDOUT,
                check=True,
            )
    doc = json.loads(dest.read_text())
    assert doc["seed"] == int(seed)
    assert all(
        p["inputs"]["packet_length"] == int(row["packet_length"]) for p in doc["paths"]
    )
    todo = set(map(key, doc["trees"]))
    assert len(todo) == int(row["right_trees"])
    sites = [{key(e["site"]) for e in path["events"]} for path in doc["paths"]]
    selected = []
    while todo:
        i = max(range(len(sites)), key=lambda j: len(sites[j] & todo))
        if not sites[i] & todo:
            raise ValueError((pair, sorted(todo)))
        if not Path(f"{prefix}-{i}.actual.json").exists():
            subprocess.run(["sh", "tools/qemu/run.sh", root, pair, str(i)], check=True)
        check(prefix, i)
        selected.append(i)
        todo -= sites[i]
    prefix.with_suffix(".coverage.json").write_text(
        json.dumps(
            dict(
                pair=pair,
                seed=doc["seed"],
                image=doc["image"],
                cases=selected,
                packet_length=int(row["packet_length"]),
                sites=doc["trees"],
            ),
            indent=2,
        )
    )


if __name__ == "__main__":
    root, inventory, seed, *names = sys.argv[1:]
    rows = {r["pair"]: r for r in csv.DictReader(open(inventory))}
    for name in names or rows:
        run(root, rows[name], seed)
