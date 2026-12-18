"""Audit only replayed cases and require each image's own PC/ordinal/role set."""

import csv
import hashlib
import json
from pathlib import Path
import sys

from check import check


def key(site):
    return site["pc"], site["ordinal"], site["kind"]


def audit(root, row):
    pair = row["pair"]
    prefix = Path(".work/qemu") / pair
    files = sorted(prefix.parent.glob(pair + "-[0-9]*.actual.json"))
    if not files:
        return
    doc = json.loads(prefix.with_suffix(".json").read_text())
    binding = json.loads((root / (pair + ".pair.json")).read_text())["right"]
    for field, source in [("image", "program"), ("layout", "layout")]:
        assert (
            doc[field]
            == hashlib.sha256((root / binding[source]).read_bytes()).hexdigest()
        )
    wanted = set(map(key, doc["trees"]))
    assert len(wanted) == int(row["right_trees"])
    actual = set()
    cases = []
    length = int(row["packet_length"])
    for file in files:
        i = int(file.name.split(".")[0].split("-")[-1])
        path = doc["paths"][i]
        assert path["inputs"]["packet_length"] == length
        check(prefix, i)
        result = json.loads(Path(f"{prefix}-{i}.check.json").read_text())
        actual.update(key(event["site"]) for event in result["actual"])
        cases.append(
            dict(
                index=i,
                leaf=path["leaf"],
                case=path["case"],
                steps=len(result["actual_pc"]),
                evidence=file.name,
                sha256=hashlib.sha256(file.read_bytes()).hexdigest(),
            )
        )
    assert actual == wanted, (pair, sorted(actual ^ wanted))
    return dict(
        pair=pair,
        image=doc["image"],
        seed=doc["seed"],
        length=length,
        cases=cases,
        short=pair.endswith("-short"),
        pcs=sorted({pc for pc, _, _ in actual}),
        sites=sorted(actual),
    )


if __name__ == "__main__":
    root, inventory = sys.argv[1:]
    rows = list(csv.DictReader(open(inventory)))
    images = [entry for row in rows if (entry := audit(Path(root), row))]
    missing = sorted({r["pair"] for r in rows} - {r["pair"] for r in images})
    summary = dict(
        images=images,
        missing=missing,
        verified=len(images),
        total=len(rows),
        short=sum(r["short"] for r in images),
    )
    Path(".work/qemu/coverage.json").write_text(json.dumps(summary, indent=2))
    print(f"{len(images)}/{len(rows)} images, {summary['short']} short")
