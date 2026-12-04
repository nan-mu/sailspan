#!/usr/bin/env python3
"""Re-solve every query exported by the ranked release verifier."""

import argparse
import gzip
import json
from pathlib import Path
import subprocess


def run_queries(report_path):
    opener = gzip.open if report_path.suffix == ".gz" else open
    with opener(report_path, "rt") as source:
        report = json.load(source)
    assert report["result"]["verdict"] == "equivalent", report["result"]["verdict"]
    assert not report["result"]["obligations"]
    assert report["contract"]["max_packet_length"] == 8258
    assert report["contract"]["min_packet_length"] == 0
    assert not report["contract"]["fixed_bytes"] and not report["contract"]["fixed_inputs"]
    assert report["equal_step"]["established"]["entry_pc"] == 0
    sections = {"contract": report["result"]["queries"]}
    for side in ("left", "right"):
        proof = report["termination"][side]["established"]
        assert proof["logical_packet_capacity"] == proof["modeled_packet_prefix"] == 8258
        assert proof["observations"] == ["finish", "packet_write"]
        sections[side] = proof["queries"]
    print(report_path.name)
    for section, queries in sections.items():
        assert queries, section
        expected = "sat" if section == "contract" else "unsat"
        for index, query in enumerate(queries, start=1):
            process = subprocess.run(
                ["z3", "-in"],
                input=query["smtlib"],
                capture_output=True,
                text=True,
                timeout=120,
                check=True,
            )
            observed = process.stdout.strip()
            assert observed == expected == query["result"], (section, index, observed, process.stderr)
            print(f"  {section} {index:02d} {observed}  {query['purpose']}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reports", type=Path, nargs="+")
    for report_path in parser.parse_args().reports:
        run_queries(report_path)


if __name__ == "__main__":
    main()
