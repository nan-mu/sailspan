"""Bound every verifier and Z3 invocation, including witness postprocessing."""
import gzip
import json
import math
import os
import signal
import subprocess
import time

import check_release_matrix as strict
import release_matrix as matrix


def command(args, label, limit, deadline, stdin=None):
    seconds = min(limit, deadline - time.monotonic())
    if seconds <= 0:
        raise TimeoutError(f"{label}: row deadline exhausted")
    with subprocess.Popen(args, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                          start_new_session=(os.name == "posix")) as process:
        try:
            output, errors = process.communicate(stdin, timeout=seconds)
        except subprocess.TimeoutExpired:
            if os.name == "posix":
                try:
                    os.killpg(process.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
            else:
                process.kill()
            process.wait()
            raise TimeoutError(f"{label}: exceeded {math.ceil(seconds)}s") from None
        matrix.require(process.returncode == 0, f"{label}: exit {process.returncode}: "
                       + errors.decode(errors="replace")[-1000:])
        if stdin is not None:
            matrix.require(not errors.strip(), f"{label}: solver diagnostics")
        return output


def verify(binary, pair, timeout, solver_timeout, row_timeout):
    name = strict.pair_name(pair)
    deadline = time.monotonic() + row_timeout

    def solve(queries):
        for query in queries:
            label = f"{name} Z3: {query['purpose']}"
            smt = query["smtlib"]
            values = "\n(get-value (" in smt
            expected = strict.solver_status(query["result"], label, values)
            output = command(["z3", "-in", "-smt2"], label, solver_timeout, deadline, smt.encode())
            matrix.require(strict.solver_status(output.decode(), label, values) == expected,
                           f"{label}: solver result differs")

    try:
        raw = command([binary, "verify", pair], f"{name} verify", timeout, deadline)
    except TimeoutError:
        if row_timeout >= timeout:
            return name, {"verdict": "undecided", "verify_timeout_seconds": timeout,
                          "obligations": ["verify did not produce a complete report"]}
        raise
    report = json.loads(raw, object_pairs_hook=strict.unique_object)
    raw_path = pair.parent / (name + ".json.gz")
    raw_path.write_bytes(gzip.compress(raw, mtime=0))
    solve(report["result"]["queries"])
    for queries in matrix.proof_queries(report):
        solve(queries)
    certificate = None
    if report["result"]["verdict"] == "different":
        saved = pair.parent / (name + ".report.json")
        saved.write_bytes(raw)
        args = [binary, "replay", pair, saved]
        replay = json.loads(command(args, f"{name} replay", timeout, deadline),
                            object_pairs_hook=strict.unique_object)
        strict.compare(replay["result"]["counterexample"], report["result"]["counterexample"],
                       name + ".replay")
        args = [binary, "check-certificate", pair, saved]
        raw = command(args, f"{name} check-certificate", timeout, deadline)
        certificate = json.loads(raw, object_pairs_hook=strict.unique_object)
        matrix.require(certificate["checked"] is True, f"{name}: witness certificate failed")
        solve(certificate["queries"])
        (pair.parent / (name + ".certificate.json.gz")).write_bytes(gzip.compress(raw, mtime=0))
    return name, matrix.verification_summary(report, certificate)
