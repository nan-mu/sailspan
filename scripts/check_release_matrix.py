"""Audit historical symbolic v0.1.3 matrices. Use release_ledger.py check for formal release acceptance."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import gzip
import json
from pathlib import Path
import re
import subprocess
import tempfile

from release_matrix import (PR4_MODELS, ROOT, UPSTREAM_MODELS, add_model_arguments,
                            digest, prepare_matrix, require, runtime_identity, verification_summary)


def unique_object(items):
    result = {}
    for key, value in items:
        require(key not in result, f"duplicate JSON key: {key}")
        result[key] = value
    return result


def load(path):
    try:
        data = path.read_bytes()
        if path.suffix == ".gz":
            data = gzip.decompress(data)
        return json.loads(data, object_pairs_hook=unique_object)
    except (OSError, ValueError, EOFError) as error:
        raise ValueError(f"{path}: {error}") from error


def pair_name(pair):
    return pair.name.removesuffix(".pair.json")


def check_inputs(matrix, rebuilt, pairs, binary):
    summaries = load(matrix / "results.json")
    expected = {pair_name(pair) for pair in pairs}
    require(len(expected) == len(pairs), "duplicate reconstructed row")
    require(isinstance(summaries, dict), "results.json must contain named rows")
    missing, unexpected = expected - summaries.keys(), summaries.keys() - expected
    require(not (missing or unexpected),
            f"row set differs: missing {sorted(missing)}, unexpected {sorted(unexpected)}")
    submitted = {pair_name(path) for path in matrix.glob("*.pair.json") if path.is_file()}
    missing, unexpected = expected - submitted, submitted - expected
    require(not (missing or unexpected),
            f"manifest set differs: missing {sorted(missing)}, unexpected {sorted(unexpected)}")
    for path in sorted(rebuilt.rglob("*")):
        if path.is_file():
            relative = path.relative_to(rebuilt)
            saved = matrix / relative
            require(saved.is_file() and digest(saved) == digest(path),
                    f"pinned input differs: {relative}")
    runtime = load(matrix / "runtime.json")
    require(runtime == runtime_identity(binary, rebuilt, pairs),
            "runtime identity differs from the trusted CLI and rebuilt model")
    require(digest(matrix / "sailspan") == runtime["binary_sha256"],
            "archived CLI identity differs")
    for name in sorted(expected):
        require(isinstance(summaries[name], dict), f"{name}: invalid row summary")
        timeout = summaries[name].get("verify_timeout_seconds")
        require(timeout is None, f"{name}: verify timed out after {timeout}s; missing proof report")
        require((matrix / f"{name}.json.gz").is_file(), f"missing report: {name}")
    return summaries


def compare(saved, rebuilt, location):
    """Report the first divergent evidence field without printing SMT or traces."""
    require(type(saved) is type(rebuilt), f"{location}: evidence type differs")
    if isinstance(rebuilt, dict):
        missing, unexpected = rebuilt.keys() - saved.keys(), saved.keys() - rebuilt.keys()
        require(not (missing or unexpected),
                f"{location}: missing {sorted(missing)}, unexpected {sorted(unexpected)}")
        for key, value in rebuilt.items():
            compare(saved[key], value, f"{location}.{key}")
    elif isinstance(rebuilt, list):
        require(len(saved) == len(rebuilt), f"{location}: evidence list length differs")
        for index, (old, new) in enumerate(zip(saved, rebuilt)):
            compare(old, new, f"{location}[{index}]")
    else:
        require(saved == rebuilt, f"{location}: evidence differs")


def run_command(args, timeout, label, script=None):
    try:
        process = subprocess.run(args, input=script, capture_output=True, text=True,
                                 timeout=timeout, check=False)
    except subprocess.TimeoutExpired as error:
        raise ValueError(f"{label}: timed out after {timeout}s") from error
    require(process.returncode == 0,
            f"{label}: exit {process.returncode}: {process.stderr.strip()}")
    if script is not None:
        require(not process.stderr.strip(), f"{label}: {process.stderr.strip()}")
    return process.stdout


def solver_status(output, label, has_values):
    status, _, tail = output.strip().partition("\n")
    require(status in {"sat", "unsat"}, f"{label}: expected SAT or UNSAT, got {status!r}")
    if has_values and status == "sat":
        require(tail.startswith("((") and tail.endswith(")") and "(error " not in tail,
                f"{label}: invalid solver value response")
    else:
        require(not tail, f"{label}: unexpected solver output after {status}")
    return status


def recheck(queries, label, timeout, required=None, *, negated=False):
    # These queries are produced by the trusted run. Candidate formulas and
    # their labels have already been compared to the rebuilt evidence.
    required = required or {}
    outcomes = {}
    for query in queries:
        purpose, script = query["purpose"], query["smtlib"]
        detail = f"{label}: {purpose}"
        has_values = "\n(get-value (" in script
        status = solver_status(query["result"], detail, has_values)
        expected = "unsat" if negated else required.get(purpose, status)
        require(status == expected, f"{detail}: expected {expected}, got {status}")
        solved = run_command(["z3", "-in", "-smt2"], timeout, detail, script)
        require(solver_status(solved, detail, has_values) == expected,
                f"{detail}: independent solver returned the wrong polarity")
        outcomes[purpose] = status
    missing = required.keys() - outcomes.keys()
    require(not missing, f"{label}: missing {sorted(missing)}")
    return outcomes


def recheck_certificate(certificate, label, timeout):
    require(certificate["checked"] is True, "certificate not established")
    outcomes = recheck(certificate["queries"], label, timeout,
                       {"fixed input satisfies contract": "sat",
                        "opposite of certified first difference": "unsat"})
    for side in ("left", "right"):
        feasible = [purpose.removesuffix(" reachability")
                    for purpose, outcome in outcomes.items()
                    if outcome == "sat" and re.fullmatch(
                        rf"{side} replay path \d+ reachability", purpose)]
        require(feasible, f"{label}: missing feasible {side} witness path")
        for path in feasible:
            require(outcomes.get(f"{path} divergence") == "unsat",
                    f"{label}: missing full observation proof for {path}")


def inductive_queries(manifest, report):
    termination = report["termination"]
    left = termination["left"]["established"]
    require(left["modeled_pcs"] and left["queries"], "missing source induction evidence")
    if "jit_boundaries" not in manifest:
        require(report["equal_step"]["established"], "missing eBPF step identity evidence")
        right = termination["right"]["established"]
        require(right["modeled_pcs"] and right["queries"], "missing target induction evidence")
        return left["queries"] + right["queries"]
    right = termination["right"]
    composition = report["jit_composition"]
    require(right["derived_from"] == "jit_composition" and right["max_machine_steps"] and
            composition["established"] is True and composition["source_terminates"] is True and
            all(composition[field] == [] for field in ("remaining", "uncovered_source_pcs",
                "unchecked_memory_pcs", "memory_premise_failures")),
            "incomplete JIT composition")
    memory = left["jit_memory"]
    validation = report["jit_steps"]["validation"]
    access = validation.get("access_lemma", {}).get("Ok", {}).get("queries")
    require(access, "missing original Jib access refinement proof")
    require(validation["entry"] == validation["full_domain_layout"] == {"Ok": None} and
            validation["entry_queries"] and not memory["failures"], "incomplete JIT premises")
    rules = {rule["ebpf_pc"]: rule for rule in validation["rules"]}
    require(len(rules) == len(validation["rules"]), "duplicate JIT rule")
    for pc in left["modeled_pcs"]:
        rule = rules.get(pc)
        require(rule and rule["result"] == {"Ok": None} and rule["queries"],
                f"missing successful JIT rule at PC {pc}")
        if rule["condition"] is not None:
            require(str(pc) in memory["checked_objects"], f"missing JIT memory premise at PC {pc}")
    return (left["queries"] + memory["queries"] + access + validation["entry_queries"] +
            [query for rule in validation["rules"] for query in rule["queries"]])


def check_row(binary, pair, matrix, summary, timeout, solver_timeout, require_rocq=False):
    name = pair_name(pair)
    manifest = load(pair)
    saved_path = matrix / f"{name}.json.gz"
    saved = load(saved_path)
    raw = run_command([binary, "verify", pair], timeout, f"{name} verify")
    report = json.loads(raw, object_pairs_hook=unique_object)
    compare(saved, report, name)
    result = report["result"]
    verdict = result["verdict"]
    if require_rocq:
        require(report.get("result_basis") == "rocq_whole_program",
                "missing whole-program Rocq certification for the fresh verdict")
    require(verdict in {"equivalent", "different"}, f"unaccepted verdict: {verdict}")
    if verdict == "equivalent":
        require(result["obligations"] == [], "unresolved proof obligations")
    observation = manifest.get("observation")
    if observation in {"packet_delivery", "in_place_response"}:
        require(report.get("observation") == observation, f"missing {observation} identity")
        induced = report.get("observation_proof") == "identical_terminating_steps"
        require(not induced or "ranked_certificate" in manifest, "missing ranked proof input")
    else:
        induced = "termination" in report
    required = {"contract satisfiability": "sat"}
    if verdict == "equivalent":
        require(result["counterexample"] is None and "witness_inputs" not in manifest,
                "equivalence requires evidence over the original domain")
    if verdict == "equivalent" and induced:
        recheck(inductive_queries(manifest, report), name, solver_timeout, negated=True)
    elif verdict == "equivalent":
        for side in ("left", "right"):
            required[f"{side} observation determinism"] = "unsat"
            required[f"{side} path coverage gap"] = "unsat"
        required["cross-program difference"] = "unsat"
    if verdict == "different":
        # The witness certificate checks all reachable outcomes at the concrete
        # shared input. Unrelated inputs need not terminate or be fully covered.
        required.update({"cross-program difference": "sat", "fixed input satisfies contract": "sat",
                         "fixed input dual reachability": "sat",
                         "fixed input opposite first difference": "unsat"})
    recheck(result["queries"], name, solver_timeout, required)
    certificate = None
    if verdict == "different":
        witness = result["counterexample"]
        require(witness["fresh_model_execution"] is True, "missing concrete witness execution")
        with tempfile.NamedTemporaryFile(mode="w") as file:
            file.write(raw)
            file.flush()
            replay = json.loads(run_command([binary, "replay", pair, file.name],
                                            timeout, f"{name} replay"))
            require(replay["result"]["verdict"] == "different", "replay did not prove a difference")
            require(replay["result"]["obligations"] == [], "replay has unresolved obligations")
            compare(replay["result"]["counterexample"], witness, f"{name} replay witness")
            certificate = json.loads(run_command([binary, "check-certificate", pair, file.name],
                                                 timeout, f"{name} certificate"))
        compare(load(matrix / f"{name}.certificate.json.gz"), certificate, f"{name} certificate")
        recheck_certificate(certificate, f"{name} certificate", solver_timeout)
    compare(summary, verification_summary(report, certificate), f"{name} summary")
    if require_rocq:
        raise ValueError("historical matrix lacks a replayable whole-program source receipt; "
                         "use release_ledger.py check for release acceptance")
    return verdict


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archives", type=Path, help="directory containing the pinned .7z files")
    parser.add_argument("matrix", type=Path, help="matrix generated by release_matrix.py")
    parser.add_argument("--binary", type=Path, default=ROOT / "target/debug/sailspan",
                        help="trusted verifier binary used to generate the matrix")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--timeout", type=int, default=900, help="seconds per verifier invocation")
    parser.add_argument("--solver-timeout", type=int, default=30, help="seconds per solver query")
    parser.add_argument("--legacy-verdicts", action="store_true",
                        help="audit historical Isla/SMT verdicts without the whole-program Rocq gate")
    add_model_arguments(parser)
    args = parser.parse_args()
    binary = args.binary.resolve()
    models = PR4_MODELS if args.pr4_baseline else UPSTREAM_MODELS
    try:
        require(min(args.jobs, args.timeout, args.solver_timeout) > 0,
                "jobs and timeouts must be positive")
        with tempfile.TemporaryDirectory(prefix="sailspan-release-") as tmp:
            rebuilt = Path(tmp)
            pairs = prepare_matrix(args.archives, rebuilt, models=models, model_dir=args.model_dir,
                                   packet_delivery=args.packet_delivery)
            controls = [p for p in pairs if pair_name(p).endswith("-short")]
            release = [p for p in pairs if not pair_name(p).endswith("-short")]
            require(len(release) == 39 and len(controls) == 24,
                    "expected 39 original pairs and 24 short controls from pinned assets")
            summaries = check_inputs(args.matrix, rebuilt, pairs, binary)

            def check(pair):
                name = pair_name(pair)
                try:
                    verdict = check_row(binary, pair, args.matrix, summaries[name],
                                        args.timeout, args.solver_timeout,
                                        require_rocq=args.packet_delivery and not args.legacy_verdicts and not args.pr4_baseline)
                except (ValueError, TypeError, KeyError, OSError, IndexError) as error:
                    print(f"{name}: rejected: {error}", flush=True)
                    return "rejected"
                print(f"{name}: checked: {verdict}", flush=True)
                return verdict

            with ThreadPoolExecutor(max_workers=args.jobs) as pool:
                original_results = Counter(pool.map(check, release))
                control_results = Counter(pool.map(check, controls))
        print(f"Original release pairs: {dict(sorted(original_results.items()))}", flush=True)
        print(f"Short controls: {dict(sorted(control_results.items()))}", flush=True)
        require(not (original_results["rejected"] or control_results["rejected"]),
                "release matrix rejected")
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
