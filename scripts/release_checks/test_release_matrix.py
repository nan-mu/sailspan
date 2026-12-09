"""Negative controls for the strict release acceptance entry point."""
import gzip
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import check_release_matrix as strict
import release_matrix as runner


REPORTS = (strict.ROOT / ".audit/taskbook/mcp/sailspan/pr4/full-domain/reports")


class InputTests(unittest.TestCase):
    def test_timed_out_row_remains_unaccepted(self):
        with patch("subprocess.check_output", side_effect=subprocess.TimeoutExpired("verify", 12)):
            name, summary = runner.verify(self.binary, self.pairs[0], timeout=12)
        self.assertEqual(summary["verdict"], "undecided")
        self.rows[name] = summary
        self.summary.write_text(json.dumps(self.rows))
        with self.assertRaisesRegex(ValueError, "verify timed out after 12s"):
            strict.check_inputs(self.matrix, self.rebuilt, self.pairs, self.binary)

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        self.matrix = root / "matrix"
        self.rebuilt = root / "rebuilt"
        self.matrix.mkdir()
        self.rebuilt.mkdir()
        self.rows = {"copy-jit": {"verdict": "equivalent"},
                     "copy-jit-short": {"verdict": "equivalent"}}
        self.pairs = [self.rebuilt / f"{name}.pair.json" for name in self.rows]
        self.binary = root / "trusted"
        self.binary.write_bytes(b"trusted verifier")
        shutil.copyfile(self.binary, self.matrix / "sailspan")
        self.fixture("xdp.ir", b"trusted model")
        self.manifests("xdp.ir", "xdp.ir")
        self.summary = self.matrix / "results.json"
        self.summary.write_text(json.dumps(self.rows))
        for name in self.rows:
            (self.matrix / f"{name}.json.gz").touch()
        (self.matrix / "runtime.json").write_text(json.dumps({
            "binary_sha256": strict.digest(self.binary),
            "model_sha256": strict.digest(self.rebuilt / "xdp.ir"),
        }))

    def fixture(self, name, content):
        path = self.rebuilt / name
        path.write_bytes(content)
        shutil.copyfile(path, self.matrix / name)

    def manifests(self, ebpf, rv32):
        for path, length in zip(self.pairs, (8258, 0), strict=True):
            manifest = {"contract": {"max_packet_length": length},
                        "left": {"model": ebpf}, "right": {"model": rv32}}
            self.fixture(path.name, json.dumps(manifest).encode())

    def test_upstream_matrix_binds_both_models(self):
        for folder in (self.rebuilt, self.matrix):
            (folder / "xdp.ir").unlink()
        self.fixture("ebpf-xdp.ir", b"trusted eBPF model")
        self.fixture("rv32-xdp.ir", b"trusted RV32 model")
        self.manifests("ebpf-xdp.ir", "rv32-xdp.ir")
        runtime = self.matrix / "runtime.json"
        identity = {"binary_sha256": strict.digest(self.binary),
                    "models": {name: strict.digest(self.rebuilt / name)
                               for name in ("ebpf-xdp.ir", "rv32-xdp.ir")}}
        runtime.write_text(json.dumps(identity))
        self.assertEqual(self.check(), self.rows)
        identity["models"].pop("rv32-xdp.ir")
        runtime.write_text(json.dumps(identity))
        with self.assertRaisesRegex(ValueError, "runtime identity differs"):
            self.check()
        identity["models"]["rv32-xdp.ir"] = strict.digest(self.rebuilt / "rv32-xdp.ir")
        runtime.write_text(json.dumps(identity))
        shutil.copyfile(self.matrix / "ebpf-xdp.ir", self.matrix / "rv32-xdp.ir")
        with self.assertRaisesRegex(ValueError, "pinned input differs: rv32-xdp.ir"):
            self.check()

    def check(self):
        return strict.check_inputs(self.matrix, self.rebuilt, self.pairs, self.binary)

    def test_complete_matrix(self):
        self.assertEqual(self.check(), self.rows)

    def test_short_control_cannot_replace_original_pair(self):
        del self.rows["copy-jit"]
        self.summary.write_text(json.dumps(self.rows))
        with self.assertRaisesRegex(ValueError, r"row set differs: missing \['copy-jit'\]"):
            self.check()

    def test_duplicate_row_cannot_collapse_in_json(self):
        self.summary.write_text('{"copy-jit": {}, "copy-jit": {}, "copy-jit-short": {}}')
        with self.assertRaisesRegex(ValueError, "duplicate JSON key: copy-jit"):
            self.check()

    def test_extra_manifest_cannot_repeat_an_original_pair(self):
        shutil.copyfile(self.pairs[0], self.matrix / "copy-jit-copy.pair.json")
        with self.assertRaisesRegex(ValueError, "manifest set differs.*copy-jit-copy"):
            self.check()

    def test_missing_report_rejected(self):
        (self.matrix / "copy-jit.json.gz").unlink()
        with self.assertRaisesRegex(ValueError, "missing report: copy-jit"):
            self.check()

    def test_short_manifest_cannot_supply_original_domain(self):
        shutil.copyfile(self.pairs[1], self.matrix / self.pairs[0].name)
        with self.assertRaisesRegex(ValueError, r"pinned input differs: copy-jit.pair.json"):
            self.check()

    def test_model_substitution_rejected(self):
        (self.matrix / "xdp.ir").write_bytes(b"other model")
        with self.assertRaisesRegex(ValueError, "pinned input differs: xdp.ir"):
            self.check()


class ModelSelectionTests(unittest.TestCase):
    def test_renamed_historical_and_probe_models_are_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            trusted = root / "model"
            copies = root / "build"
            trusted.mkdir()
            copies.mkdir()
            for model in ("xdp.ir", "rv32-xdp-probe.ir", "ebpf-xdp.ir", "rv32-xdp.ir"):
                (trusted / model).write_text(model)
            for model in runner.UPSTREAM_MODELS.values():
                shutil.copyfile(trusted / model, copies / model)
            with patch.object(runner, "ROOT", root):
                self.assertEqual(set(runner.required_model_files(runner.UPSTREAM_MODELS, copies)),
                                 {copies / model for model in runner.UPSTREAM_MODELS.values()})
                for model in ("xdp.ir", "rv32-xdp-probe.ir"):
                    with self.subTest(model=model), self.assertRaisesRegex(
                            ValueError, "historical or diagnostic model"):
                        shutil.copyfile(trusted / model, copies / "rv32-xdp.ir")
                        runner.required_model_files(runner.UPSTREAM_MODELS, copies)
                (copies / "rv32-xdp.ir").write_text("unbound alternate native build")
                with self.assertRaisesRegex(ValueError, "differs from trusted release build"):
                    runner.required_model_files(runner.UPSTREAM_MODELS, copies)


    def test_copy_must_preserve_the_checked_model_bytes(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            model = root / "models"
            output = root / "output"
            model.mkdir()
            output.mkdir()
            (model / "xdp.ir").write_text("validated model")

            def copy_changed_model(_source, destination):
                destination.write_text("changed after validation")

            with patch.object(runner.shutil, "copyfile", side_effect=copy_changed_model):
                with self.assertRaisesRegex(ValueError, "release model changed during copy"):
                    runner.prepare_matrix(root, output, models=runner.PR4_MODELS, model_dir=model)


class ReportTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.matrix = Path(tmp.name)

    def check(self, name, mutate, verdict="equivalent", *, undecided=False, require_rocq=False):
        pair = self.matrix / f"{name}.pair.json"
        pair.write_text("{}")
        source = REPORTS / f"{name}.json.gz"
        reference = strict.load(source)
        submitted = strict.load(source)
        mutate(submitted)
        if undecided:
            mutate(reference)
        (self.matrix / source.name).write_bytes(gzip.compress(json.dumps(submitted).encode()))
        with patch.object(strict, "run_command", return_value=json.dumps(reference)) as command:
            try:
                return strict.check_row("trusted", pair, self.matrix, {"verdict": verdict}, 1, 1, require_rocq=require_rocq)
            finally:
                command.assert_called_once_with(["trusted", "verify", pair], 1, f"{name} verify")

    def test_legacy_verdict_cannot_satisfy_whole_program_gate(self):
        with self.assertRaisesRegex(ValueError, "missing whole-program Rocq certification"):
            self.check("copy-ebpf-short", lambda r: None, require_rocq=True)

    def test_missing_bounded_obligation_rejected(self):
        with self.assertRaisesRegex(ValueError, r"result\.queries: evidence list length differs"):
            self.check("just_drop-llvm-aot", lambda report: report["result"]["queries"].pop())

    def test_empty_queries_and_forged_success_rejected(self):
        def forge(report):
            report["result"].update(verdict="equivalent", counterexample=None, queries=[])

        with self.assertRaisesRegex(ValueError, r"result\.(counterexample|queries|verdict)"):
            self.check("just_tx-jit", forge)

    def test_same_purpose_and_polarity_with_unrelated_formula_rejected(self):
        def forge(report):
            query = next(q for q in report["result"]["queries"]
                         if q["purpose"] == "cross-program difference")
            assert query["result"] == "unsat"
            query["smtlib"] = "(assert false)\n(check-sat)\n"

        with self.assertRaisesRegex(ValueError, r"result\.queries\[\d+\]\.smtlib"):
            self.check("just_drop-llvm-aot", forge)

    def test_wrong_program_abi_and_contract_identity_rejected(self):
        for key, update, diagnosis in [
            ("left", ("program_sha256", "0" * 64), r"left\.program_sha256"),
            ("right", ("layout_sha256", "0" * 64), r"right\.layout_sha256"),
            ("right", ("model_sha256", "0" * 64), r"right\.model_sha256"),
            ("contract", ("max_packet_length", 0), r"contract\.max_packet_length"),
        ]:
            with self.subTest(field=diagnosis), self.assertRaisesRegex(ValueError, diagnosis):
                self.check("just_drop-llvm-aot", lambda report: report[key].update([update]))
        with self.assertRaisesRegex(ValueError, r"right\.source\.binding\.code_base"):
            self.check("just_drop-llvm-aot", lambda report:
                       report["right"]["source"]["binding"].update(code_base=0x20000))

    def test_missing_reachable_jit_rule_rejected_despite_claimed_success(self):
        def forge(report):
            reachable = report["termination"]["left"]["established"]["modeled_pcs"]
            rules = report["jit_steps"]["validation"]["rules"]
            rules.remove(next(rule for rule in rules if rule["ebpf_pc"] in reachable))
            report["jit_composition"]["remaining"] = []

        with self.assertRaisesRegex(ValueError, r"jit_steps\.validation\.rules: evidence list length differs"):
            self.check("noop-jit", forge)

    def test_archived_jit_success_without_original_access_proof_is_rejected(self):
        # The historical noop certificate contains local and rank proofs,
        # with no independent proof of the access summary.
        report = strict.load(REPORTS / "noop-jit.json.gz")
        with self.assertRaisesRegex(ValueError, "missing original Jib access refinement proof"):
            strict.inductive_queries({"jit_boundaries": "boundaries.json"}, report)

    def test_genuine_undecided_rejected_even_if_it_matches(self):
        def undecide(report):
            report["result"].update(verdict="undecided", obligations=[{"detail": "missing"}])

        with self.assertRaisesRegex(ValueError, "unaccepted verdict: undecided"):
            self.check("just_drop-llvm-aot", undecide, verdict="undecided", undecided=True)


class SummaryTests(unittest.TestCase):
    def test_ranked_input_can_have_a_bounded_in_place_proof(self):
        # A ranked candidate in the manifest does not establish induction. The
        # recorded proof used bounded paths, so its gap/determinism queries matter.
        report = {"observation": "in_place_response",
                  "result": {"verdict": "equivalent", "obligations": [],
                             "counterexample": None, "queries": []}}
        with tempfile.TemporaryDirectory() as tmp:
            matrix = Path(tmp)
            pair = matrix / "copy-jit.pair.json"
            pair.write_text(json.dumps({"observation": "in_place_response", "ranked_certificate": "ranked.json"}))
            (matrix / "copy-jit.json.gz").write_bytes(gzip.compress(json.dumps(report).encode()))
            with patch.object(strict, "run_command", return_value=json.dumps(report)), patch.object(strict, "recheck") as solve:
                summary = runner.verification_summary(report, None)
                self.assertEqual(strict.check_row("trusted", pair, matrix, summary, 1, 1), "equivalent")
                self.assertEqual(solve.call_args.args[-1]["left path coverage gap"], "unsat")

    def test_difference_summary_matches_checked_report_and_certificate(self):
        reports = REPORTS.parent.parent / "hardening" / "reports"
        name = "case_mark-llvm-aot"
        report = strict.load(reports / f"{name}.json.gz")
        certificate = strict.load(reports / f"{name}.certificate.json.gz")
        replay = {"result": report["result"]}
        summary = {
            "verdict": "different",
            "standalone_replay": True,
            "independently_rechecked_queries": 16,
            "certificate_queries": 6,
            "first_difference": 0,
            "obligations": [],
        }
        with tempfile.TemporaryDirectory() as tmp:
            matrix = Path(tmp)
            pair = matrix / f"{name}.pair.json"
            pair.write_text("{}")
            for file in (f"{name}.json.gz", f"{name}.certificate.json.gz"):
                shutil.copyfile(reports / file, matrix / file)

            def check(submitted):
                outputs = iter((report, replay, certificate))
                with patch.object(strict, "run_command",
                                  side_effect=lambda *args: json.dumps(next(outputs))),                      patch.object(strict, "recheck"), patch.object(strict, "recheck_certificate"):
                    return strict.check_row("trusted", pair, matrix, submitted, 1, 1)

            self.assertEqual(check(summary), "different")
            for field, value in (
                ("certificate_queries", 0),
                ("first_difference", 999),
                ("standalone_replay", False),
                ("obligations", ["unresolved"]),
                ("independently_rechecked_queries", 0),
            ):
                with self.subTest(field=field), self.assertRaisesRegex(ValueError, f"summary.{field}"):
                    check({**summary, field: value})

            # A fresh replay on the fixed common input has no obligations.
            # Other inputs still have a gap in the original verifier report.
            replay["result"] = dict(report["result"])
            report["result"]["obligations"] = [{"detail": "other inputs remain uncovered"}]
            (matrix / f"{name}.json.gz").write_bytes(gzip.compress(json.dumps(report).encode()))
            self.assertEqual(check({**summary, "obligations": ["other inputs remain uncovered"]}), "different")


class SolverTests(unittest.TestCase):
    def setUp(self):
        self.query = {"purpose": "difference", "smtlib": "(check-sat)\n", "result": "sat"}

    def test_required_polarity_checked_even_when_claim_matches_solver(self):
        with self.assertRaisesRegex(ValueError, "expected unsat, got sat"):
            strict.recheck([self.query], "pair", 1, {"difference": "unsat"})

    @unittest.skipUnless(shutil.which("z3"), "requires Z3")
    def test_real_solver_checks_both_polarities(self):
        query = {"purpose": "opposite", "smtlib": "(assert false)\n(check-sat)\n",
                 "result": "unsat"}
        self.assertEqual(strict.recheck([self.query, query], "pair", 5,
                                       {"difference": "sat", "opposite": "unsat"}),
                         {"difference": "sat", "opposite": "unsat"})

    def test_certificate_requires_full_observations_for_both_feasible_paths(self):
        outcomes = {"left replay path 0 reachability": "sat",
                    "left replay path 0 divergence": "unsat",
                    "right replay path 0 reachability": "sat",
                    "right replay path 0 divergence": "unsat"}
        certificate = {"checked": True, "queries": []}
        with patch.object(strict, "recheck", return_value=outcomes):
            strict.recheck_certificate(certificate, "witness", 1)
            del outcomes["right replay path 0 divergence"]
            with self.assertRaisesRegex(ValueError, "missing full observation proof for right"):
                strict.recheck_certificate(certificate, "witness", 1)
            outcomes["right replay path 0 reachability"] = "unsat"
            with self.assertRaisesRegex(ValueError, "missing feasible right witness path"):
                strict.recheck_certificate(certificate, "witness", 1)

    def test_unknown_and_wrong_polarity_from_independent_solver_rejected(self):
        for response, diagnosis in [("unknown\n", "got 'unknown'"),
                                    ("unsat\n", "wrong polarity"),
                                    ("sat\n(error bad input)\n", "unexpected solver output")]:
            with self.subTest(response=response), patch.object(strict, "run_command", return_value=response):
                with self.assertRaisesRegex(ValueError, diagnosis):
                    strict.recheck([self.query], "pair", 1, {"difference": "sat"})

    def test_solver_exit_and_timeout_rejected(self):
        args = [sys.executable, "-c", "raise SystemExit(3)"]
        with self.assertRaisesRegex(ValueError, "exit 3"):
            strict.run_command(args, 2, "query", "(check-sat)\n")
        with patch.object(strict.subprocess, "run", side_effect=subprocess.TimeoutExpired(args, 1)):
            with self.assertRaisesRegex(ValueError, "timed out after 1s"):
                strict.run_command(args, 1, "query", "(check-sat)\n")


if __name__ == "__main__":
    unittest.main()
