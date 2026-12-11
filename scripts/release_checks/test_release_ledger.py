"""Recovery and acceptance controls for the original release ledger."""
import copy
import json
from pathlib import Path
import shutil
import sys
import tempfile
import time
import unittest
from unittest.mock import patch

import release_ledger as ledger
from release_checks import ledger_run
from release_checks.ledger_proof import check_image_theorems, check_saved_proof, check_source_kind


class LedgerTests(unittest.TestCase):
    def test_missing_original_is_rejected_even_if_control_is_present(self):
        bindings = {"original": {"copy-ebpf": {}}, "short_controls": {"copy-ebpf-short": {}}}
        saved = ledger.new_ledger(bindings)
        del saved["original"]["copy-ebpf"]
        with self.assertRaisesRegex(ValueError, "copy-ebpf"):
            ledger.check_bindings(saved, bindings)

    def test_component_projection_or_verdict_label_cannot_replace_whole_program(self):
        receipt = {"result": {"verdict": "equivalent"}, "result_basis": "rocq_whole_program",
                   "checked_components": [{}, {}], "equal_projection_if_entry_objects_agree": True}
        with self.assertRaisesRegex(ValueError, "whole-program"):
            check_source_kind(receipt)

    def test_contract_and_machine_identity_are_checked_for_each_row(self):
        bindings = {"original": {"copy-ebpf": {"contract": {"max_packet_length": 8258},
                                               "left_xdp_sha256": "a" * 64}}, "short_controls": {}}
        for key, value in (("contract", {"max_packet_length": 0}), ("left_xdp_sha256", "b" * 64)):
            saved = ledger.new_ledger(copy.deepcopy(bindings))
            saved["original"]["copy-ebpf"]["input"][key] = value
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, key):
                ledger.check_bindings(saved, bindings)

    def test_exb2_cannot_discard_the_response_on_an_aborted_return(self):
        row = {"input": {"verifier_observation": "packet_delivery",
                         "required_observation": "in_place_response"}, "attempt": None}
        with self.assertRaisesRegex(ValueError, "in-place readback"):
            ledger.check_program(None, Path("noop-jit.pair.json"), row, None, None)

    def test_unchecked_terminal_status_and_wrong_verifier_are_rejected(self):
        bindings = {"runtime": {"binary_sha256": "a" * 64}, "original": {"copy-jit": {}},
                    "short_controls": {}}
        saved = ledger.new_ledger(copy.deepcopy(bindings))
        saved["original"]["copy-jit"]["status"] = "equivalent"
        with self.assertRaisesRegex(ValueError, "status"):
            ledger.check_attempt(None, "copy-jit", saved["original"]["copy-jit"], bindings["runtime"])
        saved = ledger.new_ledger(copy.deepcopy(bindings))
        saved["runtime"]["binary_sha256"] = "b" * 64
        with self.assertRaisesRegex(ValueError, "binary_sha256"):
            ledger.check_bindings(saved, bindings)


class SourceProofTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        directory = ledger.ROOT / "results/v0.1.3"
        data = ledger.strict.load(directory / "ledger.json")
        row = data["original"]["just_drop-ebpf"]
        cls.proof = row["source_proof"]
        sha = row["attempt"]["files"]["just_drop-ebpf.json.gz"]
        cls.report = ledger.strict.load(ledger.evidence_file(directory, sha))
        cls.inputs = row["input"]

    def test_real_kernel_instance_binds_all_model_and_theory_dependencies(self):
        check_saved_proof(self.proof, self.report, self.inputs)
        for field in ("generated", "rules"):
            forged = copy.deepcopy(self.proof)
            if field == "rules":
                forged["candidate"][field]["production/DropImage.v"] = "e" * 64
            else:
                forged["candidate"][field][0][1] = "e" * 64
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "proof dependencies"):
                check_saved_proof(forged, self.report, self.inputs)
        changed = copy.deepcopy(self.report)
        changed["left"]["model_sha256"] = "b" * 64
        with self.assertRaisesRegex(ValueError, "versions differ"):
            check_saved_proof(self.proof, changed, self.inputs)

    def test_rocq_claim_types_are_bound_independently_of_spacing(self):
        receipt = copy.deepcopy(self.proof["receipt"])
        instance = receipt["rocq"]["instance_source"]
        receipt["rocq"]["instance_source"] = instance.replace(" : ", "\n:\n")
        check_image_theorems(self.proof["candidate"], receipt, self.report, self.inputs)
        receipt["certification"]["sides"][0]["predicate"] = "WholeImage.returns_constant"
        with self.assertRaisesRegex(ValueError, "certified proposition"):
            check_image_theorems(self.proof["candidate"], receipt, self.report, self.inputs)

    def test_structure_cannot_hide_a_later_first_finish_or_wrong_loader_offset(self):
        for field, value in (("first_terminal_step", 3), ("file_offsets", [0, 8]),
                             ("postcondition", "packet_only"), ("terminal_trace", [])):
            proof = copy.deepcopy(self.proof)
            proof["receipt"]["certification"]["sides"][0][field] = value
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "certified proposition"):
                check_saved_proof(proof, self.report, self.inputs)
        proof = copy.deepcopy(self.proof)
        proof["receipt"]["certification"]["dependencies"]["support_sources"].pop()
        with self.assertRaisesRegex(ValueError, "certified dependencies"):
            check_saved_proof(proof, self.report, self.inputs)


class RecoveryTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.directory = Path(self.tmp.name)
        source = ledger.ROOT / "results/v0.1.3"
        saved = ledger.strict.load(source / "ledger.json")
        selected = ("just_drop-ebpf", "just_drop-jit")
        saved["original"] = {n: saved["original"][n] for n in selected}
        saved["short_controls"] = {}
        self.bindings = {k: v for k, v in saved.items() if k not in ("schema", *ledger.GROUPS)}
        for group in ledger.GROUPS:
            self.bindings[group] = {n: r["input"] for n, r in saved[group].items()}
        self.path = self.directory / "ledger.json"
        ledger.save(self.path, saved)
        shutil.copytree(source / "evidence", self.directory / "evidence")

    def invoke(self, operation, *options):
        args = ["release_ledger", operation, "archives", str(self.directory), *options]
        with patch.object(ledger, "release_bindings", return_value=self.bindings), patch.object(sys, "argv", args):
            return ledger.main()

    def test_failed_reproof_withdraws_previous_equivalence_and_records_reason(self):
        with patch.object(ledger, "check_program", side_effect=ValueError("changed source proof")):
            self.assertEqual(self.invoke("prove", "--row", "just_drop-ebpf"), 1)
        row = ledger.strict.load(self.path)["original"]["just_drop-ebpf"]
        self.assertEqual((row["status"], row["proof_error"]), ("pending", "changed source proof"))
        self.assertNotIn("source_proof", row)

    def test_inspect_rejects_null_equivalence(self):
        data = ledger.strict.load(self.path)
        data["original"]["just_drop-ebpf"].update(source_proof=None, attempt=None)
        ledger.save(self.path, data)
        with self.assertRaisesRegex(ValueError, "incomplete recorded equivalence"):
            self.invoke("inspect")

    def test_corrupt_report_does_not_block_another_row_or_its_own_retry(self):
        data = ledger.strict.load(self.path)
        broken = data["original"]["just_drop-ebpf"]
        sha = broken["attempt"]["files"]["just_drop-ebpf.json.gz"]
        ledger.evidence_file(self.directory, sha).write_bytes(b"damaged")
        self.assertEqual(self.invoke("check"), 1)
        with patch.object(ledger, "run_row", side_effect=TimeoutError("Z3: exceeded 1s")):
            self.assertEqual(self.invoke("run", "--retry", "--row", "just_drop-jit"), 0)
            other = ledger.strict.load(self.path)["original"]["just_drop-jit"]
            self.assertEqual(other["attempt"]["summary"]["run_error"], "Z3: exceeded 1s")
            self.assertEqual(ledger.strict.load(self.path)["original"]["just_drop-ebpf"], broken)
            self.assertEqual(self.invoke("run", "--retry", "--row", "just_drop-ebpf"), 0)
        self.assertEqual(ledger.strict.load(self.path)["original"]["just_drop-jit"], other)
        self.assertEqual(self.invoke("inspect"), 0)


class TimeoutTests(unittest.TestCase):
    def test_process_is_terminated_by_the_earlier_command_or_row_budget(self):
        for op, remaining in ((0.1, 2), (2, 0.1)):
            start = time.monotonic()
            with self.subTest(op=op, remaining=remaining), self.assertRaisesRegex(TimeoutError, "Z3"):
                ledger_run.command([sys.executable, "-c", "import time; time.sleep(10)"], "Z3", op, start + remaining)
            self.assertLess(time.monotonic() - start, 2)

    def test_z3_replay_and_certificate_share_the_deadline_and_have_operation_budgets(self):
        query = {"purpose": "test", "result": "sat", "smtlib": "(check-sat)"}
        result = {"result": {"queries": [query], "verdict": "different", "counterexample": {}}}
        for target in ("Z3", "replay", "check-certificate"):
            calls = []
            def run(args, label, limit, deadline, stdin=None):
                calls.append((label, limit, deadline))
                if target in label:
                    raise TimeoutError(label)
                if "Z3" in label:
                    return b"sat"
                return json.dumps(result).encode()
            with tempfile.TemporaryDirectory() as tmp, patch.object(ledger_run, "command", side_effect=run):
                with self.subTest(target=target), self.assertRaisesRegex(TimeoutError, target):
                    ledger_run.verify(Path("trusted"), Path(tmp) / "row.pair.json", 7, 3, 21)
            self.assertEqual(calls[-1][1], 3 if target == "Z3" else 7)
            self.assertEqual(len({c[2] for c in calls}), 1)
