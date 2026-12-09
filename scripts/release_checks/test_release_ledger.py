"""Recovery and acceptance controls for the original release ledger."""
import copy
import unittest

import release_ledger as ledger
from release_checks.ledger_proof import check_source_kind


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
        from pathlib import Path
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
            ledger.check_bindings(saved, bindings)
        saved = ledger.new_ledger(copy.deepcopy(bindings))
        saved["runtime"]["binary_sha256"] = "b" * 64
        with self.assertRaisesRegex(ValueError, "binary_sha256"):
            ledger.check_bindings(saved, bindings)
