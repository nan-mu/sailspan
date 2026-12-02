import unittest

from check_raw import compare_trace, read_state
from raw_machine import Event, Memory, decode_listing, disassemble, run_bpf, run_rv

BINDING = {"packet_base": 0x1000, "ctx_base": 0x2000, "stack_top": 0x4000}
BASE = 0x10000
RET = "4: 8082 c.jr ra\n"


class RawOracleTest(unittest.TestCase):
    def rv(self, raw, listing, packet=b"", context=bytes(8)):
        instructions = decode_listing(bytes.fromhex(raw), listing)
        return run_rv(instructions, Memory(BINDING, packet, context), BASE, 0)

    def test_context_store_is_observed(self):
        raw = "230405008280"  # sb zero, 8(a0); c.jr ra
        actual = self.rv(raw, "0: 00050423 sb zero, 0x8(a0)\n" + RET,
                         context=bytes([255]) * 8)
        self.assertEqual(actual, [
            Event(0, "context_write", {"offset": 8, "width": 1, "value": 0}),
            Event(4, "finish", {"action": 0x2000}),
        ])
        with self.assertRaisesRegex(ValueError, "left event 1 differs"):
            compare_trace(actual, [{"pc": 4, "kind": "finish", "fields": {"action": "#x2000"}}],
                          "left")

    def test_positive_decimal_immediate_is_not_a_register(self):
        raw = "1305a0028280"  # addi a0, zero, 42; c.jr ra
        for text in ("42", "0x2a", "+42"):
            with self.subTest(text=text):
                self.assertEqual(self.rv(raw, f"0: 02a00513 addi a0, zero, {text}\n" + RET),
                                 [Event(4, "finish", {"action": 42})])
        self.assertEqual(self.rv("130510ff8280", "0: ff100513 addi a0, zero, -15\n" + RET),
                         [Event(4, "finish", {"action": 0xfffffff1})])

    def test_zero_discards_writes_and_context_load_uses_input(self):
        raw = "1300a002034585008280"  # addi zero, zero, 42; lbu a0, 8(a0); c.jr ra
        self.assertEqual(self.rv(raw, "0: 02a00013 addi zero, zero, 42\n"
                                 "4: 00854503 lbu a0, 8(a0)\n8: 8082 c.jr ra",
                                 context=b"\x8d" + bytes(7)),
                         [Event(8, "finish", {"action": 0x8d})])

    def test_auipc_uses_runtime_base_and_image_offset(self):
        raw = "0100171500008280"  # c.nop; auipc a0, 1; c.jr ra
        listing = "0: 0001 c.nop\n2: 00001517 auipc a0, 1\n6: 8082 c.jr ra"
        code = decode_listing(bytes.fromhex(raw), listing)
        self.assertEqual(run_rv(code, Memory(BINDING, b"", bytes(8)), BASE, 2),
                         [Event(6, "finish", {"action": 0x11002})])

    def test_unknown_register_opcode_and_format_fail(self):
        cases = (
            ("0: 02a00513 addi a0, missing, 42", "unknown RV32 register"),
            ("0: 02a00513 addi a0, zero, 42z", "unknown immediate"),
            ("0: 02a00513 unknown a0, zero, 42", "unsupported RV32 instruction"),
            ("0: 1305a002 addi a0, zero, 42", "bytes differ"),
            ("0: broken", "unsupported RV32 disassembly"),
        )
        for line, message in cases:
            with self.subTest(line=line), self.assertRaisesRegex(ValueError, message):
                self.rv("1305a0028280", line + "\n" + RET)
        with self.assertRaisesRegex(ValueError, "unknown eBPF register"):
            run_bpf(bytes.fromhex("b40f000001000000"), 64, {}, Memory(BINDING, b"", bytes(8)))

    def test_unbound_and_cross_boundary_memory_fails(self):
        mem = Memory(BINDING, b"ab", bytes(8))
        for address, width in ((0x1001, 2), (0x1002, 1), (0x8000, 1), (0x200f, 2)):
            with self.subTest(address=address, width=width):
                with self.assertRaisesRegex(ValueError, "unbound or out-of-bounds"):
                    mem.access(0, address, width)
        with self.assertRaisesRegex(ValueError, "context packet pointers"):
            mem.access(0, 0x2007, 1, 42)
        with self.assertRaisesRegex(ValueError, "unsupported helper"):
            mem.lookup(0, 1, 0, 0)
        self.assertEqual(mem.events, [])

    def test_packet_length_and_witness_fields_are_explicit(self):
        inputs = {"packet_length": "#x01", "packet_0": "#x42", "packet_1": "#x99",
                  **{f"ctx_{i}": "#x00" for i in range(8, 16)}}
        self.assertEqual(read_state(inputs, 2, None), (b"B", bytes(8), []))
        for changed, message in ((dict(inputs, packet_length="#x03"), "packet length"),
                                 (dict(inputs, arg_foo="#x00"), "unexpected witness inputs")):
            with self.assertRaisesRegex(ValueError, message):
                read_state(changed, 2, None)
        del inputs["ctx_15"]
        with self.assertRaisesRegex(KeyError, "ctx_15"):
            read_state(inputs, 2, None)

    def test_private_stack_accesses_do_not_hide_ordered_packet_writes(self):
        mem = Memory(BINDING, b"\x01\x02", bytes(8))
        mem.access(0, 0x3ff8, 4, 42)
        self.assertEqual(mem.access(4, 0x3ff8, 4), 42)
        mem.access(8, 0x1001, 1, 7)
        mem.access(12, 0x1000, 1, 8)
        mem.access(16, 0x1001, 1, 2)
        mem.access(20, 0x1000, 1, 1)
        self.assertEqual(mem.packet, b"\x01\x02")
        expected = [(8, 1, 7), (12, 0, 8), (16, 1, 2), (20, 0, 1)]
        self.assertEqual(mem.events, [
            Event(pc, "packet_write", {"offset": offset, "width": 1, "value": value})
            for pc, offset, value in expected
        ])
        claim = [{"pc": pc, "kind": "packet_write",
                  "fields": {"offset": f"#x{offset:x}", "width": "#x01", "value": f"#x{value:x}"}}
                 for pc, offset, value in expected]
        compare_trace(mem.events, claim, "right")
        for field, wrong in (("offset", "#x00"), ("width", "#x04"), ("value", "#x00")):
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "event 1 differs"):
                bad = [dict(claim[0], fields=dict(claim[0]["fields"], **{field: wrong})), *claim[1:]]
                compare_trace(mem.events, bad, "right")
        with self.assertRaisesRegex(ValueError, "event 1 differs"):
            compare_trace(mem.events, [claim[1], claim[0], *claim[2:]], "right")
        with self.assertRaisesRegex(ValueError, "trace length differs"):
            compare_trace(mem.events, claim[:-1], "right")

    def test_last_loop_iteration_can_add_context_observation(self):
        # The branch skips the final instruction on the first iteration.
        # The original stores in the private frame, and the mutation targets ctx.
        # t0=2; t0--; bne t0,zero,4; sb zero,-1(sp); c.jr ra
        original = bytes.fromhex("930220009382f2ffe39e02fe a30f01fe 8280")
        mutated = original[:12] + bytes.fromhex("23040500") + original[16:]
        actual = []
        for raw in (original, mutated, bytes.fromhex("8280")):
            mem = Memory(BINDING, b"", bytes(8))
            events = run_rv(disassemble(raw), mem, BASE, 0)
            actual.append([(e.kind, e.fields) for e in events])
        finish = ("finish", {"action": 0x2000})
        self.assertEqual(actual[0], [finish])
        self.assertEqual(actual[2], [finish])
        self.assertEqual(actual[1], [
            ("context_write", {"offset": 8, "width": 1, "value": 0}), finish,
        ])

    def test_lookup_reads_bound_key_value_and_tracks_width(self):
        binding = dict(BINDING, map={"handle": 0x5000, "values_base": 0x6000})
        contract = {"entries": 2, "id": 1}
        slots = [(False, 17, bytes(4)), (True, 17, b"\x01\x02\x03\x04")]
        mem = Memory(binding, b"\x11\x00\x00\x00", bytes(8), map_contract=contract, slots=slots)
        ptr = mem.lookup(24, 1, 0x5000, 0x1000)
        self.assertEqual(ptr, 0x6008)
        self.assertEqual(mem.access(28, ptr, 4), 0x04030201)
        self.assertEqual(mem.access(32, ptr, 1), 1)
        self.assertEqual(mem.events, [
            Event(24, "helper_call", {"helper_id": 1, "map_id": 1, "key": 17}),
            Event(24, "map_lookup", {"map_id": 1, "key": 17, "hit": 1}),
            Event(28, "map_read", {"map_id": 1, "key": 17, "offset": 0, "width": 4,
                                   "value": 0x04030201}),
            Event(32, "map_read", {"map_id": 1, "key": 17, "offset": 0, "width": 1, "value": 1}),
        ])
        with self.assertRaisesRegex(ValueError, "duplicate occupied map key"):
            Memory(binding, b"", bytes(8), map_contract=contract, slots=[slots[1]] * 2)


if __name__ == "__main__":
    unittest.main()
