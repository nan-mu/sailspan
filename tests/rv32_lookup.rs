//! Exercise lookup ABI and caller-save validity through the native forest.
#[path = "rv32/common.rs"]
mod common;
use common::*;
use isla_lib::smt::smtlib::{Exp, bits64};
use sailspan::rv32::{
    self, Binding, Exit, Forest, Isa, Limits, MapBinding, MapContract, MapKind, Outcome,
};
use std::collections::BTreeMap;

const REPEAT: [&str; 18] = [
    "addi sp, sp, -16",
    "sw ra, 0(sp)",
    "sw a1, 12(sp)",
    "addi a2, sp, 12",
    "li a1, 1024",
    "li a0, 1",
    "jal ra, 232",
    "addi a2, sp, 12",
    "li a1, 1024",
    "li a0, 1",
    "li a3, 3",
    "li a4, 4",
    "mv a5, sp",
    "jal ra, 204",
    "li a0, 2",
    "lw ra, 0(sp)",
    "addi sp, sp, 16",
    "ret",
];

fn fixture() -> (Binding, Limits, BTreeMap<String, u64>) {
    let mut binding = Binding::new(Isa::Rv32, "0".into());
    binding.code_base = 0x8000;
    binding.lookup_target = Some(0x8100);
    binding.parameter_registers.insert("key".into(), 11);
    binding.parameter_registers.insert("unused".into(), 15);
    binding.map = Some(MapBinding {
        symbol: None,
        handle: 1024,
        values_base: 0x6000,
    });
    let limits = Limits {
        packet_capacity: 0,
        parameters: BTreeMap::from([("key".into(), 32), ("unused".into(), 32)]),
        map: Some(MapContract {
            id: 41,
            kind: MapKind::Hash,
            entries: 1,
            value_bytes: 4,
        }),
        ..Limits::default()
    };
    let pins = BTreeMap::from([
        ("arg_key".into(), 42),
        ("arg_unused".into(), 5),
        ("map_present_0".into(), 1),
        ("map_key_0".into(), 42),
    ]);
    (binding, limits, pins)
}

fn history(source: [&str; REPEAT.len()], max_steps: usize) -> Forest {
    let (binding, mut limits, mut pins) = fixture();
    pins.remove("arg_unused");
    pins.insert("map_value_0".into(), 1);
    limits.max_steps = max_steps;
    let code = assemble(&source.join("\n"));
    let (_, forest) = rv32::analyze(&code, None, &binding, &limits, &pins).unwrap();
    assert_eq!(forest.pending.len() + forest.ends.len(), 1);
    forest
}

fn at(forest: &Forest, index: usize) -> &rv32::Migration {
    let terminal = forest.ends.first().or(forest.pending.first()).unwrap();
    let history = forest.result_history(*terminal).unwrap();
    let m = &forest.migrations[history[index]];
    assert_eq!(forest.arrivals[m.from].pc, 0x8000 + 4 * index as u64);
    m
}

fn stopped(forest: &Forest, instruction: usize) {
    assert!(forest.ends.is_empty());
    let [stop] = forest.pending[..] else {
        panic!("expected one stop")
    };
    let migration = &forest.migrations[stop];
    assert!(migration.step.is_none());
    let Exit::Stop(Outcome::Unresolved { pc, .. }) = migration.exit else {
        panic!()
    };
    assert_eq!(pc, 0x8000 + (instruction as u64) * 4);
    assert_eq!(
        retired_pcs(forest, stop),
        (0..instruction as u64)
            .map(|i| 0x8000 + i * 4)
            .collect::<Vec<_>>()
    );
    prove(&migration.output, Exp::Bool(true));
}

fn successful_lookups(forest: &Forest) {
    assert!(forest.pending.is_empty());
    let history = finished_history(forest);
    assert_eq!(
        history
            .iter()
            .map(|&id| forest.occurrence(id).unwrap())
            .map(|e| (e.ordinal, e.event.kind))
            .collect::<Vec<_>>(),
        [
            (0, "helper_call"),
            (2, "map_lookup"),
            (0, "helper_call"),
            (2, "map_lookup"),
            (0, "finish"),
        ]
    );
    for i in [0, 2] {
        let call = forest.occurrence(history[i]).unwrap();
        let [key] = call.helper_keys.as_slice() else {
            panic!("one successful key per call")
        };
        assert!(key.read.is_none());
        prove(&key.prefix, eq(term(&key.fields["key"]), bits64(42, 32)));
        let lookup = forest.occurrence(history[i + 1]).unwrap();
        assert_eq!(term(&lookup.event.fields["hit"]), bits64(1, 8));
        assert_eq!(term(&lookup.event.fields["map_id"]), bits64(41, 64));
        assert_eq!(term(&lookup.event.fields["key"]), bits64(42, 32));
    }
    assert_eq!(
        term(&forest.occurrence(history[4]).unwrap().event.fields["action"]),
        bits64(2, 64)
    );
}

#[test]
fn lookup_does_not_consume_unused_slots() {
    for (instructions, invalid) in [
        (["li a3, 3", "li a4, 4", "mv a5, sp"], 0),
        (["li a3, 3", "li a4, 4", "addi a5, sp, -1"], 0),
        (["nop"; 3], 0b111),
        (["mv t1, a5", "mv t1, t1", "mv a3, t1"], 0b111),
    ] {
        let mut source = REPEAT;
        source[10..13].copy_from_slice(&instructions);
        let forest = history(source, REPEAT.len());
        successful_lookups(&forest);
        let mask = at(&forest, 12).step.as_ref().unwrap().dirty_gprs;
        assert_eq!((mask >> 13) & 7, invalid);
    }
}

#[test]
fn scratch_copies_preserve_invalidity_until_redefined() {
    let mut source = REPEAT;
    source[10..13].copy_from_slice(&["mv t4, a5", "mv a3, t4", "mv t4, a0"]);
    let prefix = history(source, 12);
    stopped(&prefix, 12);
    let mask = at(&prefix, 11).step.as_ref().unwrap().dirty_gprs;
    assert_ne!(mask & (1 << 29), 0);
    assert_ne!(mask & (1 << 13), 0);

    let forest = history(source, REPEAT.len());
    successful_lookups(&forest);
    for (i, src, dest) in [(10, 15, 29), (11, 29, 13), (12, 10, 29)] {
        let migration = at(&forest, i);
        let step = migration.step.as_ref().unwrap();
        assert_eq!(
            registers(&forest, &migration.output),
            [(src, false), (dest, true)]
        );
        assert!(step.access.is_none() && migration.observations.is_empty());
        assert_eq!(step.dirty_gprs & (1 << dest) != 0, i != 12);
    }

    // A stale copy also invalidates a previously clean destination.
    source[10..13].copy_from_slice(&["mv a3, a0", "mv a3, a5", "mv a5, a0"]);
    let forest = history(source, REPEAT.len());
    successful_lookups(&forest);
    for (i, mask) in [(10, 0b110), (11, 0b111), (12, 0b011)] {
        assert_eq!(
            (at(&forest, i).step.as_ref().unwrap().dirty_gprs >> 13) & 7,
            mask
        );
    }
}

#[test]
fn forwarded_bits_cannot_be_consumed() {
    let mut source = REPEAT;
    // The stale pointer still addresses initialized stack memory.
    source[7] = "mv t0, a2";
    source[8..11].copy_from_slice(&REPEAT[7..10]);
    source[11] = "mv a3, t0";
    for consumer in [
        "addi t1, a3, 1",
        "ori t1, a3, 0",
        "mv ra, a3",
        "mv sp, a3",
        "mv s1, a3",
        "mv a0, a3",
        "mv a1, a3",
        "mv a2, a3",
        "lw t1, 0(a3)",
        "sw a3, 0(sp)",
        "beq a3, zero, 8",
        "jr a3",
    ] {
        source[12] = consumer;
        let forest = history(source, REPEAT.len());
        stopped(&forest, 12);
        assert!(at(&forest, 12).observations.is_empty(), "{consumer}");
    }
}

#[test]
fn invalid_data_cannot_commit_a_map_write() {
    let mut source = REPEAT;
    source[7] = "mv t2, a5";
    source[8] = "sw t2, 0(a0)";
    let invalid = history(source, 9);
    stopped(&invalid, 8);
    assert!(invalid.query(32, 0, "map_write").leaves.is_empty());
    assert!(at(&invalid, 8).observations.is_empty());
    source[7] = "mv t2, zero";
    let clean = history(source, 9);
    stopped(&clean, 9);
    let [id] = at(&clean, 8).observations[..] else {
        panic!("missing committed write")
    };
    let write = clean.occurrence(id).unwrap();
    assert_eq!(write.event.kind, "map_write");
    prove(
        &write.prefix,
        eq(term(&write.event.fields["value"]), bits64(0, 64)),
    );
}

#[test]
fn lookup_requires_live_inputs_and_respects_the_private_stack() {
    for (index, instruction, failure) in [
        (7, "nop", 13),
        (8, "nop", 13),
        (9, "li a0, 2", 13),
        (8, "li a1, 1025", 13),
        (7, "addi a2, sp, -1", 13),
        (7, "addi a2, sp, 13", 13),
        (14, "mv a0, a5", 14),
        (14, "lw a0, -4(sp)", 14),
    ] {
        let mut source = REPEAT;
        source[index] = instruction;
        let forest = history(source, REPEAT.len());
        stopped(&forest, failure);
        let calls = forest.query(52, 0, "helper_call");
        if index == 9 || instruction == "li a1, 1025" || instruction.starts_with("addi a2") {
            // A rejected dispatch still has a request, but no key or result.
            let call = forest.occurrence(calls.leaves[0].cases[0]).unwrap();
            assert!(call.helper_keys.is_empty());
            assert!(forest.query(52, 2, "map_lookup").leaves.is_empty());
        } else if failure == 13 {
            // The adapter refuses a clobbered argument before dispatch.
            assert!(calls.leaves.is_empty());
        }
    }
}

#[test]
fn empty_hash_slot_does_not_restrict_its_backing_key() {
    let (binding, mut limits, mut pins) = fixture();
    limits.map.as_mut().unwrap().entries = 2;
    pins.insert("map_present_1".into(), 0);
    pins.insert("map_key_1".into(), 42);
    let code = assemble(&REPEAT.join("\n"));
    let (_, forest) = rv32::analyze(&code, None, &binding, &limits, &pins).unwrap();
    successful_lookups(&forest);
    pins.insert("map_present_1".into(), 1);
    assert!(rv32::analyze(&code, None, &binding, &limits, &pins).is_err());
}

#[test]
fn second_key_uses_one_actual_map_read_at_its_own_cut() {
    use isla_lib::smt::{self, SmtResult, Solver};
    use isla_lib::source_loc::SourceLoc;
    use sailspan::whole_model::tree_verification::ObservationIndex;
    let (binding, limits, pins) = fixture();
    let mut code = REPEAT;
    code[7] = "mv a2, a0";
    let bytes = assemble(&code.join("\n"));
    let result = rv32::infer(&bytes, None, &binding, &limits, &pins).unwrap();
    result.validate().unwrap();
    let f = &result.forest;
    assert!(f.pending.is_empty());
    let requests = f.query(52, 0, "helper_call");
    let [request] = requests.leaves[0].cases[..] else {
        panic!("second request")
    };
    let [key] = f.occurrence(request).unwrap().helper_keys.as_slice() else {
        panic!("one actual key read")
    };
    let read = key.read.unwrap();
    let occurrence = f.occurrence(read).unwrap();
    assert_eq!(occurrence.event.kind, "map_read");
    assert_eq!(occurrence.previous, Some(request));
    assert_eq!(f.query(52, 1, "map_read").leaves[0].cases, [read]);
    prove(
        &occurrence.prefix,
        eq(term(&occurrence.event.fields["key"]), bits64(42, 32)),
    );
    let value = term(&key.prefix.inputs()["map_value_0"]);
    prove(&key.prefix, eq(term(&key.fields["key"]), value.clone()));
    let hit = eq(value, bits64(42, 32));
    let ctx = smt::Context::new(smt::Config::new());
    let mut solver = Solver::from_checkpoint(&ctx, key.prefix.checkpoint().clone());
    for predicate in [hit.clone(), Exp::Not(hit.clone().into())] {
        assert_eq!(
            solver.check_sat_with(&predicate, SourceLoc::unknown()),
            SmtResult::Sat
        );
    }
    let lookups = f.query(52, 2, "map_lookup");
    let cases = &lookups.leaves[0].cases;
    assert_eq!(cases.len(), 2);
    for &r in cases {
        let o = f.occurrence(r).unwrap();
        assert_eq!(o.previous, Some(read));
        assert!(o.helper_keys.is_empty());
        prove(
            &o.prefix,
            eq(hit.clone(), eq(term(&o.event.fields["hit"]), bits64(1, 8))),
        );
    }
    let mut pinned = pins;
    pinned.insert("map_value_0".into(), 41);
    let other = rv32::infer(&bytes, None, &binding, &limits, &pinned).unwrap();
    assert!(other.forest.occurrence(read).is_none());
    assert!(other.forest.history(request).is_none());
}
