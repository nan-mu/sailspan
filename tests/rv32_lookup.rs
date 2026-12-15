//! Exercise lookup ABI and caller-save validity through the native forest.
#[path = "rv32/common.rs"]
mod common;
use common::*;
use isla_lib::smt::smtlib::{Exp, bits64};
use sailspan::whole_model::{
    Binding, Limits, MapBinding, MapContract, MapKind, Rv32Format,
    access::LogicalObject,
    inference::{self, Forest, GlobalRelation},
};
use std::collections::BTreeMap;

const REPEAT: [&str; 18] = [
    "addi sp, sp, -16",
    "sw ra, 0(sp)",
    "sw a1, 12(sp)",
    "addi a2, sp, 12",
    "li a1, 1024",
    "sltiu a0, zero, 16",
    "jal ra, 232",
    "addi a2, sp, 12",
    "li a1, 1024",
    "sltiu a0, zero, 16",
    "li a3, 3",
    "li a4, 4",
    "mv a5, sp",
    "jal ra, 204",
    "li a0, 2",
    "lw ra, 0(sp)",
    "addi sp, sp, 16",
    ".option rvc\nc.jr ra",
];

fn fixture() -> (Binding, Limits, BTreeMap<String, u64>) {
    let mut binding = Binding::rv32_raw("0".into(), Rv32Format::Imc);
    binding.code_base = 0x8000;
    binding.lookup_target = Some(0x8100);
    binding.parameter_registers.insert("key".into(), 11);
    binding.parameter_registers.insert("unused".into(), 13);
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

fn saved_link(binding: &Binding, limits: &Limits, code: &[u8]) -> Binding {
    returns::bind(
        binding,
        limits,
        code,
        &[68],
        "save ra at sp+0; key at sp+12, map values outside stack; both dispatches preserve stack; restore saved link after last dispatch",
    )
}

fn history(source: [&str; REPEAT.len()], max_steps: usize) -> Forest {
    let (binding, mut limits, mut pins) = fixture();
    pins.remove("arg_unused");
    pins.insert("map_value_0".into(), 1);
    limits.max_steps = max_steps;
    // A closed self-loop after the invalid use needs no return premise.
    // Reaching that loop would fail the stop-location and history checks.
    let fragment = matches!(source[12], "mv ra, a3" | "mv sp, a3");
    let code = if fragment {
        assemble(&format!("{}\nj 0", source[..13].join("\n")))
    } else {
        assemble(&source.join("\n"))
    };
    let binding = if fragment {
        binding
    } else {
        saved_link(&binding, &limits, &code)
    };
    let forest = inference::infer(&code, None, &binding, &limits, &pins)
        .unwrap()
        .forest;
    assert_eq!(forest.pending.len() + ends(&forest).len(), 1);
    forest
}

fn stopped(forest: &Forest, instruction: usize) -> &GlobalRelation {
    assert!(ends(forest).is_empty());
    let [stop] = forest.pending.as_slice() else {
        panic!("expected one stop")
    };
    let loc = 4 * instruction as u64;
    assert_eq!(stop.location, loc, "{}", stop.detail);
    let end = stop.instance.expect("source prefix");
    assert_eq!(
        retired_pcs(forest, end),
        (0..instruction as u64)
            .map(|i| 0x8000 + i * 4)
            .collect::<Vec<_>>(),
        "{}",
        stop.detail
    );
    prove(&stop.condition.global, Exp::Bool(true));
    &stop.condition.global
}

fn dirty(scope: &GlobalRelation) -> u32 {
    use isla_lib::{bitvector::BV, ir::Val};
    let Val::Bits(value) = scope.state["rv32_dirty_gprs"].as_ref() else {
        panic!("symbolic dirty mask")
    };
    value.lower_u64() as u32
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
        let [key] = forest.helper_key_projections(call.reference).unwrap() else {
            panic!("one successful key per call")
        };
        assert_eq!(key.read.key.object, LogicalObject::Stack);
        prove(
            &key.relation.global,
            eq(term(&key.read.value), bits64(42, 32)),
        );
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
        (["addi zero, zero, 42"; 3], 0b111),
        (["mv t0, a3", "mv t0, t0", "mv a3, t0"], 0b111),
    ] {
        let mut source = REPEAT;
        source[10..13].copy_from_slice(&instructions);
        let forest = history(source, REPEAT.len());
        successful_lookups(&forest);
        let cut = history(source, 13);
        let mask = dirty(stopped(&cut, 13));
        assert_eq!((mask >> 13) & 7, invalid);
    }
}

#[test]
fn scratch_copies_preserve_invalidity_until_redefined() {
    let mut source = REPEAT;
    source[10..13].copy_from_slice(&["mv t4, a3", "mv a3, t4", "mv t4, a0"]);
    let prefix = history(source, 12);
    stopped(&prefix, 12);
    let mask = dirty(stopped(&prefix, 12));
    assert_ne!(mask & (1 << 29), 0);
    assert_ne!(mask & (1 << 13), 0);

    let forest = history(source, REPEAT.len());
    successful_lookups(&forest);
    for (i, src, dest) in [(10, 13, 29), (11, 29, 13), (12, 10, 29)] {
        let before = history(source, i);
        let after = history(source, i + 1);
        let src = format!("x{src}");
        let dest_key = format!("x{dest}");
        let pre = stopped(&before, i);
        let post = stopped(&after, i + 1);
        // Compare only fixed operands across independent runs. A symbolic
        // source is checked against the preserved source in the same prefix.
        if let isla_lib::ir::Val::Bits(_) = pre.state[src.as_str()].as_ref() {
            assert_eq!(pre.state[src.as_str()], post.state[src.as_str()]);
        }
        prove(
            post,
            eq(
                term(&post.state[dest_key.as_str()]),
                term(&post.state[src.as_str()]),
            ),
        );
        assert_eq!(dirty(post) & (1 << dest) != 0, i != 12);
        assert!(after.instances.iter().all(|n| {
            n.accesses.iter().all(|a| a.file_offset != i as u64 * 4)
                && n.observations
                    .iter()
                    .all(|o| o.event.file_offset != i as u64 * 4)
        }));
    }

    // A stale copy also invalidates a previously clean destination.
    source[10..13].copy_from_slice(&["mv a3, a0", "mv a3, t0", "mv a5, a0"]);
    let forest = history(source, REPEAT.len());
    successful_lookups(&forest);
    for (i, mask) in [(10, 0b110), (11, 0b111), (12, 0b011)] {
        assert_eq!(
            (dirty(stopped(&history(source, i + 1), i + 1)) >> 13) & 7,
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
        "sw a3, 4(sp)",
        "beq a3, zero, 8",
    ] {
        source[12] = consumer;
        let forest = history(source, REPEAT.len());
        stopped(&forest, 12);
        assert!(
            forest
                .instances
                .iter()
                .flat_map(|n| &n.observations)
                .all(|e| e.event.file_offset != 48),
            "{consumer}"
        );
    }
}

#[test]
fn invalid_data_cannot_commit_a_map_write() {
    let mut source = REPEAT;
    source[7] = "mv t2, a3";
    source[8] = "sw t2, 0(a0)";
    let invalid = history(source, 9);
    stopped(&invalid, 8);
    assert!(
        invalid
            .query_site(inference::ObservationKey {
                pc: 0x8020,
                ordinal: 0,
                kind: "map_write"
            })
            .is_none()
    );
    assert!(
        invalid
            .instances
            .iter()
            .all(|n| n.observations.iter().all(|o| o.event.file_offset != 32)
                && n.accesses.iter().all(|a| a.file_offset != 32))
    );
    source[7] = "andi t2, sp, 0";
    let clean = history(source, 9);
    stopped(&clean, 9);
    let [id] = at(&clean, 0x8020, 0, "map_write").leaves[0].cases[..] else {
        panic!("missing committed write")
    };
    let write = clean.occurrence(id).unwrap();
    assert_eq!(write.event.kind, "map_write");
    prove(
        &write.relation.global,
        eq(term(&write.event.fields["value"]), bits64(0, 64)),
    );
}

#[test]
fn lookup_requires_live_inputs_and_respects_the_private_stack() {
    for (index, instruction, failure) in [
        (7, "addi zero, zero, 42", 13),
        (8, "addi zero, zero, 42", 13),
        (9, "li a0, 2", 13),
        (8, "li a1, 1025", 13),
        (7, "addi a2, sp, -1", 13),
        (7, "addi a2, sp, 13", 13),
        (14, "mv a0, a3", 14),
        (14, "lw a0, -4(sp)", 14),
    ] {
        let mut source = REPEAT;
        source[index] = instruction;
        let forest = history(source, REPEAT.len());
        stopped(&forest, failure);
        let calls = forest.query_site(inference::ObservationKey {
            pc: 0x8034,
            ordinal: 0,
            kind: "helper_call",
        });
        if index == 9 || instruction == "li a1, 1025" || instruction.starts_with("addi a2") {
            // A rejected dispatch still has a request, but no key or result.
            let call = forest
                .occurrence(calls.unwrap().leaves[0].cases[0])
                .unwrap();
            assert!(
                forest
                    .helper_key_projections(call.reference)
                    .unwrap()
                    .is_empty()
            );
            assert!(
                forest
                    .query_site(inference::ObservationKey {
                        pc: 0x8034,
                        ordinal: 2,
                        kind: "map_lookup"
                    })
                    .is_none()
            );
        } else if failure == 13 {
            // The adapter refuses a clobbered argument before dispatch.
            assert!(calls.is_none());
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
    let binding = saved_link(&binding, &limits, &code);
    let forest = inference::infer(&code, None, &binding, &limits, &pins)
        .unwrap()
        .forest;
    successful_lookups(&forest);
    pins.insert("map_present_1".into(), 1);
    assert!(inference::infer(&code, None, &binding, &limits, &pins).is_err());
}

#[test]
fn second_key_uses_one_actual_map_read_at_its_own_cut() {
    use isla_lib::smt::SmtResult;
    use sailspan::whole_model::tree_verification::ObservationIndex;
    let (binding, limits, pins) = fixture();
    let mut code = REPEAT;
    code[7] = "mv a2, a0";
    let bytes = assemble(&code.join("\n"));
    let binding = saved_link(&binding, &limits, &bytes);
    let result = inference::infer(&bytes, None, &binding, &limits, &pins).unwrap();
    result.validate().unwrap();
    let f = &result.forest;
    assert!(f.pending.is_empty());
    let requests = at(f, 0x8034, 0, "helper_call");
    let [request] = requests.leaves[0].cases[..] else {
        panic!("second request")
    };
    let [key] = f.helper_key_projections(request).unwrap() else {
        panic!("one actual key read")
    };
    let [read] = at(f, 0x8034, 1, "map_read").leaves[0].cases[..] else {
        panic!("one public read")
    };
    assert!(matches!(
        key.read.key.object,
        LogicalObject::MapValue { id: 41, .. }
    ));
    let occurrence = f.occurrence(read).unwrap();
    assert_eq!(occurrence.event.kind, "map_read");
    assert_eq!(result.previous(read).unwrap(), Some(request));
    assert_eq!(at(f, 0x8034, 1, "map_read").leaves[0].cases, [read]);
    prove(
        &occurrence.relation.global,
        eq(term(&occurrence.event.fields["key"]), bits64(42, 32)),
    );
    let value = term(&key.relation.global.original["map_value_0"]);
    prove(
        &key.relation.global,
        eq(term(&key.read.value), value.clone()),
    );
    let hit = eq(value, bits64(42, 32));

    for predicate in [hit.clone(), Exp::Not(hit.clone().into())] {
        assert_eq!(
            key.relation.global.check(&predicate).unwrap(),
            SmtResult::Sat
        );
    }
    let lookups = at(f, 0x8034, 2, "map_lookup");
    let cases = &lookups.leaves[0].cases;
    assert_eq!(cases.len(), 2);
    for &r in cases {
        let o = f.occurrence(r).unwrap();
        assert_eq!(result.previous(r).unwrap(), Some(read));
        assert!(f.helper_key_projections(r).unwrap().is_empty());
        let [witness] = &f.read_history(r).unwrap()[..] else {
            panic!()
        };
        assert_eq!(witness.key, key.read.key);
        for b in [true, false] {
            let predicate = if b {
                hit.clone()
            } else {
                Exp::Not(hit.clone().into())
            };
            assert_eq!(witness.prefix.check(&predicate).unwrap(), SmtResult::Sat);
        }
        prove(
            &o.relation.global,
            eq(hit.clone(), eq(term(&o.event.fields["hit"]), bits64(1, 8))),
        );
    }
    let mut pinned = pins;
    pinned.insert("map_value_0".into(), 41);
    let other = inference::infer(&bytes, None, &binding, &limits, &pinned).unwrap();
    assert!(other.forest.occurrence(read).is_none());
    assert!(other.forest.history(request).is_none());
}
