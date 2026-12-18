//! Check the common hash semantics at both native calling conventions.
#[path = "common/assembly.rs"]
mod assembly;
#[path = "common/returns.rs"]
mod returns;
use assembly::{assemble, xdp};
use isla_lib::{
    bitvector::b129::B129,
    primop_util::smt_value,
    smt::{
        self, SmtResult, Solver,
        smtlib::{Exp, bits64},
    },
    source_loc::SourceLoc,
};
use sailspan::whole_model;
use sailspan::whole_model::tree_verification::{NativeScope, ObservationIndex};
use sailspan::whole_model::{
    Binding, Limits, MapBinding, Rv32Format,
    ebpf::xdp_binding,
    inference,
    inference::analyze_xdp,
    tree_verification::{InputContract, Verdict, verify},
};
use std::collections::BTreeMap;

// The comparison alone would accept two identical mistakes. Check every
// actual read and return directly at its own native prefix on both ISAs.
fn check_observations<I: ObservationIndex>(index: &I) {
    let loc = SourceLoc::unknown();
    let mut seen = std::collections::BTreeSet::new();
    for id in index.references() {
        let event = index.occurrence(id).unwrap();
        let kind = I::site(event).kind;
        let checks: &[_] = match kind {
            "map_lookup" => &[("key", 42, 32), ("hit", 1, 8)],
            "map_read" => &[
                ("key", 42, 32),
                ("offset", 0, 64),
                ("width", 4, 8),
                ("value", 2, 32),
            ],
            "finish" => &[("action", 2, 64)],
            "helper_call" => continue,
            other => panic!("unexpected event {other}"),
        };
        seen.insert(kind);
        let ctx = smt::Context::new(smt::Config::new());
        let mut solver = Solver::<B129>::new(&ctx);
        for def in I::prefix(event).definitions() {
            solver.add(def.clone());
        }
        assert_eq!(solver.check_sat(loc), SmtResult::Sat);
        for &(field, expected, width) in checks {
            let v = &I::fields(event)[field];
            let term = smt_value(v, loc).unwrap();
            let value = solver.define_const(term, loc);
            let actual = solver.length(value).unwrap();
            assert!(
                actual == width || (field == "value" && actual == 64),
                "{kind} {field} is {actual} bits"
            );
            let eq = Exp::Eq(Exp::Var(value).into(), bits64(expected, actual).into());
            assert_eq!(
                solver.check_sat_with(&Exp::Not(eq.into()), loc),
                SmtResult::Unsat,
                "{kind} {field}"
            );
        }
    }
    assert_eq!(
        seen,
        std::collections::BTreeSet::from(["map_lookup", "map_read", "finish"])
    );
}

fn machines(entries: usize) -> (Vec<u8>, Vec<u8>, Binding, Limits, Limits) {
    let elf = xdp(&format!(
        r#"
        .pushsection maps, "aw", @progbits
        .globl M
        .type M, @object
    M:
        .long 1,4,4,{entries},0
        .size M, .-M
        .popsection
        r3 = 42
        *(u32 *)(r10 - 4) = r3
        r2 = r10
        r2 += -4
        r1 = M ll
        call 1
        if r0 == 0 goto done
        r0 = *(u32 *)(r0 + 0)
    done:
        exit
    "#
    ));
    let rv = assemble(
        "
        addi sp, sp, -16
        sw ra, 0(sp)
        li t0, 42
        sw t0, 12(sp)
        addi a2, sp, 12
        li a1, 1024
        sltiu a0, zero, 16
        jal ra, 228
        beqz a0, 8
        lw a0, 0(a0)
        lw ra, 0(sp)
        addi sp, sp, 16
        .option rvc
        c.jr ra
    ",
    );
    let mut binding = Binding::rv32_raw("0".into(), Rv32Format::Imc);
    binding.code_base = 0x8000;
    binding.lookup_target = Some(0x8100);
    binding.map = Some(MapBinding {
        symbol: None,
        handle: 1024,
        values_base: 0x6000,
    });
    let limits = Limits {
        packet_capacity: 0,
        ..Default::default()
    };
    let rv_limits = Limits {
        map: xdp_binding(&elf).unwrap().1,
        ..limits.clone()
    };
    let binding = returns::bind(
        &binding,
        &rv_limits,
        &rv,
        &[48],
        "save ra at sp+0; key at sp+12; both arms restore the saved link",
    );
    (elf, rv, binding, limits, rv_limits)
}

#[test]
fn empty_slots_are_invisible_but_do_not_renumber_the_matching_value() {
    let (elf, rv, binding, limits, rv_limits) = machines(3);
    let mut pins = BTreeMap::from([
        ("map_present_0".into(), 0),
        ("map_key_0".into(), 42),
        ("map_value_0".into(), 1),
        ("map_key_2".into(), 42),
        ("map_present_2".into(), 1),
        ("map_value_2".into(), 2),
    ]);
    // Slot 1 remains symbolic and may duplicate 42 only when absent.
    let left = analyze_xdp(&elf, &limits, Some(&pins)).unwrap();
    let right = inference::infer(&rv, None, &binding, &rv_limits, &pins).unwrap();
    check_observations(&left);
    check_observations(&right);
    let mut contract = InputContract::from_limits(&rv_limits);
    contract.fixed_inputs = pins.clone();
    let same = verify(&left, &right, &contract);
    assert_eq!(same.verdict, Verdict::Equivalent, "{same:?}");
    assert_eq!(same.left.counts.equivalent, 4);
    pins.insert("map_present_1".into(), 1);
    pins.insert("map_key_1".into(), 42);
    contract.fixed_inputs = pins.clone();
    let empty = verify(&left, &right, &contract);
    assert_eq!(empty.verdict, Verdict::Unknown);
    assert!(empty.obligations.iter().any(|s| s.contains("empty legal")));
    assert!(analyze_xdp(&elf, &limits, Some(&pins)).is_err());
    assert!(inference::infer(&rv, None, &binding, &rv_limits, &pins).is_err());
}

// Reconstruct a small independent domain at entry. All eight live masks
// are combined with all eight assignments of two distinct keys to slots.
fn check_entry_domain<I: ObservationIndex>(index: &I) {
    use isla_lib::smt::smtlib::Exp::{And, Bool, Eq};
    let scope = index.entry().unwrap();
    let loc = SourceLoc::unknown();
    let ctx = smt::Context::new(smt::Config::new());
    let mut solver = Solver::<B129>::new(&ctx);
    for def in scope.definitions() {
        solver.add(def.clone());
    }
    for mask in 0..8 {
        for assignment in 0..8 {
            let mut pin = Bool(true);
            let mut keys = std::collections::BTreeSet::new();
            let mut unique = true;
            for i in 0..3 {
                let bit = u64::from(mask & (1 << i) != 0);
                let key = if assignment & (1 << i) == 0 {
                    0
                } else {
                    u32::MAX as u64
                };
                if bit == 1 && !keys.insert(key) {
                    unique = false;
                }
                for (role, width, v) in [("key", 32, key), ("present", 1, bit)] {
                    let input =
                        smt_value(&scope.inputs()[&format!("map_{role}_{i}")], loc).unwrap();
                    let same = Eq(input.into(), bits64(v, width).into());
                    pin = And(pin.into(), same.into());
                }
            }
            assert_eq!(
                solver.check_sat_with(&pin, loc),
                if unique {
                    SmtResult::Sat
                } else {
                    SmtResult::Unsat
                },
                "live mask {mask}, keys {assignment}"
            );
        }
    }
}

// Independently check all keys, presence bits and values for a small
// logical table. An absent slot is allowed to hold any stale key or data.
fn check_symbolic_lookup<I: ObservationIndex>(index: &I) {
    use isla_lib::smt::smtlib::Exp::*;
    index.validate().unwrap();
    assert!(index.stops().next().is_none());
    let loc = SourceLoc::unknown();
    let mut found_any = [false; 2];
    let mut finished = [false; 2];
    let mut selected_slots = [false; 3];
    for id in index.references() {
        let event = index.occurrence(id).unwrap();
        let site = I::site(event);
        let scope = I::prefix(event);
        let ctx = smt::Context::new(smt::Config::new());
        let mut solver = Solver::<B129>::new(&ctx);
        for d in scope.definitions() {
            solver.add(d.clone());
        }
        let input =
            |role: &str, i| smt_value(&scope.inputs()[&format!("map_{role}_{i}")], loc).unwrap();
        let field = |name: &str| smt_value(&I::fields(event)[name], loc).unwrap();
        let mut hit = Bool(false);
        let mut value = bits64(0, 32);
        for (i, seen) in selected_slots.iter_mut().enumerate() {
            let on = Eq(input("present", i).into(), bits64(1, 1).into());
            let same = Eq(input("key", i).into(), bits64(42, 32).into());
            let selected = And(on.into(), same.into());
            if site.kind == "map_read" {
                match solver.check_sat_with(&selected, loc) {
                    SmtResult::Sat => *seen = true,
                    SmtResult::Unsat => (),
                    SmtResult::Unknown => panic!("unresolved slot {i}"),
                }
            }
            value = Ite(
                selected.clone().into(),
                input("value", i).into(),
                value.into(),
            );
            hit = Or(hit.into(), selected.into());
        }
        let mismatch = match site.kind {
            "map_lookup" => {
                let actual = field("hit");
                let expected = Ite(hit.clone().into(), bits64(1, 8).into(), bits64(0, 8).into());
                Neq(actual.into(), expected.into())
            }
            "map_read" => {
                let actual = solver.define_const(field("value"), loc);
                let expected = match solver.length(actual).unwrap() {
                    32 => value,
                    64 => ZeroExtend(32, value.into()),
                    _ => panic!("invalid value width"),
                };
                Or(
                    Not(hit.clone().into()).into(),
                    Neq(Var(actual).into(), expected.into()).into(),
                )
            }
            "finish" => Neq(field("action").into(), ZeroExtend(32, value.into()).into()),
            "helper_call" => continue,
            _ => panic!("unexpected shared observation"),
        };
        assert_eq!(solver.check_sat(loc), SmtResult::Sat);
        assert_eq!(
            solver.check_sat_with(&mismatch, loc),
            SmtResult::Unsat,
            "{site:?}"
        );
        for (present, condition) in [Not(hit.clone().into()), hit].into_iter().enumerate() {
            match solver.check_sat_with(&condition, loc) {
                SmtResult::Sat => match site.kind {
                    "map_lookup" => found_any[present] = true,
                    "finish" => finished[present] = true,
                    _ => (),
                },
                SmtResult::Unknown => panic!("unresolved membership"),
                _ => (),
            }
        }
    }
    assert_eq!(found_any, [true, true]);
    assert_eq!(finished, [true, true]);
    assert_eq!(selected_slots, [true; 3]);
}

#[test]
fn every_active_slot_supplies_its_own_value_for_the_candidate_key() {
    let (elf, rv, binding, limits, rv_limits) = machines(3);
    let left = analyze_xdp(&elf, &limits, None).unwrap();
    let right = inference::infer(&rv, None, &binding, &rv_limits, &BTreeMap::new()).unwrap();
    check_entry_domain(&left);
    check_entry_domain(&right);
    check_symbolic_lookup(&left);
    check_symbolic_lookup(&right);
    let report = verify(&left, &right, &InputContract::from_limits(&rv_limits));
    assert_eq!(report.verdict, Verdict::Equivalent, "{report:?}");
}

#[test]
fn last_slot_has_its_full_offset_and_remains_visible_behind_holes() {
    let (elf, rv, binding, limits, rv_limits) = machines(256);
    let mut pins = BTreeMap::new();
    for i in 0..256 {
        pins.insert(format!("map_present_{i}"), u64::from(i == 255));
        pins.insert(format!("map_key_{i}"), 42);
        pins.insert(format!("map_value_{i}"), if i == 255 { 2 } else { 1 });
    }
    let left = analyze_xdp(&elf, &limits, Some(&pins)).unwrap();
    let right = inference::infer(&rv, None, &binding, &rv_limits, &pins).unwrap();
    check_observations(&left);
    check_observations(&right);
    let mut contract = InputContract::from_limits(&rv_limits);
    contract.fixed_inputs = pins;
    let report = verify(&left, &right, &contract);
    assert_eq!(report.verdict, Verdict::Equivalent, "{report:?}");
}
