//! Exercise one logical hash table with two different native implementations.
#[path = "common/assembly.rs"]
mod assembly;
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
use sailspan::whole_model::tree_verification::{NativeScope, ObservationIndex};
use sailspan::whole_model::{
    Binding, Isa, Limits, MapBinding,
    ebpf::xdp_binding,
    inference::analyze_xdp,
    rv32,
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

#[test]
fn empty_slots_are_invisible_but_do_not_renumber_the_matching_value() {
    let elf = xdp(r#"
        .pushsection maps, "aw", @progbits
        .globl M
        .type M, @object
    M:
        .long 1,4,4,3,0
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
    "#);
    let rv = assemble(
        "
        addi sp, sp, -16
        sw ra, 0(sp)
        li t0, 42
        sw t0, 12(sp)
        addi a2, sp, 12
        li a1, 1024
        li a0, 1
        jal ra, 228
        beqz a0, 8
        lw a0, 0(a0)
        lw ra, 0(sp)
        addi sp, sp, 16
        ret
    ",
    );
    let mut binding = Binding::new(Isa::Rv32, "0".into());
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
    let right = rv32::infer(&rv, None, &binding, &rv_limits, &pins).unwrap();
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
    assert!(rv32::infer(&rv, None, &binding, &rv_limits, &pins).is_err());
}
