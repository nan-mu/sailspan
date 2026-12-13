//! Both instruction sets are held to the same prefix and coverage obligations.
#[path = "common/assembly.rs"]
mod assembly;
use assembly::{assemble, xdp};
use isla_lib::{
    bitvector::b129::B129,
    ir::Val,
    smt::{
        self, SmtResult, Solver,
        smtlib::{Exp, bits64},
    },
    source_loc::SourceLoc,
};
use sailspan::whole_model::{
    Binding, Isa, Limits,
    inference::analyze_xdp,
    rv32,
    tree_verification::{InputContract, NativeScope, ObservationIndex, Verdict::*, verify},
};
use std::collections::BTreeMap;

fn rv() -> Binding {
    let mut binding = Binding::new(Isa::Rv32, "0".into());
    binding.code_base = 0x8000;
    binding.ctx_base = 0x30000;
    binding.stack_top = 0x40000;
    binding
}

#[test]
fn one_straight_path_can_retire_multiple_native_instructions() {
    let program = xdp("r0 = 2\nexit");
    let machine = assemble("li a0, 2\nret");
    let pins = BTreeMap::from([("packet_length".into(), 1)]);
    let binding = rv();
    for (steps, paths) in [(8, 1), (1, 1), (8, 0)] {
        let limits = Limits {
            packet_capacity: 1,
            max_steps: steps,
            max_paths: paths,
            ..Limits::default()
        };
        let left = analyze_xdp(&program, &limits, Some(&pins)).unwrap();
        let right = rv32::infer(&machine, None, &binding, &limits, &pins).unwrap();
        let blocked = steps < 2 || paths == 0;
        assert_eq!(
            (left.forest.pending.len(), right.forest.pending.len()),
            (blocked as usize, blocked as usize),
            "steps {steps} paths {paths}: {:?}",
            left.forest
                .pending
                .iter()
                .map(|p| &p.detail)
                .collect::<Vec<_>>()
        );
        assert_eq!(
            verify(&left, &right, &InputContract::fixed_length(1)).verdict,
            if blocked { Unknown } else { Equivalent }
        );
    }
}

// Independently import the original definitions and check the partition
// over a complete small domain. Production inference leaves the byte free.
fn coverage(scope: &impl NativeScope, counts: &mut [usize; 256]) {
    let ctx = smt::Context::new(smt::Config::new());
    let mut solver = Solver::<B129>::new(&ctx);
    for def in scope.definitions() {
        solver.add(def.clone());
    }
    let Val::Symbolic(sym) = scope.inputs()["packet_0"] else {
        panic!("the packet must remain symbolic");
    };
    let mut any = false;
    for (input, count) in counts.iter_mut().enumerate() {
        let eq = Exp::Eq(Exp::Var(sym).into(), bits64(input as u64, 8).into());
        match solver.check_sat_with(&eq, SourceLoc::unknown()) {
            SmtResult::Sat => {
                any = true;
                *count += 1;
            }
            SmtResult::Unsat => (),
            SmtResult::Unknown => panic!("unresolved guard"),
        }
    }
    assert!(any);
}

fn inspect_fork<P: ObservationIndex>(inference: &P, limited: bool) {
    inference.validate().unwrap();
    let mut writes = [0; 256];
    let mut finishes = [0; 256];
    let mut stopped = [0; 256];
    for (prefix, reason) in inference.stops() {
        assert!(
            reason.contains("path") && reason.contains("budget"),
            "{reason}"
        );
        coverage(prefix, &mut stopped);
    }
    for reference in inference.references() {
        let event = inference.occurrence(reference).unwrap();
        match P::site(event).kind {
            "packet_write" => coverage(P::prefix(event), &mut writes),
            "finish" => coverage(P::prefix(event), &mut finishes),
            _ => (),
        }
    }
    assert_eq!(writes, [1; 256]);
    assert_eq!(stopped, [limited as usize; 256]);
    assert_eq!(finishes, [(!limited) as usize; 256]);
}

#[test]
fn fork_keeps_committed_writes_and_all_input_guards() {
    let program = xdp("
        r2 = *(u32 *)(r1 + 0)
        r3 = *(u32 *)(r1 + 4)
        r4 = r2
        r4 += 1
        r0 = 0
        if r4 > r3 goto done
        r5 = *(u8 *)(r2 + 0)
        r4 = 7
        *(u8 *)(r2 + 0) = r4
        r5 &= 1
        r0 = 2
        if r5 == 0 goto done
        r0 = 1
    done:
        exit");
    let machine = assemble(
        "
        lw a1, 0(a0)
        lw a2, 4(a0)
        lbu t0, 0(a1)
        li t1, 7
        sb t1, 0(a1)
        andi t0, t0, 1
        li a0, 2
        beqz t0, done
        li a0, 1
    done:
        ret",
    );
    let pins = BTreeMap::from([("packet_length".into(), 1)]);
    for max_paths in [1, 2] {
        let limits = Limits {
            packet_capacity: 1,
            max_paths,
            ..Limits::default()
        };
        let left = analyze_xdp(&program, &limits, Some(&pins)).unwrap();
        let right = rv32::infer(&machine, None, &rv(), &limits, &pins).unwrap();
        inspect_fork(&left, max_paths == 1);
        inspect_fork(&right, max_paths == 1);
        let report = verify(&left, &right, &InputContract::fixed_length(1));
        let expected = if max_paths == 1 { Unknown } else { Equivalent };
        assert_eq!(report.verdict, expected, "{:?}", report.obligations);
    }
}

fn sibling_coverage<P: ObservationIndex>(program: &P) {
    let mut pending = [0; 256];
    let mut finished = [0; 256];
    for (scope, reason) in program.stops() {
        assert!(reason.contains("budget"), "{reason}");
        coverage(scope, &mut pending);
    }
    for r in program.references() {
        let event = program.occurrence(r).unwrap();
        if P::site(event).kind == "finish" {
            coverage(P::prefix(event), &mut finished);
        }
    }
    for x in 0..256 {
        assert_eq!(pending[x], usize::from(x & 1 == 0));
        assert_eq!(finished[x], x & 1);
    }
}

#[test]
fn a_refused_fork_does_not_revoke_an_admitted_sibling() {
    let program = xdp("
        r2 = *(u32 *)(r1 + 0)
        r3 = *(u32 *)(r1 + 4)
        r4 = r2
        r4 += 1
        r0 = 0
        if r4 > r3 goto end
        r2 = *(u8 *)(r2 + 0)
        r3 = r2
        r3 &= 1
        if r3 != 0 goto odd
        r2 &= 2
        if r2 == 0 goto end
        r0 = 2
    end:
        exit
    odd:
        r0 = 1
        exit");
    let machine = assemble(
        "
        lw a1, 0(a0)
        lw a2, 4(a0)
        lbu t0, 0(a1)
        li a0, 0
        andi t1, t0, 1
        bnez t1, odd
        andi t1, t0, 2
        beqz t1, done
        li a0, 2
    done:
        ret
    odd:
        li a0, 1
        ret",
    );
    let pins = BTreeMap::from([("packet_length".into(), 1)]);
    for max_paths in [2, 3] {
        let limits = Limits {
            max_paths,
            packet_capacity: 1,
            ..Limits::default()
        };
        let left = analyze_xdp(&program, &limits, Some(&pins)).unwrap();
        let right = rv32::infer(&machine, None, &rv(), &limits, &pins).unwrap();
        if max_paths == 2 {
            sibling_coverage(&left);
            sibling_coverage(&right);
        }
        let expected = if max_paths == 2 { Unknown } else { Equivalent };
        let report = verify(&left, &right, &InputContract::fixed_length(1));
        assert_eq!(report.verdict, expected, "{:?}", report.obligations);
    }
}
