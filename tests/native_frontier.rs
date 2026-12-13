//! Both instruction sets are held to the same prefix and coverage obligations.
#[path = "common/assembly.rs"]
mod assembly;
#[path = "common/returns.rs"]
mod returns;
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
use sailspan::whole_model;
use sailspan::whole_model::{
    Binding, Limits, Rv32Format, inference,
    inference::analyze_xdp,
    tree_verification::{InputContract, NativeScope, ObservationIndex, Verdict::*, verify},
};
use std::collections::BTreeMap;

fn rv() -> Binding {
    let mut binding = Binding::rv32_raw("0".into(), Rv32Format::Imc);
    binding.code_base = 0x8000;
    binding.ctx_base = 0x30000;
    binding.stack_top = 0x40000;
    binding
}

#[test]
fn one_straight_path_can_retire_multiple_native_instructions() {
    let program = xdp("r0 = 2\nexit");
    let machine = assemble("li a0, 2\n.option rvc\nc.jr ra");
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
        let binding = returns::leaf(&binding, &limits, &machine, &[4]);
        let right = inference::infer(&machine, None, &binding, &limits, &pins).unwrap();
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
        let report = verify(&left, &right, &InputContract::fixed_length(1));
        assert_eq!(report.verdict, if blocked { Unknown } else { Equivalent });
        for (side, pc) in [(&report.left, 8), (&report.right, binding.code_base + 4)] {
            let row = side
                .trees
                .iter()
                .find(|r| r.site.kind == "finish" && r.site.pc == pc)
                .expect("a return behind the unresolved prefix still has a directory entry");
            assert_eq!(row.cases == 0, blocked);
            assert_eq!(row.leaves == 0, blocked);
            assert_eq!(side.counts.complete, !blocked);
            assert_eq!(side.percentages.is_none(), blocked);
        }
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
    let returns = inference
        .trees()
        .filter(|(site, _)| site.kind == "finish")
        .collect::<Vec<_>>();
    assert_eq!(returns.len(), 1, "same return site after a fork");
    assert_eq!(inference.leaves(returns[0].1).next().is_none(), limited);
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
        .option rvc
        c.li a0, 1
    done:
        c.jr ra",
    );
    let pins = BTreeMap::from([("packet_length".into(), 1)]);
    for max_paths in [1, 2] {
        let limits = Limits {
            packet_capacity: 1,
            max_paths,
            ..Limits::default()
        };
        let left = analyze_xdp(&program, &limits, Some(&pins)).unwrap();
        let binding = returns::leaf(&rv(), &limits, &machine, &[34]);
        let right = inference::infer(&machine, None, &binding, &limits, &pins).unwrap();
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
        andi a0, sp, 0
        andi t1, t0, 1
        bnez t1, odd
        andi t1, t0, 2
        beqz t1, done
        li a0, 2
    done:
        .option rvc
        c.jr ra
    odd:
        c.li a0, 1
        c.jr ra",
    );
    let pins = BTreeMap::from([("packet_length".into(), 1)]);
    for max_paths in [2, 3] {
        let limits = Limits {
            max_paths,
            packet_capacity: 1,
            ..Limits::default()
        };
        let left = analyze_xdp(&program, &limits, Some(&pins)).unwrap();
        let binding = returns::leaf(&rv(), &limits, &machine, &[36, 40]);
        let right = inference::infer(&machine, None, &binding, &limits, &pins).unwrap();
        if max_paths == 2 {
            sibling_coverage(&left);
            sibling_coverage(&right);
            // The even branch alone needs more paths. A second, narrower
            // verification can prove its unresolved guards unreachable.
            let mut subset = InputContract::fixed_length(1);
            subset.fixed_inputs.insert("packet_0".into(), 1);
            let selected = verify(&left, &right, &subset);
            assert_eq!(selected.verdict, Equivalent, "{:?}", selected.obligations);
            for side in [&selected.left, &selected.right] {
                assert_eq!(side.counts.total, 4);
                assert!(side.counts.complete);
                assert!(
                    side.trees
                        .iter()
                        .all(|r| r.cases > 0 && r.pending.is_empty())
                );
            }
            subset.fixed_inputs.insert("packet_0".into(), 0);
            let stopped = verify(&left, &right, &subset);
            assert_eq!(stopped.verdict, Unknown);
            for side in [&stopped.left, &stopped.right] {
                assert!(!side.counts.complete);
                assert_eq!(
                    side.trees
                        .iter()
                        .filter(|row| row.site.kind == "finish" && row.leaves == 0)
                        .count(),
                    1
                );
            }
        }
        let expected = if max_paths == 2 { Unknown } else { Equivalent };
        let report = verify(&left, &right, &InputContract::fixed_length(1));
        assert_eq!(report.verdict, expected, "{:?}", report.obligations);
    }
}

#[test]
fn closed_directions_filter_targets_without_manufacturing_occurrences() {
    let program = xdp("goto target\nr0 = 1\nexit\ntarget:\nr0 = 2\nexit");
    let limits = Limits {
        packet_capacity: 1,
        max_steps: 0,
        ..Limits::default()
    };
    let mut result = analyze_xdp(&program, &limits, None).unwrap();
    result.validate().unwrap();
    let targets = result
        .trees
        .keys()
        .map(|site| (site.pc, site.kind))
        .collect::<Vec<_>>();
    assert_eq!(targets, [(32, "finish")]);
    let site = *result.trees.keys().next().unwrap();
    let tree = &result.trees[&site];
    assert!(tree.leaves.is_empty() && tree.instances.is_empty() && tree.arrivals.is_empty());
    assert_eq!(tree.pending, result.pending);
    assert_eq!(result.references().count(), 0);
    assert_eq!(result.forest.input_trees(), result.trees);
    let mut original = result.trees.remove(&site).unwrap();
    assert!(result.validate().is_err(), "losing the only target");
    let mut another = analyze_xdp(&program, &limits, None).unwrap();
    result
        .trees
        .insert(site, another.trees.remove(&site).unwrap());
    assert!(
        result.validate().is_err(),
        "same pending number from another forest"
    );
    original.pending.clear();
    result.trees.insert(site, original);
    assert!(result.validate().is_err(), "unjustified empty tree");
}

#[test]
fn an_out_of_image_direct_target_fails_before_the_frontier() {
    let machine = assemble(".option rvc\nc.beqz a0, 12\nli a0, 2\nc.jr ra");
    let pins = BTreeMap::from([("packet_length".into(), 1)]);
    let limits = Limits {
        packet_capacity: 1,
        max_steps: 0,
        ..Limits::default()
    };
    let binding = returns::leaf(&rv(), &limits, &machine, &[4]);
    assert!(
        matches!(inference::infer(&machine, None, &binding, &limits, &pins),
        Err(e) if e.contains("taken target") && e.contains("not an instruction start"))
    );
    // The valid counterpart still owns its pending migration and must
    // reject another forest's tree even when both budgets are zero.
    let machine = assemble(".option rvc\nc.beqz a0, 4\nli a0, 2\nc.jr ra");
    let binding = returns::leaf(&rv(), &limits, &machine, &[4]);
    let mut f = inference::infer(&machine, None, &binding, &limits, &pins).unwrap();
    f.validate().unwrap();
    assert!(f.unclassified().is_empty());
    assert_eq!(f.pending.len(), 1);
    let site = *f
        .trees
        .keys()
        .find(|k| k.kind == "finish" && k.pc == rv().code_base + 4)
        .unwrap();
    let tree = &f.trees[&site];
    assert_eq!(*tree, f.forest.query_site(site));
    assert_eq!(tree.pending, f.pending);
    assert!(tree.leaves.is_empty());
    assert_eq!(f.references().count(), 0);
    let mut other = inference::infer(&machine, None, &binding, &limits, &pins).unwrap();
    f.trees.insert(site, other.trees.remove(&site).unwrap());
    assert!(
        f.validate().is_err(),
        "a pending migration belongs to its own forest"
    );
}
