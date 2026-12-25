//! Both instruction sets are held to the same prefix and coverage obligations.
#[path = "common/assembly.rs"]
mod assembly;
#[path = "native_frontier/extraction.rs"]
mod extraction;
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
fn discarded_packet_load_and_both_identical_stores_survive_extraction() {
    use sailspan::whole_model::tree_verification::effects;
    let limits = Limits {
        packet_capacity: 1,
        ..Limits::default()
    };
    let pins = BTreeMap::from([("packet_length".into(), 1)]);
    let contract = InputContract::fixed_length(1);
    // The load is dead, and the second store cannot change the final byte.
    // These static PCs come from the two hand-written instruction sequences.
    let elf = xdp("r2 = *(u32 *)(r1 + 0)
        r5 = *(u8 *)(r2 + 0)
        r4 = 7
        *(u8 *)(r2 + 0) = r4
        *(u8 *)(r2 + 0) = r4
        r0 = 2
        exit");
    let machine = assemble(
        "lw a1, 0(a0)
        lbu t0, 0(a1)
        li t1, 7
        sb t1, 0(a1)
        sb t1, 0(a1)
        li a0, 2
        ret",
    );
    let mut left = analyze_xdp(&elf, &limits, Some(&pins)).unwrap();
    let binding = returns::leaf(&rv(), &limits, &machine, &[24]);
    let mut right = inference::infer(&machine, None, &binding, &limits, &pins).unwrap();
    for (index, start, stride, packet) in [
        (&mut left, 0, 8, 0x10000),
        (&mut right, binding.code_base, 4, binding.packet_base),
    ] {
        extraction::check_repeated_stores(index, start, stride, packet);
        index.validate().unwrap();
        let mut previous = None;
        let mut word = Vec::new();
        for r in index.references() {
            assert_eq!(index.previous(r).unwrap(), previous);
            let e = index.occurrence(r).unwrap();
            word.push((e.pc, e.event.kind));
            previous = Some(r);
        }
        assert_eq!(
            word,
            [
                (start, "context_read"),
                (start + stride, "packet_read"),
                (start + 3 * stride, "packet_write"),
                (start + 4 * stride, "packet_write"),
                (start + 6 * stride, "finish"),
            ]
        );
    }
    let reduced = xdp("r2 = *(u32 *)(r1 + 0)\nr4 = 7\n*(u8 *)(r2 + 0) = r4\nr0 = 2\nexit");
    let plain = analyze_xdp(&reduced, &limits, Some(&pins)).unwrap();
    let audit = verify(&left, &plain, &contract);
    assert!(
        audit
            .left
            .trees
            .iter()
            .any(|t| t.site.kind == "packet_read" && t.verdict == Different)
    );
    let result = effects::analyze(&right, &plain, &contract);
    assert_eq!(result.verdict, effects::Verdict::Equivalent, "{result:?}");
    assert_eq!(result.erased[0].packet_reads, 1);
    assert_eq!(result.erased[0].folded_packet_writes, 2);
    assert_eq!(result.erased[1].folded_packet_writes, 1);

    // Removing only the read's tree must invalidate even a projection
    // that is allowed to erase that read after validation.
    right.trees.retain(|site, _| site.kind != "packet_read");
    let saved = serde_json::to_value(&result).unwrap();
    assert!(effects::replay(&right, &plain, &contract, &saved).is_err());
    assert_eq!(
        effects::analyze(&right, &plain, &contract).verdict,
        effects::Verdict::Review
    );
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
                .find(|r| r.site.kind == "finish" && r.site.pc == pc);
            if blocked {
                assert!(row.is_none() && side.trees.is_empty());
            } else {
                let row = row.expect("the completed return must appear");
                assert_eq!((row.cases, row.leaves), (1, 1));
            }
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
    assert_eq!(returns.len(), usize::from(!limited));
    if !limited {
        assert!(inference.leaves(returns[0].1).next().is_some());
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
            use sailspan::whole_model::tree_verification::paired::joint;
            let joint = joint::analyze(&left, &right, &subset);
            assert_eq!(
                joint.decision,
                joint::Decision::Conditional,
                "{:?}",
                joint.reason
            );
            assert!(joint.relation.as_ref().unwrap().directories.iter().all(
                |side| side.counts.total == 4 && side.rates.as_ref().unwrap().agreement == 1.0
            ));
            joint::replay(
                &left,
                &right,
                &subset,
                &serde_json::to_value(&joint).unwrap(),
            )
            .unwrap();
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
            let unresolved = joint::analyze(&left, &right, &subset);
            assert_eq!(unresolved.decision, joint::Decision::Review);
            assert!(
                unresolved.relation.is_none()
                    && unresolved.refinement.is_none()
                    && unresolved.shared.is_none()
            );
            for stops in unresolved.blocked.as_ref().unwrap() {
                assert!(!stops.is_empty());
                for stop in stops {
                    assert!(matches!(
                        stop.point,
                        whole_model::tree_verification::StopPoint::Pending { .. }
                    ));
                    assert_eq!(stop.input["packet_0"], 0);
                    let last = stop.history.as_ref().unwrap().last().unwrap();
                    assert_eq!(last.site.kind, "packet_read");
                    assert_eq!(last.fields["value"], 0);
                }
            }
            let mut saved = serde_json::to_value(&unresolved).unwrap();
            joint::replay(&left, &right, &subset, &saved).unwrap();
            saved["blocked"][1][0]["history"] = serde_json::json!([]);
            assert!(joint::replay(&left, &right, &subset, &saved).is_err());
            for side in [&stopped.left, &stopped.right] {
                assert!(!side.counts.complete);
                assert!(side.percentages.is_none());
                assert!(side.trees.iter().all(|row| row.leaves > 0 && row.cases > 0));
                assert_eq!(
                    side.trees
                        .iter()
                        .filter(|row| row.site.kind == "finish")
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
fn local_suffix_check_protects_symbolic_bytes_without_unblocking_the_report() {
    use std::collections::BTreeSet;
    use whole_model::tree_verification::paired::joint::{
        self,
        suffix::{Resource, Summary, Verdict, Write, check},
    };
    // The second read covers [2, 3] or [3, 4]. Its offset depends on the
    // first packet byte. A single stop sample cannot decide interference.
    let program = xdp("r2 = *(u32 *)(r1 + 0)
        r3 = *(u8 *)(r2 + 0)
        r3 &= 1
        r2 += r3
        r4 = *(u16 *)(r2 + 2)
        *(u8 *)(r2 + 5) = r4
        r0 = 1
        exit");
    let limits = Limits {
        packet_capacity: 8,
        max_steps: 5,
        ..Limits::default()
    };
    let index = analyze_xdp(
        &program,
        &limits,
        Some(&BTreeMap::from([("packet_length".into(), 8)])),
    )
    .unwrap();
    let contract = InputContract::fixed_length(8);
    let blocked = joint::analyze(&index, &index, &contract);
    assert_eq!(
        blocked.decision,
        joint::Decision::Review,
        "{:?}",
        blocked.reason
    );
    let cut = &blocked.blocked.as_ref().unwrap()[0][0];
    let whole_model::tree_verification::StopPoint::Pending { reference, .. } = cut.point else {
        panic!("expected pending prefix");
    };
    let history = cut.history.as_ref().unwrap();
    let target = history.last().unwrap().site;
    assert_eq!((target.pc, target.kind), (32, "packet_read"));
    let protected = BTreeSet::from([target]);
    let summary = Summary {
        may_visit: BTreeSet::from([
            inference::ObservationKey {
                pc: 40,
                ordinal: 0,
                kind: "packet_write",
            },
            inference::ObservationKey {
                pc: 56,
                ordinal: 0,
                kind: "finish",
            },
        ]),
        may_write: vec![Write {
            resource: Resource::Packet,
            bytes: 5..=6,
        }],
        preserves_order: true,
    };
    let verdict = |contract: &InputContract, s| {
        check(
            &index,
            contract,
            &protected,
            &BTreeMap::from([(reference, s)]),
        )
    };
    assert_eq!(verdict(&contract, summary.clone()), Verdict::Invariant);
    let mut unrelated = summary.clone();
    unrelated.may_write.push(Write {
        resource: Resource::Map { map_id: 1, key: 0 },
        bytes: 0..=u64::MAX,
    });
    assert_eq!(verdict(&contract, unrelated), Verdict::Invariant);
    let mut touches_anchor = summary.clone();
    touches_anchor.may_write.push(Write {
        resource: Resource::Packet,
        bytes: 0..=0,
    });
    assert_eq!(
        verdict(&contract, touches_anchor.clone()),
        Verdict::Invariant
    );
    let anchors = BTreeSet::from([target, history[1].site]);
    assert!(matches!(
        check(
            &index,
            &contract,
            &anchors,
            &BTreeMap::from([(reference, touches_anchor)])
        ),
        Verdict::Review(_)
    ));
    let mut again = summary.clone();
    again.may_visit.insert(target);
    assert!(matches!(verdict(&contract, again), Verdict::Review(_)));
    let mut order = summary.clone();
    order.preserves_order = false;
    assert!(matches!(verdict(&contract, order), Verdict::Review(_)));
    let mut overlap = summary.clone();
    overlap.may_write[0].bytes = 4..=6;
    assert!(matches!(
        verdict(&contract, overlap.clone()),
        Verdict::Review(_)
    ));
    let mut pinned = contract.clone();
    pinned.fixed_inputs.insert("packet_0".into(), 0);
    assert_eq!(verdict(&pinned, overlap), Verdict::Invariant);
    let mut unknown = summary.clone();
    unknown.may_write.clear();
    assert!(matches!(verdict(&contract, unknown), Verdict::Review(_)));
    assert!(matches!(
        check(&index, &contract, &protected, &BTreeMap::new()),
        Verdict::Review(_)
    ));
    let report = joint::analyze(&index, &index, &contract);
    assert_eq!(report.decision, joint::Decision::Review);
    assert!(report.local.is_none() && report.relation.is_none() && report.shared.is_none());
    joint::replay(
        &index,
        &index,
        &contract,
        &serde_json::to_value(report).unwrap(),
    )
    .unwrap();
}

#[test]
fn a_model_fault_is_not_an_unknown_suffix() {
    use whole_model::tree_verification::paired::joint::suffix::{Verdict, check};
    let program = xdp("r2 = *(u32 *)(r1 + 0)
        r3 = *(u8 *)(r2 + 0)
        r0 = *(u8 *)(r2 + 1)
        exit");
    let limits = Limits {
        packet_capacity: 1,
        ..Limits::default()
    };
    let pins = BTreeMap::from([("packet_length".into(), 1)]);
    let index = analyze_xdp(&program, &limits, Some(&pins)).unwrap();
    let roles = index
        .trees()
        .filter_map(|(k, _)| (k.pc == 8).then_some(k))
        .collect();
    assert_eq!(
        check(
            &index,
            &InputContract::fixed_length(1),
            &roles,
            &BTreeMap::new()
        ),
        Verdict::Review("reachable model fault".into())
    );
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
    let exit = |pc| inference::ObservationKey {
        pc,
        ordinal: 0,
        kind: "finish",
    };
    let site = exit(32);
    assert!(result.trees.is_empty());
    assert!(result.forest.input_trees().is_empty());
    assert!(result.forest.query_site(site).is_none());
    assert!(result.forest.query("finish").is_none());
    assert_eq!(result.forest.pending_for(site), result.pending);
    assert!(result.forest.pending_for(exit(16)).is_empty());
    assert!(result.graph.demands.queries.contains_key(&exit(16)));
    assert_eq!(result.references().count(), 0);
    let pending = result.pending.pop().unwrap();
    assert!(result.validate().is_err(), "lost frontier");
    result.pending.push(pending);
    let mut complete = analyze_xdp(&program, &Limits::default(), None).unwrap();
    complete.validate().unwrap();
    let mut tree = complete.trees.remove(&site).unwrap();
    assert!(
        complete.validate().is_err(),
        "missing a whole confirmed tree"
    );
    result.trees.insert(site, tree.clone());
    assert!(result.validate().is_err(), "foreign occurrence");
    tree.leaves.clear();
    tree.pending.push(pending);
    complete.trees.insert(site, tree);
    assert!(
        complete.validate().is_err(),
        "a frontier cannot witness a leaf"
    );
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
    // The valid counterpart has a frontier but no confirmed occurrence.
    let machine = assemble(".option rvc\nc.beqz a0, 4\nli a0, 2\nc.jr ra");
    let binding = returns::leaf(&rv(), &limits, &machine, &[4]);
    let mut f = inference::infer(&machine, None, &binding, &limits, &pins).unwrap();
    f.validate().unwrap();
    assert!(f.forest.unclassified().is_empty());
    assert_eq!(f.pending.len(), 1);
    let site = inference::ObservationKey {
        pc: rv().code_base + 4,
        ordinal: 0,
        kind: "finish",
    };
    assert!(f.trees.is_empty() && f.forest.query_site(site).is_none());
    assert_eq!(f.forest.pending_for(site), f.pending);
    assert_eq!(f.references().count(), 0);
    let complete = Limits {
        max_steps: 5,
        ..limits
    };
    assert!(
        matches!(inference::infer(&machine,None,&binding,&complete,&pins),
        Err(e) if e.contains("proof subject changed"))
    );
    let confirmed = returns::leaf(&rv(), &complete, &machine, &[4]);
    let mut full = inference::infer(&machine, None, &confirmed, &complete, &pins).unwrap();
    f.trees.insert(site, full.trees.remove(&site).unwrap());
    assert!(
        f.validate().is_err(),
        "unrelated confirmed tree on pending-only execution"
    );
}
