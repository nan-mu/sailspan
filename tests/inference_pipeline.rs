//! This binary runs a single test because Isla's task IDs are process-wide.
mod common;

use std::collections::BTreeSet;

use common::{WORDS, elf, pc};
use isla_lib::{
    bitvector::b129::B129,
    executor::TaskId,
    primop_util::smt_value,
    smt::{self, SmtResult, Solver, smtlib::bits64},
    source_loc::SourceLoc,
};
use object::{Architecture, BinaryFormat, Endianness, SectionKind, write::Object};
use sailspan::whole_model::{
    Limits,
    inference::{
        Arm, Expression as E, Inference, NativeRelation, ObservationKey, analyze_xdp,
        with_xdp_sources,
    },
};

fn key(slot: usize, ordinal: usize, kind: &'static str) -> ObservationKey {
    ObservationKey {
        pc: pc(slot),
        ordinal,
        kind,
    }
}

// Every call into the Sail executor allocates a fresh Isla task. Solver
// queries on completed checkpoints do not.
fn without_execution<T>(run: impl FnOnce() -> T) -> T {
    let before = TaskId::fresh().as_usize();
    let result = run();
    assert_eq!(TaskId::fresh().as_usize(), before + 1);
    result
}

// In this fixture the conditional at slot 9 tests packet[1] & 1.
// Reuse this contract at every interface, regardless of allocation strategy.
fn check_parity_branch(relation: &NativeRelation) {
    let targets = relation
        .cases
        .values()
        .flat_map(|case| &case.exits)
        .filter(|exit| exit.disposition == Some(0))
        .map(|exit| {
            assert!(!exit.reads.is_empty());
            (exit.taken.unwrap(), exit.target.unwrap())
        })
        .collect::<BTreeSet<_>>();
    assert_eq!(targets, BTreeSet::from([(false, pc(10)), (true, pc(13))]));
}

#[test]
fn compiled_relations_feed_forward_inference_and_all_input_trees() {
    let limits = Limits {
        packet_capacity: 32,
        ..Limits::default()
    };
    let forward = with_xdp_sources(&elf(), &limits, None, |mut sources| {
        sources.compile_all();
        let nodes = sources.nodes();
        assert_eq!(nodes.entry, pc(0));
        assert!(!nodes.sources.contains_key(&pc(9)));
        assert_eq!(nodes.migrations[&pc(9)].edges.len(), 2);
        check_parity_branch(
            sources.program().migrations[&pc(9)]
                .relation
                .as_deref()
                .unwrap(),
        );

        let plan = without_execution(|| sources.build_graph());
        assert!(plan.graph().tasks[&pc(18)].ancestors.contains(&pc(20)));
        check_parity_branch(
            plan.program().migrations[&pc(9)]
                .relation
                .as_deref()
                .unwrap(),
        );
        plan.infer()
    })
    .unwrap();

    // No model or input bytes survive in the query interface.
    let forest = forward.forest();
    check_parity_branch(
        forest.program.migrations[&pc(9)]
            .relation
            .as_deref()
            .unwrap(),
    );
    let shared = forest
        .query_where(|_, o| o.observation_key() == key(0, 0, "context_read"))
        .expect("confirmed observation")
        .leaves;
    let result = without_execution(|| forward.finish());
    assert_eq!(shared, result.trees[&key(0, 0, "context_read")].leaves);
    without_execution(|| check_trees(&result));
    check_stops();
}

fn check_trees(result: &Inference) {
    let forest = &result.forest;
    assert!(result.pending.is_empty() && result.faults.is_empty());
    let expected = [
        (0, 0, "context_read", 1),
        (1, 0, "context_read", 1),
        (4, 0, "packet_read", 1),
        (5, 0, "packet_read", 1),
        (8, 0, "packet_write", 1),
        (15, 0, "packet_write", 1),
        (18, 0, "packet_write", 6),
        (22, 0, "packet_read", 8),
        (26, 0, "helper_call", 8),
        (26, 1, "packet_read", 8),
        (26, 2, "map_lookup", 8),
        (28, 0, "map_read", 8),
        (30, 0, "map_write", 8),
        (36, 0, "finish", 17),
    ];
    assert_eq!(result.trees.len(), expected.len());
    let root = result.trees[&key(0, 0, "context_read")].leaves[0].cases[0];
    assert!(!forest.instances[root.instance].successors.is_empty());
    let mut seen = BTreeSet::new();
    for (slot, ordinal, kind, count) in expected {
        let site = key(slot, ordinal, kind);
        let tree = &result.trees[&site];
        assert_eq!(tree.leaves.len(), count, "{site:?}");
        assert!(tree.instances.contains(&root.instance));
        assert_eq!(
            *tree,
            forest
                .query_where(|_, event| event.observation_key() == site)
                .expect("confirmed observation")
        );
        for group in &tree.leaves {
            let leaf = group.cases[0];
            assert_eq!(group.history, forest.instances[leaf.instance].arrival);
            let cases = tree.matching_cases(leaf).unwrap();
            assert_eq!(cases.len(), if kind == "map_lookup" { 2 } else { 1 });
            for &reference in cases {
                assert!(seen.insert(reference));
                let case = forest.observation_case(reference).unwrap();
                assert_eq!(case.occurrence.observation_key(), site);
                assert_eq!(case.history.first(), Some(&root));
                assert_eq!(case.history.last(), Some(&reference));
                assert!(tree.instances.contains(&reference.instance));
                if kind == "helper_call" {
                    assert_eq!(case.helper_keys.len(), 1);
                    let step = case
                        .migrations
                        .iter()
                        .find(|s| s.edge.source == pc(9))
                        .unwrap();
                    check_parity_branch(step.relation.as_deref().unwrap());
                    assert_eq!(
                        step.edge.target,
                        Some(match step.edge.arm {
                            Arm::Taken => pc(13),
                            Arm::Fallthrough => pc(10),
                            arm => panic!("unexpected parity arm {arm:?}"),
                        })
                    );
                    let g = &case.occurrence.relation.global;
                    let byte = smt_value(&g.original["packet_1"], SourceLoc::unknown()).unwrap();
                    let bit = E::Bvand(byte.into(), bits64(1, 8).into());
                    let wrong = u64::from(step.edge.arm == Arm::Taken);
                    // A verifier can import the whole prefix into a fresh
                    // solver with no access to a machine or evaluator.
                    let ctx = smt::Context::new(smt::Config::new());
                    let mut solver = Solver::<B129>::new(&ctx);
                    for definition in g.definitions() {
                        solver.add(definition.clone());
                    }
                    let loc = SourceLoc::unknown();
                    assert_eq!(solver.check_sat(loc), SmtResult::Sat);
                    let other_arm = E::Eq(bit.into(), bits64(wrong, 8).into());
                    assert_eq!(solver.check_sat_with(&other_arm, loc), SmtResult::Unsat);
                }
            }
        }
    }
    // A loop write is both a cutoff and part of a later write's history.
    let writes = &result.trees[&key(18, 0, "packet_write")];
    assert!(writes.references().any(|leaf| {
        let history = forest.history(leaf).unwrap();
        history[..history.len() - 1]
            .iter()
            .any(|r| writes.matching_cases(*r).is_some())
    }));

    // Both lookup results share the exact request and key-read prefix.
    for leaf in &result.trees[&key(26, 2, "map_lookup")].leaves {
        let cases = &leaf.cases;
        let [a, b] = cases[..] else { unreachable!() };
        let a = forest.observation_case(a).unwrap();
        let b = forest.observation_case(b).unwrap();
        assert_ne!(
            a.occurrence.event.fields["hit"],
            b.occurrence.event.fields["hit"]
        );
        let prefix = &a.history[..a.history.len() - 1];
        assert_eq!(prefix, &b.history[..b.history.len() - 1]);
        let request = prefix[prefix.len() - 2];
        assert!(
            result.trees[&key(26, 0, "helper_call")]
                .matching_cases(request)
                .is_some()
        );
        assert_eq!(forest.history(request).unwrap(), prefix[..prefix.len() - 1]);
    }

    let actual = forest
        .instances
        .iter()
        .flat_map(|node| &node.observations)
        .map(|event| event.reference)
        .collect::<BTreeSet<_>>();
    assert_eq!(seen, actual);
    assert_eq!(result.trees, forest.input_trees());
}

fn check_stops() {
    // Reuse the public fixture's data pointer load, packet read and return.
    let mut object = Object::new(BinaryFormat::Elf, Architecture::Bpf, Endianness::Little);
    let text = object.add_section(vec![], b"xdp".to_vec(), SectionKind::Text);
    let code = [WORDS[0], WORDS[4], WORDS[35], WORDS[36]].map(u64::to_le_bytes);
    object.append_section_data(text, code.as_flattened(), 8);
    let bytes = object.write().unwrap();
    for max_steps in [0, 2] {
        let limits = Limits {
            packet_capacity: 1,
            max_steps,
            ..Limits::default()
        };
        let result = analyze_xdp(&bytes, &limits, None).unwrap();
        assert_eq!(result.pending.len(), 1);
        let pending = &result.forest.pending[result.pending[0]];
        assert!(pending.detail.contains("step budget"));
        let finish = key(3, 0, "finish");
        assert!(result.forest.query_site(finish).is_none());
        assert!(result.graph.demands.queries.contains_key(&finish));
        assert_eq!(result.forest.pending_for(finish), result.pending);
        let confirmed = result.trees.len();
        if max_steps == 0 {
            assert!(result.faults.is_empty());
            assert_eq!(confirmed, 0);
            for site in [key(0, 0, "context_read"), key(1, 0, "packet_read")] {
                assert_eq!(result.forest.pending_for(site), result.pending);
            }
            continue;
        }
        assert_eq!(confirmed, 2);
        assert!(
            result
                .trees
                .values()
                .all(|tree| tree.pending == result.pending)
        );
        assert_eq!(result.trees[&key(0, 0, "context_read")].leaves.len(), 1);
        let read = result.trees[&key(1, 0, "packet_read")].leaves[0].cases[0];
        assert_eq!(Some(read.instance), pending.instance);
        let [id] = result.faults[..] else {
            panic!("expected one bounds fault")
        };
        let fault = &result.forest.instances[id];
        assert_eq!(fault.fault.as_ref().unwrap().kind, "runtime_packet_bounds");
        assert_eq!(fault.observations.len(), 1);
        assert_ne!(id, read.instance);

        use sailspan::whole_model::tree_verification::{InputContract, StopPoint, paired::joint};
        let contract = InputContract::from_limits(&limits);
        let report = joint::analyze(&result, &result, &contract);
        assert_eq!(report.decision, joint::Decision::Review);
        assert!(report.relation.is_none() && report.refinement.is_none());
        for side in report.blocked.as_ref().unwrap() {
            let [pending, fault] = side.as_slice() else {
                panic!("expected both outcomes")
            };
            assert!(matches!(
                pending.point,
                StopPoint::Pending { reference: 0, .. }
            ));
            assert_eq!(pending.input["packet_length"], 1);
            let history = pending.history.as_ref().unwrap();
            assert_eq!(history.len(), 2);
            assert_eq!(history[1].site.kind, "packet_read");
            assert_eq!(history[1].fields["value"], pending.input["packet_0"]);
            assert!(matches!(fault.point,StopPoint::Fault{instance,..} if instance==id));
            assert_eq!(fault.input["packet_length"], 0);
            assert_eq!(fault.history.as_ref().unwrap().len(), 1);
        }
        let mut saved = serde_json::to_value(report).unwrap();
        joint::replay(&result, &result, &contract, &saved).unwrap();
        saved["blocked"][0][1]["input"]["packet_length"] = serde_json::json!(1);
        assert!(joint::replay(&result, &result, &contract, &saved).is_err());
    }
}
