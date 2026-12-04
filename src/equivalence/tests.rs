use super::*;

fn contract(predicate: &str) -> Contract {
    Contract {
        inputs: vec![Input {
            name: "packet_length".into(),
            width: 8,
        }],
        predicate: predicate.into(),
    }
}

fn path(condition: &str, fields: &str, visible_write: bool) -> Path {
    let mut observations = Vec::new();
    if visible_write {
        observations.push(Observation {
            kind: "packet_write".into(),
            pc: 9,
            fields: BTreeMap::from([("value".into(), "#x42".into())]),
        });
    }
    observations.push(Observation {
        kind: "finish".into(),
        pc: 11,
        fields: BTreeMap::from([("action".into(), fields.into())]),
    });
    Path {
        regions: Vec::new(),
        packet_exit: None,
        relation: Relation {
            smtlib: "(declare-const v1 (_ BitVec 8))\n(declare-const v2 (_ BitVec 8))\n(define-fun v3 () (_ BitVec 8) (bvadd v1 #x01))\n".into(),
            predicate: condition.into(),
            inputs: BTreeMap::from([("packet_length".into(), "v1".into())]),
            registers: BTreeMap::new(),
            memory: None,
            accesses: Vec::new(),
        },
        observations,
        helper_calls: Vec::new(),
    }
}

fn execution(paths: Vec<Path>) -> Execution {
    Execution {
        composition: Default::default(),
        paths,
        obligations: Vec::new(),
    }
}

#[test]
fn branch_partitions_can_cover_the_same_shared_input() {
    let left = execution(vec![path("true", "v3", false)]);
    let right = execution(vec![
        path("(= v1 #xff)", "#x00", false),
        path(
            "(and (distinct v1 #xff) (= v2 v1))",
            "(bvadd v2 #x01)",
            false,
        ),
    ]);
    let report = verify(&contract("true"), &left, &right);
    assert!(
        matches!(report.verdict, Verdict::Equivalent),
        "{:?}",
        report.obligations
    );
}

#[test]
fn constructor_domains_that_determine_observations_stay_in_the_proof() {
    let left = execution(vec![path("true", "#x0000002a", false)]);
    let mut right = path("(or (= tag #x0000002a) false)", "alias", false);
    right
        .relation
        .smtlib
        .push_str("(declare-const tag (_ BitVec 32))\n(define-fun alias () (_ BitVec 32) tag)\n");
    let report = verify(&contract("true"), &left, &execution(vec![right]));
    assert!(
        matches!(report.verdict, Verdict::Equivalent),
        "{:?}",
        report.obligations
    );
}

#[test]
fn same_final_action_can_hide_a_write_on_one_input() {
    let left = execution(vec![path("true", "#x02", false)]);
    let right = execution(vec![
        path("(= v1 #xff)", "#x02", true),
        path("(distinct v1 #xff)", "#x02", false),
    ]);
    let report = verify_with_replay(&contract("true"), &left, &right, |input| {
        assert_eq!(input["packet_length"], "#xff");
        Ok((left.clone(), right.clone()))
    });
    assert!(
        matches!(report.verdict, Verdict::Different),
        "{:?}",
        report.obligations
    );
    let witness = report.counterexample.unwrap();
    assert_eq!(witness.first_difference, 0);
    assert_eq!(witness.left[0].pc, 11);
    assert_eq!(witness.right[0].pc, 9);
    assert_eq!(witness.right[0].fields["value"], "#x42");
}

#[test]
fn rejects_empty_contract_missing_paths_and_nondeterminism() {
    let complete = execution(vec![path("true", "#x02", false)]);
    let partial = execution(vec![path("(= v1 #x00)", "#x02", false)]);
    let nondeterministic = execution(vec![path("true", "v2", false)]);
    assert!(matches!(
        verify(&contract("false"), &complete, &complete).verdict,
        Verdict::InvalidContract
    ));
    assert!(matches!(
        verify(&contract("true"), &complete, &partial).verdict,
        Verdict::Undecided
    ));
    assert!(matches!(
        verify(&contract("true"), &complete, &nondeterministic).verdict,
        Verdict::Undecided
    ));
}

#[test]
fn only_reachable_obligations_prevent_equivalence() {
    let complete = execution(vec![path("true", "#x02", false)]);
    let mut blocked = complete.clone();
    blocked.obligations.push(Obligation {
        pc: Some(13),
        detail: "unsupported instruction".into(),
        relation: Some(path("(= v1 #x00)", "#x02", false).relation),
    });
    let report = verify(&contract("true"), &complete, &blocked);
    assert!(matches!(report.verdict, Verdict::Undecided));
    assert_eq!(report.obligations[0].pc, Some(13));
    assert!(matches!(
        verify(
            &contract("(distinct packet_length #x00)"),
            &complete,
            &blocked
        )
        .verdict,
        Verdict::Equivalent,
    ));
}

#[test]
fn fresh_replay_must_confirm_the_difference() {
    let left = execution(vec![path("true", "#x02", false)]);
    let right = execution(vec![path("true", "#x01", false)]);
    let report = verify_with_replay(&contract("true"), &left, &right, |_| {
        Ok((left.clone(), left.clone()))
    });
    assert!(matches!(report.verdict, Verdict::Undecided));
    assert!(report.counterexample.is_none());
}

#[test]
fn evidence_omits_unused_inputs_and_factors_branch_pairs() {
    let mut contract = contract("true");
    let mut left = execution(vec![path("true", "v3", false)]);
    let mut right = execution(
        (0..8)
            .map(|i| path(&format!("(= ((_ extract 2 0) v1) #b{i:03b})"), "v3", false))
            .collect(),
    );
    for i in 0..512 {
        let name = format!("unused_packet_{i}");
        let symbol = format!("v{}", i + 10);
        contract.inputs.push(Input {
            name: name.clone(),
            width: 8,
        });
        for path in left.paths.iter_mut().chain(&mut right.paths) {
            path.relation
                .smtlib
                .push_str(&format!("(declare-const {symbol} (_ BitVec 8))\n"));
            path.relation.inputs.insert(name.clone(), symbol.clone());
        }
    }
    let report = verify(&contract, &left, &right);
    assert!(
        matches!(report.verdict, Verdict::Equivalent),
        "{:?}",
        report.obligations
    );
    assert_eq!(report.queries.len(), 6);
    let bytes = report.queries.iter().map(|q| q.smtlib.len()).sum::<usize>();
    assert!(bytes < 30_000, "query evidence used {bytes} bytes");
    assert!(
        report
            .queries
            .iter()
            .all(|q| !q.smtlib.contains("unused_packet_"))
    );
}

#[test]
fn a_witness_can_exclude_an_unfinished_path_on_other_inputs() {
    let left = execution(vec![path("true", "#x02", false)]);
    let mut right = execution(vec![path("(= v1 #x00)", "#x01", false)]);
    right.obligations.push(Obligation {
        pc: Some(34),
        detail: "unmodeled helper".into(),
        relation: Some(path("(distinct v1 #x00)", "#x00", false).relation),
    });
    let result = verify_with_replay(&contract("true"), &left, &right, |_| {
        Ok((left.clone(), right.clone()))
    });
    assert!(
        matches!(result.verdict, Verdict::Different),
        "{:?}",
        result.obligations
    );
    assert_eq!(
        result.counterexample.unwrap().input["packet_length"],
        "#x00"
    );
}
