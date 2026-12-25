use super::*;
use sailspan::whole_model::tree_verification::paired::{
    Verdict, analyze_fixed,
    discovery::{Status, discover, replay},
};
use std::collections::BTreeSet;

fn exits(values: &[u64]) -> Example {
    let mut p = Example::new();
    for (i, &v) in values.iter().enumerate() {
        p.push(site(i as u64, "finish"), None, p.entry.clone(), action(v));
    }
    p
}

fn repeated(kind: &'static str) -> Example {
    let mut p = Example::new();
    p.exclusive = true;
    for pc in 1..=2 {
        p.append(site(pc, kind), memory(0, 1, bits(7, 8)));
    }
    p.finish();
    p
}

// Independent exhaustive oracle: run the original fixed-joint API on
// every subset, including those that fail directory coverage.
fn exhaustive(l: &Example, r: &Example, expected: usize) {
    let c = InputContract::fixed_length(8);
    let result = discover(l, r, &c);
    assert_ne!(result.status, Status::Review, "{result:?}");
    let f = result.family.as_ref().unwrap();
    let mut supported = BTreeSet::new();
    let mut count = 0;
    assert!(f.candidates.len() <= 9);
    for mask in 0..1usize << f.candidates.len() {
        let ids: BTreeSet<_> = (0..f.candidates.len())
            .filter(|i| mask & (1 << i) != 0)
            .collect();
        let m: Vec<_> = ids.iter().map(|&i| f.candidates[i].clone()).collect();
        let yes = analyze_fixed(l, r, &c, &m).verdict == Verdict::Conditional;
        assert_eq!(f.accepts(&ids), yes, "subset {mask} of {f:?}");
        if yes {
            supported.extend(ids);
            count += 1;
        }
    }
    assert_eq!(count, expected);
    assert_eq!(f.supported, supported.into_iter().collect::<Vec<_>>());
    assert_eq!(f.example.is_some(), count > 0);
    replay(l, r, &c, &serde_json::to_value(&result).unwrap()).unwrap();
}

#[test]
fn all_members_and_edge_support_agree_with_exhaustive_checks() {
    let p = exits(&[2, 2]);
    exhaustive(&p, &p, 2);
    let reads = repeated("packet_read");
    exhaustive(&reads, &reads, 4);
    let writes = repeated("packet_write");
    exhaustive(&writes, &writes, 1);
    exhaustive(&p, &exits(&[2, 3]), 0);
}

#[test]
fn support_is_not_a_joint_solution() {
    let p = exits(&[1, 1]);
    let c = InputContract::fixed_length(8);
    let report = discover(&p, &p, &c);
    let family = report.family.unwrap();
    assert_eq!(family.supported.len(), 4);
    assert!(!family.accepts(&BTreeSet::from([0, 1, 2, 3])));
    assert_eq!(family.example.unwrap().len(), 2);
}

#[test]
fn two_incompatible_input_regions_need_two_samples() {
    let left = exits(&[0, 1]);
    let mut right = Example::new();
    for i in 0..2 {
        let sym = Sym::from_u32(2100 + i);
        let term = E::Ite(
            right.entry.bit(0).into(),
            bits64(1 - i as u64, 64).into(),
            bits64(i as u64, 64).into(),
        );
        right.entry.defs.push(Def::DefineConst(sym, term));
    }
    for i in 0..2 {
        right.push(
            site(i, "finish"),
            None,
            right.entry.clone(),
            Fields::from([(
                "action".into(),
                Value::Symbolic(Sym::from_u32(2100 + i as u32)),
            )]),
        );
    }
    let c = InputContract::fixed_length(8);
    for bit in [0, 1] {
        let mut pin = c.clone();
        pin.fixed_inputs.insert("packet_0".into(), bit);
        assert_eq!(discover(&left, &right, &pin).status, Status::Conditional);
    }
    let result = discover(&left, &right, &c);
    assert_eq!(result.status, Status::NoOrderedCover, "{result:?}");
    let mut v = serde_json::to_value(result).unwrap();
    assert_eq!(v["family"]["rounds"].as_array().unwrap().len(), 2);
    replay(&left, &right, &c, &v).unwrap();
    v["family"]["rounds"].as_array_mut().unwrap().pop();
    assert!(replay(&left, &right, &c, &v).is_err());
}

#[test]
fn incomplete_inputs_are_not_negative_certificates() {
    let a = exits(&[1]);
    let mut b = exits(&[1]);
    let mut c = InputContract::fixed_length(8);
    b.pending = Some(b.entry.clone());
    let review = discover(&a, &b, &c);
    assert_eq!(review.status, Status::Review);
    assert!(review.family.is_none());
    assert!(replay(&a, &b, &c, &serde_json::to_value(review).unwrap()).is_err());
    c.fixed_inputs.insert("packet_length".into(), 0);
    assert_eq!(discover(&a, &a, &c).status, Status::Review);
}

#[test]
fn projection_replay_rejects_tampering() {
    let a = exits(&[1, 1]);
    let c = InputContract::fixed_length(8);
    let original = serde_json::to_value(discover(&a, &a, &c)).unwrap();
    for path in [
        "/family/rounds/0/input/packet_0",
        "/family/rounds/0/obligations",
        "/family/example",
        "/family/supported",
        "/family/verification/pairs",
    ] {
        let mut forged = original.clone();
        *forged.pointer_mut(path).unwrap() = serde_json::json!([]);
        assert!(replay(&a, &a, &c, &forged).is_err(), "{path}");
    }
}
#[test]
fn missing_peer_preserves_partial_results_and_marks_unreachable_roles() {
    let l = repeated("packet_read");
    let mut r = Example::new();
    for pc in 1..=2 {
        r.append(site(pc, "packet_read"), memory(0, 1, bits(7, 8)));
    }
    r.append(site(3, "packet_write"), memory(0, 1, bits(7, 8)));
    r.finish();
    let result = discover(&l, &r, &InputContract::fixed_length(8));
    assert_eq!(result.status, Status::NoOrderedCover);
    let family = result.family.unwrap();
    assert_eq!(family.visit_candidates.len(), 5);
    assert!(family.supported.is_empty());
    assert!(family.cover.contains(&vec![]));

    let mut dead = exits(&[1]);
    dead.push(
        site(9, "finish"),
        None,
        dead.entry.arm(E::Bool(false), true),
        action(1),
    );
    let result = discover(&dead, &dead, &InputContract::fixed_length(8));
    assert_eq!(result.status, Status::Conditional, "{result:?}");
    let f = result.family.unwrap();
    assert_eq!(f.unreachable[0][0].pc, 9);
    assert_eq!(f.unreachable[1][0].pc, 9);
}

#[test]
fn private_values_and_correlated_choices_cannot_fabricate_a_solution() {
    let mut a = Example::new();
    a.entry
        .defs
        .push(Def::DeclareConst(local(), Ty::BitVec(64)));
    a.append(
        site(1, "finish"),
        Fields::from([("action".into(), Value::Symbolic(local()))]),
    );
    let c = InputContract::fixed_length(8);
    assert_eq!(discover(&a, &a, &c).status, Status::Review);
    let program = |flip| {
        let mut p = Example::new();
        for x in [0, 1] {
            let read = p.push(
                site(1, "packet_read"),
                None,
                p.entry.clone(),
                memory(0, 1, bits(x, 8)),
            );
            p.push(
                site(2, "finish"),
                Some(read),
                p.entry.clone(),
                action(x ^ flip),
            );
        }
        p
    };
    let result = discover(&program(0), &program(1), &c);
    assert_eq!(result.status, Status::NoOrderedCover);
    assert_eq!(result.family.unwrap().visit_candidates.len(), 2);
}
#[test]
fn one_symbolic_family_represents_more_than_a_trillion_relations() {
    let mut a = Example::new();
    a.exclusive = true;
    for pc in 0..8 {
        a.append(site(pc, "packet_read"), memory(0, 1, bits(7, 8)));
    }
    a.finish();
    let result = discover(&a, &a, &InputContract::fixed_length(8));
    let f = result.family.unwrap();
    assert_eq!(f.candidates.len(), 65);
    assert_eq!(f.supported.len(), 65);
    // The eight diagonal pairs and finish are forced. All other
    // read edges are independent options, giving 2^56 valid relations.
    let diag = f
        .candidates
        .iter()
        .enumerate()
        .filter_map(|(i, [a, b])| (a == b).then_some(i))
        .collect::<BTreeSet<_>>();
    assert_eq!(diag.len(), 9);
    assert!(f.accepts(&diag));
    assert!(f.accepts(&f.supported.iter().copied().collect()));
    assert_eq!(f.rounds.len(), 1);
    for obligation in &f.rounds[0].obligations {
        assert_eq!(obligation.alternatives.len(), 1);
        let term = &obligation.alternatives[0];
        assert!(term.forbidden.is_empty());
        assert_eq!(term.required, diag.iter().copied().collect::<Vec<_>>());
    }
}

#[test]
fn repeated_visits_and_same_value_writes_constrain_extra_edges() {
    let mut a = Example::new();
    a.exclusive = true;
    for (pc, kind) in [(1, "packet_read"), (3, "packet_write"), (2, "packet_read")] {
        a.append(site(pc, kind), memory(0, 1, bits(7, 8)));
    }
    a.finish();
    exhaustive(&a, &a, 1);
    let mut b = Example::new();
    b.exclusive = true;
    for pc in [1, 1, 2] {
        b.append(site(pc, "packet_read"), memory(0, 1, bits(7, 8)));
    }
    b.finish();
    exhaustive(&b, &b, 1);
}
