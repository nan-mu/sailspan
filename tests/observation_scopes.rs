mod common;

use isla_lib::{
    primop_util::smt_value,
    smt::{SmtResult, smtlib::bits64},
    source_loc::SourceLoc,
};
use sailspan::whole_model::{
    Limits,
    inference::{Expression as E, Forest, ObservationRef, analyze_xdp},
};
use std::{collections::BTreeMap, sync::Arc};

fn run(initial: u64) -> Forest {
    // Fix the path to the lookup, leaving both hit and miss feasible.
    let pins = BTreeMap::from([
        ("packet_length".into(), 16),
        ("packet_0".into(), 0),
        ("packet_1".into(), 0),
        ("map_value_0".into(), initial),
    ]);
    let limits = Limits {
        packet_capacity: 16,
        ..Limits::default()
    };
    let forest = analyze_xdp(&common::elf(), &limits, Some(&pins))
        .unwrap()
        .forest;
    assert!(forest.pending.is_empty());
    forest
}

fn write(forest: &Forest, expected: u64) -> ObservationRef {
    let tree = forest.query("map_write").expect("confirmed observation");
    let [leaf] = tree.references().collect::<Vec<_>>()[..] else {
        panic!("expected a single map write")
    };
    let write = forest.occurrence(leaf).unwrap();
    let value = smt_value(&write.event.fields["value"], SourceLoc::unknown()).unwrap();
    let equals = E::Eq(value.into(), bits64(expected, 32).into());
    let prefix = &write.relation.global;
    assert_eq!(prefix.check(&equals).unwrap(), SmtResult::Sat);
    assert_eq!(
        prefix.check(&E::Not(equals.into())).unwrap(),
        SmtResult::Unsat
    );
    leaf
}

fn rejects(forest: &Forest, foreign: ObservationRef) {
    assert!(forest.occurrence(foreign).is_none());
    assert!(forest.observation(foreign).is_none());
    assert!(forest.occurrence_cases(foreign).is_none());
    assert!(forest.history(foreign).is_none());
    assert!(forest.migration_history(foreign).is_none());
    assert!(forest.read_history(foreign).is_none());
    assert!(forest.helper_key_projections(foreign).is_none());
}

#[test]
fn equal_slots_in_different_forests_cannot_resolve_each_other() {
    let mut a = run(6);
    let b = run(7);
    let seven = write(&a, 7);
    let eight = write(&b, 8);
    // Exercise a collision even if traversal or slot allocation changes.
    let mut collision = seven;
    collision.instance = eight.instance;
    collision.event = eight.event;
    rejects(&b, collision);
    assert!(
        b.observation(seven).is_none(),
        "write 7 resolved to write 8"
    );
    assert_ne!(seven, eight);
    assert_ne!(
        serde_json::to_value(seven).unwrap(),
        serde_json::to_value(eight).unwrap()
    );
    rejects(&a, eight);
    rejects(&b, seven);

    // Every case and every element of its history carries the same origin.
    let tree = a
        .query_where(|_, o| o.event.kind == "map_lookup")
        .expect("confirmed observation");
    let copy = tree.clone();
    assert_eq!(copy.leaves.len(), 1);
    let leaf = copy.leaves[0].cases[0];
    let foreign = b.query("map_lookup").expect("confirmed observation");
    assert!(foreign.matching_cases(leaf).is_none());
    assert!(copy.matching_cases(foreign.leaves[0].cases[0]).is_none());
    let cases = copy.matching_cases(leaf).unwrap();
    assert_eq!(cases.len(), 2);
    for &case in cases {
        assert_eq!(a.occurrence_cases(case).unwrap().len(), 2);
        assert!(!a.migration_history(case).unwrap().is_empty());
        for r in a.history(case).unwrap() {
            assert!(a.occurrence(r).is_some());
            rejects(&b, r);
        }
    }

    let read = a.query("map_read").expect("confirmed observation").leaves[0].cases[0];
    assert!(a.access_history(read.instance_ref(), 0).is_some());
    assert!(b.access_history(read.instance_ref(), 0).is_none());
    assert!(a.instance_ref(a.instances.len()).is_none());
    rejects(&a, read.instance_ref().observation(usize::MAX));

    // Copy the shared request into the other result's slot. Its identity
    // and key projections survive a separate allocation in the same forest.
    let request = a
        .query("helper_call")
        .expect("confirmed observation")
        .leaves[0]
        .cases[0];
    let lookup = *cases
        .iter()
        .find(|r| r.instance != request.instance)
        .unwrap();
    let index = a.instances[lookup.instance]
        .observations
        .iter()
        .position(|o| o.reference == request)
        .unwrap();
    let alias = lookup.instance_ref().observation(index);
    let slot = &mut a.instances[alias.instance].observations[alias.event];
    *slot = Arc::new((**slot).clone());
    assert_eq!(a.occurrence(alias).unwrap().reference, request);
    assert_eq!(a.history(alias).unwrap(), a.history(request).unwrap());
    assert_eq!(a.read_history(alias).unwrap().len(), 1);
    assert_eq!(a.helper_key_projections(alias).unwrap().len(), 1);
    assert!(a.helper_key_projections(leaf).unwrap().is_empty());
    rejects(&b, alias);
    assert!(!b.helper_keys.contains_key(&request));

    // The vectors are public. Replacing a case or a shared prefix with a
    // foreign one must not produce a valid result for a local query.
    let mut mixed = tree;
    mixed.leaves[0].cases[1] = foreign.leaves[0].cases[1];
    assert!(mixed.matching_cases(leaf).is_none());
    mixed.leaves = foreign.leaves.clone();
    assert!(mixed.matching_cases(foreign.leaves[0].cases[0]).is_none());

    a.instances[alias.instance].observations[alias.event] =
        Arc::clone(&b.instances[alias.instance].observations[alias.event]);
    rejects(&a, alias);
    assert!(a.history(lookup).is_none());
}
