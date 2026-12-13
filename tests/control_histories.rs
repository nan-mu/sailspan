//! Independent checks of logical control histories after rebuilding the
//! index from a forest. All programs are assembled locally for the test.
#[path = "common/assembly.rs"]
mod assembly;
use assembly::{assemble, xdp};
use sailspan::whole_model::{
    Binding, Isa, Limits,
    inference::{self, Arm},
    rv32::{self, Exit},
    tree_verification::{InputContract, ObservationIndex, Verdict::*, verify},
};
use std::collections::BTreeMap;

fn same_pc() -> (rv32::Inference, InputContract) {
    let mut binding = Binding::new(Isa::Rv32, "0".into());
    binding.parameter_registers.insert("flag".into(), 11);
    let limits = Limits {
        packet_capacity: 0,
        parameters: BTreeMap::from([("flag".into(), 8)]),
        ..Limits::default()
    };
    let code = assemble("beqz a1, join\njoin:\nli a0, 2\nret");
    let inference = rv32::infer(&code, None, &binding, &limits, &BTreeMap::new()).unwrap();
    (inference, InputContract::from_limits(&limits))
}

#[test]
fn equal_target_and_equal_result_do_not_identify_branch_histories() {
    let (mut p, contract) = same_pc();
    let finish = p.trees.values().next().unwrap();
    assert_eq!(finish.leaves.len(), 2);
    assert_eq!(verify(&p, &p, &contract).verdict, Equivalent);
    let mut exits: Vec<_> = p
        .forest
        .occurrences
        .iter()
        .filter(|o| o.event.kind == "finish")
        .map(|o| o.arrival)
        .collect();
    exits.sort_unstable();
    assert_eq!(exits.len(), 2);
    p.forest.arrivals[exits[0]].history = p.forest.arrivals[exits[1]].history;
    p.trees = p.forest.trees();
    assert_eq!(p.trees.values().next().unwrap().leaves.len(), 1);
    let r = verify(&p, &p, &contract);
    assert_eq!(r.verdict, Unknown, "accepted a merged control history");
    assert!(!r.left.counts.complete);
    assert!(!r.obligations.is_empty());
}

#[test]
fn changing_local_names_and_moving_the_entry_preserve_the_proof() {
    let (mut p, contract) = same_pc();
    let f = &mut p.forest;
    for a in &mut f.arrivals {
        a.history = usize::MAX - a.history;
        a.results.reverse();
    }
    // Permute every use of a local arrival name consistently.
    let last = f.arrivals.len() - 1;
    f.arrivals.reverse();
    for m in &mut f.migrations {
        m.from = last - m.from;
        if let Exit::Next(n) = &mut m.exit {
            *n = last - *n;
        }
    }
    for o in &mut f.occurrences {
        o.arrival = last - o.arrival;
    }
    p.trees = p.forest.trees();
    p.validate().unwrap();
    assert_eq!(verify(&p, &p, &contract).verdict, Equivalent);
}

fn same_source() -> (inference::Inference, InputContract) {
    let object = xdp("
        r1 = *(u32 *)(r1 + 0)
        r2 = *(u8 *)(r1 + 0)
        if r2 == 0 goto join
    join:
        r0 = 2
        exit");
    let limits = Limits {
        packet_capacity: 1,
        ..Limits::default()
    };
    let pins = BTreeMap::from([("packet_length".into(), 1)]);
    let p = inference::analyze_xdp(&object, &limits, Some(&pins)).unwrap();
    (p, InputContract::fixed_length(1))
}

#[test]
fn at_one_source_a_control_word_has_one_arrival() {
    let (mut p, contract) = same_source();
    let report = verify(&p, &p, &contract);
    assert_eq!(report.verdict, Equivalent, "{report:?}");
    let f = &mut p.forest;
    let ids: Vec<_> = f
        .instances
        .iter()
        .enumerate()
        .filter(|(_, n)| n.terminated)
        .map(|(id, _)| id)
        .collect();
    assert_eq!(ids.len(), 2);
    let first = &f.instances[ids[0]];
    let path = first.migrations.clone();
    let edge = path.as_ref().unwrap().edge;
    let second = &mut f.instances[ids[1]];
    let original = second.migrations.as_ref().unwrap().edge;
    assert_eq!(edge.target, original.target);
    assert_ne!(edge.arm, original.arm);
    second.migrations = path.clone();
    second.predecessor.as_mut().unwrap().edge = edge;
    f.arrivals[second.arrival].cases[second.arrival_case].migrations = path;
    p.trees = f.input_trees();
    let r = verify(&p, &p, &contract);
    assert_eq!(
        r.verdict, Unknown,
        "accepted two names for one migration word"
    );
}

#[test]
fn reindexing_does_not_excuse_a_wrong_case_or_incoming_direction() {
    let (mut p, _) = same_source();
    p.validate().unwrap();
    let id = p
        .forest
        .instances
        .iter()
        .position(|i| i.terminated)
        .unwrap();
    let saved = p.forest.instances[id].arrival_case;
    p.forest.instances[id].arrival_case = usize::MAX;
    p.trees = p.forest.input_trees();
    assert!(p.validate().is_err(), "accepted missing arrival case");
    p.forest.instances[id].arrival_case = saved;
    p.validate().unwrap();
    let inlet = p.forest.instances[id].predecessor.as_mut().unwrap();
    inlet.edge.arm = match inlet.edge.arm {
        Arm::Taken => Arm::Fallthrough,
        Arm::Fallthrough => Arm::Taken,
        _ => panic!(),
    };
    assert!(
        p.validate().is_err(),
        "accepted the opposite incoming direction"
    );
}

#[test]
fn migration_copies_prove_their_own_direction_and_earlier_prefix() {
    use inference::MigrationStep;
    use std::sync::Arc;
    // Two independent leading transfers before the very first source.
    let object = xdp("goto first\nfirst:\ngoto second\nsecond:\nr0 = 2\nexit");
    let mut p = inference::analyze_xdp(
        &object,
        &Limits {
            packet_capacity: 0,
            ..Limits::default()
        },
        None,
    )
    .unwrap();
    p.validate().unwrap();
    fn copy(t: &MigrationStep) -> MigrationStep {
        MigrationStep {
            previous: t.previous.as_deref().map(|p| Arc::new(copy(p))),
            edge: t.edge,
            relation: t.relation.clone(),
            factor: t.factor,
            input: t.input.clone(),
            output: t.output.clone(),
        }
    }
    let result = &p.forest.instances[0];
    let original = result.migrations.as_deref().unwrap();
    let fresh = copy(original);
    let mut broken = copy(original);
    Arc::get_mut(broken.previous.as_mut().unwrap())
        .unwrap()
        .factor
        .as_mut()
        .unwrap()
        .pc += 8;
    p.forest.instances[0].migrations = Some(Arc::new(fresh));
    p.validate().unwrap();
    p.forest.instances[0].migrations = Some(Arc::new(broken));
    assert!(
        p.validate().is_err(),
        "a bad early step was covered by the correct suffix"
    );
}

#[test]
fn conclusions_require_actual_source_locations_and_both_directions_of_membership() {
    use std::sync::Arc;
    let (mut p, _) = same_source();
    p.validate().unwrap();
    let id = p
        .forest
        .instances
        .iter()
        .position(|n| n.terminated)
        .unwrap();
    let parent = p.forest.instances[id]
        .predecessor
        .as_ref()
        .unwrap()
        .predecessor;
    let successors = std::mem::take(&mut p.forest.instances[parent].successors);
    assert!(p.validate().is_err());
    p.forest.instances[parent].successors = successors;
    p.forest.instances[parent].successors.reverse();
    p.validate().unwrap();
    Arc::make_mut(&mut p.forest.instances[id].observations[0]).pc += 8192;
    p.trees = p.forest.input_trees();
    assert!(p.validate().is_err(), "invented a site outside the source");
}
