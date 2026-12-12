use super::*;

fn input(x: u8) -> Input {
    Input {
        packet: vec![x],
        context: [0; 8],
    }
}

fn read(value: u64) -> Event {
    Event::Access {
        object: Object::Packet,
        write: false,
        offset: 0,
        width: 1,
        value,
    }
}

fn evidence(rows: impl IntoIterator<Item = (u8, Vec<Event>)>) -> Evidence {
    Evidence {
        projection: Projection::Ordered,
        histories: rows
            .into_iter()
            .map(|(x, row)| {
                let history = row
                    .into_iter()
                    .enumerate()
                    .map(|(event, value)| Observed {
                        at: ObservationRef {
                            instance: x.into(),
                            event,
                        },
                        event: value,
                    })
                    .collect();
                (input(x), history)
            })
            .collect(),
    }
}

#[test]
fn candidates_are_guarded_functions_in_both_directions() {
    let x = input(0);
    let y = input(1);
    let first = Values::from([(&x, read(0)), (&y, read(1))]);
    let second = Values::from([(&x, read(1)), (&y, read(0))]);
    let kind = Kind::Read(Object::Packet);
    let tree = |index| Tree { kind, index };
    let a = Index::from([(kind, vec![first.clone(), second.clone()])]);
    let b = Index::from([(kind, vec![second, first.clone()])]);
    assert_eq!(
        refine(&a, &b).unwrap(),
        BTreeMap::from([(tree(0), tree(1)), (tree(1), tree(0))])
    );
    // A partial tree can refine a total one without the converse.
    let partial = Index::from([(kind, vec![Values::from([(&x, read(0))])])]);
    let total = Index::from([(kind, vec![first.clone()])]);
    assert!(refine(&partial, &total).is_ok());
    assert!(refine(&total, &partial).is_err());
    let duplicate = Index::from([(kind, vec![first.clone(), first])]);
    assert!(refine(&duplicate, &total).is_ok());
    assert!(refine(&total, &duplicate).is_err());
    assert!(refine(&total, &Index::new()).is_err());
}

#[test]
fn duplicate_or_uncovered_evidence_is_inconclusive() {
    let repeated = evidence([(0, vec![read(3), read(3), Event::Exit(2)])]);
    assert!(matches!(
        repeated.compare(&repeated),
        Verdict::Unknown { .. }
    ));
    let partial = evidence([(0, vec![Event::Exit(2)])]);
    let total = evidence([(0, vec![Event::Exit(2)]), (1, vec![Event::Exit(2)])]);
    assert!(matches!(partial.compare(&total), Verdict::Unknown { .. }));
    assert!(matches!(total.compare(&partial), Verdict::Unknown { .. }));
    let empty = evidence([]);
    assert!(matches!(empty.compare(&empty), Verdict::Unknown { .. }));
    assert!(matches!(
        verify(
            &Forest::default(),
            &Forest::default(),
            &Contract::one_byte([0; 8], Projection::Exit)
        ),
        Verdict::Unknown { .. }
    ));
}

#[test]
fn a_tree_permutation_cannot_reorder_the_joint_observation() {
    let a = evidence([
        (0, vec![read(0), read(1), Event::Exit(1)]),
        (1, vec![read(1), read(0), Event::Exit(2)]),
    ]);
    let b = evidence([
        (1, vec![read(0), read(1), Event::Exit(2)]),
        (0, vec![read(1), read(0), Event::Exit(1)]),
    ]);
    // All per-position ranges match. Even the individual trees have a
    // bijection, but the actual histories at the same input disagree.
    assert!(refine(&a.index(), &b.index()).is_ok());
    assert!(refine(&b.index(), &a.index()).is_ok());
    let Verdict::Different {
        input: witness,
        left,
        right,
    } = a.compare(&b)
    else {
        panic!()
    };
    assert_eq!(witness, input(0));
    assert_eq!(left[0].event, read(0));
    assert_eq!(right[0].event, read(1));
    assert_eq!(left[2].event, right[2].event);
}

#[test]
fn equal_action_ranges_still_have_a_shared_counterexample() {
    let exits = |test| {
        evidence((0..=u8::MAX).map(|x| (x, vec![Event::Exit(if x == test { 1 } else { 2 })])))
    };
    let a = exits(0);
    let b = exits(1);
    assert!(matches!(a.compare(&a), Verdict::Equivalent { .. }));
    let Verdict::Different { input, left, right } = a.compare(&b) else {
        panic!()
    };
    assert_eq!(input.packet, [0]);
    assert_eq!(left[0].event, Event::Exit(1));
    assert_eq!(right[0].event, Event::Exit(2));
}
