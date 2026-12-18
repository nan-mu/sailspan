use super::*;

// Exhaustively compare the emitted adjacency relation with the
// mathematical cut criterion. This checks both coverage and maximality.
// A halfword inside a word is an independent vertex.
#[test]
fn all_small_tables_have_exactly_the_required_internal_links() {
    let options = [
        (Flow::Sequential, 2),
        (Flow::Sequential, 4),
        (Flow::Exit, 2),
        (Flow::Jump(Some(0)), 2),
        (Flow::Jump(Some(6)), 4),
        (Flow::Compare(Some(4)), 2),
        (Flow::Compare(Some(8)), 4),
    ];
    for pattern in 0..options.len().pow(5) {
        let mut code = pattern;
        let table: BTreeMap<_, _> = (0..=8)
            .step_by(2)
            .map(|pc| {
                let (flow, size) = options[code % options.len()];
                code /= options.len();
                (pc, (flow, Some(pc + size)))
            })
            .collect();
        let straight = |p: &u64| matches!(table.get(p), Some((Flow::Sequential | Flow::Exit, _)));
        for entry in [0, 4] {
            let plan = partition([entry], &table);
            let mut seen = BTreeSet::new();
            let mut internal = BTreeSet::new();
            for (&first, body) in &plan.sources {
                assert_eq!(body.instructions.first(), Some(&first));
                for &pc in &body.instructions {
                    assert!(straight(&pc) && seen.insert(pc));
                }
                for pair in body.instructions.windows(2) {
                    internal.insert((pair[0], pair[1]));
                }
                let last = body.instructions.last().unwrap();
                match table[last] {
                    (Flow::Exit, _) => assert!(body.exits.is_empty()),
                    (Flow::Sequential, next) => assert_eq!(
                        body.exits,
                        [Edge {
                            source: first,
                            arm: Arm::Sequential,
                            target: next
                        }]
                    ),
                    _ => panic!("jump in a straight-line program"),
                }
            }
            let mut expected = BTreeSet::new();
            for (&pc, &(flow, next)) in &table {
                if !straight(&pc) {
                    let edges = &plan.migrations[&pc];
                    assert!(seen.insert(pc));
                    match flow {
                        Flow::Jump(target) => assert_eq!(
                            edges,
                            &[Edge {
                                source: pc,
                                arm: Arm::Jump,
                                target
                            }]
                        ),
                        Flow::Compare(target) => {
                            assert_eq!(edges.len(), 2);
                            for (arm, target) in [(Arm::Taken, target), (Arm::Fallthrough, next)] {
                                assert!(edges.contains(&Edge {
                                    source: pc,
                                    arm,
                                    target
                                }));
                            }
                        }
                        _ => unreachable!(),
                    }
                    continue;
                }
                assert!(!plan.migrations.contains_key(&pc));
                let q = next.unwrap();
                if !matches!(flow, Flow::Sequential) || !straight(&q) || entry == q {
                    continue;
                }
                let boundary = table.iter().any(|(&other, &(op, fall))| match op {
                    Flow::Compare(target) | Flow::Jump(target) => {
                        target == Some(q) || fall == Some(q)
                    }
                    Flow::Sequential => other != pc && fall == Some(q),
                    Flow::Exit => false,
                });
                if !boundary {
                    expected.insert((pc, q));
                }
            }
            assert_eq!(seen.len(), table.len());
            assert_eq!(internal, expected, "entry={entry}, table={table:?}");
        }
    }
}
