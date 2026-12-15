//! Private stages of T01. The public pipeline is exercised from tests/t01.rs.
use super::*;
use common::{WORDS, elf, pc};

#[path = "../../../tests/common/mod.rs"]
pub(super) mod common;
#[path = "t01/histories.rs"]
mod histories;
#[path = "t01/native.rs"]
mod native;
#[path = "t01/partition.rs"]
mod partition;

fn loaded() -> (Image, Binding, Limits) {
    load_fixture(&elf())
}

fn load_fixture(bytes: &[u8]) -> (Image, Binding, Limits) {
    let (binding, limits, image) = load(
        bytes,
        &Limits {
            packet_capacity: 32,
            ..Limits::default()
        },
    )
    .unwrap();
    (image, binding, limits)
}
fn linked() -> SourceGraph {
    let (image, binding, limits) = loaded();
    pipeline::decode_linked(&image, &binding, &limits).unwrap()
}

// Compile the local relations without creating a single arrival.
type Markers = BTreeMap<&'static str, isla_lib::ir::Name>;
fn compiled() -> (LocalProgram, Markers) {
    let (image, binding, limits) = loaded();

    with_initial(
        &image,
        &binding,
        &limits,
        None,
        |shared, inputs, isa, pc, mut state, bodies| {
            let graph = SourceNodes::decode(
                &image,
                &ebpf::INTERFACE,
                shared,
                Arc::clone(&bodies.declarations),
                &state.frame,
                state.checkpoint(),
            )?
            .into_graph();
            let entities = Entities::new(shared, graph.interface, bodies.declarations.checked()?)?;
            let evaluator = Evaluator {
                declarations: graph.decode.declarations.clone(),
                bodies,
                abi: super::super::abi::Abi::link(
                    &image,
                    &binding,
                    &limits,
                    shared,
                    inputs,
                    &mut state,
                    bodies.declarations.checked()?,
                )?,
                shared,
                image: &image,
                binding: &binding,
                limits: &limits,
                isa,
                pc,
                inference_interface: &entities,
                task: TaskState::new().with_zero_announce_exit(false),
            };
            let markers = Markers::from([
                ("helper_call", crate::model::name(shared, "xdp_call_id")?),
                (
                    "map_lookup",
                    crate::model::name(shared, "xdp_last_map_ptr")?,
                ),
                ("finish", crate::model::name(shared, "xdp_status")?),
            ]);
            Ok((LocalProgram::compile(&graph, &evaluator)?, markers))
        },
    )
    .unwrap()
}

fn hand_parts(image: &Image) -> (BTreeMap<Address, Source>, BTreeMap<Address, Migration>) {
    use ebpf::{AccessRule, Direction::*};
    // Only reuse physical placement. Neither instruction decoding nor leader
    // discovery nor access classification is part of the stage-two fixture.
    let inst = |slot: usize| SailInstruction {
        pc: pc(slot),
        file_offset: image.instructions[&0].file_offset + pc(slot),
        word: if slot == 24 {
            0x8000_0000_1118
        } else {
            WORDS[slot]
        },
        extra: 0,
    };
    let candidate = |slot: usize| {
        let (base_register, displacement, width, direction) = match slot {
            0 => (1, 0, 4, Read),
            1 => (1, 4, 4, Read),
            4 => (6, 0, 1, Read),
            5 => (6, 1, 1, Read),
            8 => (6, 4, 1, Write),
            15 => (9, 0, 1, Write),
            18 => (6, 3, 1, Write),
            22 => (8, 8, 1, Read),
            26 => (2, 0, 4, LookupKey),
            28 => (0, 0, 4, Read),
            30 => (0, 0, 4, Write),
            36 => {
                return Candidate {
                    pc: pc(36),
                    access: None,
                    helper: false,
                    finish: true,
                };
            }
            _ => unreachable!(),
        };
        Candidate {
            pc: pc(slot),
            access: Some(AccessRule {
                base_register,
                displacement,
                width,
                direction,
            }),
            helper: slot == 26,
            finish: false,
        }
    };
    let edge = |from, arm, to| Edge {
        source: pc(from),
        arm,
        target: Some(pc(to)),
    };
    let spans: &[(usize, usize, &[usize])] = &[
        (0, 3, &[0, 1]),
        (4, 9, &[4, 5, 8]),
        (10, 12, &[]),
        (13, 15, &[]),
        (15, 17, &[15]),
        (18, 20, &[18]),
        (21, 27, &[22, 26]),
        (28, 31, &[28, 30]),
        (31, 34, &[]),
        (35, 36, &[]),
        (36, 37, &[36]),
    ];
    let sources = spans
        .iter()
        .map(|&(start, end, sites)| {
            (
                pc(start),
                Source {
                    entry: pc(start),
                    interface: &ebpf::INTERFACE,
                    ir: (start..end).filter(|&slot| slot != 25).map(inst).collect(),
                    candidates: sites.iter().copied().map(candidate).collect(),
                    exits: if start == 36 {
                        vec![]
                    } else {
                        vec![edge(start, Arm::Sequential, end)]
                    },
                },
            )
        })
        .collect();
    let migrations = [
        (3, 35, Some(4)),
        (9, 13, Some(10)),
        (12, 15, None),
        (17, 21, Some(18)),
        (20, 18, Some(21)),
        (27, 31, Some(28)),
        (34, 36, None),
    ]
    .into_iter()
    .map(|(slot, to, fall)| {
        (
            pc(slot),
            Migration {
                instruction: inst(slot),
                edges: match fall {
                    Some(f) => vec![edge(slot, Arm::Taken, to), edge(slot, Arm::Fallthrough, f)],
                    None => vec![edge(slot, Arm::Jump, to)],
                },
            },
        )
    })
    .collect();
    (sources, migrations)
}

fn hand_graph(image: &Image) -> SourceGraph {
    let (sources, migrations) = hand_parts(image);
    let graph = SourceGraph::from_parts(0, sources, migrations);
    assert_eq!(graph.entry, pc(0), "#67 entry");
    partition::check_parts(&graph, image);
    graph
}

#[test]
fn stage2_reverse_graph() {
    use Arm::*;
    let g = hand_graph(&loaded().0);
    let mut expected = BTreeMap::<_, Vec<_>>::new();
    let directions = [
        (0, Some(3), Taken, 35),
        (0, Some(3), Fallthrough, 4),
        (4, Some(9), Taken, 13),
        (4, Some(9), Fallthrough, 10),
        (10, Some(12), Jump, 15),
        (13, None, Sequential, 15),
        (15, Some(17), Taken, 21),
        (15, Some(17), Fallthrough, 18),
        (18, Some(20), Taken, 18),
        (18, Some(20), Fallthrough, 21),
        (21, Some(27), Taken, 31),
        (21, Some(27), Fallthrough, 28),
        (28, None, Sequential, 31),
        (31, Some(34), Jump, 36),
        (35, None, Sequential, 36),
    ];
    for (from, via, arm, to) in directions {
        for (a, b, d) in
            via.map(|m| (from, m, Sequential))
                .into_iter()
                .chain([(via.unwrap_or(from), to, arm)])
        {
            let list = expected.entry(pc(b)).or_default();
            let edge = Edge {
                source: pc(a),
                target: Some(pc(b)),
                arm: d,
            };
            if !list.contains(&edge) {
                list.push(edge);
            }
        }
    }
    assert_eq!(g.predecessors.len(), expected.len());
    for (address, edges) in expected {
        let actual = &g.predecessors[&address];
        assert!(
            actual.len() == edges.len() && edges.iter().all(|e| actual.contains(e)),
            "#67 predecessors at {address} expected {edges:?}, got {actual:?}"
        );
    }
    let sites: &[(usize, &[usize])] = &[
        (0, &[0, 1]),
        (4, &[4, 5, 8]),
        (10, &[]),
        (13, &[]),
        (15, &[15]),
        (18, &[18]),
        (21, &[22, 26]),
        (28, &[28, 30]),
        (31, &[]),
        (35, &[]),
        (36, &[36]),
    ];
    assert_eq!(g.tasks.len(), 11);
    assert_eq!((g.sources.len(), g.migrations.len()), (11, 7));
    for &(s, positions) in sites {
        let task = &g.tasks[&pc(s)];
        assert_eq!(task.source, pc(s));
        assert_eq!(
            task.candidates,
            positions.iter().copied().map(pc).collect::<Vec<_>>(),
            "#67 source {s}"
        );
        let mut ancestors = BTreeSet::from([pc(s)]);
        loop {
            let before = ancestors.len();
            for (from, via, _, to) in directions {
                if ancestors.contains(&pc(to)) {
                    ancestors.insert(pc(from));
                    ancestors.extend(via.map(pc));
                }
            }
            if ancestors.len() == before {
                break;
            }
        }
        assert_eq!(task.ancestors, ancestors, "#67 reverse closure at {s}");
    }
}
use crate as api;
#[path = "../../../tests/common/oracle.rs"]
pub(super) mod oracle;
