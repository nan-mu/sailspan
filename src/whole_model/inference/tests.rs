use super::*;
use crate::whole_model::{
    as_u64,
    ebpf::{Direction, ObjectId, PointerOrigin, tests::same_store_elf},
};
use isla_lib::{
    bitvector::BV,
    smt::smtlib::{Exp, bits64},
};

fn predicate(value: &Value) -> Expression {
    match value {
        Value::Symbolic(symbol) => Expression::Var(*symbol),
        Value::Bits(bits) => bits64(bits.lower_u64(), bits.len()),
        _ => panic!("not a bitvector: {value:?}"),
    }
}

fn eq(lhs: Expression, rhs: Expression) -> Expression {
    Expression::Eq(Box::new(lhs), Box::new(rhs))
}

fn not(expression: Expression) -> Expression {
    Expression::Not(Box::new(expression))
}

fn proves(global: &GlobalRelation, expression: Expression) {
    assert!(matches!(
        global.check(&not(expression)).unwrap(),
        SmtResult::Unsat
    ));
}

#[test]
fn independent_forest_queries_keep_bypasses_and_cut_before_later_observations() {
    let machine = ebpf::tests::elf(&[(0x95, 0, 0, 0)]);
    let (binding, limits, image) = load(&machine, &Limits::default()).unwrap();
    with_initial(
        ebpf::IR,
        &image,
        &binding,
        &limits,
        None,
        InitialMode::VectorBranches,
        |shared, _, _, _, state| {
            let entities = Entities::new(shared, &graph::XDP_INTERFACE)?;
            let global = Arc::new(GlobalRelation::initial(BTreeMap::new(), &state, &entities));
            let input = InputRelation::bind(global);
            let output = OutputRelation::identity(&input);
            let reference = |instance, event| ObservationRef { instance, event };
            let observation = |instance, ordinal, kind| {
                Arc::new(Occurrence {
                    reference: reference(instance, ordinal),
                    pc: 24,
                    ordinal,
                    event: NativeObservation {
                        kind,
                        file_offset: 24,
                        fields: BTreeMap::new(),
                    },
                    relation: output.clone(),
                    key: None,
                    helper: None,
                    helper_read: None,
                })
            };
            let instance = |predecessor: Option<usize>, observations, successors| Instance {
                source: 0,
                input: Arc::clone(&input),
                output: output.clone(),
                predecessor: predecessor.map(|predecessor| Incoming {
                    predecessor,
                    edge: Edge {
                        source: 0,
                        target: Some(0),
                        arm: Arm::Sequential,
                    },
                    input: Arc::clone(&input),
                    output: Arc::new(output.clone()),
                }),
                migrations: None,
                accesses: Vec::new(),
                factors: Vec::new(),
                observations,
                successors,
                terminated: false,
                fault: None,
            };
            // B can follow A in the same instance, follow A in a successor,
            // or lie on a branch that bypasses A entirely.
            let forest = Forest {
                instances: vec![
                    instance(None, vec![], vec![1, 3]),
                    instance(
                        Some(0),
                        vec![observation(1, 0, "a"), observation(1, 1, "b")],
                        vec![2],
                    ),
                    instance(Some(1), vec![observation(2, 0, "b")], vec![]),
                    instance(Some(0), vec![observation(3, 0, "b")], vec![]),
                ],
                pending: vec![Pending {
                    instance: Some(3),
                    location: 24,
                    edge: None,
                    migrations: None,
                    detail: "symbolic target unresolved".into(),
                    helper_attempt: None,
                    condition: output.clone(),
                }],
                ..Forest::default()
            };
            let a = forest.query("a");
            let b = forest.query("b");
            assert_eq!(b, forest.query("b"));
            assert_eq!(a, forest.query("a"));
            assert_eq!(a.instances, BTreeSet::from([0, 1]));
            assert_eq!(a.leaves, [reference(1, 0)]);
            assert_eq!(
                b.leaves,
                [reference(1, 1), reference(2, 0), reference(3, 0)]
            );
            for (leaf, history) in [
                (reference(1, 0), vec![reference(1, 0)]),
                (
                    reference(2, 0),
                    vec![reference(1, 0), reference(1, 1), reference(2, 0)],
                ),
                (reference(3, 0), vec![reference(3, 0)]),
            ] {
                assert_eq!(forest.history(leaf).unwrap(), history);
            }
            let absent = forest.query("c");
            assert!(absent.leaves.is_empty());
            assert_eq!(absent.pending, [0]);
            assert_eq!(forest.machine_steps, 0);
            Ok(())
        },
    )
    .unwrap();
}

#[test]
fn compiled_fixture_reports_the_first_divergent_inference_stage() {
    let machine = ebpf::tests::INFERENCE_STAGES_ELF;
    let graph = source_graph(machine).unwrap();
    for (start, instructions) in [
        (0, &[0, 8, 16, 24, 32][..]),
        (48, &[48, 56, 72, 80]),
        (96, &[96, 104, 112, 120, 128, 136]),
        (144, &[144, 152, 160]),
        (176, &[176]),
    ] {
        assert_eq!(
            graph.sources[&start]
                .ir
                .iter()
                .map(|step| step.pc)
                .collect::<Vec<_>>(),
            instructions,
            "stage 1 source {start:#x}"
        );
    }
    assert_eq!(
        graph.migrations.keys().copied().collect::<Vec<_>>(),
        [40, 88, 168],
        "stage 1 migrations"
    );
    assert_eq!(
        graph.tasks[&144].ancestors,
        BTreeSet::from([0, 40, 48, 88, 96, 144, 168]),
        "stage 2 loop task at 144"
    );
    assert_eq!(
        graph.tasks[&144].candidates,
        [152],
        "stage 2 loop store at 152"
    );
    let limits = Limits {
        packet_capacity: 10,
        ..Limits::default()
    };
    for (length, rounds, action) in [
        (9, 1, 2),
        (10, 0, 0x83),
        (10, 1, 0x8a),
        (10, 2, 0x8d),
        (10, 3, 0x98),
    ] {
        let pins = BTreeMap::from([
            ("packet_length".into(), length),
            ("packet_0".into(), rounds),
            ("packet_8".into(), 5),
            ("packet_9".into(), 7),
        ]);
        let analysis = analyze_xdp(machine, &limits, Some(&pins)).unwrap();
        let forest = &analysis.forest;
        assert!(
            forest.pending.is_empty(),
            "stage 3 length {length}, rounds {rounds}: {:?}",
            problems(forest)
        );
        let actual_writes = forest
            .instances
            .iter()
            .flat_map(|instance| &instance.accesses)
            .filter(|access| access.instruction == 152)
            .count();
        let trips = if length < 10 { 0 } else { rounds as usize };
        assert_eq!(
            actual_writes, trips,
            "stage 3 length {length}, rounds {rounds}, pc 152"
        );
        let finish = forest.query("finish");
        let [leaf] = finish.leaves.as_slice() else {
            panic!("stage 4 length {length}, rounds {rounds}, pc 176: {finish:?}");
        };
        let mut history = vec![(8, "context_read"), (16, "context_read")];
        if length >= 10 {
            history.extend([(48, "packet_read"), (72, "rodata_read")]);
        }
        if trips > 0 {
            history.push((136, "packet_read"));
            history.extend(std::iter::repeat_n((152, "packet_write"), trips));
        }
        history.push((176, "finish"));
        assert_eq!(
            forest
                .history(*leaf)
                .unwrap()
                .iter()
                .map(|reference| {
                    let observation = forest.occurrence(*reference).unwrap();
                    (observation.pc, observation.event.kind)
                })
                .collect::<Vec<_>>(),
            history,
            "stage 4 length {length}, rounds {rounds}, pc 176 history"
        );
        assert_eq!(
            as_u64(&forest.observation(*leaf).unwrap().fields["action"]),
            Some(action),
            "stage 4 length {length}, rounds {rounds}, pc 176 action"
        );
    }
}

fn isolated_program(machine: &[u8], check: impl FnOnce(&LocalProgram)) {
    let limits = Limits {
        packet_capacity: 1,
        ..Limits::default()
    };
    let (binding, limits, image) = load(machine, &limits).unwrap();
    let graph = SourceGraph::build(&image);
    with_initial(
        ebpf::IR,
        &image,
        &binding,
        &limits,
        None,
        InitialMode::VectorBranches,
        |shared, _, isa, pc, state| {
            let evaluator = Evaluator {
                shared,
                image: &image,
                isa,
                pc,
                events: [name(shared, "xdp_event")?, name(shared, "xdp_event2")?],
                packet: None,
                inference_interface: None,
                task: TaskState::new().with_zero_announce_exit(false),
                remaining_expansions: 0,
            };
            check(&LocalProgram::compile(&graph, &evaluator, &state.frame)?);
            Ok(())
        },
    )
    .unwrap();
}

fn retired_source(source: &SourceRelation) -> Vec<FactorChoice> {
    source
        .factors
        .iter()
        .map(|step| {
            let case = &step.relation.as_ref().unwrap().cases[&0];
            let (exit, _) = case
                .exits
                .iter()
                .enumerate()
                .find(|(_, exit)| {
                    exit.fault.is_none() && matches!(exit.observation_code, Some(0 | 1))
                })
                .unwrap();
            FactorChoice {
                pc: step.instruction.pc,
                case: 0,
                exit,
            }
        })
        .collect()
}

#[test]
fn source_projection_keeps_actual_outputs_and_native_expression_dependencies() {
    use isla_lib::{
        smt::{
            Config, Context, Solver,
            smtlib::{Def, Ty},
        },
        source_loc::SourceLoc,
    };

    // Each first instruction writes r6, then an independent MOV reads it to
    // write r0. JA separates the later EXIT from both writes.
    let rows = [
        ("add", (0x07, 0x06, 0, 1), Some(6), 1),
        ("copy", (0xbf, 0x76, 0, 0), Some(7), 0),
        ("self copy", (0xbf, 0x66, 0, 0), Some(6), 0),
        ("constant", (0xb7, 0x06, 0, 19), None, 19),
    ];
    for (label, instruction, input, addend) in rows {
        let machine = ebpf::tests::elf(&[
            instruction,
            (0xbf, 0x60, 0, 0),
            (0x05, 0, 0, 0),
            (0x95, 0, 0, 0),
        ]);
        isolated_program(&machine, |program| {
            let source = &program.sources[&0];
            let choices = retired_source(source);
            let projection = source.project(&choices).unwrap();
            assert_eq!(
                projection
                    .i
                    .iter()
                    .filter_map(|slot| slot.index)
                    .collect::<Vec<_>>(),
                input.into_iter().collect::<Vec<_>>(),
                "{label} I"
            );
            assert_eq!(
                projection
                    .o
                    .keys()
                    .filter_map(|slot| slot.index)
                    .collect::<Vec<_>>(),
                [0, 6],
                "{label} O"
            );
            let [first, second] = projection.p.as_slice() else {
                panic!("{label} expects two native factors");
            };
            let case = &source.factors[0].relation.as_ref().unwrap().cases[&0];
            let dirty = *first
                .native
                .reads
                .keys()
                .find(|&&slot| case.entity(slot) == Some("ebpf_dirty_gprs"))
                .unwrap();
            assert_eq!(dirty.width, 16, "{label} validity mask width");
            assert!(!dirty.array);
            assert_eq!(
                projection.i.len(),
                1 + usize::from(input.is_some()),
                "{label} all source inputs"
            );
            assert!(projection.i.contains(&dirty));
            assert_eq!(projection.o.len(), 3, "{label} all source outputs");
            assert_eq!(projection.o[&dirty], choices[1]);
            let target = *first
                .native
                .writes
                .keys()
                .find(|slot| slot.index == Some(6))
                .unwrap();
            assert_eq!(
                projection.p[1].bindings[&target],
                ReachingDefinition::Write(choices[0]),
                "{label} timed binding"
            );
            let free = first
                .native
                .reads
                .keys()
                .filter(|slot| input.is_some() && slot.index == input)
                .copied()
                .collect();
            let expected = match input {
                Some(index) => {
                    let symbol = first
                        .native
                        .reads
                        .iter()
                        .find(|(slot, _)| slot.index == Some(index))
                        .unwrap()
                        .1;
                    Expression::Bvadd(
                        Box::new(Expression::Var(*symbol)),
                        Box::new(bits64(addend, 64)),
                    )
                }
                None => bits64(addend, 64),
            };
            let check = |factor: &ProjectedFactor<'_>, output, expected, dependencies, role| {
                let ctx = Context::new(Config::new());
                let mut solver = Solver::<isla_lib::bitvector::b129::B129>::new(&ctx);
                for (slot, &symbol) in &factor.native.reads {
                    assert!(!slot.array);
                    solver.add(Def::DeclareConst(symbol, Ty::BitVec(slot.width)));
                }
                for definition in &factor.native.definitions {
                    solver.add(definition.clone());
                }
                let expression = factor.native.output_expression(output).unwrap();
                assert_eq!(
                    factor.native.free_inputs(&expression).unwrap(),
                    dependencies,
                    "{label} {role} free inputs"
                );
                let loc = SourceLoc::unknown();
                assert!(
                    matches!(solver.check_sat(loc), SmtResult::Sat),
                    "{label} {role} applicability"
                );
                assert!(
                    matches!(
                        solver.check_sat_with(&not(eq(expression, expected)), loc),
                        SmtResult::Unsat
                    ),
                    "{label} {role} expression"
                );
            };
            check(first, target, expected, free, "r6");
            let r0 = *second
                .native
                .writes
                .keys()
                .find(|slot| slot.index == Some(0))
                .unwrap();
            check(
                second,
                r0,
                Expression::Var(second.native.reads[&target]),
                BTreeSet::from([target]),
                "r0",
            );
            for (factor, written) in [(first, 6), (second, 0)] {
                let mask = Expression::Bvand(
                    Box::new(Expression::Var(factor.native.reads[&dirty])),
                    Box::new(bits64(0xffff ^ (1 << written), 16)),
                );
                check(
                    factor,
                    dirty,
                    mask,
                    BTreeSet::from([dirty]),
                    "validity mask",
                );
            }

            let migration = &program.migrations[&16].relation.as_ref().unwrap().cases[&0];
            assert!(
                migration.inputs.keys().all(|slot| slot.index.is_none()),
                "{label} JA has no GPR operand"
            );
        });
    }
}

#[test]
fn timed_mapping_distinguishes_equal_register_values_at_a_migration() {
    for (label, compare, right) in [("r7", 0x76, 7), ("r8", 0x86, 8)] {
        // Equal entry values make the wrong right-hand register invisible to
        // a return-value test. Its identity still belongs to the migration.
        let machine = ebpf::tests::elf(&[
            (0xb7, 0x06, 0, 18),
            (0xb7, 0x07, 0, 19),
            (0xb7, 0x08, 0, 19),
            (0x05, 0, 0, 0),
            (0x07, 0x06, 0, 1),
            (0xbd, compare, 0, 0),
            (0xbf, 0x60, 0, 0),
            (0x95, 0, 0, 0),
        ]);
        let analysis = analyze_xdp(
            &machine,
            &Limits {
                packet_capacity: 1,
                ..Limits::default()
            },
            None,
        )
        .unwrap();
        let forest = &analysis.forest;
        assert!(forest.pending.is_empty(), "{label}: {:?}", problems(forest));
        let [leaf] = forest
            .query("finish")
            .leaves
            .as_slice()
            .to_vec()
            .try_into()
            .unwrap();
        let end = &forest.instances[leaf.instance];
        let event = forest.observation(leaf).unwrap();
        assert_eq!(as_u64(&event.fields["action"]), Some(19), "{label}");
        let migration = end.migrations.as_ref().unwrap();
        let choice = migration.factor.unwrap();
        assert_eq!(choice.pc, 40);
        let relation = &migration.relation.as_ref().unwrap().cases[&choice.case];
        let native = &relation.exits[choice.exit];
        assert_eq!(
            native
                .reads
                .keys()
                .filter_map(|slot| slot.index)
                .collect::<Vec<_>>(),
            [6, right],
            "{label} M_b distinguishes equal-valued registers"
        );
        for &slot in native.reads.keys().filter(|slot| slot.index.is_some()) {
            assert_eq!(
                relation.entity(slot),
                Some("xdp_regs"),
                "{label} read object"
            );
            assert_eq!(slot.width, 64, "{label} read width");
        }
        let source = &forest.instances[end.predecessor.as_ref().unwrap().predecessor];
        let projection = forest.program.sources[&source.source]
            .project(&source.factors)
            .unwrap();
        assert_eq!(
            projection
                .i
                .iter()
                .filter_map(|slot| slot.index)
                .collect::<Vec<_>>(),
            [6],
            "{label} I_s"
        );
        assert_eq!(
            projection
                .o
                .keys()
                .filter_map(|slot| slot.index)
                .collect::<Vec<_>>(),
            [6],
            "{label} O_s"
        );
        assert!(Arc::ptr_eq(&source.output.global, &migration.input.global));
        assert!(Arc::ptr_eq(&migration.output.global, &end.input.global));
    }
}

#[test]
fn base_tasks_recover_ancestors_and_direction_from_supplied_topology() {
    let edge = |source, arm, target| Edge {
        source,
        arm,
        target: Some(target),
    };
    let taken = edge(8, Arm::Taken, 16);
    let fallthrough = edge(8, Arm::Fallthrough, 16);
    let back = edge(24, Arm::Jump, 8);
    let source = |entry, exits| Source {
        entry,
        ir: Vec::new(),
        interface: &graph::XDP_INTERFACE,
        exits,
        candidates: vec![Candidate {
            pc: entry,
            access: None,
            helper: false,
            finish: true,
        }],
    };
    let migration = |pc, edges| Migration {
        instruction: SailInstruction {
            pc,
            file_offset: 0,
            word: 0,
            extra: 0,
        },
        edges,
    };
    let graph = SourceGraph::from_parts(
        0,
        BTreeMap::from([
            (16, source(16, vec![edge(16, Arm::Sequential, 24)])),
            (32, source(32, Vec::new())),
        ]),
        BTreeMap::from([
            (0, migration(0, vec![edge(0, Arm::Jump, 8)])),
            (8, migration(8, vec![taken, fallthrough])),
            (24, migration(24, vec![back])),
            (40, migration(40, vec![edge(40, Arm::Jump, 40)])),
        ]),
    );
    assert_eq!(graph.entry, 0);
    assert_eq!(graph.predecessors[&16], [taken, fallthrough]);
    assert_eq!(graph.predecessors[&8][1], back);
    assert_eq!(graph.predecessors[&40], [edge(40, Arm::Jump, 40)]);
    assert_eq!(graph.tasks[&16].ancestors, BTreeSet::from([0, 8, 16, 24]));
    assert_eq!(graph.tasks[&16].candidates, [16]);
    assert_eq!(graph.tasks[&32].ancestors, BTreeSet::from([32]));
    assert_eq!(graph.tasks.len(), 2);
}

#[test]
fn entry_migrations_are_consumed_before_the_first_source() {
    let machine = ebpf::tests::elf(&[
        (0x05, 0, 0, 0),
        (0x05, 0, 0, 0),
        (0xb7, 0, 0, 2),
        (0x95, 0, 0, 0),
    ]);
    let (binding, limits, image) = load(&machine, &Limits::default()).unwrap();
    let word = |pc, word| SailInstruction {
        pc,
        file_offset: image.instructions[&pc].file_offset,
        word,
        extra: 0,
    };
    let jump = |pc| Migration {
        instruction: word(pc, 0x05),
        edges: vec![Edge {
            source: pc,
            arm: Arm::Jump,
            target: Some(pc + 8),
        }],
    };
    let graph = SourceGraph {
        entry: 0,
        interface: &graph::XDP_INTERFACE,
        sources: BTreeMap::from([(
            16,
            Source {
                entry: 16,
                ir: vec![word(16, (2 << 32) | 0xb7), word(24, 0x95)],
                interface: &graph::XDP_INTERFACE,
                exits: Vec::new(),
                candidates: vec![Candidate {
                    pc: 24,
                    access: None,
                    helper: false,
                    finish: true,
                }],
            },
        )]),
        migrations: BTreeMap::from([(0, jump(0)), (8, jump(8))]),
        predecessors: BTreeMap::new(),
        tasks: BTreeMap::from([(
            16,
            BaseTask {
                candidates: vec![24],
                ancestors: BTreeSet::from([0, 8, 16]),
            },
        )]),
    };
    let forest = analyze_linked(&graph, &image, &binding, &limits, None).unwrap();
    assert!(forest.pending.is_empty(), "{:?}", problems(&forest));
    assert_eq!(forest.instances.len(), 1);
    let finish = forest.query("finish");
    let [leaf] = finish.leaves.as_slice() else {
        panic!("{finish:?}");
    };
    let history = forest.migration_history(*leaf).unwrap();
    let [first, second] = history.as_slice() else {
        panic!("expected two entry migrations");
    };
    assert_eq!((first.edge.source, second.edge.source), (0, 8));
    assert!(Arc::ptr_eq(
        &first.input.global,
        forest.entry.as_ref().unwrap()
    ));
    assert!(Arc::ptr_eq(&first.output.global, &second.input.global));
    assert!(Arc::ptr_eq(
        &second.output.global,
        &forest.instances[0].input.global
    ));
    assert!(forest.instances[0].predecessor.is_none());
}

#[test]
fn jump_only_ring_leaves_a_pending_prefix_without_a_source() {
    let machine = ebpf::tests::elf(&[(0x05, 0, -1, 0)]);
    let limits = Limits {
        max_steps: 3,
        ..Limits::default()
    };
    let analysis = analyze_xdp(&machine, &limits, None).unwrap();
    assert!(analysis.graph.sources.is_empty());
    assert!(analysis.graph.tasks.is_empty());
    let forest = analysis.forest;
    assert!(forest.instances.is_empty());
    let [pending] = forest.pending.as_slice() else {
        panic!("{:?}", problems(&forest));
    };
    assert!(pending.detail.contains("step budget"));
    let mut step = pending.migrations.as_deref();
    for _ in 0..3 {
        let completed = step.unwrap();
        assert_eq!(completed.edge, analysis.graph.migrations[&0].edges[0]);
        step = completed.previous.as_deref();
    }
    assert!(step.is_none());
    let finish = forest.query("finish");
    assert_eq!(finish.pending, [0]);
    assert!(finish.leaves.is_empty());
}

#[test]
fn same_store_composes_two_arrivals_from_the_typed_sail_model() {
    let limits = Limits {
        packet_capacity: 1,
        ..Limits::default()
    };
    let pins = BTreeMap::from([("packet_length".into(), 1)]);
    let analysis = analyze_xdp(&same_store_elf(), &limits, Some(&pins)).unwrap();
    let forest = &analysis.forest;
    assert!(
        forest.pending.is_empty(),
        "{:?}",
        forest
            .pending
            .iter()
            .map(|p| (&p.detail, p.location))
            .collect::<Vec<_>>()
    );
    let source = &analysis.graph.sources[&80];
    assert!(std::ptr::eq(source.interface, analysis.graph.interface));
    assert_eq!(source.candidates[0].pc, 80);
    assert_eq!(
        source.candidates[0].access.unwrap().direction,
        Direction::Write
    );
    assert_eq!(analysis.graph.predecessors[&80].len(), 2);

    let stores: Vec<_> = forest
        .instances
        .iter()
        .filter(|node| node.source == 80)
        .collect();
    assert_eq!(stores.len(), 2);
    assert_ne!(
        stores[0].predecessor.as_ref().unwrap().predecessor,
        stores[1].predecessor.as_ref().unwrap().predecessor
    );
    for node in stores {
        let incoming = node.predecessor.as_ref().unwrap();
        let predecessor = &forest.instances[incoming.predecessor];
        assert!(Arc::ptr_eq(
            &predecessor.output.global,
            &incoming.input.global
        ));
        assert!(Arc::ptr_eq(&incoming.output.global, &node.input.global));
        assert!(Arc::ptr_eq(
            &node.input.global.original,
            &node.output.global.original
        ));
        assert!(!node.output.updates.contains_key("xdp_len"));
        assert!(Arc::ptr_eq(
            &node.input.global.state["xdp_len"],
            &node.output.global.state["xdp_len"]
        ));

        let [store] = node.accesses.as_slice() else {
            panic!("{:?}", node.accesses)
        };
        assert_eq!(
            (store.instruction, store.file_offset, store.rule.width),
            (80, source.ir[0].file_offset, 1)
        );
        let packet_0 = predicate(&node.input.global.original["packet_0"]);
        let zero = eq(packet_0, bits64(0, 8));
        let packet = match (store.object, store.origin.as_ref()) {
            (
                ObjectId::Packet,
                PointerOrigin::ContextField {
                    instruction: 0,
                    offset: 0,
                },
            ) => {
                assert_eq!(store.constant_offset, 0);
                assert!(node.output.updates.contains_key("xdp_packet"));
                assert!(!node.output.updates.contains_key("xdp_stack"));
                assert_eq!(node.observations[0].event.kind, "packet_write");
                not(zero)
            }
            (ObjectId::Stack, PointerOrigin::EntryRegister(10)) => {
                assert_eq!(store.constant_offset, -1);
                assert!(node.output.updates.contains_key("xdp_stack"));
                assert!(!node.output.updates.contains_key("xdp_packet"));
                assert!(node.observations.is_empty());
                zero
            }
            _ => panic!("{store:?}"),
        };
        proves(&node.output.global, packet);
        proves(
            &node.output.global,
            eq(predicate(store.data.as_ref().unwrap()), bits64(7, 64)),
        );
        for output in [&predecessor.output, incoming.output.as_ref(), &node.output] {
            assert_eq!(output.o.len(), output.p.len());
        }
    }
    let packet = forest.query("packet_write");
    let finish = forest.query("finish");
    assert_eq!(packet.leaves.len(), 1);
    assert_eq!(finish.leaves.len(), 2);
    assert!(
        !forest.instances[packet.leaves[0].instance]
            .successors
            .is_empty()
    );
    assert!(
        finish
            .leaves
            .iter()
            .any(|&leaf| forest.history(leaf).unwrap().contains(&packet.leaves[0]))
    );
}

#[test]
fn loop_instances_preserve_event_order_exit_history_and_budgets() {
    let machine = ebpf::tests::elf(&[
        (0x61, 0x16, 0, 0),
        (0x61, 0x17, 4, 0),
        (0xbf, 0x62, 0, 0),
        (0x07, 0x02, 0, 1),
        (0x2d, 0x72, 8, 0), // PC 32: short packet goes to return setup
        (0x71, 0x63, 0, 0),
        (0x57, 0x03, 0, 3), // n = packet[0] & 3
        (0xb7, 0x04, 0, 0), // i = 0
        (0x3d, 0x34, 4, 0), // PC 64: if i >= n, go to return setup
        (0x73, 0x46, 0, 0), // PC 72: packet[0] = i
        (0x07, 0x04, 0, 1), // i++
        (0x05, 0, -4, 0),
        (0x95, 0, 0, 0), // unreachable EXIT
        (0xb7, 0, 0, 2),
        (0x95, 0, 0, 0), // PC 112: shared EXIT
    ]);
    let limits = Limits {
        packet_capacity: 1,
        ..Limits::default()
    };
    let pins = BTreeMap::from([("packet_length".into(), 1)]);
    let analysis = analyze_xdp(&machine, &limits, Some(&pins)).unwrap();
    assert!(
        analysis.graph.predecessors[&64]
            .iter()
            .any(|edge| edge.source == 88 && edge.arm == Arm::Jump)
    );
    assert_eq!(analysis.graph.sources[&104].ir.len(), 2);
    assert_eq!(analysis.graph.tasks[&72].candidates, [72]);
    assert!(analysis.graph.tasks[&72].ancestors.contains(&64));
    let forest = &analysis.forest;
    assert!(forest.pending.is_empty(), "{:?}", problems(forest));
    let a = forest.query("packet_write");
    let b = forest.query("finish");
    let steps = forest.machine_steps;
    assert_eq!(forest.query("finish"), b);
    assert_eq!(forest.query("packet_write"), a);
    assert_eq!(forest.machine_steps, steps);
    assert_eq!(a.leaves.len(), 3);
    assert_eq!(b.leaves.len(), 4);
    let mut counts = Vec::new();
    for leaf in b.leaves {
        let node = &forest.instances[leaf.instance];
        assert_eq!(node.source, 104);
        let writes: Vec<_> = forest
            .history(leaf)
            .unwrap()
            .into_iter()
            .filter(|event| a.leaves.contains(event))
            .collect();
        let n = writes.len();
        let jumps: Vec<_> = forest
            .migration_history(leaf)
            .unwrap()
            .into_iter()
            .map(|step| (step.edge.source, step.edge.arm))
            .collect();
        let mut expected = vec![(32, Arm::Fallthrough)];
        for _ in 0..n {
            expected.extend([(64, Arm::Fallthrough), (88, Arm::Jump)]);
        }
        expected.push((64, Arm::Taken));
        assert_eq!(jumps, expected);
        counts.push(n);
        let original = predicate(&node.output.global.original["packet_0"]);
        proves(
            &node.output.global,
            eq(
                Expression::Bvand(Box::new(original), Box::new(bits64(3, 8))),
                bits64(n as u64, 8),
            ),
        );
        for (i, occurrence) in writes.into_iter().enumerate() {
            let observed = forest.observation(occurrence).unwrap();
            assert_eq!(
                crate::whole_model::as_u64(&observed.fields["value"]),
                Some(i as u64)
            );
            assert!(!forest.instances[occurrence.instance].successors.is_empty());
        }
    }
    counts.sort();
    assert_eq!(counts, [0, 1, 2, 3]);

    let limited = Limits {
        max_steps: 12,
        ..limits
    };
    let limited = analyze_xdp(&machine, &limited, Some(&pins)).unwrap();
    assert!(!limited.forest.pending.is_empty());
    for pending in &limited.forest.pending {
        assert!(pending.detail.contains("step budget"), "{}", pending.detail);
        assert!(pending.instance.is_some());
        assert!(matches!(
            pending
                .condition
                .global
                .check(&Expression::Bool(true))
                .unwrap(),
            SmtResult::Sat
        ));
    }
    assert!(!limited.forest.query("packet_write").leaves.is_empty());
}

#[test]
fn both_arms_to_one_target_keep_distinct_instances_with_equal_state() {
    let machine = ebpf::tests::elf(&[
        (0x61, 0x16, 0, 0),
        (0x61, 0x17, 4, 0),
        (0xbf, 0x62, 0, 0),
        (0x07, 0x02, 0, 1),
        (0x2d, 0x72, 3, 0),
        (0x71, 0x63, 0, 0),
        (0x15, 0x03, 0, 0), // PC 48: both outcomes land at PC 56.
        (0xb7, 0x03, 0, 0), // remove the only register containing the tested byte
        (0xb7, 0, 0, 0),    // initialize the return register
        (0x95, 0, 0, 0),
    ]);
    let limits = Limits {
        packet_capacity: 1,
        ..Limits::default()
    };
    let pins = BTreeMap::from([("packet_length".into(), 1)]);
    let analysis = analyze_xdp(&machine, &limits, Some(&pins)).unwrap();
    let forest = &analysis.forest;
    assert!(forest.pending.is_empty(), "{:?}", problems(forest));
    let finish = forest.query("finish");
    let [a, b] = finish.leaves.as_slice() else {
        panic!("{finish:?}")
    };
    let a = &forest.instances[a.instance];
    let b = &forest.instances[b.instance];
    assert_eq!(a.input.global.state, b.input.global.state);
    let arrival = |exit: &Instance| {
        let setup = exit.predecessor.as_ref().unwrap().predecessor;
        forest.instances[setup].predecessor.as_ref().unwrap()
    };
    let a = arrival(a);
    let b = arrival(b);
    assert_eq!(a.predecessor, b.predecessor);
    assert_ne!(a.edge.arm, b.edge.arm);
    assert_eq!(a.edge.target, b.edge.target);
    assert!(Arc::ptr_eq(&a.input, &b.input));
    assert!(!a.output.guards.is_empty());
    assert!(!b.output.guards.is_empty());
    for arrival in [a, b] {
        let zero = eq(
            predicate(&arrival.output.global.original["packet_0"]),
            bits64(0, 8),
        );
        proves(
            &arrival.output.global,
            if arrival.edge.arm == Arm::Taken {
                zero
            } else {
                not(zero)
            },
        );
    }
    assert!(
        a.output.mapping.iter().any(|(native, symbol)| {
            !a.input.i.contains(native) && b.output.mapping.get(native) == Some(symbol)
        }),
        "the condition was evaluated once before Isla split the two arms"
    );
}

#[test]
fn dynamic_offset_preserves_original_byte_dependence_through_exit() {
    let machine = ebpf::tests::dynamic_offset_elf();
    let limits = Limits {
        packet_capacity: 16,
        ..Limits::default()
    };
    let pins = BTreeMap::from([("packet_length".into(), 16)]);
    let analysis = analyze_xdp(&machine, &limits, Some(&pins)).unwrap();
    let forest = &analysis.forest;
    assert!(forest.pending.is_empty(), "{:?}", problems(forest));
    let finish = forest.query("finish");
    let [leaf] = finish.leaves.as_slice() else {
        panic!("{finish:?}")
    };
    let read = &forest.instances[leaf.instance];
    let access = read
        .accesses
        .iter()
        .find(|access| access.instruction == 64)
        .unwrap();
    assert_eq!(
        (access.object, access.constant_offset),
        (ObjectId::Packet, 8)
    );
    assert_eq!(access.variable_offset[0].register, 2);
    let reads = forest.query("packet_read");
    let occurrence = reads
        .leaves
        .iter()
        .find_map(|&leaf| {
            let occurrence = forest.occurrence(leaf)?;
            (occurrence.pc == 64).then_some(occurrence)
        })
        .expect("the indirect byte load is an external occurrence");
    let key = occurrence.key.as_ref().unwrap();
    assert_eq!(
        (occurrence.ordinal, key.object.clone(), key.width),
        (0, ebpf::LogicalObject::Packet, 1)
    );
    let at_read = &occurrence.relation.global;
    let byte_at_read = |i| predicate(&at_read.original[&format!("packet_{i}")]);
    let low = Expression::Extract(0, 0, Box::new(byte_at_read(0)));
    let first = eq(low, bits64(0, 1));
    proves(
        at_read,
        eq(
            predicate(&key.start),
            Expression::Ite(
                Box::new(first.clone()),
                Box::new(bits64(8, 64)),
                Box::new(bits64(9, 64)),
            ),
        ),
    );
    let value = predicate(&occurrence.event.fields["value"]);
    proves(
        at_read,
        eq(
            value,
            Expression::ZeroExtend(
                56,
                Box::new(Expression::Ite(
                    Box::new(first),
                    Box::new(byte_at_read(8)),
                    Box::new(byte_at_read(9)),
                )),
            ),
        ),
    );
    assert_eq!(read.output.o.len(), read.output.p.len());
    assert!(!read.output.p.is_empty());
    assert!(
        read.output
            .p
            .values()
            .all(|p| p.variables().iter().all(|v| read.input.i.contains(v)))
    );
    let global = &read.output.global;
    for (&output, expression) in &read.output.p {
        proves(global, eq(Expression::Var(output), expression.clone()));
    }
    let byte = |i| Box::new(predicate(&global.original[&format!("packet_{i}")]));
    let low = Expression::Extract(0, 0, byte(0));
    let action = predicate(&forest.observation(*leaf).unwrap().fields["action"]);
    let select = Expression::Ite(Box::new(eq(low, bits64(0, 1))), byte(8), byte(9));
    proves(
        global,
        eq(action.clone(), Expression::ZeroExtend(56, Box::new(select))),
    );
    for i in [8, 9] {
        let wrong = eq(action.clone(), Expression::ZeroExtend(56, byte(i)));
        assert!(matches!(global.check(&not(wrong)).unwrap(), SmtResult::Sat));
    }
    let short = BTreeMap::from([("packet_length".into(), 9)]);
    let short = analyze_xdp(&machine, &limits, Some(&short)).unwrap();
    assert!(
        short.forest.pending.is_empty(),
        "{:?}",
        problems(&short.forest)
    );
    assert!(
        short
            .forest
            .instances
            .iter()
            .all(|node| node.accesses.iter().all(|a| a.instruction != 64))
    );
}

#[test]
fn map_helper_and_read_keep_order_and_symbolic_packet_key() {
    let machine = ebpf::tests::map_lookup_elf_with_observations(false, true);
    let limits = Limits {
        packet_capacity: 4,
        ..Limits::default()
    };
    let pins = BTreeMap::from([("packet_length".into(), 4)]);
    let analysis = analyze_xdp(&machine, &limits, Some(&pins)).unwrap();
    let forest = &analysis.forest;
    assert!(forest.pending.is_empty(), "{:?}", problems(forest));
    let source = &analysis.graph.sources[&48];
    assert_eq!(
        source.ir.iter().map(|step| step.pc).collect::<Vec<_>>(),
        [48, 56, 72, 80]
    );
    assert!(
        source
            .candidates
            .iter()
            .any(|site| site.pc == 72 && site.helper)
    );
    let calls = forest.query("helper_call");
    let lookups = forest.query("map_lookup");
    let reads = forest.query("map_read");
    let key_reads =
        forest.query_where(|_, event| event.pc == 72 && event.event.kind == "packet_read");
    assert_eq!(calls.leaves.len(), 1);
    assert_eq!(key_reads.leaves.len(), 1);
    assert_eq!(lookups.leaves.len(), 2);
    assert_eq!(reads.leaves.len(), 1);
    let call = forest.occurrence(calls.leaves[0]).unwrap();
    let key_read = forest.occurrence(key_reads.leaves[0]).unwrap();
    assert_eq!(call.ordinal, 0);
    assert_eq!(key_read.ordinal, 1);
    let helper = call.helper.as_ref().unwrap();
    assert_eq!(helper.id, 1);
    assert_eq!(helper.arg_width, 64);
    assert_eq!(helper.frame_bytes.len(), 512);
    let bindings = helper.register_bindings.as_ref().unwrap();
    assert!(matches!(bindings[0], ebpf::Register::Map(_)));
    assert!(
        matches!(bindings[1], ebpf::Register::Pointer(ref pointer) if pointer.object == ObjectId::Packet)
    );
    assert!(
        matches!(bindings[5], ebpf::Register::Pointer(ref pointer) if pointer.object == ObjectId::Stack)
    );
    assert_eq!(key_read.key.as_ref().unwrap().width, 4);
    for prefix in [call, key_read] {
        let global = &prefix.relation.global;
        let active = predicate(&global.original["map_present_0"]);
        for present in [0, 1] {
            assert!(matches!(
                global
                    .check(&eq(active.clone(), bits64(present, 1)))
                    .unwrap(),
                SmtResult::Sat
            ));
        }
    }
    for &lookup in &lookups.leaves {
        let node = &forest.instances[lookup.instance];
        let occurrence = forest.occurrence(lookup).unwrap();
        assert_eq!(occurrence.ordinal, 2);
        let history = forest.history(lookup).unwrap();
        assert_eq!(
            &history[history.len() - 3..],
            &[call.reference, key_read.reference, lookup]
        );
        let event = &occurrence.event;
        match as_u64(&event.fields["hit"]) {
            Some(0) => assert!(matches!(
                node.output.global.register_binding(0),
                Some(ebpf::Register::Scalar(Some(0)))
            )),
            Some(1) => assert!(
                matches!(node.output.global.register_binding(0), Some(ebpf::Register::Pointer(pointer)) if matches!(pointer.object, ObjectId::MapValue(_)))
            ),
            hit => panic!("invalid lookup result {hit:?}"),
        }
        let program = &forest.program.sources[&node.source];
        let projection = program.project(&node.factors).unwrap();
        let helper = projection
            .p
            .iter()
            .find(|factor| factor.choice.pc == 72)
            .unwrap();
        let case = &program
            .factors
            .iter()
            .find(|step| step.instruction.pc == 72)
            .unwrap()
            .relation
            .as_ref()
            .unwrap()
            .cases[&helper.choice.case];
        assert!(helper.native.reads.keys().any(|&slot| slot.array
            && slot.width == 1
            && case.entity(slot) == Some("xdp_stack_initialized")));
        let global = &occurrence.relation.global;
        for relation in [&node.input.global, global, &node.output.global] {
            assert_eq!(relation.state.len(), source.interface.entities.len());
            for entity in source.interface.entities {
                assert!(relation.state.contains_key(entity), "missing {entity}");
            }
        }
        let dirty = "ebpf_dirty_gprs";
        assert_eq!(
            crate::whole_model::as_u64(&node.input.global.state[dirty]),
            Some(0x338)
        );
        assert_eq!(
            crate::whole_model::as_u64(&global.state[dirty]),
            Some(0x338)
        );
        assert_eq!(
            crate::whole_model::as_u64(&node.output.updates[dirty]),
            Some(0x23e)
        );
        assert!(!node.successors.is_empty());
        for &successor in &node.successors {
            let next = &forest.instances[successor];
            assert!(Arc::ptr_eq(
                &node.output.global.state[dirty],
                &next.input.global.state[dirty]
            ));
        }
        let r8 = |global: &GlobalRelation| -> Option<u64> {
            let Value::Vector(registers) = global.state["xdp_regs"].as_ref() else {
                panic!("missing Sail register vector")
            };
            crate::whole_model::as_u64(&registers[8])
        };
        assert_eq!(r8(global), r8(&node.input.global));
        assert_ne!(r8(global), Some(41));
        assert_eq!(r8(&node.output.global), Some(41));
        let bytes = (0..4)
            .rev()
            .map(|i| predicate(&global.original[&format!("packet_{i}")]));
        let key = bytes
            .reduce(|hi, lo| Expression::Concat(Box::new(hi), Box::new(lo)))
            .unwrap();
        proves(global, eq(predicate(&event.fields["key"]), key.clone()));
        proves(
            &key_read.relation.global,
            eq(predicate(&key_read.event.fields["value"]), key),
        );
    }
    let history = forest.history(reads.leaves[0]).unwrap();
    assert!(history.iter().any(|event| calls.leaves.contains(event)));
    assert!(history.iter().any(|event| lookups.leaves.contains(event)));
}

#[test]
fn stack_key_read_requires_all_bytes_and_uses_the_saved_value() {
    let limits = Limits {
        packet_capacity: 1,
        ..Limits::default()
    };
    let pins = BTreeMap::from([("packet_length".into(), 1)]);
    for (store, initialized) in [(None, 0), (Some(0x73), 1), (Some(0x63), 4)] {
        let machine = ebpf::tests::stack_key_elf(store);
        let analysis = analyze_xdp(&machine, &limits, Some(&pins)).unwrap();
        let forest = &analysis.forest;
        let calls = forest.query("helper_call");
        let results = forest.query("map_lookup");
        let frame = if initialized == 4 {
            assert!(forest.pending.is_empty(), "{:?}", problems(forest));
            assert_eq!(calls.leaves.len(), 1);
            assert_eq!(results.leaves.len(), 2);
            for reference in results.leaves {
                let occurrence = forest.occurrence(reference).unwrap();
                let read = occurrence.helper_read.as_ref().unwrap();
                assert_eq!(read.key.object, ebpf::LogicalObject::Stack);
                assert_eq!(read.key.width, 4);
                let global = &occurrence.relation.global;
                let byte = predicate(&global.original["packet_0"]);
                let expected = Expression::Bvadd(
                    Box::new(Expression::ZeroExtend(24, Box::new(byte.clone()))),
                    Box::new(bits64(1, 32)),
                );
                proves(global, eq(predicate(&read.value), expected.clone()));
                proves(
                    global,
                    eq(predicate(&occurrence.event.fields["key"]), expected),
                );
                proves(
                    global,
                    Expression::Or(
                        Box::new(not(eq(byte, bits64(255, 8)))),
                        Box::new(eq(predicate(&read.value), bits64(256, 32))),
                    ),
                );
            }
            forest
                .occurrence(calls.leaves[0])
                .unwrap()
                .helper
                .as_ref()
                .unwrap()
        } else {
            assert!(forest.pending.is_empty(), "{:?}", problems(forest));
            let [call] = calls.leaves.as_slice() else {
                panic!("expected one invoked helper before the fault");
            };
            assert!(results.leaves.is_empty());
            assert!(forest.query("finish").leaves.is_empty());
            let instance = &forest.instances[call.instance];
            assert!(instance.terminated);
            assert_eq!(
                instance.fault.as_ref().unwrap().kind,
                "runtime_uninitialized_stack"
            );
            let invocation = forest.occurrence(*call).unwrap();
            assert!(invocation.helper_read.is_none());
            invocation.helper.as_ref().unwrap()
        };
        assert_eq!(frame.frame_bytes.len(), 512);
        let mask = frame.frame_initialized.as_ref().unwrap();
        for (index, byte) in mask.iter().enumerate() {
            let expected = u64::from((508..508 + initialized).contains(&index));
            assert_eq!(
                as_u64(byte),
                Some(expected),
                "byte {index}, store {store:?}"
            );
        }
    }
}

#[test]
fn partial_stack_overwrite_and_later_reuse_keep_the_captured_business_key() {
    let limits = Limits {
        packet_capacity: 1,
        ..Limits::default()
    };
    // The guarded run covers both lookup outcomes. The pinned hit places
    // lookup and dereference within one source to check the internal edge.
    let length = BTreeMap::from([("packet_length".into(), 1)]);
    let mut hit = length.clone();
    hit.extend([
        ("packet_0".into(), 0),
        ("map_present_0".into(), 1),
        ("map_key_0".into(), 0x1201),
        ("map_present_1".into(), 0),
    ]);
    for (guarded, pins) in [(true, length), (false, hit)] {
        let machine = ebpf::tests::stack_key_overwrite_elf(guarded);
        let analysis = analyze_xdp(&machine, &limits, Some(&pins)).unwrap();
        let forest = &analysis.forest;
        assert!(forest.pending.is_empty(), "{:?}", problems(forest));
        assert_eq!(forest.query("packet_write").leaves.len(), 1);
        let read = forest.query("map_read");
        let [leaf] = read.leaves.as_slice() else {
            panic!("{read:?}")
        };
        let read = forest.occurrence(*leaf).unwrap();
        let instance = &forest.instances[read.reference.instance];
        let program = &forest.program.sources[&instance.source];
        let projection = program.project(&instance.factors).unwrap();
        let factor = projection
            .p
            .iter()
            .find(|factor| factor.choice.pc == 136)
            .unwrap();
        let pointer_write = if guarded {
            None
        } else {
            Some(
                instance
                    .factors
                    .iter()
                    .copied()
                    .find(|choice| choice.pc == 112)
                    .unwrap(),
            )
        };
        for field in [LookupField::Result, LookupField::BusinessKey] {
            let (&slot, binding) = factor.bindings.iter().find(|(_, binding)| {
            matches!(binding, ReachingDefinition::Lookup { operand, .. } if operand.field == field)
        }).unwrap();
            assert_eq!(
                *binding,
                ReachingDefinition::Lookup {
                    operand: LookupOperand { register: 0, field },
                    pointer_write
                }
            );
            assert!(!projection.i.contains(&slot));
        }
        let ebpf::LogicalObject::MapValue { business_key, .. } = &read.key.as_ref().unwrap().object
        else {
            panic!("the lookup's value object must retain its business key")
        };
        let global = &read.relation.global;
        let original = predicate(&global.original["packet_0"]);
        let increment = Expression::Bvadd(Box::new(original), Box::new(bits64(1, 8)));
        let expected = Expression::Concat(Box::new(bits64(0x12, 24)), Box::new(increment));
        proves(global, eq(predicate(business_key), expected));
        proves(
            global,
            not(eq(predicate(business_key), bits64(0x00200400, 32))),
        );
        let Value::Vector(bytes) = global.state["xdp_stack"].as_ref() else {
            panic!("missing stack")
        };
        assert_eq!(
            bytes[1020..].iter().map(as_u64).collect::<Vec<_>>(),
            [Some(0), Some(4), Some(0x20), Some(0)]
        );
    }
}

#[test]
fn a_packet_bounds_fault_commits_no_write_and_preserves_the_prefix() {
    let machine = ebpf::tests::elf(&[(0x61, 0x16, 0, 0), (0x72, 0x06, 0, 7), (0x95, 0, 0, 0)]);
    let limits = Limits {
        packet_capacity: 1,
        ..Limits::default()
    };
    let pins = BTreeMap::from([("packet_length".into(), 0)]);
    let analysis = analyze_xdp(&machine, &limits, Some(&pins)).unwrap();
    let forest = &analysis.forest;
    assert!(forest.pending.is_empty());
    assert!(forest.query("packet_write").leaves.is_empty());
    assert!(forest.query("runtime_packet_bounds").leaves.is_empty());
    assert!(forest.query("finish").leaves.is_empty());
    let [instance] = forest.instances.as_slice() else {
        panic!("expected a single faulting path")
    };
    assert_eq!(
        instance.fault.as_ref().unwrap().kind,
        "runtime_packet_bounds"
    );
    assert!(instance.terminated);
    assert_eq!(instance.accesses.len(), 1);
    assert_eq!(forest.query("context_read").leaves.len(), 1);
    assert!(Arc::ptr_eq(
        &instance.input.global.state["xdp_packet"],
        &instance.output.global.state["xdp_packet"]
    ));
}

#[test]
fn a_disjoint_symbolic_stack_store_preserves_a_spilled_pointer() {
    // A one-byte update at -16 or -15 cannot touch the saved R6 at [-8, 0).
    let machine = ebpf::tests::elf(&[
        (0xb7, 0, 0, 2),
        (0x61, 0x16, 0, 0),
        (0x61, 0x17, 4, 0),
        (0xbf, 0x62, 0, 0),
        (0x07, 0x02, 0, 1),
        (0x2d, 0x72, 9, 0),
        (0x7b, 0x6a, -8, 0),
        (0x71, 0x62, 0, 0),
        (0x57, 0x02, 0, 1),
        (0xbf, 0xa3, 0, 0),
        (0x07, 0x03, 0, -16),
        (0x0f, 0x23, 0, 0),
        (0x72, 0x03, 0, 7),
        (0x79, 0xa4, -8, 0),
        (0x71, 0x40, 0, 0),
        (0x95, 0, 0, 0),
    ]);
    let limits = Limits {
        packet_capacity: 1,
        ..Limits::default()
    };
    let pins = BTreeMap::from([("packet_length".into(), 1)]);
    let analysis = analyze_xdp(&machine, &limits, Some(&pins)).unwrap();
    let forest = &analysis.forest;
    assert!(forest.pending.is_empty(), "{:?}", problems(forest));
    let finish = forest.query("finish");
    let [leaf] = finish.leaves.as_slice() else {
        panic!("{finish:?}")
    };
    let terminal = forest.occurrence(*leaf).unwrap();
    let global = &terminal.relation.global;
    let returned = predicate(&terminal.event.fields["action"]);
    proves(
        global,
        eq(
            returned,
            Expression::ZeroExtend(56, Box::new(predicate(&global.original["packet_0"]))),
        ),
    );
}

#[test]
fn a_symbolic_partial_store_only_changes_the_overlapping_byte() {
    // p[1+(p[0]&1)] = 0x5a, then read the two-byte interval p[1..3). Both
    // offsets remain reachable under the same source relation.
    let machine = ebpf::tests::elf(&[
        (0xb7, 0, 0, 2),
        (0x61, 0x16, 0, 0),
        (0x61, 0x17, 4, 0),
        (0xbf, 0x62, 0, 0),
        (0x07, 0x02, 0, 3),
        (0x2d, 0x72, 6, 0),
        (0x71, 0x62, 0, 0),
        (0x57, 0x02, 0, 1),
        (0xbf, 0x63, 0, 0),
        (0x0f, 0x23, 0, 0),
        (0x72, 0x03, 1, 0x5a),
        (0x69, 0x60, 1, 0),
        (0x95, 0, 0, 0),
    ]);
    let limits = Limits {
        packet_capacity: 3,
        ..Limits::default()
    };
    let pins = BTreeMap::from([("packet_length".into(), 3)]);
    let analysis = analyze_xdp(&machine, &limits, Some(&pins)).unwrap();
    let forest = &analysis.forest;
    assert!(forest.pending.is_empty(), "{:?}", problems(forest));
    let read = forest.query_where(|_, occurrence| occurrence.pc == 88);
    let [leaf] = read.leaves.as_slice() else {
        panic!("{read:?}")
    };
    let read = forest.occurrence(*leaf).unwrap();
    assert_eq!(read.key.as_ref().unwrap().width, 2);
    let instance = &forest.instances[read.reference.instance];
    let program = &forest.program.sources[&instance.source];
    let projection = program.project(&instance.factors).unwrap();
    let mut writes = projection.memory_writes();
    let (store, interval) = writes.next().expect("one logical byte store");
    assert!(writes.next().is_none());
    assert_eq!(store.pc, 80);
    assert_eq!(interval.key.object, ebpf::LogicalObject::Packet);
    assert_eq!(interval.key.width, 1);
    let factor = projection
        .p
        .iter()
        .find(|factor| factor.choice.pc == 88)
        .unwrap();
    let case = &program
        .factors
        .iter()
        .find(|step| step.instruction.pc == 88)
        .unwrap()
        .relation
        .as_ref()
        .unwrap()
        .cases[&factor.choice.case];
    let (&packet, _) = factor
        .native
        .reads
        .iter()
        .find(|(slot, _)| case.entity(**slot) == Some("xdp_packet"))
        .unwrap();
    assert_eq!(factor.bindings[&packet], ReachingDefinition::Write(store));
    let write = forest.query("packet_write");
    let [write] = write.leaves.as_slice() else {
        panic!("{write:?}")
    };
    let write = forest.occurrence(*write).unwrap();
    assert_eq!(write.key.as_ref().unwrap().width, 1);
    let global = &read.relation.global;
    let bit = Expression::Extract(0, 0, Box::new(predicate(&global.original["packet_0"])));
    let concat = |hi, lo| Expression::Concat(Box::new(hi), Box::new(lo));
    let byte = bits64(0x5a, 8);
    for (which, pair) in [
        (
            0,
            concat(predicate(&global.original["packet_2"]), byte.clone()),
        ),
        (1, concat(byte, predicate(&global.original["packet_1"]))),
    ] {
        let condition = eq(bit.clone(), bits64(which, 1));
        assert!(matches!(global.check(&condition).unwrap(), SmtResult::Sat));
        let expected = eq(
            predicate(&read.event.fields["value"]),
            Expression::ZeroExtend(48, Box::new(pair)),
        );
        proves(
            global,
            Expression::Or(Box::new(not(condition)), Box::new(expected)),
        );
    }
}

#[test]
fn one_observation_prefix_is_shared_before_two_helper_outcomes() {
    let machine = ebpf::tests::map_lookup_elf_with_observations(true, false);
    let limits = Limits {
        packet_capacity: 4,
        ..Limits::default()
    };
    let pins = BTreeMap::from([("packet_length".into(), 4)]);
    let analysis = analyze_xdp(&machine, &limits, Some(&pins)).unwrap();
    let forest = &analysis.forest;
    assert!(forest.pending.is_empty(), "{:?}", problems(forest));
    assert_eq!(analysis.graph.tasks[&48].candidates, [48, 80]);
    let writes = forest.query("packet_write");
    let [write] = writes.leaves.as_slice() else {
        panic!("{writes:?}");
    };
    let lookups = forest.query("map_lookup");
    assert_eq!(lookups.leaves.len(), 2);
    let first = &forest.instances[lookups.leaves[0].instance];
    let second = &forest.instances[lookups.leaves[1].instance];
    assert!(Arc::ptr_eq(&first.input, &second.input));
    assert!(Arc::ptr_eq(&first.observations[0], &second.observations[0]));
    let prefix = forest.occurrence(*write).unwrap();
    let prefix_history = forest.history(*write).unwrap();
    assert_eq!(prefix_history.last(), Some(write));
    for lookup in lookups.leaves {
        let node = &forest.instances[lookup.instance];
        assert!(forest.history(lookup).unwrap().starts_with(&prefix_history));
        let occurrence = forest.occurrence(lookup).unwrap();
        assert!(prefix.relation.guards.len() < occurrence.relation.guards.len());
        for (id, symbol) in &prefix.relation.mapping {
            assert_eq!(node.output.mapping.get(id), Some(symbol));
            assert_eq!(occurrence.relation.mapping.get(id), Some(symbol));
        }
        let (native, symbol) = occurrence
            .relation
            .mapping
            .iter()
            .find(|(native, _)| !prefix.relation.mapping.contains_key(native))
            .expect("helper introduced a native variable after the store");
        let var = || Box::new(Exp::Var(*symbol));
        let query = Exp::Eq(var(), var());
        assert!(matches!(
            occurrence.relation.global.check_scoped(&query).unwrap(),
            SmtResult::Sat
        ));
        assert!(
            prefix.relation.global.check_scoped(&query).is_err(),
            "helper symbol {native} did not exist at the store"
        );
        let key = predicate(&occurrence.event.fields["key"]);
        proves(
            &occurrence.relation.global,
            eq(Expression::Extract(7, 0, Box::new(key)), bits64(0x33, 8)),
        );
    }
    let finish = forest.query("finish");
    assert_eq!(finish.leaves.len(), 2);
    for leaf in finish.leaves {
        assert!(forest.history(leaf).unwrap().starts_with(&prefix_history));
    }
}

#[test]
fn step_budget_inside_a_source_keeps_the_last_completed_state() {
    let machine = ebpf::tests::map_lookup_elf_with_observations(true, false);
    let limits = Limits {
        packet_capacity: 4,
        max_steps: 7,
        ..Limits::default()
    };
    let pins = BTreeMap::from([("packet_length".into(), 4)]);
    let forest = analyze_xdp(&machine, &limits, Some(&pins)).unwrap().forest;
    let [pending] = forest.pending.as_slice() else {
        panic!("{:?}", problems(&forest));
    };
    assert!(pending.detail.contains("step budget"));
    let instance = &forest.instances[pending.instance.unwrap()];
    assert_eq!(instance.source, 48);
    let [store] = instance.observations.as_slice() else {
        panic!("expected the store before the cutoff");
    };
    assert_eq!(store.event.kind, "packet_write");
    let global = &pending.condition.global;
    assert_eq!(
        crate::whole_model::as_u64(&global.state["xdp_pc"]),
        Some(56)
    );
    let Value::Vector(packet) = global.state["xdp_packet"].as_ref() else {
        panic!("missing Sail packet vector");
    };
    assert_eq!(crate::whole_model::as_u64(&packet[0]), Some(0x33));
    assert!(Arc::ptr_eq(global, &instance.output.global));
    assert!(Arc::ptr_eq(
        &global.original,
        &store.relation.global.original
    ));
    assert!(matches!(
        global.check(&Expression::Bool(true)).unwrap(),
        SmtResult::Sat
    ));
}

#[test]
fn released_xpost_objects_feed_the_same_queryable_forest() {
    let limits = Limits {
        packet_capacity: 82,
        ..Limits::default()
    };
    for (name, machine, expected_writes) in ebpf::tests::xpost_objects() {
        let pins = ebpf::tests::xpost_pins(name);
        let analysis = analyze_xdp(machine, &limits, Some(&pins)).unwrap();
        let forest = &analysis.forest;
        assert!(forest.pending.is_empty(), "{name}: {:?}", problems(forest));
        let writes = forest.query("packet_write");
        let finish = forest.query("finish");
        assert_eq!(writes.leaves.len(), expected_writes, "{name}");
        let [leaf] = finish.leaves.as_slice() else {
            panic!("{name}: {finish:?}")
        };
        let history = forest.history(*leaf).unwrap();
        assert_eq!(history.last(), Some(leaf));
        assert_eq!(
            history
                .iter()
                .filter(|event| writes.leaves.contains(event))
                .count(),
            expected_writes,
            "{name}"
        );
        let occurrence = forest.occurrence(*leaf).unwrap();
        proves(
            &occurrence.relation.global,
            eq(predicate(&occurrence.event.fields["action"]), bits64(3, 64)),
        );
        let map_events: Vec<_> = history
            .iter()
            .map(|&event| forest.observation(event).unwrap().kind)
            .filter(|kind| {
                matches!(
                    *kind,
                    "helper_call" | "map_lookup" | "map_read" | "map_write"
                )
            })
            .collect();
        if name == "just_tx" {
            assert_eq!(
                map_events,
                ["helper_call", "map_lookup", "map_read", "map_write"],
                "{name}"
            );
        } else {
            assert!(map_events.is_empty(), "{name}: {map_events:?}");
        }
    }
}

fn problems(forest: &Forest) -> Vec<(&str, u64)> {
    forest
        .pending
        .iter()
        .map(|pending| (pending.detail.as_str(), pending.location))
        .collect()
}
