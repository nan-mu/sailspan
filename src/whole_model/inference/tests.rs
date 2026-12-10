use super::*;
use crate::whole_model::ebpf::{Direction, ObjectId, PointerOrigin, tests::same_store_elf};
use isla_lib::{bitvector::BV, smt::smtlib::bits64};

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
                assert_eq!(node.observations[0].kind, "packet_write");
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
            .any(|edge| edge.source == 72 && edge.arm == Arm::Jump)
    );
    assert_eq!(analysis.graph.sources[&112].ir.len(), 1);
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
        assert_eq!(node.source, 112);
        let writes: Vec<_> = forest
            .history(leaf)
            .unwrap()
            .into_iter()
            .filter(|event| a.leaves.contains(event))
            .collect();
        let n = writes.len();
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
        (0x95, 0, 0, 0),    // PC 64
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
    let exit = &forest.instances[leaf.instance];
    let read = &forest.instances[exit.predecessor.as_ref().unwrap().predecessor];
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
    assert_eq!(read.output.o.len(), read.output.p.len());
    assert!(!read.output.p.is_empty());
    assert!(
        read.output
            .p
            .values()
            .all(|p| p.variables().iter().all(|v| read.input.i.contains(v)))
    );
    let global = &exit.output.global;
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
    let machine = ebpf::tests::map_lookup_elf();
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
        [48, 56, 72]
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
    assert!(!calls.leaves.is_empty());
    assert_eq!(calls.leaves.len(), lookups.leaves.len());
    assert_eq!(reads.leaves.len(), 1);
    for (&call, &lookup) in calls.leaves.iter().zip(&lookups.leaves) {
        assert_eq!(call.instance, lookup.instance);
        assert_eq!(call.event + 1, lookup.event);
        let node = &forest.instances[lookup.instance];
        let event = &node.observations[lookup.event];
        let global = &node.output.global;
        let bytes = (0..4)
            .rev()
            .map(|i| predicate(&global.original[&format!("packet_{i}")]));
        let key = bytes
            .reduce(|hi, lo| Expression::Concat(Box::new(hi), Box::new(lo)))
            .unwrap();
        proves(global, eq(predicate(&event.fields["key"]), key));
        assert_eq!(
            node.observations[call.event].fields["key"],
            event.fields["key"]
        );
    }
    let history = forest.history(reads.leaves[0]).unwrap();
    assert!(history.iter().any(|event| calls.leaves.contains(event)));
    assert!(history.iter().any(|event| lookups.leaves.contains(event)));
}

fn problems(forest: &Forest) -> Vec<(&str, u64)> {
    forest
        .pending
        .iter()
        .map(|pending| (pending.detail.as_str(), pending.location))
        .collect()
}
