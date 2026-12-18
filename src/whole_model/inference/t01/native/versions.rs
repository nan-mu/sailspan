//! Resolve each formal read at its own arrival or migration, including
//! the pre-clobber call and the last writer of every byte of the key.
use super::*;
use oracle::same_global;

fn same(global: &GlobalRelation, label: &str, actual: &Value, expected: &Value) {
    if actual == expected {
        return;
    }
    let diff = Exp::Neq(
        Box::new(value_smt(actual).unwrap()),
        Box::new(value_smt(expected).unwrap()),
    );
    let ctx = smt::Context::new(smt::Config::new());
    let mut solver = Solver::from_checkpoint(&ctx, global.checkpoint().clone());
    match solver.check_sat_with(&diff, SourceLoc::unknown()) {
        SmtResult::Unsat => (),
        SmtResult::Sat => panic!(
            "#94 {label} expected {expected:?} got {actual:?}, witness {:?}",
            smt::Model::new(&solver)
        ),
        SmtResult::Unknown => panic!("#94 {label} unknown {diff:?}"),
    }
}

fn regs(global: &GlobalRelation) -> &[Value] {
    let Value::Vector(values) = global.state["xdp_regs"].as_ref() else {
        panic!("#94 GPRs")
    };
    values
}

fn entry(input: &InputRelation, field: Field, slots: &Slots, label: &str) {
    let global = &input.global;
    let value = input
        .operand_value(operand(field, slots))
        .unwrap_or_else(|| panic!("#94 {label} missing {field:?}"));
    let expected = match field {
        RESULT | BUSINESS => {
            let Some(Register::Pointer(pointer)) = global.register_binding(0) else {
                panic!("#94 {label} V pointer")
            };
            let PointerOrigin::Lookup {
                instruction,
                key,
                result,
            } = pointer.origin.as_ref()
            else {
                panic!("#94 {label} origin")
            };
            assert_eq!(
                (*instruction, pointer.object),
                (pc(26), ObjectId::MapValue(1))
            );
            if field == RESULT { result } else { key }
        }
        Field(name, Some(i), ..) => {
            let Value::Vector(values) = global.state[name].as_ref() else {
                panic!("#94 {label} expected vector {name}");
            };
            &values[i]
        }
        _ => global.state[field.0].as_ref(),
    };
    oracle::same_value(
        global,
        value,
        expected,
        &format!("#94 {label} entry {field:?}"),
    );
    let mut symbols = Default::default();
    value.collect_symbolic_variables(&mut symbols);
    for s in symbols {
        assert!(input.i.contains(&s), "#94 {label} {field:?} unbound {s:?}");
        assert_eq!(
            input.mapping[&s], global.symbols[&s],
            "#94 {label} {field:?} wrong scope"
        );
    }
}

fn migration(forest: &Forest, slots: &Slots, node: &Instance, label: &str) {
    let Some(incoming) = &node.predecessor else {
        assert_eq!(node.source, 0);
        return;
    };
    let prior = &forest.instances[incoming.predecessor];
    let edge = oracle::direction((prior.source / 8) as usize, (node.source / 8) as usize);
    let slot = (edge.source / 8) as usize;
    let step = node.migrations.as_ref().unwrap();
    assert_eq!(step.edge, incoming.edge, "#94 {label} incoming edge");
    assert_eq!(step.edge.target, Some(node.source), "#94 {label} successor");
    check_migration(slots, step, edge, &format!("#94 {label} slot {slot}"));
    if edge.arm == Arm::Sequential {
        same_global(&prior.output.global, &node.input.global, label);
        return;
    }
    same_global(&prior.output.global, &step.input.global, label);
    same_global(&node.input.global, &step.output.global, label);
    let row = source_row(slot, false);
    for &field in row.reads {
        entry(&step.input, field, slots, label);
    }
    if slot == 20 {
        let new_i = &regs(&prior.output.global)[9];
        let n = &regs(&prior.input.global)[7];
        for (index, expected) in [(9, new_i), (7, n)] {
            let bound = step
                .input
                .operand_value(InputOperand::Frame(slots[&r(index)]))
                .unwrap();
            same(
                &step.input.global,
                &format!("{label} slot 20 R{index}"),
                bound,
                expected,
            );
        }
    }
}

fn check_access(
    label: &str,
    global: &GlobalRelation,
    access: &BoundAccess,
    row: Row,
    stack: bool,
    history_writes: usize,
) {
    let rule = row.access().unwrap();
    assert_eq!(
        (
            access.instruction,
            access.rule,
            access.width,
            access.direction
        ),
        (pc(row.slot), Some(rule), rule.width, rule.direction),
        "#94 {label}"
    );
    let (object, offset) = match row.slot {
        0 => (ObjectId::Context, 0),
        1 => (ObjectId::Context, 4),
        4 | 26 => (ObjectId::Packet, 0),
        5 => (ObjectId::Packet, 1),
        8 => (ObjectId::Packet, 4),
        15 if stack => (ObjectId::Stack, -1),
        15 => (ObjectId::Packet, 2),
        18 => (ObjectId::Packet, 3),
        22 => (ObjectId::Packet, 8),
        28 | 30 => (ObjectId::MapValue(1), 0),
        _ => unreachable!(),
    };
    assert_eq!(access.object, object, "#94 {label} slot {}", row.slot);
    let base = match object {
        ObjectId::Context => {
            assert!(matches!(
                access.origin.as_ref(),
                PointerOrigin::EntryRegister(1)
            ));
            0x2000
        }
        ObjectId::Stack => {
            assert!(matches!(
                access.origin.as_ref(),
                PointerOrigin::EntryRegister(10)
            ));
            0x4000
        }
        ObjectId::Packet => {
            assert!(matches!(
                access.origin.as_ref(),
                PointerOrigin::ContextField {
                    instruction: 0,
                    offset: 0
                }
            ));
            0x10000
        }
        ObjectId::MapValue(1) => {
            let PointerOrigin::Lookup {
                instruction,
                key,
                result,
            } = access.origin.as_ref()
            else {
                panic!("#94 {label} map origin")
            };
            assert_eq!(*instruction, pc(26));
            same(global, label, access.key.as_ref().unwrap(), key);
            same(global, label, key, &global.state[KEY.0]);
            same(global, label, result, &bv(0x9000, 64));
            0x9000
        }
        _ => unreachable!(),
    };
    let extra = i128::from(row.slot == 22 && !stack);
    // On each branch the offset at slot 22 is already determined. It
    // may be folded or retain the addition from slot 21.
    match access.variable_offset.as_slice() {
        [] => assert_eq!(
            access.constant_offset,
            Some(offset + extra),
            "#94 {label} folded offset"
        ),
        [term] if row.slot == 22 => {
            assert_eq!(access.constant_offset, Some(offset));
            assert_eq!(
                (term.instruction, term.register, term.subtract),
                (pc(21), 8, false)
            );
            same(global, label, &term.operand, &bv(extra as u64, 64));
        }
        _ => panic!("#94 {label} unexpected offset terms"),
    }
    let start = (offset + extra) as u64;
    same(global, label, &access.offset, &bv(start, 64));
    same(
        global,
        label,
        &access.base,
        &bv(start.wrapping_add(base) - rule.displacement as u64, 64),
    );
    let data = access.data.as_ref().unwrap();
    match row.slot {
        15 => same(global, label, data, &bv(7, 8)),
        18 => same(global, label, data, &bv((history_writes - 1) as u64, 8)),
        26 => assert_eq!(access.key.as_ref(), Some(data)),
        _ => (),
    }
}

fn call(forest: &Forest, node: &Instance, label: &str, stack: bool, c: usize, writes: &[usize]) {
    let [z, request, read, lookup] = node.observations.as_slice() else {
        panic!("#94 {label} H events")
    };
    assert_eq!(
        [
            (z.pc, z.event.kind),
            (request.pc, request.event.kind),
            (read.pc, read.event.kind),
            (lookup.pc, lookup.event.kind)
        ],
        [
            (pc(22), "packet_read"),
            (pc(26), "helper_call"),
            (pc(26), "packet_read"),
            (pc(26), "map_lookup")
        ]
    );
    let global = &request.relation.global;
    assert_eq!(request.event.fields["helper_id"], bv(1, 64));
    same(global, label, &regs(global)[1], &bv(0x8000, 64));
    same(global, label, &regs(global)[2], &bv(0x10000, 64));
    assert!(
        matches!(global.register_binding(1), Some(Register::Map(1))),
        "#94 {label} R1"
    );
    let Some(Register::Pointer(packet)) = global.register_binding(2) else {
        panic!("#94 {label} R2")
    };
    assert_eq!(packet.object, ObjectId::Packet);
    assert!(matches!(
        packet.origin.as_ref(),
        PointerOrigin::ContextField {
            instruction: 0,
            offset: 0
        }
    ));
    assert_eq!(packet.constant, 0);
    assert!(packet.terms.is_empty() && !packet.packet_end);
    let projected = forest.helper_key_projections(request.reference).unwrap();
    let [key] = projected else {
        panic!("#94 {label} key projections")
    };
    let prefix = &key.relation.global;
    assert_eq!(key.map_id, bv(1, 64));
    assert_eq!(key.read.key.object, LogicalObject::Packet);
    assert_eq!(key.read.key.width, 4);
    same(prefix, label, &key.read.key.start, &bv(0, 64));
    assert_eq!(read.key.as_ref(), Some(&key.read.key));
    assert_eq!(read.event.fields["value"], key.read.value);
    assert_eq!(lookup.event.fields["key"], key.read.value);
    assert_eq!(lookup.event.fields["map_id"], key.map_id);

    let output = &node.output.global;
    let result = &regs(output)[0];
    same(output, label, result, &output.state[PTR.0]);
    same(output, label, &output.state[KEY.0], &key.read.value);
    if lookup.event.fields["hit"] == bv(1, 8) {
        let Some(Register::Pointer(pointer)) = output.register_binding(0) else {
            panic!("#94 {label} missing return binding")
        };
        assert_eq!(pointer.object, ObjectId::MapValue(1));
        let PointerOrigin::Lookup {
            instruction,
            key: captured,
            result: address,
        } = pointer.origin.as_ref()
        else {
            panic!("#94 {label} missing lookup origin")
        };
        assert_eq!(*instruction, request.pc);
        same(output, label, captured, &key.read.value);
        same(output, label, address, result);
        same(output, label, result, &bv(0x9000, 64));
    } else {
        assert!(matches!(
            output.register_binding(0),
            Some(Register::Scalar(Some(0)))
        ));
        same(output, label, result, &bv(0, 64));
    }
    let history = forest.read_history(request.reference).unwrap();
    let [history] = history.as_slice() else {
        panic!("#94 {label} read history")
    };
    assert_eq!(history.key, key.read.key);
    assert_eq!(history.value, &key.read.value);
    let expected = [None, None, (!stack).then_some(c), writes.last().copied()];
    for (j, producer) in expected.into_iter().enumerate() {
        let sources = history.byte_sources(j as u8).unwrap();
        let mut source = None;
        for item in sources {
            match item {
                ByteSource::Entry => {
                    source = Some(None);
                    break;
                }
                ByteSource::Write {
                    instance,
                    access,
                    byte,
                    matches,
                } => {
                    if prefix.check(&matches).unwrap() == SmtResult::Unsat {
                        continue;
                    }
                    assert_eq!(
                        prefix.check(&Exp::Not(Box::new(matches))).unwrap(),
                        SmtResult::Unsat
                    );
                    assert_eq!(byte, 0);
                    let writer = &forest.instances[instance];
                    let [write] = writer.accesses.as_slice() else {
                        panic!("#94 {label} expected one write")
                    };
                    assert_eq!(access.file_offset, write.file_offset);
                    assert_eq!(access.memory_key(), write.memory_key());
                    assert_eq!(access.data, write.data);
                    check_access(
                        label,
                        &writer.output.global,
                        access,
                        source_row((writer.source / 8) as usize, stack),
                        stack,
                        writes.len(),
                    );
                    source = Some(Some(instance));
                    break;
                }
            }
        }
        assert_eq!(source, Some(producer), "#94 {label} key byte {j} producer");
        let expected = match (j, producer) {
            (2, Some(_)) => bv(7, 8),
            (3, Some(_)) => bv((writes.len() - 1) as u64, 8),
            _ => prefix.original[&format!("packet_{j}")].clone(),
        };
        let diff = Exp::Neq(
            Box::new(key.read.byte(j as u8).unwrap().unwrap()),
            Box::new(value_smt(&expected).unwrap()),
        );
        assert_eq!(
            prefix.check(&diff).unwrap(),
            SmtResult::Unsat,
            "#94 {label} key byte {j} {diff:?}"
        );
    }
}

// Shared inputs survive a fork. A new definition introduced at another
// arrival cannot be borrowed, even when Isla reuses the same native ID.
fn scopes(forest: &Forest) {
    let entry = forest.entry.as_deref().unwrap();
    let Value::Symbolic(id) = entry.original["packet_length"] else {
        panic!("#94 length")
    };
    let shared = entry.symbols[&id];
    let reflexive = |s| Exp::Eq(Box::new(Exp::Var(s)), Box::new(Exp::Var(s)));
    let check_pair = |g: &GlobalRelation, current: GlobalSymbol, foreign: GlobalSymbol| {
        assert_eq!(g.check_scoped(&reflexive(current)).unwrap(), SmtResult::Sat);
        g.check_scoped(&reflexive(foreign))
            .expect_err("#94 foreign scope accepted");
    };
    // Exercise both sides even when every native ID is globally fresh.
    let descendant = &forest
        .instances
        .iter()
        .find(|node| node.terminated)
        .unwrap()
        .output
        .global;
    check_pair(
        descendant,
        shared,
        GlobalSymbol {
            scope: shared.scope ^ 1,
            ..shared
        },
    );

    let mut introduced = HashMap::new();
    let mut first = HashMap::new();
    let mut tested_siblings = false;
    let mut inspect = |g: &GlobalRelation, input: &GlobalRelation, at: (bool, usize)| {
        for value in entry.original.values() {
            for id in value.symbolic_variables() {
                assert_eq!(g.symbols[&id], entry.symbols[&id], "#94 original {id}");
            }
        }
        for (&id, &symbol) in &g.symbols {
            assert_eq!(symbol.native, id, "#94 native identity");
            if let Some(inherited) = input.symbols.get(&id) {
                assert_eq!(*inherited, symbol, "#94 rebound {id}");
                continue;
            }
            assert_eq!(
                *introduced.entry(symbol).or_insert(at),
                at,
                "#94 unrelated arrivals share {symbol:?}"
            );
            let other = *first.entry(id).or_insert(symbol);
            if !tested_siblings && symbol != other {
                check_pair(g, symbol, other);
                tested_siblings = true;
            }
        }
    };
    for node in &forest.instances {
        let input = &node.input.global;
        if let Some(step) = &node.migrations {
            // Both arms can share definitions made before selecting the edge.
            let prev = node.predecessor.as_ref().unwrap().predecessor;
            inspect(&step.output.global, &step.input.global, (true, prev));
        }
        let at = (false, node.arrival);
        inspect(&node.output.global, input, at);
        for observation in &node.observations {
            inspect(&observation.relation.global, input, at);
            for projection in forest
                .helper_key_projections(observation.reference)
                .unwrap()
            {
                inspect(&projection.relation.global, input, at);
            }
        }
    }
}

pub(super) fn check(forest: &Forest, slots: &Slots) {
    scopes(forest);
    let mut calls = BTreeSet::new();
    let mut visited = BTreeSet::new();
    for (id, node) in forest.instances.iter().enumerate() {
        let history = std::iter::successors(Some(id), |&i| {
            forest.instances[i]
                .predecessor
                .as_ref()
                .map(|p| p.predecessor)
        })
        .collect::<Vec<_>>();
        let label = format!("instance {id}, predecessors {history:?}");
        assert!(node.fault.is_none(), "#94 {label}");
        migration(forest, slots, node, &label);
        let stack = history
            .iter()
            .any(|&i| forest.instances[i].source == pc(13));
        let writes = history
            .iter()
            .rev()
            .copied()
            .filter(|&i| forest.instances[i].source == pc(18))
            .collect::<Vec<_>>();
        let src = &forest.program.sources[&node.source];
        let segment = SEGMENTS.iter().find(|s| pc(s[0]) == node.source).unwrap();
        let rows = segment
            .iter()
            .map(|&s| source_row(s, stack))
            .collect::<Vec<_>>();
        // Derive the selected exit from the actual successor and the hand
        // table. The hit and miss exits have identical operand shapes.
        let hit = if node.source == pc(21) {
            let [next] = node.successors.as_slice() else {
                panic!("#94 {label} expected one H successor")
            };
            let hit = match forest.instances[*next].source / 8 {
                28 => true,
                31 => false,
                _ => panic!("#94 {label} invalid lookup continuation"),
            };
            let lookup = node.observations.last().unwrap();
            same(
                &lookup.relation.global,
                &format!("{label} lookup continuation"),
                &lookup.event.fields["hit"],
                &bv(u64::from(hit), 8),
            );
            Some(hit)
        } else {
            None
        };
        let mut parent = None;
        let expected = rows
            .iter()
            .zip(&src.factors)
            .map(|(row, step)| {
                let case = &step.relation.as_ref().unwrap().cases[&row.tag];
                let mut matches = retired(case).filter(|(_, e)| {
                    e.origin.parent == parent && (row.slot != 26 || e.candidates[2].hit == hit)
                });
                let (exit, _) = matches
                    .next()
                    .unwrap_or_else(|| panic!("#94 {label} {row:?} no matching exit"));
                assert!(
                    matches.next().is_none(),
                    "#94 {label} {row:?} ambiguous exit"
                );
                let choice = FactorChoice {
                    pc: pc(row.slot),
                    case: row.tag,
                    exit,
                };
                parent = Some(choice);
                choice
            })
            .collect::<Vec<_>>();
        assert_eq!(
            node.factors, expected,
            "#94 {label} local exit for outcome {hit:?}"
        );
        let projection = src.project(&node.factors).unwrap();
        verify_projection("#94", slots, src, &rows, &expected, &projection);
        for row in &rows {
            visited.insert((row.slot, row.tag));
            for &field in row.reads {
                if projection.i.contains(&operand(field, slots)) {
                    entry(&node.input, field, slots, &label);
                }
            }
        }
        let memory = rows
            .iter()
            .filter(|row| row.access().is_some())
            .collect::<Vec<_>>();
        assert_eq!(memory.len(), node.accesses.len(), "#94 {label} accesses");
        for (row, access) in memory.into_iter().zip(&node.accesses) {
            check_access(
                &label,
                &node.output.global,
                access,
                *row,
                stack,
                writes.len(),
            );
        }
        match node.source / 8 {
            15 => assert_eq!(
                node.observations.len(),
                usize::from(!stack),
                "#94 {label} private stack"
            ),
            18 => {
                same(
                    &node.input.global,
                    &label,
                    &regs(&node.input.global)[9],
                    &bv((writes.len() - 1) as u64, 64),
                );
                same(
                    &node.output.global,
                    &label,
                    &regs(&node.output.global)[9],
                    &bv(writes.len() as u64, 64),
                );
            }
            21 => {
                let c = history
                    .iter()
                    .copied()
                    .find(|&i| forest.instances[i].source == pc(15))
                    .unwrap();
                call(forest, node, &label, stack, c, &writes);
                let hit = hit.unwrap();
                assert!(
                    calls.insert((stack, writes.len(), hit)),
                    "#94 duplicate {label}"
                );
            }
            _ => (),
        }
    }
    for row in ROWS {
        if !forest.program.migrations.contains_key(&pc(row.slot)) {
            assert!(
                visited.contains(&(row.slot, row.tag)),
                "#94 missing {row:?}"
            );
        }
    }
    assert_eq!(calls.len(), 16, "#94 call paths {calls:?}");
    assert!(calls.iter().all(|(_, n, _)| *n <= 3));
}

// On a hit, use an alias of the returned pointer as a second lookup's key
// buffer after the value update. The buffer's identity is the first key,
// while its new contents are the second key.
#[test]
fn lookup_reads_the_updated_value_through_an_alias() {
    let (mut image, binding, limits) = loaded();
    let load_map = image.instructions[&pc(24)].word;
    let set = |image: &mut Image, slot, word| {
        image.instructions.get_mut(&pc(slot)).unwrap().word = word;
    };
    // Redirect the miss to S. Replace R by R2 = R0, load map, lookup.
    set(&mut image, 27, WORDS[27] + (4 << 16));
    set(&mut image, 31, WORDS[23] & !(15 << 12));
    set(&mut image, 32, load_map);
    image.instructions.remove(&pc(33));
    set(&mut image, 34, WORDS[26]);
    let pins = BTreeMap::from([
        ("packet_length".to_owned(), 16),
        ("packet_0".to_owned(), 0),
        ("packet_1".to_owned(), 1),
    ]);
    let graph = pipeline::decode_linked(&image, &binding, &limits).unwrap();
    let f = analyze_linked(&graph, &image, &binding, &limits, Some(&pins)).unwrap();
    assert!(
        f.pending.is_empty(),
        "{:?}",
        f.pending.iter().map(|p| &p.detail).collect::<Vec<_>>()
    );
    let calls = f
        .query_where(|_, o| o.pc == pc(34) && o.event.kind == "helper_call")
        .expect("confirmed observation");
    let [call] = calls.references().collect::<Vec<_>>()[..] else {
        panic!("second lookup requires a hit")
    };
    let [projection] = f.helper_key_projections(call).unwrap() else {
        panic!("missing map-backed key")
    };
    let g = &projection.relation.global;
    let LogicalObject::MapValue {
        id: 1,
        business_key,
    } = &projection.read.key.object
    else {
        panic!("missing first lookup binding")
    };
    let first = oracle::key(g, &[0, 4, 10, 15, 21]);
    let second = oracle::plus(oracle::input(g, "map_value_0"), oracle::u(1, 32));
    let facts = oracle::all([
        oracle::eq(oracle::expr(business_key), first.clone()),
        oracle::eq(oracle::input(g, "map_key_0"), first.clone()),
        oracle::eq(oracle::input(g, "map_present_0"), oracle::u(1, 1)),
        oracle::eq(oracle::expr(&projection.read.value), second.clone()),
    ]);
    assert_eq!(g.check(&oracle::neg(facts)).unwrap(), SmtResult::Unsat);
    let alias = oracle::eq(first, second.clone());
    assert_eq!(g.check(&alias).unwrap(), SmtResult::Sat);
    assert_eq!(
        g.check(&oracle::neg(alias.clone())).unwrap(),
        SmtResult::Sat
    );

    // Only the original key is present. The second lookup hits exactly
    // when the updated contents of the buffer equal that key.
    let results = f
        .query_where(|_, o| o.pc == pc(34) && o.event.kind == "map_lookup")
        .expect("confirmed observation");
    let mut outcomes = BTreeSet::new();
    for result in results.references() {
        let lookup = f.occurrence(result).unwrap();
        let hit = lookup.event.fields["hit"] == bv(1, 8);
        assert!(outcomes.insert(hit));
        let facts = oracle::all([
            oracle::eq(oracle::expr(&lookup.event.fields["key"]), second.clone()),
            if hit {
                alias.clone()
            } else {
                oracle::neg(alias.clone())
            },
        ]);
        let output = &lookup.relation.global;
        assert_eq!(output.check(&facts).unwrap(), SmtResult::Sat);
        assert_eq!(output.check(&oracle::neg(facts)).unwrap(), SmtResult::Unsat);
    }
    assert_eq!(outcomes.len(), 2);
    let reads = f.read_history(call).unwrap();
    let [read] = reads.as_slice() else {
        panic!("expected one dereference")
    };
    for i in 0..4 {
        let sources = read.byte_sources(i).unwrap();
        let source = sources.into_iter().find(|s| match s {
            ByteSource::Write { matches, .. } => g.check(matches).unwrap() != SmtResult::Unsat,
            ByteSource::Entry => true,
        });
        let Some(ByteSource::Write {
            access,
            byte,
            matches,
            ..
        }) = source
        else {
            panic!("missing map write")
        };
        assert_eq!((access.instruction, byte), (pc(30), i));
        assert_eq!(g.check(&oracle::neg(matches)).unwrap(), SmtResult::Unsat);
    }
}
