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
        .operand_value(operand(field, slots[&field]))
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
        Field(_, Some(i), ..) => &regs(global)[i],
        _ => global.state[field.0].as_ref(),
    };
    assert_eq!(value, expected, "#94 {label} entry {field:?}");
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
    let slot = match prior.source / 8 {
        0 => 3,
        4 => 9,
        10 => 12,
        15 => 17,
        18 => 20,
        21 => 27,
        31 => 34,
        13 | 28 | 35 => {
            same_global(&prior.output.global, &node.input.global, label);
            return;
        }
        _ => panic!("#94 {label} invalid predecessor"),
    };
    let step = node.migrations.as_ref().unwrap();
    let choice = step.factor.unwrap();
    assert_eq!(
        (choice.pc, choice.case),
        (pc(slot), 0),
        "#94 {label} migration"
    );
    assert_eq!(step.edge, incoming.edge, "#94 {label} edge");
    same_global(&prior.output.global, &step.input.global, label);
    same_global(&node.input.global, &step.output.global, label);
    let relation = forest.program.migrations[&pc(slot)]
        .relation
        .as_ref()
        .unwrap();
    let expected = &relation.cases[&choice.case];
    let case = &step.relation.as_ref().unwrap().cases[&choice.case];
    assert_eq!(case.inputs, expected.inputs, "#94 {label} migration inputs");
    let e = &case.exits[choice.exit];
    same_exit(e, &expected.exits[choice.exit], label);
    assert!(
        e.fault.is_none() && e.disposition == Some(0),
        "#94 {label} migration did not retire"
    );
    assert_eq!(e.target, Some(node.source), "#94 {label} successor");
    assert_eq!(
        e.taken,
        match step.edge.arm {
            Arm::Taken => Some(true),
            Arm::Fallthrough => Some(false),
            Arm::Jump => None,
            _ => panic!("#94 {label} direction"),
        }
    );
    let row = source_row(slot, false);
    for &field in row.reads {
        entry(&step.input, field, slots, label);
    }
    if slot == 20 {
        let new_i = &regs(&prior.output.global)[9];
        let n = &regs(&prior.input.global)[7];
        assert_eq!(
            step.input.operand_value(InputOperand::Frame(slots[&r(9)])),
            Some(new_i),
            "#94 {label} slot 20 wrong i"
        );
        assert_eq!(
            step.input.operand_value(InputOperand::Frame(slots[&r(7)])),
            Some(n),
            "#94 {label} slot 20 wrong n"
        );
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
        (access.instruction, access.rule),
        (pc(row.slot), rule),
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
    assert_eq!(
        (access.object, access.constant_offset),
        (object, offset),
        "#94 {label} slot {}",
        row.slot
    );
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
            assert_eq!(access.key.as_ref(), Some(key));
            assert_eq!(key, global.state[KEY.0].as_ref());
            same(global, label, result, &bv(0x9000, 64));
            0x9000
        }
        _ => unreachable!(),
    };
    let extra = if row.slot == 22 {
        let [term] = access.variable_offset.as_slice() else {
            panic!("#94 {label} z offset")
        };
        assert_eq!(
            (term.instruction, term.register, term.subtract),
            (pc(21), 8, false)
        );
        let b = u64::from(!stack);
        same(global, label, &term.operand, &bv(b, 64));
        b
    } else {
        assert!(access.variable_offset.is_empty());
        0
    };
    let start = offset as u64 + extra;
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
    let site = request.helper.as_ref().unwrap();
    assert_eq!(
        (site.id, site.arg_width, site.frame_base, site.frame_top),
        (1, 64, 0x3e00, 0x4000)
    );
    assert_eq!(
        site.arguments,
        [0x8000, 0x10000, 0, 0, 0].map(|n| bv(n, 64)),
        "#94 {label} R1-R5"
    );
    assert_eq!(site.arguments.as_slice(), &regs(global)[1..6]);
    assert_eq!(regs(global)[10], bv(0x4000, 64));
    let [map, packet, a3, a4, a5, fp] = site.register_bindings.as_ref().unwrap();
    assert!(matches!(map, Register::Map(1)), "#94 {label} R1");
    assert!(
        [a3, a4, a5]
            .iter()
            .all(|a| matches!(a, Register::Scalar(None)))
    );
    let (Register::Pointer(packet), Register::Pointer(fp)) = (packet, fp) else {
        panic!("#94 {label} R2, R10")
    };
    assert_eq!(
        (packet.object, fp.object),
        (ObjectId::Packet, ObjectId::Stack)
    );
    assert!(matches!(
        packet.origin.as_ref(),
        PointerOrigin::ContextField {
            instruction: 0,
            offset: 0
        }
    ));
    assert!(matches!(
        fp.origin.as_ref(),
        PointerOrigin::EntryRegister(10)
    ));
    for pointer in [packet, fp] {
        assert_eq!(pointer.constant, 0);
        assert!(pointer.terms.is_empty() && !pointer.packet_end);
    }
    let init = global.stack_frame_initialized().unwrap();
    assert_eq!((site.frame_bytes.len(), init.len()), (512, 512));
    if let Some(snapshot) = &site.frame_initialized {
        assert_eq!(snapshot, init);
    }
    for (index, byte) in site.frame_bytes.iter().enumerate() {
        let written = stack && index == 511;
        same(
            global,
            &format!("{label} stack[{index}]"),
            byte,
            &bv(if written { 7 } else { 0 }, 8),
        );
        same(
            global,
            &format!("{label} initialized[{index}]"),
            &init[index],
            &bv(u64::from(written), 1),
        );
    }
    let stack_writes = global.stack_writes().collect::<Vec<_>>();
    assert_eq!(
        stack_writes.len(),
        usize::from(stack),
        "#94 {label} private history"
    );
    if stack {
        let write = stack_writes[0];
        assert_eq!((write.instruction, write.width), (pc(15), 1));
        same(global, label, &write.offset, &bv(u64::MAX, 64));
        same(global, label, &write.data, &bv(7, 8));
    }
    let projected = forest.helper_key_projections(request.reference);
    let [key] = projected else {
        panic!("#94 {label} key projections")
    };
    let prefix = &key.relation.global;
    assert_eq!(key.map_id, bv(1, 64));
    assert_eq!(key.read.key.object, LogicalObject::Packet);
    assert_eq!(key.read.key.width, 4);
    same(prefix, label, &key.read.key.start, &bv(0, 64));
    assert!(request.helper_read.is_none());
    for observation in [read, lookup] {
        let actual = observation.helper_read.as_ref().unwrap();
        assert_eq!(actual.key, key.read.key);
        assert_eq!(actual.value, key.read.value);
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

// A declaration belongs to the ordered SMT prefix up to that definition.
// In T01, sibling paths diverge at a guard. Intern typed prefixes so a copied
// checkpoint shares the same definitions but a later fork cannot alias them.
fn scopes<'a>(forest: &'a Forest) {
    use smt::Event;
    let entry = forest.entry.as_deref().unwrap();
    let Value::Symbolic(id) = entry.original["packet_length"] else {
        panic!("#94 length")
    };
    let shared = entry.symbols[&id];
    let reflexive = |s| Exp::Eq(Box::new(Exp::Var(s)), Box::new(Exp::Var(s)));
    let check_pair = |g: &GlobalRelation, current: GlobalSymbol, foreign: GlobalSymbol| {
        assert_eq!(g.check_scoped(&reflexive(current)).unwrap(), SmtResult::Sat);
        let error = g
            .check_scoped(&reflexive(foreign))
            .expect_err("#94 foreign scope accepted");
        assert!(error.contains("different global scope"), "#94 {error}");
    };
    // Exercise both sides even when every native ID is globally fresh.
    let descendant = &forest.instances.last().unwrap().output.global;
    check_pair(
        descendant,
        shared,
        GlobalSymbol {
            scope: shared.scope ^ 1,
            ..shared
        },
    );

    let mut prefixes: Vec<Vec<(&Def, usize)>> = vec![Vec::new()];
    let mut by_prefix = HashMap::new();
    let mut by_symbol = HashMap::new();
    let mut first = HashMap::new();
    let mut tested_siblings = false;
    let mut inspect = |g: &'a GlobalRelation, label: &str| {
        let mut at = 0;
        let mut count = 0;
        for event in fresh_domains::sat_prefix(g.checkpoint()).into_iter().rev() {
            let Event::Smt(def, ..) = event else { continue };
            at = if let Some((_, next)) =
                prefixes[at].iter().find(|(prior, _)| same_def(prior, def))
            {
                *next
            } else {
                let next = prefixes.len();
                prefixes[at].push((def, next));
                prefixes.push(Vec::new());
                next
            };
            let (Def::DeclareConst(id, _) | Def::DeclareFun(id, ..) | Def::DefineConst(id, _)) =
                def
            else {
                continue;
            };
            let symbol = g.symbols[id];
            assert_eq!(symbol.native, *id, "#94 {label} native identity");
            assert_eq!(
                *by_prefix.entry(at).or_insert(symbol),
                symbol,
                "#94 {label} renamed shared definition {id}"
            );
            assert_eq!(
                *by_symbol.entry(symbol).or_insert(at),
                at,
                "#94 {label} unrelated definitions share {symbol:?}"
            );
            count += 1;
            let other = *first.entry(*id).or_insert(symbol);
            if !tested_siblings && symbol != other && !matches!(def, Def::DeclareFun(..)) {
                check_pair(g, symbol, other);
                tested_siblings = true;
            }
        }
        assert_eq!(count, g.symbols.len(), "#94 {label} declarations");
    };
    inspect(forest.entry.as_ref().unwrap(), "entry");
    for (id, node) in forest.instances.iter().enumerate() {
        let label = format!("instance {id}");
        inspect(&node.input.global, &label);
        inspect(&node.output.global, &label);
        if let Some(m) = &node.migrations {
            inspect(&m.input.global, &label);
            inspect(&m.output.global, &label);
        }
        for observation in &node.observations {
            inspect(&observation.relation.global, &label);
            for projection in forest.helper_key_projections(observation.reference) {
                inspect(&projection.relation.global, &label);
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
            assert_eq!(
                node.observations.last().unwrap().event.fields["hit"],
                bv(u64::from(hit), 8),
                "#94 {label} lookup continuation"
            );
            Some(hit)
        } else {
            None
        };
        let expected = rows
            .iter()
            .zip(&src.factors)
            .map(|(row, step)| {
                let case = &step.relation.as_ref().unwrap().cases[&row.tag];
                let mut matches =
                    retired(case).filter(|(_, e)| row.slot != 26 || e.candidates[2].hit == hit);
                let (exit, _) = matches
                    .next()
                    .unwrap_or_else(|| panic!("#94 {label} {row:?} no matching exit"));
                assert!(
                    matches.next().is_none(),
                    "#94 {label} {row:?} ambiguous exit"
                );
                FactorChoice {
                    pc: pc(row.slot),
                    case: row.tag,
                    exit,
                }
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
                if projection.i.contains(&operand(field, slots[&field])) {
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
