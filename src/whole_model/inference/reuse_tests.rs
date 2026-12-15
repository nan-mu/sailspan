//! Reuse a real terminal computation under two alternative native pasts.
use super::*;
use crate::whole_model::assembly::xdp;
use isla_lib::{
    executor::{freeze_frame, unfreeze_frame},
    primop_util::smt_value,
    smt::{
        self, Event, Solver,
        smtlib::{Exp, bits64},
    },
    source_loc::SourceLoc,
};

#[test]
fn sharing_a_symbolic_write_and_return_keeps_each_history_and_rebinds_local_names() {
    let code = xdp("r2=*(u32*)(r1+0)\nr3=*(u8*)(r2+0)\nr3+=1\n*(u8*)(r2+0)=r3\nr0=2\nexit");
    let limits = Limits {
        packet_capacity: 1,
        ..Limits::default()
    };
    let pins = [("packet_length".into(), 1)].into();
    with_xdp_sources(&code, &limits, Some(&pins), |sources| {
        let XdpPlan {
            graph,
            program,
            execution,
        } = sources.build_graph();
        let Execution {
            mut evaluator,
            original,
            initial,
            ..
        } = execution;
        let entities = evaluator.inference_interface;
        let scope = fresh_scope()?;
        let entry = Arc::new(GlobalRelation::initial(scope, original, &initial, entities));
        let mut forest = Forest {
            scope: Some(scope),
            program,
            entry: Some(entry.clone()),
            ..Forest::default()
        };
        let mut reuse = Continuations::default();
        let mut histories = Histories::default();
        let loc = SourceLoc::unknown();
        let x = smt_value(&entry.original["packet_0"], loc).unwrap();
        let sum = Exp::Bvadd(Box::new(x.clone()), Box::new(bits64(1, 8)));
        // An ordinary first visit need not be cached. The subsequent
        // entries have distinct, state-preserving read histories. No
        // machine branch is pruned to manufacture an equal condition.
        let mut former = vec![];
        for preceding in [None, Some("xdp_regs"), Some("xdp_pc")] {
            let ctx = smt::Context::new(smt::Config::new());
            let mut solver = Solver::from_checkpoint(&ctx, initial.checkpoint().clone());
            if let Some(name) = preceding {
                let r = crate::model::name(evaluator.shared, name)?;
                let value = reg(&initial.frame, r)
                    .ok_or("missing test register")?
                    .clone();
                solver.add_event(Event::ReadReg(r, vec![], value));
            }
            assert_eq!(solver.check_sat(loc), SmtResult::Sat);
            let cut = smt::checkpoint(&mut solver);
            let global = OutputRelation::record_prefix(
                fresh_scope()?,
                &mut Definitions::default(),
                &InputRelation::bind(entry.clone()),
                &cut,
                &entry.state,
                entry.bindings(),
                Some((std::iter::empty::<&Value>(), &[])),
            )?
            .global;
            let mut state =
                MachineState::reachable(unfreeze_frame(&freeze_frame(&initial.frame)), cut.clone());
            state.provenance = initial.provenance.clone();
            let item = WorkItem {
                pc: graph.entry,
                history: 0,
                state,
                remaining: limits.max_steps,
                global,
                incoming: None,
                migrations: None,
            };
            let index = forest.instances.len();
            forward::explore(item, 1, |item, queue| {
                item.apply_source(
                    queue,
                    &graph,
                    &mut forest,
                    &mut histories,
                    &mut evaluator,
                    &mut reuse,
                )
            })?;
            assert!(forest.pending.is_empty());
            let node = &forest.instances[index];
            assert!(node.terminated && node.fault.is_none());
            let [ctx, read, write, finish] = node.observations.as_slice() else {
                panic!("missing event")
            };
            assert_eq!(
                [ctx, read, write, finish].map(|o| o.event.kind),
                ["context_read", "packet_read", "packet_write", "finish"]
            );
            assert_eq!(
                forest.history(finish.reference).unwrap(),
                [ctx, read, write, finish].map(|o| o.reference)
            );
            for (o, key, expected) in [
                (read, "value", x.clone()),
                (write, "value", sum.clone()),
                (finish, "action", bits64(2, 64)),
            ] {
                assert_eq!(o.reference.instance, index);
                let at = &o.relation.global;
                let actual = smt_value(&o.event.fields[key], loc).unwrap();
                let test = Exp::Eq(Box::new(actual), Box::new(expected));
                assert_eq!(at.check(&test)?, SmtResult::Sat);
                assert_eq!(at.check(&Exp::Not(Box::new(test)))?, SmtResult::Unsat);
                let trace = fresh_domains::suffix(&cut, at.checkpoint())?;
                let writes = trace
                    .iter()
                    .filter(|e| matches!(e, Event::WriteMem { .. }))
                    .count();
                assert_eq!(writes, usize::from(o.pc >= write.pc));
            }
            for prior in &former {
                assert!(fresh_domains::suffix(prior, write.relation.global.checkpoint()).is_err());
            }
            if preceding.is_some() {
                former.push(cut);
            }
        }
        let (&current, &original) = forest
            .reused
            .iter()
            .next()
            .expect("equal entries should reuse at least one expansion");
        assert_ne!(current, original);
        let local = |i: usize| {
            let write = &forest.instances[i].observations[2];
            let v = &write.event.fields["value"];
            let Value::Symbolic(s) = v else {
                panic!("symbolic update required")
            };
            write.relation.mapping[s]
        };
        let a = local(original);
        let b = local(current);
        assert_ne!(a, b);
        let other = &forest.instances[current].output.global;
        assert!(
            other
                .check_scoped(&Exp::Eq(Box::new(Exp::Var(a)), Box::new(Exp::Var(a))))
                .is_err()
        );
        Ok(())
    })
    .unwrap();
}

#[test]
fn a_reused_fork_binds_both_migrations_and_respects_each_arrivals_budget() {
    let code = xdp(
        "r2=*(u32*)(r1+0)\nr3=*(u32*)(r1+4)\nif r2 == r3 goto empty\nr0=2\nexit\nempty:\nr0=1\nexit",
    );
    let limits = Limits {
        packet_capacity: 1,
        ..Limits::default()
    };
    with_xdp_sources(&code, &limits, None, |sources| {
        let XdpPlan {
            graph,
            program,
            execution,
        } = sources.build_graph();
        let Execution {
            mut evaluator,
            original,
            initial,
            ..
        } = execution;
        let entities = evaluator.inference_interface;
        let scope = fresh_scope()?;
        let entry = Arc::new(GlobalRelation::initial(scope, original, &initial, entities));
        let mut forest = Forest {
            scope: Some(scope),
            program,
            entry: Some(entry.clone()),
            ..Forest::default()
        };
        let mut branch = None;
        let root = WorkItem {
            pc: graph.entry,
            history: 0,
            state: initial,
            remaining: limits.max_steps,
            global: entry,
            incoming: None,
            migrations: None,
        };
        forward::explore(root, 2, |item, queue| {
            if graph.migrations.contains_key(&item.pc) {
                assert!(branch.replace(item).is_none());
                return Ok(());
            }
            item.apply_source(
                queue,
                &graph,
                &mut forest,
                &mut Histories::default(),
                &mut evaluator,
                &mut Continuations::default(),
            )
        })?;
        let branch = branch.ok_or("missing conditional")?;
        let pc = branch.pc;
        let mut reuse: Continuations<continuations::Direction> = Continuations::default();
        let mut past = None;
        let mut prior_symbols = BTreeSet::new();
        let loc = SourceLoc::unknown();
        let length = smt_value(&branch.global.original["packet_length"], loc).unwrap();
        let empty = Exp::Eq(Box::new(length), Box::new(bits64(0, 64)));
        for (lap, (paths, steps)) in [(2, 2), (2, 1), (1, 1), (2, 0), (2, 1)]
            .into_iter()
            .enumerate()
        {
            let ctx = smt::Context::new(smt::Config::new());
            let mut solver = Solver::from_checkpoint(&ctx, branch.state.checkpoint().clone());
            let name = if lap % 2 == 0 { "xdp_regs" } else { "xdp_pc" };
            let r = crate::model::name(evaluator.shared, name)?;
            solver.add_event(Event::ReadReg(
                r,
                vec![],
                reg(&branch.state.frame, r).unwrap().clone(),
            ));
            let cut = smt::checkpoint(&mut solver);
            let global = OutputRelation::record_prefix(
                fresh_scope()?,
                &mut Definitions::default(),
                &InputRelation::bind(branch.global.clone()),
                &cut,
                &branch.global.state,
                branch.global.bindings(),
                Some((std::iter::empty::<&Value>(), &[])),
            )?
            .global;
            let mut state = MachineState::reachable(
                unfreeze_frame(&freeze_frame(&branch.state.frame)),
                cut.clone(),
            );
            state.provenance = branch.state.provenance.clone();
            let item = WorkItem {
                pc,
                history: 0,
                state,
                remaining: steps,
                global,
                incoming: branch.incoming.as_ref().map(clone_inlet),
                migrations: None,
            };
            if lap >= 2 {
                let all = reuse
                    .find(pc, &item.state.frame, &cut, 1, |_, _| true)
                    .expect("both admitted directions retained");
                assert_eq!(all.len(), 2);
                let predecessor = item.incoming.as_ref().map(|p| p.predecessor);
                for (_, hit) in &all {
                    assert!(forest.same_previous(predecessor, hit.result.0));
                    assert!(item.global.retains_state(&hit.result.1.input.global));
                    fresh_domains::suffix(&cut, &hit.output)?;
                }
                let local = LocalInput {
                    state: MachineState::reachable(
                        unfreeze_frame(&freeze_frame(&item.state.frame)),
                        cut.clone(),
                    ),
                    remaining_steps: 1,
                };
                let input = InputRelation::bind_operands(
                    item.global.clone(),
                    &forest.program.migrations[&pc].operands,
                    entities,
                )?;
                assert!(
                    forest
                        .replay_directions(&reuse, &local, predecessor, &input, pc)
                        .is_some()
                );

                assert!(
                    reuse
                        .find(
                            pc,
                            &item.state.frame,
                            &cut,
                            1,
                            |(_, m): &continuations::Direction, _| m.edge.arm == Arm::Taken
                        )
                        .is_none()
                );
            }
            let pending = forest.pending.len();
            let mut results = Vec::new();
            forward::explore(item, paths, |item, queue| {
                if item.pc == pc {
                    item.migrate(
                        queue,
                        &graph,
                        &graph.migrations[&pc],
                        &mut forest,
                        &mut evaluator,
                        &mut reuse,
                    )?;
                    if steps > 0 {
                        assert_eq!(queue.budget.capacity(), 1);
                    }
                } else {
                    assert_eq!(item.remaining, steps - 1);
                    results.push(item.migrations.unwrap());
                }
                Ok(())
            })?;
            if steps == 0 || paths == 1 {
                assert!(results.is_empty());
                let stops = &forest.pending[pending..];
                assert_eq!(stops.len(), if steps == 0 { 1 } else { 2 });
                if paths == 1 {
                    for arm in [Arm::Taken, Arm::Fallthrough] {
                        let p = stops
                            .iter()
                            .find(|p| p.edge.is_some_and(|e| e.arm == arm))
                            .unwrap();
                        assert_eq!(
                            p.condition.global.check(&empty)?,
                            if arm == Arm::Taken {
                                SmtResult::Sat
                            } else {
                                SmtResult::Unsat
                            }
                        );
                    }
                }
                continue;
            }
            assert_eq!(pending, forest.pending.len());
            assert_eq!(results.len(), 2);
            let mut scopes = BTreeSet::new();
            for arm in [Arm::Taken, Arm::Fallthrough] {
                let m = results.iter().find(|m| m.edge.arm == arm).unwrap();
                let out = &m.output.global;
                fresh_domains::suffix(&cut, out.checkpoint())?;
                if let Some(old) = &past {
                    assert!(fresh_domains::suffix(old, out.checkpoint()).is_err());
                }
                for (predicate, applies) in [
                    (&empty, arm == Arm::Taken),
                    (&Exp::Not(Box::new(empty.clone())), arm == Arm::Fallthrough),
                ] {
                    assert_eq!(
                        out.check(predicate)?,
                        if applies {
                            SmtResult::Sat
                        } else {
                            SmtResult::Unsat
                        }
                    );
                }
                for (sym, id) in &out.symbols {
                    if !branch.global.symbols.contains_key(sym) {
                        assert!(!prior_symbols.contains(&id.scope));
                        scopes.insert(id.scope);
                    }
                }
            }
            prior_symbols.extend(scopes);
            past = Some(cut);
        }
        Ok(())
    })
    .unwrap();
}

type Cut = smt::Checkpoint<isla_lib::bitvector::b129::B129>;

// Distinguish the histories by native reads with no effect on live values.
// Seed a known source. Its single-predecessor descendants are all new.
fn two_prefixes(
    code: &str,
    length: Option<u64>,
    budgets: [usize; 2],
) -> Result<(Forest, Vec<Cut>), String> {
    let object = xdp(code);
    let limits = Limits {
        packet_capacity: 1,
        ..Limits::default()
    };
    let pins = length.map(|n| [("packet_length".into(), n)].into());
    with_xdp_sources(&object, &limits, pins.as_ref(), |sources| {
        paired_prefixes(sources, budgets)
    })
}

// The two producers use exactly the same local composition and reuse
// policy. Only their initialized register sets differ.
fn paired_prefixes(
    sources: XdpSources<'_, '_>,
    budgets: [usize; 2],
) -> Result<(Forest, Vec<Cut>), String> {
    let XdpPlan {
        graph,
        program,
        execution,
    } = sources.build_graph();
    let Execution {
        mut evaluator,
        original,
        initial,
        ..
    } = execution;
    let entities = evaluator.inference_interface;
    let scope = fresh_scope()?;
    let entry = Arc::new(GlobalRelation::initial(scope, original, &initial, entities));
    let mut forest = Forest {
        scope: Some(scope),
        program,
        entry: Some(entry.clone()),
        ..Forest::default()
    };
    let mut reuse = Continuations::default();
    let mut directions = Continuations::default();
    let mut histories = Histories::default();
    // Make the first node eligible for discovering a common expansion.
    drop(reuse.begin(graph.entry, false, &initial.frame, initial.checkpoint()));
    let mut items = vec![];
    let mut cuts = vec![];
    for (name, remaining) in ["xdp_pc", "xdp_regs"].into_iter().zip(budgets) {
        let ctx = smt::Context::new(smt::Config::new());
        let mut solver = Solver::from_checkpoint(&ctx, initial.checkpoint().clone());
        let r = crate::model::name(evaluator.shared, name)?;
        solver.add_event(Event::ReadReg(
            r,
            vec![],
            reg(&initial.frame, r).unwrap().clone(),
        ));
        let cut = smt::checkpoint(&mut solver);
        let global = OutputRelation::record_prefix(
            fresh_scope()?,
            &mut Definitions::default(),
            &InputRelation::bind(entry.clone()),
            &cut,
            &entry.state,
            entry.bindings(),
            Some((std::iter::empty::<&Value>(), &[])),
        )?
        .global;
        let mut state =
            MachineState::reachable(unfreeze_frame(&freeze_frame(&initial.frame)), cut.clone());
        state.provenance = initial.provenance.clone();
        cuts.push(cut);
        items.push(WorkItem {
            pc: graph.entry,
            history: 0,
            state,
            remaining,
            global,
            incoming: None,
            migrations: None,
        });
    }
    let [first, second]: [_; 2] = items.try_into().ok().unwrap();
    let mut other = Some(second);
    forward::explore(first, 4, |mut item, queue| {
        if let Some(second) = other.take() {
            queue.schedule(second, None);
        }
        entities.install(&mut item.state, &item.global, evaluator.shared)?;
        if let Some(m) = graph.migrations.get(&item.pc) {
            item.migrate(
                queue,
                &graph,
                m,
                &mut forest,
                &mut evaluator,
                &mut directions,
            )
        } else {
            item.apply_source(
                queue,
                &graph,
                &mut forest,
                &mut histories,
                &mut evaluator,
                &mut reuse,
            )
        }
    })?;

    Ok((forest, cuts))
}

fn history_at(cuts: &[Cut], checkpoint: &Cut) -> usize {
    let pasts: Vec<_> = cuts
        .iter()
        .enumerate()
        .filter(|(_, start)| fresh_domains::suffix(start, checkpoint).is_ok())
        .map(|(i, _)| i)
        .collect();
    assert_eq!(pasts.len(), 1);
    pasts[0]
}

#[test]
fn replay_a_deep_continuation_across_unvisited_single_entry_nodes() -> Result<(), String> {
    let mut code = String::new();
    for i in 0..21 {
        code.push_str(&format!("r0=2\ngoto step_{i}\nstep_{i}:\n"));
    }
    code.push_str("r2=*(u32*)(r1+0)\nr3=*(u8*)(r2+0)\n*(u8*)(r2+0)=r3\nexit");

    let (forest, cuts) = two_prefixes(&code, Some(1), [64; 2])?;
    assert!(forest.pending.is_empty());
    assert_eq!(forest.instances.len(), 44);
    let mut seen = BTreeMap::<_, Vec<_>>::new();
    for (id, instance) in forest.instances.iter().enumerate() {
        seen.entry(instance.source).or_default().push(id);
    }
    for (pc, ids) in &seen {
        assert_eq!(ids.len(), 2);
        let origins = ids
            .iter()
            .map(|id| forest.reused.get(id).unwrap_or(id))
            .collect::<BTreeSet<_>>();
        assert_eq!(origins.len(), 1, "unshared continuation at {pc}");
        assert!(ids.contains(*origins.first().unwrap()));
    }
    let mut endings = BTreeSet::new();
    for ins in forest.instances.iter().filter(|ins| ins.terminated) {
        let [_, read, write, finish] = ins.observations.as_slice() else {
            panic!("missing terminal observation")
        };
        assert_eq!(write.event.kind, "packet_write");
        assert_eq!(finish.event.kind, "finish");
        assert!(endings.insert(history_at(&cuts, write.relation.global.checkpoint())));
        let loc = SourceLoc::unknown();
        let ne = Exp::Neq(
            smt_value(&read.event.fields["value"], loc).unwrap().into(),
            smt_value(&write.event.fields["value"], loc).unwrap().into(),
        );
        assert_eq!(write.relation.global.check(&ne)?, SmtResult::Unsat);
    }
    assert_eq!(endings, BTreeSet::from([0, 1]));

    Ok(())
}

#[test]
fn the_cached_descendant_never_supplies_the_remaining_steps() -> Result<(), String> {
    let code = "r0=2\ngoto next\nnext:\nr2=*(u32*)(r1+0)\n*(u8*)(r2+0)=r0\nexit";
    for budgets in [[5, 4], [4, 5]] {
        let (forest, cuts) = two_prefixes(code, Some(1), budgets)?;
        let [pending] = forest.pending.as_slice() else {
            panic!("exactly one shorter history")
        };
        assert!(pending.detail.contains("step"));
        assert_eq!(
            budgets[history_at(&cuts, pending.condition.global.checkpoint())],
            4
        );
        let mut written = BTreeSet::new();
        let mut returned = vec![];
        for event in forest.instances.iter().flat_map(|i| &i.observations) {
            let past = history_at(&cuts, event.relation.global.checkpoint());
            match event.event.kind {
                "finish" => returned.push(budgets[past]),
                "packet_write" => assert!(written.insert(past)),
                _ => (),
            }
        }
        assert_eq!(written.len(), 2);
        assert_eq!(returned, [5]);
    }
    Ok(())
}

#[test]
fn replay_both_continuations_without_confusing_equal_branch_targets() -> Result<(), String> {
    let (forest, cuts) = two_prefixes(
        "r2=*(u32*)(r1+0)\nr3=*(u32*)(r1+4)\nif r2 == r3 goto both\nboth:\nr0=2\nexit",
        None,
        [5, 5],
    )?;
    let entry = forest.entry.as_ref().unwrap();
    assert!(forest.pending.is_empty());
    let len = smt_value(&entry.original["packet_length"], SourceLoc::unknown()).unwrap();
    // A free input with an identical native number is still an independent
    // choice when its global binding changes. A fresh label is safe only
    // for a definition, after proving the definition in its own prefix.
    let Exp::Var(length) = len else {
        panic!("symbolic length required")
    };
    let mut other = (**entry).clone();
    other.symbols.get_mut(&length).unwrap().scope = fresh_scope()?;
    assert!(!other.retains_state(entry));
    assert!(!entry.retains_state(&other));
    let empty = Exp::Eq(Box::new(Exp::Var(length)), bits64(0, 64).into());
    let mut origins = BTreeMap::<usize, (bool, BTreeSet<usize>)>::new();
    for (id, result) in forest
        .instances
        .iter()
        .enumerate()
        .filter(|(_, i)| i.terminated)
    {
        let prev = result.predecessor.as_ref().unwrap();
        let taken = prev.edge.arm == Arm::Taken;
        let [last] = result.observations.as_slice() else {
            panic!("one observed return")
        };
        assert_eq!(last.event.kind, "finish");
        let finish = &last.relation.global;
        assert_eq!(
            finish.check(&empty)?,
            if taken {
                SmtResult::Sat
            } else {
                SmtResult::Unsat
            }
        );
        assert_eq!(
            finish.check(&Exp::Not(empty.clone().into()))?,
            if taken {
                SmtResult::Unsat
            } else {
                SmtResult::Sat
            }
        );
        let origin = forest.reused.get(&id).copied().unwrap_or(id);
        let (arm, pasts) = origins.entry(origin).or_insert((taken, BTreeSet::new()));
        assert_eq!(*arm, taken, "branches with opposite guards shared a result");
        assert!(pasts.insert(history_at(&cuts, finish.checkpoint())));
    }
    assert_eq!(origins.len(), 2, "one reusable successor per direction");
    assert!(origins.values().all(|(_, pasts)| pasts.len() == 2));
    assert_eq!(
        origins
            .values()
            .map(|(taken, _)| taken)
            .collect::<BTreeSet<_>>()
            .len(),
        2
    );

    Ok(())
}

#[test]
fn outstanding_arrivals_keep_their_own_compatible_arm_across_interleaved_work() {
    let object = xdp("r0=2\nexit");
    with_xdp_sources(&object, &Limits::default(), None, |sources| {
        let initial = &sources.execution.initial;
        let frame = &initial.frame;
        let entry = initial.checkpoint();
        let mut cache = Continuations::default();
        let mut parent = cache.begin(1, true, frame, entry).unwrap();
        for id in [0, 1] {
            parent.record(id, frame, entry, []);
        }
        let (left, right) = (parent.ticket(0).unwrap(), parent.ticket(1).unwrap());
        cache.remember(parent, 1, 2);
        let repeated = cache.find(1, frame, entry, 1, |_, _| true).unwrap();
        // Two active consumers of each arm reach the same target.
        for (t, id) in [(&left, 10), (&right, 20)] {
            cache.arrive(Some(t));
            let mut work = cache.begin(2, false, frame, entry).unwrap();
            work.record(id, frame, entry, []);
            cache.remember(work, 1, 1);
        }
        drop((left, right));
        cache.arrive(None);
        for i in 3..70 {
            let mut other = cache.begin(i, true, frame, entry).unwrap();
            other.record(0, frame, entry, []);
            cache.remember(other, 1, 1);
        }
        for (_, hit) in repeated {
            cache.arrive(Some(&hit.next));
            let expected = if hit.result == 0 { 10 } else { 20 };
            assert!(cache.find(2, frame, entry, 1, |_, _| false).is_none());
            assert!(cache.find(2, frame, entry, 0, |_, _| true).is_none());
            let result = cache
                .find(2, frame, entry, 1, |&id, _| id == expected)
                .unwrap();
            assert_eq!(result.len(), 1);
            assert_eq!(result[0].1.result, expected);
        }
        // The first two consumers have both left the queue. Another
        // incoming condition now completes at the same PC. A later visit
        // through the parent must still discover both earlier successors.
        cache.arrive(None);
        let mut unrelated = cache.begin(2, true, frame, entry).unwrap();
        unrelated.record(30, frame, entry, []);
        cache.remember(unrelated, 1, 1);
        for (_, hit) in cache.find(1, frame, entry, 1, |_, _| true).unwrap() {
            cache.arrive(Some(&hit.next));
            let expected = if hit.result == 0 { 10 } else { 20 };
            assert!(
                cache
                    .find(2, frame, entry, 1, |&id, _| id == expected)
                    .is_some()
            );
        }
        Ok(())
    })
    .unwrap();
}

// Make the first read of the initialized model's lazy PMP registers
// precede both histories. A first fetch with fresh declarations is never
// evidence for reuse in a distinct history.
fn rv_prefixes(
    code: &str,
    exits: &[u64],
    length: Option<u64>,
    budgets: [usize; 2],
) -> Result<(Forest, Vec<Cut>), String> {
    use crate::whole_model::{Rv32Format, assembly::assemble};
    let object = assemble(code);
    let mut binding = Binding::rv32_raw("0".into(), Rv32Format::Imc);
    binding.code_base = 0x8000;
    binding.packet_base = 0x10000;
    binding.ctx_base = 0x30000;
    binding.stack_top = 0x40000;
    let limits = Limits {
        packet_capacity: 1,
        ..Limits::default()
    };
    let binding = crate::returns::leaf(&binding, &limits, &object, exits);
    let pins = length.map(|n| [("packet_length".into(), n)].into());
    with_sources(
        &object,
        None,
        &binding,
        &limits,
        pins.as_ref(),
        |mut sources| {
            let frame = &mut sources.execution.initial;
            let shared = sources.execution.evaluator.shared;
            let ctx = smt::Context::new(smt::Config::new());
            let mut solver = Solver::from_checkpoint(&ctx, frame.checkpoint().clone());
            frame
                .frame
                .regs_mut()
                .get(
                    crate::model::name(shared, "pmpaddr_n")?,
                    shared,
                    &mut solver,
                    SourceLoc::unknown(),
                )
                .map_err(|e| e.to_string())?
                .ok_or("missing PMP register")?;
            frame.checkpoint = smt::checkpoint(&mut solver);
            paired_prefixes(sources, budgets)
        },
    )
}

#[test]
fn shared_register_steps_and_live_cuts_retain_their_own_past() -> Result<(), String> {
    for instruction in ["li a0,2", "lw a0,0(a0)"] {
        let (forest, cuts) = rv_prefixes(
            &format!("{instruction}\n.option rvc\nc.jr ra"),
            &[4],
            Some(1),
            [2; 2],
        )?;
        assert!(forest.pending.is_empty());
        let mut origins = BTreeSet::new();
        let mut pasts = BTreeSet::new();
        for (id, i) in forest
            .instances
            .iter()
            .enumerate()
            .filter(|(_, i)| i.source == 0x8000)
        {
            origins.insert(forest.reused.get(&id).copied().unwrap_or(id));
            assert_ne!(
                i.input.global.state["minstret"],
                i.output.global.state["minstret"]
            );
            let past = history_at(&cuts, i.output.global.checkpoint());
            assert!(pasts.insert(past));
            let (finish, prefix) = i.observations.split_last().expect("completed source");
            assert_eq!(finish.event.kind, "finish");
            assert_eq!(history_at(&cuts, finish.relation.global.checkpoint()), past);
            if instruction.starts_with("lw") {
                let [read] = prefix else {
                    panic!("missing read")
                };
                assert_eq!(read.event.kind, "context_read");
                assert_eq!(read.reference.instance, id);
                assert_eq!(history_at(&cuts, read.relation.global.checkpoint()), past);
                assert_eq!(
                    read.relation.global.state["x10"],
                    i.input.global.state["x10"]
                );
                assert_ne!(
                    read.relation.global.state["x10"],
                    i.output.global.state["x10"]
                );
                for (key, expected) in [("offset", 0), ("width", 4), ("value", 0x10000)] {
                    let term = crate::relation::value_smt(&read.event.fields[key])?;
                    let different = Exp::Neq(
                        term.into(),
                        bits64(expected, if key == "width" { 8 } else { 64 }).into(),
                    );
                    assert_eq!(read.relation.global.check(&different)?, SmtResult::Unsat);
                }
            } else {
                assert!(prefix.is_empty());
                assert_eq!(
                    crate::whole_model::as_u64(&i.output.global.state["x10"]),
                    Some(2)
                );
            }
        }
        assert_eq!(pasts.len(), 2);
        assert_eq!(origins.len(), 1, "missing reuse for {instruction}");
    }
    Ok(())
}

#[test]
fn shared_live_prefixes_preserve_derived_loads_writes_and_fuel() -> Result<(), String> {
    // A real jump separates the common context read from the packet
    // operations. Both histories reach the write, only one can finish.
    let body = "lw a2,0(a0)\n.option rvc\nc.j 2\n.option norvc\naddi a3,a2,1\nlbu a4,0(a2)\naddi a5,a4,1\nsb a5,0(a2)\n.option rvc\nc.jr ra";
    let (forest, cuts) = rv_prefixes(body, &[22], Some(1), [7, 6])?;
    let [pending] = forest.pending.as_slice() else {
        panic!("one short history")
    };
    assert_eq!(history_at(&cuts, pending.condition.global.checkpoint()), 1);
    let mut read_pasts = BTreeSet::new();
    let mut write_pasts = BTreeSet::new();
    let mut finishes = 0;
    for i in &forest.instances {
        for o in &i.observations {
            let at = &o.relation.global;
            let past = history_at(&cuts, at.checkpoint());
            match o.event.kind {
                "packet_read" | "packet_write" => {
                    let input = crate::relation::value_smt(&at.original["packet_0"])?;
                    let add = u64::from(o.event.kind == "packet_write");
                    let x = Exp::Bvadd(input.into(), bits64(add, 8).into());
                    let value = crate::relation::value_smt(&o.event.fields["value"])?;
                    let wrong = Exp::Neq(Exp::ZeroExtend(56, x.into()).into(), value.into());
                    assert_eq!(at.check(&wrong)?, SmtResult::Unsat);
                    assert!(if add == 1 {
                        write_pasts.insert(past)
                    } else {
                        read_pasts.insert(past)
                    });
                }
                "finish" => {
                    assert_eq!(past, 0);
                    finishes += 1;
                }
                "context_read" => (),
                _ => panic!("unexpected observation"),
            }
        }
    }
    assert_eq!((read_pasts.len(), write_pasts.len(), finishes), (2, 2, 1));
    assert!(!forest.reused.is_empty());
    Ok(())
}

#[test]
fn guarded_rv_arms_keep_both_private_histories() -> Result<(), String> {
    let code = "lw a1,0(a0)\nlw a2,4(a0)\nbeq a1,a2,empty\n .option rvc\nc.li a0,1\nc.jr ra\nempty:\nc.li a0,2\nc.jr ra";
    let (forest, cuts) = rv_prefixes(code, &[14, 18], None, [5; 2])?;
    assert!(forest.pending.is_empty());
    let mut outcomes = BTreeSet::new();
    for i in forest.instances.iter().filter(|i| i.terminated) {
        let done = i.observations.last().unwrap();
        let scope = &done.relation.global;
        let len = crate::relation::value_smt(&scope.original["packet_length"])?;
        let empty = Exp::Eq(len.into(), bits64(0, 64).into());
        let yes = scope.check(&empty)?;
        let no = scope.check(&Exp::Not(empty.into()))?;
        let expected = match (yes, no) {
            (SmtResult::Sat, SmtResult::Unsat) => 2,
            (SmtResult::Unsat, SmtResult::Sat) => 1,
            _ => panic!("missing guard"),
        };
        let action = crate::relation::value_smt(&done.event.fields["action"])?;
        assert_eq!(
            scope.check(&Exp::Neq(action.into(), bits64(expected, 64).into()))?,
            SmtResult::Unsat
        );
        assert!(outcomes.insert((history_at(&cuts, scope.checkpoint()), expected)));
    }
    assert_eq!(outcomes.len(), 4);
    Ok(())
}

#[test]
fn no_replay_after_a_counter_change_missing_arm_or_fresh_choice() -> Result<(), String> {
    use crate::whole_model::{Rv32Format, assembly::assemble};
    let code = assemble("li a0,2\n.option rvc\nc.jr ra");
    let binding = Binding::rv32_raw("0".into(), Rv32Format::Imc);
    let binding = crate::returns::leaf(&binding, &Limits::default(), &code, &[4]);
    with_sources(&code, None, &binding, &Limits::default(), None, |sources| {
        let exec = &sources.execution;
        let frame = &exec.initial.frame;
        let cp = exec.initial.checkpoint();
        let shared = exec.evaluator.shared;
        let pc = sources.nodes.entry;
        let mut cache = Continuations::default();
        let ctx = smt::Context::new(smt::Config::new());
        let mut solver = Solver::from_checkpoint(&ctx, cp.clone());
        solver.declare_const(smt::smtlib::Ty::Bool, SourceLoc::unknown());
        let private = smt::checkpoint(&mut solver);
        for second in [None, Some(&private), Some(cp)] {
            let mut candidate = cache.begin(pc, true, frame, cp).unwrap();
            candidate.record(0, frame, cp, []);
            if let Some(out) = second {
                candidate.record(1, frame, out, []);
            }
            cache.remember(candidate, 1, 2);
            let hits = cache.find(pc, frame, cp, 1, |_, _| true);
            if second.is_some_and(|out| std::ptr::eq(out, cp)) {
                assert_eq!(hits.unwrap().len(), 2);
            } else {
                assert!(hits.is_none());
            }
        }
        assert!(cache.find(pc, frame, cp, 1, |&i, _| i == 0).is_none());
        let mut different = unfreeze_frame(&freeze_frame(frame));
        let count = crate::model::name(shared, "minstret")?;
        assert_ne!(reg(frame, count), Some(&bv(1, 64)));
        different.regs_mut().assign(count, bv(1, 64), shared);
        assert!(cache.find(pc, &different, cp, 1, |_, _| true).is_none());
        Ok(())
    })
}

#[test]
fn shorter_revisit_reuses_only_the_certified_prefix() -> Result<(), String> {
    use crate::whole_model::as_u64;
    let bytes = xdp("r2=*(u32*)(r1+0)
        r6=7
        r7=8
        goto again
    again:
        *(u8*)(r2+0)=r6
        *(u8*)(r2+1)=r7
        goto again");
    fn run<const SHARE: bool>(bytes: &[u8], k: usize) -> Result<Forest, String> {
        let limits = Limits {
            packet_capacity: 2,
            max_steps: 4 + 5 * 3 + k,
            ..Default::default()
        };
        let pins = BTreeMap::from([("packet_length".into(), 2u64)]);
        with_xdp_sources(bytes, &limits, Some(&pins), |s| {
            let XdpPlan {
                graph,
                program,
                execution,
            } = s.build_graph();
            program.require_prepared()?;
            traverse::<SHARE>(&graph, program, execution)
        })
    }
    for k in 0..=2 {
        let full = run::<false>(&bytes, k)?;
        let reused = run::<true>(&bytes, k)?;
        assert!(full.reused.is_empty());
        assert!(!reused.reused.is_empty());
        assert_eq!(full.instances.len(), reused.instances.len());
        let last = reused.instances.len() - 1;
        if k != 0 {
            assert!(
                reused.reused.contains_key(&last),
                "k={k}, origins={:?}",
                reused.reused
            );
        }
        for f in [&full, &reused] {
            let [pending] = f.pending.as_slice() else {
                panic!("one frontier")
            };
            assert!(pending.detail.contains("step"));
            assert_eq!(
                pending.condition.global.check(&Exp::Bool(true))?,
                SmtResult::Sat
            );
            assert_eq!(f.instances[last].steps, k);
            assert_eq!(f.instances[last].accesses.len(), k);
            assert_eq!(f.instances[last].observations.len(), k);
            assert_eq!(f.instances[last].factors.len(), k);
            let next = f
                .program
                .sources
                .get(&32)
                .unwrap()
                .factors
                .get(k)
                .unwrap_or(&f.program.migrations[&48]);
            assert_eq!(pending.location, next.instruction.file_offset);
            assert_eq!(
                as_u64(&pending.condition.global.state["xdp_pc"]),
                Some(32 + 8 * (k as u64))
            );
            for j in 0..2 {
                let key = ObservationKey {
                    pc: 32 + 8 * j,
                    ordinal: 0,
                    kind: "packet_write",
                };
                let tree = f.query_site(key).unwrap();
                assert_eq!(tree.leaves.len(), 5 + usize::from(j < k as u64));
                assert_eq!(tree.pending, [0]);
                for r in tree.references() {
                    let occurrence = f.occurrence(r).unwrap();
                    assert_eq!(as_u64(&occurrence.event.fields["value"]), Some(7 + j));
                    assert_eq!(as_u64(&occurrence.event.fields["offset"]), Some(j));
                    let selected = f.demand_history(r).unwrap();
                    let cut = selected.last().unwrap();
                    assert_eq!(cut.instance, r.instance_ref());
                    assert_eq!(cut.choice.pc, key.pc);
                    assert!(cut.selected.observation);
                    assert!(cut.cutoff.is_some());
                }
            }
        }
        for (a, b) in full.instances.iter().zip(&reused.instances) {
            assert_eq!(a.steps, b.steps);
            assert!(
                a.factors
                    .iter()
                    .map(|f| f.pc)
                    .eq(b.factors.iter().map(|f| f.pc))
            );
            assert_eq!(a.observations.len(), b.observations.len());
            assert_eq!(a.accesses.len(), b.accesses.len());
            for (l, r) in a.accesses.iter().zip(&b.accesses) {
                assert_eq!(
                    (l.instruction, l.direction, l.width, &l.data, &l.offset),
                    (r.instruction, r.direction, r.width, &r.data, &r.offset)
                );
            }
            for (l, r) in a.observations.iter().zip(&b.observations) {
                for step in [l, r] {
                    assert_eq!(
                        step.relation.global.check(&Exp::Bool(true))?,
                        SmtResult::Sat
                    );
                }
                let left = full.migration_history(l.reference).unwrap();
                let right = reused.migration_history(r.reference).unwrap();
                assert!(left.iter().map(|s| s.edge).eq(right.iter().map(|s| s.edge)));
                let selected = |f: &Forest, r| {
                    f.demand_history(r)
                        .unwrap()
                        .into_iter()
                        .map(|s| {
                            (
                                s.choice.pc,
                                s.direction.map(|m| m.edge),
                                s.cutoff.map(|c| c.ordinal),
                            )
                        })
                        .collect::<Vec<_>>()
                };
                assert_eq!(selected(&full, l.reference), selected(&reused, r.reference));
            }
        }
    }
    Ok(())
}
