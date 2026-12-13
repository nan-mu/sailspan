//! Apply the native source and migration relations at a queued arrival.
//! The shared traversal owns history identities and path admission.
use super::*;
use forward::Frontier;

impl Forest {
    fn next_instance(&self) -> Result<InstanceRef, String> {
        Ok(InstanceRef {
            scope: self.scope.ok_or("missing inference scope")?,
            index: self.instances.len(),
        })
    }
}

impl<'ir> WorkItem<'ir> {
    pub(super) fn migrate(
        self,
        queue: &mut Frontier<Self>,
        graph: &SourceGraph,
        migration: &Migration,
        forest: &mut Forest,
        evaluator: &mut Evaluator<'ir, '_>,
        reuse: &mut Continuations<'ir, continuations::Direction>,
    ) -> Result<(), String> {
        let entities = evaluator.inference_interface;
        let Self {
            pc,
            history,
            state,
            remaining,
            global,
            incoming,
            migrations,
        } = self;
        let mut local = LocalInput {
            state,
            remaining_steps: remaining,
        };
        if queue.budget.begin(remaining, Ok(())).is_ok() {
            let conditional = migration.edges.iter().any(|edge| edge.arm == Arm::Taken);
            forest
                .program
                .migrations
                .get_mut(&pc)
                .ok_or("missing control step")?
                .prepare(&graph.decode, conditional, evaluator);
        }
        let operation = &forest.program.migrations[&pc];
        let mut input = InputRelation::bind_operands(global, &operation.operands, entities)?;
        local.state.install_bindings(&input)?;
        let written = BTreeSet::new();
        let mut bindings = LocalBindings::default();
        let predecessor = incoming.as_ref().map(|inlet| inlet.predecessor);
        reuse.arrive(queue.incoming.as_ref());
        let eligible = queue
            .budget
            .begin(
                remaining,
                operation.unresolved.as_deref().map_or(Ok(()), Err),
            )
            .is_ok();
        let hits = eligible
            .then(|| forest.replay_directions(reuse, &local, predecessor, &input, pc))
            .flatten()
            .filter(|group| group.len() <= queue.budget.capacity());
        let mut start = None;
        let mut tickets = Vec::new();
        let exits = if let Some(hits) = hits {
            // A short budget uses the ordinary all-guards cut, never the
            // strict subset that happens to fit.
            if !queue.budget.admit(hits.len()) {
                return Err("migration partition no longer fits its reservation".into());
            }
            tickets = hits.iter().map(|(_, hit)| hit.next.clone()).collect();
            continuations::apply_directions(
                hits,
                &input,
                &mut bindings.definitions,
                operation.instruction,
                evaluator,
            )?
        } else {
            if eligible {
                let join = graph.predecessors.get(&pc).is_some_and(|v| v.len() > 1);
                start = reuse.begin(pc, join, &local.state.frame, local.state.checkpoint());
            }
            evaluator.instruction_step(
                &mut queue.budget,
                operation,
                local,
                Some(ReachingInputs {
                    entry: &input,
                    interface: &operation.operands,
                    written: &written,
                }),
            )?
        };
        input = input.at_arrival(
            std::slice::from_ref(operation),
            &operation.operands,
            &exits,
            entities,
        )?;
        let expected = exits.len();
        for (arm, exit) in exits.into_iter().enumerate() {
            let reusable = exit.consumed_steps == 1
                && exit.factors.len() == 1
                && exit.attempted_factor.is_none()
                && exit.records.is_empty()
                && exit.accesses.is_empty();
            let Evaluated {
                transfer,
                relation,
                factors,
                attempted_factor,
                observations,
                remaining,
                location,
                ..
            } = bind_exit(
                &mut bindings,
                forest.next_instance()?,
                entities,
                &input,
                exit,
                remaining,
            )?;
            if !observations.is_empty() {
                return Err(format!(
                    "migration emitted a Sail observation at {location:#x}"
                ));
            }
            let native = factors
                .first()
                .or(attempted_factor.as_ref())
                .and_then(|factor| {
                    operation
                        .relation
                        .as_ref()?
                        .cases
                        .get(&factor.case)?
                        .exits
                        .get(factor.exit)
                });
            let taken = native
                .and_then(|exit| exit.taken)
                .or_else(|| graph.interface.direction(&relation.global));
            let edge = match &transfer {
                Transfer::Continue { target, .. } => select_edge(&migration.edges, *target, taken),
                Transfer::Unresolved { .. } => {
                    native.and_then(|exit| select_edge(&migration.edges, exit.target, exit.taken))
                }
                Transfer::Terminate { .. } => None,
            };
            let detail = match &transfer {
                Transfer::Continue { target, .. } => match edge.and_then(|edge| edge.target) {
                    Some(pc)
                        if graph.owners.contains_key(&pc) || graph.migrations.contains_key(&pc) =>
                    {
                        match relation.global.check(&Expression::Bool(true))? {
                            SmtResult::Unsat => continue,
                            SmtResult::Unknown => {
                                Some("Isla solver returned unknown for composed migration".into())
                            }
                            SmtResult::Sat => None,
                        }
                    }
                    _ => Some(format!(
                        "Sail migration target {target:?} is outside the graph"
                    )),
                },
                Transfer::Unresolved { detail, .. } => Some(detail.clone()),
                Transfer::Terminate { .. } => Some("migration terminated unexpectedly".into()),
            };
            if let Some(detail) = detail {
                forest.pending.push(Pending {
                    arrival: predecessor.map(|id| forest.instances[id].arrival),
                    instance: predecessor,
                    location,
                    edge,
                    migrations: migrations.clone(),
                    detail,
                    condition: relation,
                });
                continue;
            }
            let edge = edge.ok_or("feasible migration lacks an edge")?;
            let Transfer::Continue { state, .. } = transfer else {
                unreachable!()
            };
            let output = Arc::new(relation);
            let step = Arc::new(MigrationStep {
                previous: migrations.clone(),
                edge,
                relation: factors.first().and(operation.relation.clone()),
                factor: factors.first().copied(),
                input: Arc::clone(&input),
                output: Arc::clone(&output),
            });
            if reusable && let Some(start) = &mut start {
                start.record(
                    (predecessor, step.clone()),
                    &state.frame,
                    state.checkpoint(),
                    std::iter::empty(),
                );
            }
            let via = tickets
                .get(arm)
                .cloned()
                .or_else(|| start.as_ref()?.ticket(arm));
            let history = queue.words.extend(history, edge);
            queue.schedule(
                WorkItem {
                    pc: edge.target.ok_or("feasible migration lacks a target")?,
                    history,
                    state: *state,
                    remaining,
                    global: Arc::clone(&output.global),
                    incoming: predecessor.map(|predecessor| Incoming {
                        predecessor,
                        edge,
                        input: Arc::clone(&input),
                        output,
                    }),
                    migrations: Some(step),
                },
                via,
            );
        }
        if let Some(start) = start {
            reuse.remember(start, 1, expected);
        }
        Ok(())
    }

    pub(super) fn apply_source(
        self,
        queue: &mut Frontier<Self>,
        graph: &SourceGraph,
        forest: &mut Forest,
        histories: &mut Histories,
        evaluator: &mut Evaluator<'ir, '_>,
        reuse: &mut Continuations<'ir>,
    ) -> Result<(), String> {
        let entities = evaluator.inference_interface;
        let Self {
            pc,
            history,
            state,
            remaining,
            global,
            incoming,
            migrations,
        } = self;
        let mut local = LocalInput {
            state,
            remaining_steps: remaining,
        };
        let &(owner, start_index) = graph
            .owners
            .get(&pc)
            .ok_or_else(|| format!("missing source at {pc:#x}"))?;
        let source = &graph.sources[&owner];
        let task = &graph.tasks[&owner];
        // Only an actual open transfer can leave the explicit predecessor
        // closure. An unrelated indirect jump does not relax this test.
        let known = |from| task.ancestors.contains(&from);
        let follows = |start| {
            let mut at = migrations.as_deref();
            while let Some(m) = at {
                if m.edge.arm == Arm::Jump
                    && m.factor.is_none()
                    && graph
                        .sources
                        .get(&m.edge.source)
                        .is_some_and(|s| s.exits.iter().any(|e| e.arm == Arm::Unresolved))
                {
                    return m
                        .edge
                        .target
                        .is_some_and(|to| known(graph.owners.get(&to).map_or(to, |p| p.0)));
                }
                if m.edge.source == start {
                    break;
                }
                at = m.previous.as_deref();
            }
            false
        };
        let prior = incoming
            .as_ref()
            .map(|inlet| forest.instances[inlet.predecessor].source);
        for from in [
            Some(graph.entry),
            prior,
            migrations.as_ref().map(|s| s.edge.source),
        ]
        .into_iter()
        .flatten()
        {
            let from = graph.owners.get(&from).map_or(from, |p| p.0);
            if !known(from) && !follows(from) {
                return Err(format!(
                    "arrival history disagrees with the base task at {pc:#x} from {from:#x}"
                ));
            }
        }
        let mut bindings = LocalBindings::default();
        if queue.budget.begin(remaining, Ok(())).is_ok() {
            forest
                .program
                .sources
                .get_mut(&owner)
                .ok_or("missing source relation")?
                .prepare(&graph.decode, evaluator, start_index, remaining);
        }
        let program = task
            .available(source.entry, &forest.program)
            .ok_or_else(|| format!("base task lacks the source relation at {pc:#x}"))?;
        let suffix =
            (start_index != 0).then(|| OperandInterface::source(&program.factors[start_index..]));
        let operands = suffix.as_ref().unwrap_or(&program.operands);
        let mut input = InputRelation::bind_operands(global, operands, entities)?;
        let predecessor = incoming.as_ref().map(|inlet| inlet.predecessor);
        reuse.arrive(queue.incoming.as_ref());
        let eligible = queue.budget.capacity() != 0;
        let cached = if eligible {
            forest.replay_source(reuse, &local, predecessor, &input, pc)
        } else {
            None
        };
        let mut start = None;
        let mut via = None;
        let exits = if let Some((frame, hit)) = cached {
            via = Some(hit.next.clone());
            local.state.frame = frame;
            forest.reused.insert(forest.instances.len(), hit.result);
            vec![forest.apply_hit(hit, local, program, evaluator)?]
        } else {
            if eligible {
                let join = graph
                    .predecessors
                    .get(&pc)
                    .is_some_and(|edges| edges.len() > 1);
                start = reuse.begin(pc, join, &local.state.frame, local.state.checkpoint());
            }
            let exits = program.apply(
                evaluator,
                &mut queue.budget,
                local,
                &input,
                start_index,
                operands,
            )?;
            if !program.can_share(&exits) {
                start = None;
            }
            exits
        };
        input = input.at_arrival(&program.factors[start_index..], operands, &exits, entities)?;
        let (arrival, arrival_case) = histories.arrive(
            &mut forest.arrivals,
            &mut forest.first_arrivals,
            history,
            pc,
            predecessor.map(|id| forest.instances[id].arrival),
            ArrivalCase {
                input: Arc::clone(&input),
                predecessor,
                migrations: migrations.clone(),
                results: Vec::new(),
            },
        );
        if exits.is_empty() {
            forest.pending.push(Pending {
                arrival: Some(arrival),
                instance: None,
                location: evaluator.image.instructions[&pc].file_offset,
                edge: None,
                migrations: migrations.clone(),
                detail: "reachable source has no execution result".into(),
                condition: OutputRelation::identity(&input),
            });
        }
        for exit in exits {
            let id = forest.instances.len();
            let steps = exit.consumed_steps;
            let Evaluated {
                transfer,
                relation,
                observations,
                accesses,
                factors,
                remaining,
                location,
                ..
            } = bind_exit(
                &mut bindings,
                forest.next_instance()?,
                entities,
                &input,
                exit,
                remaining,
            )?;
            if let Some(inlet) = &incoming {
                forest.instances[inlet.predecessor].successors.push(id);
            }
            if let Transfer::Unresolved { detail, .. } = &transfer {
                forest.pending.push(Pending {
                    arrival: Some(arrival),
                    instance: Some(id),
                    location,
                    edge: None,
                    migrations: migrations.clone(),
                    detail: detail.clone(),
                    condition: relation.clone(),
                });
            }
            forest.arrivals[arrival].cases[arrival_case]
                .results
                .push(id);
            forest.instances.push(Instance {
                arrival,
                arrival_case,
                steps,
                source: pc,
                input: Arc::clone(&input),
                output: relation.clone(),
                predecessor: incoming.as_ref().map(clone_inlet),
                migrations: migrations.clone(),
                observations,
                accesses,
                factors,
                successors: Vec::new(),
                terminated: matches!(transfer, Transfer::Terminate { .. }),
                fault: match &transfer {
                    Transfer::Terminate { fault, .. } => fault.clone(),
                    _ => None,
                },
            });
            if let Some(mut prior) = start.take() {
                let completed = match &transfer {
                    Transfer::Continue { state, .. } => Some((&state.frame, state.checkpoint())),
                    Transfer::Terminate {
                        frame,
                        checkpoint,
                        fault: None,
                        ..
                    } => Some((frame.as_ref(), checkpoint)),
                    _ => None,
                };
                if let Some((frame, output)) = completed {
                    prior.record(
                        id,
                        frame,
                        output,
                        forest.instances[id]
                            .observations
                            .iter()
                            .map(|o| o.relation.global.checkpoint()),
                    );
                    via = prior.ticket(0);
                    reuse.remember(prior, program.factors.len(), 1);
                }
            }
            let Transfer::Continue { state, target } = transfer else {
                continue;
            };
            let edge = program
                .exits
                .iter()
                .copied()
                .find(|edge| edge.target == target && target.is_some())
                .or_else(|| {
                    program
                        .exits
                        .iter()
                        .any(|e| e.arm == Arm::Unresolved)
                        .then_some(Edge {
                            source: owner,
                            target,
                            arm: Arm::Jump,
                        })
                });
            let Some(target) = edge.and_then(|edge| edge.target).filter(|target| {
                graph.owners.contains_key(target) || graph.migrations.contains_key(target)
            }) else {
                forest.pending.push(Pending {
                    arrival: Some(arrival),
                    instance: Some(id),
                    location,
                    edge,
                    migrations: migrations.clone(),
                    detail: format!("Sail source target {target:?} is outside the graph"),
                    condition: relation,
                });
                continue;
            };
            let edge = edge.ok_or("sequential transfer lacks an edge")?;
            let connector_input = InputRelation::bind(Arc::clone(&relation.global));
            let connector_output = Arc::new(OutputRelation::identity(&connector_input));
            let (history, migrations) =
                if graph.owners.contains_key(&target) || edge.arm == Arm::Jump {
                    (
                        queue.words.extend(history, edge),
                        Some(Arc::new(MigrationStep {
                            previous: migrations.clone(),
                            edge,
                            relation: None,
                            factor: None,
                            input: Arc::clone(&connector_input),
                            output: Arc::clone(&connector_output),
                        })),
                    )
                } else {
                    (history, migrations.clone())
                };
            queue.schedule(
                WorkItem {
                    pc: target,
                    history,
                    state: *state,
                    remaining,
                    global: Arc::clone(&relation.global),
                    incoming: Some(Incoming {
                        predecessor: id,
                        edge,
                        input: connector_input,
                        output: connector_output,
                    }),
                    migrations,
                },
                via.take(),
            );
        }
        forest.helper_keys.extend(bindings.helper_keys);
        Ok(())
    }
}
