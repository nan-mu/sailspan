//! A cached expansion never supplies a predecessor, arrival or migration.
//! A successful replay still goes through the normal binding and scheduling.
use super::*;
use crate::whole_model::{
    as_u64,
    continuation::{Hit, same_block, same_conditions},
};

impl SourceRelation {
    pub(super) fn can_share(&self, exits: &[LocalOutput]) -> bool {
        let [exit] = exits else { return false };
        matches!(
            exit.transfer,
            Transfer::Continue {
                target: Some(_),
                ..
            } | Transfer::Terminate { fault: None, .. }
        ) && exit.records.iter().all(|record| {
            matches!(record, LocalRecord::Observation(o)
                if (o.key.is_some() || o.event.kind == "finish") && o.helper_key.is_none())
        }) && exit.consumed_steps == self.factors.len()
            && exit.attempted_factor.is_none()
    }
}

pub(super) enum Reuse<'ir> {
    Complete(Box<(Frame<'ir>, Hit)>),
    Prefix(InstanceId),
}

pub(super) type Direction = (Option<InstanceId>, Arc<MigrationStep>);

impl Forest {
    pub(super) fn replay_directions<'ir>(
        &self,
        reuse: &Continuations<'ir, Direction>,
        local: &LocalInput<'ir>,
        predecessor: Option<InstanceId>,
        input: &InputRelation,
        pc: Address,
    ) -> Option<Vec<(Frame<'ir>, Hit<Direction>)>> {
        reuse.find(
            pc,
            &local.state.frame,
            local.state.checkpoint(),
            local.remaining_steps,
            |(past, step), shifted| {
                (!shifted || step.output.o.is_empty())
                    && input.global.retains_state(&step.input.global)
                    && self.same_previous(predecessor, *past)
            },
        )
    }

    pub(super) fn same_previous(
        &self,
        current: Option<InstanceId>,
        cached: Option<InstanceId>,
    ) -> bool {
        self.previous_outputs(current, cached, None)
    }

    // Either compare the identical evaluation or prove equality by
    // projection of two aligned, deterministic, pure predecessor outputs.
    // The caller separately checks the complete joint input at the join.
    fn previous_outputs(
        &self,
        current: Option<InstanceId>,
        cached: Option<InstanceId>,
        via: Option<(Address, &MigrationStep, &MigrationStep)>,
    ) -> bool {
        let (a, b) = match (current, cached) {
            (Some(a), Some(b)) if a == b => return self.instances.get(a).is_some(),
            (Some(a), Some(b)) => (&self.instances[a], &self.instances[b]),
            (None, None) => return true,
            _ => return false,
        };
        let (x, y) = (&a.output, &b.output);
        if x.o != y.o
            || x.p != y.p
            || x.global.symbols != x.mapping
            || y.global.symbols != y.mapping
            || !same_block(&y.definitions, &x.definitions)
            || ![x, y].into_iter().all(|out| {
                out.definitions
                    .iter()
                    .filter_map(|d| match d {
                        isla_lib::smt::smtlib::Def::Assert(g) => Some(g),
                        _ => None,
                    })
                    .eq(&out.guards)
            })
            || !same_conditions(x.global.checkpoint(), y.global.checkpoint())
        {
            return false;
        }
        if a.source == b.source
            && a.steps == b.steps
            && a.factors == b.factors
            && x.updates == y.updates
            && x.global.retains_state(&y.global)
            && a.input.global.retains_state(&b.input.global)
            && same_conditions(a.input.global.checkpoint(), b.input.global.checkpoint())
        {
            return true;
        }
        // Updates only describe changes in value. Check actual committed
        // output locations too, so an additional equal-value write cannot
        // disappear when forming the output tuple.
        let (Some(left), Some(right)) = (self.pure_outputs(a), self.pure_outputs(b)) else {
            return false;
        };
        if left != right || !x.global.retains_environment(&y.global) {
            return false;
        }
        let coordinate = if a.source == b.source {
            None
        } else {
            let (Some(control), Some((join, ma, mb))) = (self.program.control, via) else {
                return false;
            };
            // Align only the proven outgoing coordinates. Data, links,
            // conditions and the complete later entry retain their values.
            if !self.exits_via(a, ma, join, control) || !self.exits_via(b, mb, join, control) {
                return false;
            }
            Some(control)
        };
        // A delta omits an equal-value write. Compare the resulting
        // components at the actual output locations, interpreting an
        // omitted component by its incoming value on that same side.
        x.global.state.len() == y.global.state.len()
            && x.global.state.iter().all(|(key, value)| {
                Some(*key) == coordinate || y.global.state.get(key) == Some(value)
            })
            && x.updates.keys().chain(y.updates.keys()).all(|key| {
                Some(*key) == coordinate
                    || x.updates.get(key).or_else(|| a.input.global.state.get(key))
                        == y.updates.get(key).or_else(|| b.input.global.state.get(key))
            })
    }

    fn pure_outputs(&self, n: &Instance) -> Option<BTreeSet<Slot>> {
        let source = self.program.sources.get(&n.source)?;
        if n.terminated
            || n.fault.is_some()
            || !n.accesses.is_empty()
            || !n.observations.is_empty()
            || n.factors.len() != source.factors.len()
        {
            return None;
        }
        let projection = source.project(&n.factors)?;
        if projection.p.iter().any(|f| {
            let e = f.native;
            e.fault.is_some()
                || e.disposition != Some(0)
                || e.memory.is_some()
                || !e.candidates.is_empty()
        }) {
            return None;
        }
        Some(projection.o.into_keys().collect())
    }

    fn exits_via(&self, n: &Instance, jump: &MigrationStep, join: Address, control: &str) -> bool {
        let Some(s) = self.program.sources.get(&n.source) else {
            return false;
        };
        let [
            Edge {
                arm: Arm::Sequential,
                target: Some(end),
                ..
            },
        ] = s.exits.as_slice()
        else {
            return false;
        };
        let Some(choice) = jump.factor else {
            return false;
        };
        let Some(leg) = jump
            .relation
            .as_ref()
            .and_then(|r| r.cases.get(&choice.case))
            .and_then(|c| c.exits.get(choice.exit))
        else {
            return false;
        };
        let here = |g: &GlobalRelation| g.state.get(control).and_then(|v| as_u64(v));
        jump.edge
            == Edge {
                source: *end,
                arm: Arm::Jump,
                target: Some(join),
            }
            && choice.pc == *end
            && leg.disposition == Some(0)
            && leg.taken.is_none()
            && leg.target == Some(join)
            && here(&n.output.global) == Some(*end)
            && n.output.updates.get(control).and_then(|v| as_u64(v)) == Some(*end)
            && here(&jump.input.global) == Some(*end)
            && here(&jump.output.global) == Some(join)
    }

    pub(super) fn replay_source<'ir>(
        &self,
        reuse: &Continuations<'ir>,
        local: &LocalInput<'ir>,
        predecessor: Option<InstanceId>,
        input: &InputRelation,
        pc: Address,
        via: Option<&MigrationStep>,
    ) -> Option<Reuse<'ir>> {
        let compatible = |id: usize| {
            let earlier = &self.instances[id];
            input.global.retains_state(&earlier.input.global)
                && self.previous_outputs(
                    predecessor,
                    earlier.predecessor.as_ref().map(|p| p.predecessor),
                    via.zip(earlier.migrations.as_deref())
                        .map(|(a, b)| (pc, a, b)),
                )
        };
        if let Some(origin) = reuse.prefix(
            pc,
            &local.state.frame,
            local.state.checkpoint(),
            local.remaining_steps,
            compatible,
        ) {
            return Some(Reuse::Prefix(origin));
        }
        let [one]: [_; 1] = reuse
            .find(
                pc,
                &local.state.frame,
                &local.state.checkpoint,
                local.remaining_steps,
                |&id, shifted| {
                    let earlier = &self.instances[id];
                    (!shifted
                        || (earlier.output.o.is_empty()
                            && earlier.observations.iter().all(|o| o.relation.o.is_empty())))
                        && compatible(id)
                },
            )?
            .try_into()
            .ok()?;
        Some(Reuse::Complete(Box::new(one)))
    }

    pub(super) fn apply_hit<'ir>(
        &self,
        hit: Hit,
        local: LocalInput<'ir>,
        program: &SourceRelation,
        evaluator: &Evaluator<'ir, '_>,
    ) -> Result<LocalOutput<'ir>, String> {
        let previous = &self.instances[hit.result];
        let location = program
            .factors
            .last()
            .ok_or("empty source on continuation")?
            .instruction
            .file_offset;
        if previous.observations.len() != hit.prefixes.len() {
            return Err("missing replayed Sail observation prefix".into());
        }
        let records = previous
            .observations
            .iter()
            .zip(hit.prefixes)
            .map(|(old, checkpoint)| {
                let at = &old.relation.global;
                LocalRecord::Observation(Arc::new(LocalObservation {
                    pc: old.pc,
                    ordinal: old.ordinal,
                    event: old.event.clone(),
                    key: old.key.clone(),
                    helper_key: None,
                    snapshot: Arc::new(ObservationState {
                        checkpoint,
                        state: super::super::RelationState {
                            entities: at.state.clone(),
                            provenance: at.bindings().cloned(),
                        },
                    }),
                }))
            })
            .collect();
        let provenance = previous.output.global.bindings().cloned();
        let transfer = if previous.terminated {
            Transfer::Terminate {
                frame: Box::new(local.state.frame),
                checkpoint: hit.output,
                provenance: provenance.map(Box::new),
                fault: None,
            }
        } else {
            let mut state = MachineState::reachable(local.state.frame, hit.output);
            state.provenance = provenance;
            let target = reg(&state.frame, evaluator.pc).and_then(as_u64);
            Transfer::Continue {
                state: Box::new(state),
                target,
            }
        };
        Ok(LocalOutput {
            cursor: None,
            allocations: Vec::new(),
            transfer,
            records,
            accesses: previous.accesses.clone(),
            factors: previous.factors.clone(),
            attempted_factor: None,
            consumed_steps: previous.steps,
            location,
        })
    }
}

pub(super) fn apply_directions<'ir>(
    hits: Vec<(Frame<'ir>, Hit<Direction>)>,
    input: &InputRelation,
    definitions: &mut Definitions,
    instruction: SailInstruction,
    evaluator: &Evaluator<'ir, '_>,
) -> Result<Vec<LocalOutput<'ir>>, String> {
    let mut scopes = HashMap::new();
    hits.into_iter()
        .map(|(frame, hit)| {
            let prior = &hit.result.1;
            let declarations = hit.declarations(
                &mut scopes,
                |sym| prior.output.global.symbols.get(&sym).map(|v| v.scope),
                fresh_scope,
            )?;
            definitions.reissued(input.global.checkpoint(), &hit.output, &declarations)?;
            let target = reg(&frame, evaluator.pc).and_then(as_u64);
            if target != prior.edge.target {
                return Err("cached migration lost its target".into());
            }
            let mut state = MachineState::reachable(frame, hit.output);
            state.provenance = prior.output.global.bindings().cloned();
            Ok(LocalOutput {
                cursor: None,
                allocations: Vec::new(),
                transfer: Transfer::Continue {
                    state: Box::new(state),
                    target,
                },
                records: Vec::new(),
                accesses: Vec::new(),
                factors: prior.factor.into_iter().collect(),
                attempted_factor: None,
                consumed_steps: 1,
                location: instruction.file_offset,
            })
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::whole_model::assembly::xdp;

    #[test]
    fn the_preceding_local_outputs_are_a_separate_obligation() {
        let code = xdp("r0=2\nloop:\nr0=2\ngoto loop");
        let mut f = analyze_xdp(
            &code,
            &Limits {
                packet_capacity: 1,
                max_steps: 15,
                ..Limits::default()
            },
            None,
        )
        .unwrap()
        .forest;
        let (&current, &origin) = f.reused.iter().next().expect("two visits should agree");
        let prior = |i: InstanceId| f.instances[i].predecessor.as_ref().unwrap().predecessor;
        let (current, origin) = (prior(current), prior(origin));
        assert_ne!(current, origin);
        assert!(f.same_previous(Some(current), Some(origin)));
        // The global entry of the successor did not change, but the
        // predecessor now has a different visible output tuple.
        let saved = std::mem::take(&mut f.instances[current].output.updates);
        assert!(!saved.is_empty());
        assert!(!f.same_previous(Some(current), Some(origin)));
        f.instances[current].output.updates = saved;
        assert!(f.same_previous(Some(current), Some(origin)));
        assert!(!f.same_previous(Some(current), None));
    }
}
