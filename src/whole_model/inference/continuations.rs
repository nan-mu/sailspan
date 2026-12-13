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

    // Equal incoming states plus an identical preceding factor selection
    // and identical scoped outputs suffice. In particular an overwritten
    // difference at the predecessor must not be hidden by a later jump.
    pub(super) fn same_previous(
        &self,
        current: Option<InstanceId>,
        cached: Option<InstanceId>,
    ) -> bool {
        let (a, b) = match (current, cached) {
            // The very same immutable predecessor result also preserves
            // private declarations. A syntactic comparison between two
            // different results cannot generally rebind those choices.
            (Some(a), Some(b)) if a == b => return self.instances.get(a).is_some(),
            (Some(a), Some(b)) => (&self.instances[a], &self.instances[b]),
            (None, None) => return true,
            _ => return false,
        };
        a.source == b.source
            && a.steps == b.steps
            && a.factors == b.factors
            && a.output.o == b.output.o
            && a.output.p == b.output.p
            && a.output.global.symbols == a.output.mapping
            && b.output.global.symbols == b.output.mapping
            && same_block(&b.output.definitions, &a.output.definitions)
            && [&a.output, &b.output].into_iter().all(|out| {
                out.definitions
                    .iter()
                    .filter_map(|d| match d {
                        isla_lib::smt::smtlib::Def::Assert(guard) => Some(guard),
                        _ => None,
                    })
                    .eq(&out.guards)
            })
            && a.output.updates == b.output.updates
            && a.output.global.retains_state(&b.output.global)
            && a.input.global.retains_state(&b.input.global)
            && same_conditions(a.input.global.checkpoint(), b.input.global.checkpoint())
            && same_conditions(a.output.global.checkpoint(), b.output.global.checkpoint())
    }

    pub(super) fn replay_source<'ir>(
        &self,
        reuse: &Continuations<'ir>,
        local: &LocalInput<'ir>,
        predecessor: Option<InstanceId>,
        input: &InputRelation,
        pc: Address,
    ) -> Option<(Frame<'ir>, Hit)> {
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
                        && input.global.retains_state(&earlier.input.global)
                        && self.same_previous(
                            predecessor,
                            earlier.predecessor.as_ref().map(|p| p.predecessor),
                        )
                },
            )?
            .try_into()
            .ok()?;
        Some(one)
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
