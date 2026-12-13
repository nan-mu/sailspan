//! A cached expansion never supplies a predecessor, arrival or migration.
//! A successful replay still goes through the normal binding and scheduling.
use super::*;
use crate::whole_model::{
    as_u64,
    continuation::{Hit, same_conditions},
};

impl SourceRelation {
    pub(super) fn can_share(&self, exits: &[LocalOutput]) -> bool {
        let [exit] = exits else { return false };
        matches!(
            exit.transfer,
            Transfer::Continue {
                target: Some(_),
                ..
            }
        ) && exit.records.is_empty()
            && exit.accesses.is_empty()
            && exit.factors.len() == self.factors.len()
            && exit.consumed_steps == exit.factors.len()
            && exit.attempted_factor.is_none()
    }
}

impl Forest {
    // Equal incoming states plus an identical preceding factor selection
    // and identical scoped outputs suffice. In particular an overwritten
    // difference at the predecessor must not be hidden by a later jump.
    fn same_previous(&self, current: Option<InstanceId>, cached: Option<InstanceId>) -> bool {
        let (a, b) = match (current, cached) {
            (Some(a), Some(b)) => (&self.instances[a], &self.instances[b]),
            (None, None) => return true,
            _ => return false,
        };
        a.source == b.source
            && a.factors == b.factors
            && a.output.o == b.output.o
            && a.output.p == b.output.p
            && a.output.mapping == b.output.mapping
            && a.output.guards == b.output.guards
            && a.output.updates == b.output.updates
            && a.output.global.same_state(&b.output.global)
            && a.input.global.same_state(&b.input.global)
            && same_conditions(a.input.global.checkpoint(), b.input.global.checkpoint())
            && same_conditions(a.output.global.checkpoint(), b.output.global.checkpoint())
    }

    pub(super) fn replay_source<'ir>(
        &self,
        reuse: &Continuations<'ir>,
        local: &mut LocalInput<'ir>,
        predecessor: Option<InstanceId>,
        input: &InputRelation,
        pc: Address,
    ) -> Option<Hit> {
        reuse.find(
            pc,
            &mut local.state.frame,
            &local.state.checkpoint,
            local.remaining_steps,
            |id| {
                let earlier = &self.instances[id];
                input.global.same_state(&earlier.input.global)
                    && self.same_previous(
                        predecessor,
                        earlier.predecessor.as_ref().map(|p| p.predecessor),
                    )
            },
        )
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
        let mut state = MachineState::reachable(local.state.frame, hit.output);
        state.provenance = previous.output.global.bindings().cloned();
        let target = reg(&state.frame, evaluator.pc).and_then(as_u64);
        Ok(LocalOutput {
            transfer: Transfer::Continue {
                state: Box::new(state),
                target,
            },
            records: vec![],
            accesses: vec![],
            factors: previous.factors.clone(),
            attempted_factor: None,
            consumed_steps: previous.factors.len(),
            location,
        })
    }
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
