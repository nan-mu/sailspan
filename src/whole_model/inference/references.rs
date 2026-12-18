//! Coordinates are local to one evaluation. Its entry scope stays unique
//! even after the forest is dropped, and survives moves and structural copies.
use super::{Forest, Instance, InstanceId, Occurrence};
use serde::Serialize;

/// An instance index bound to the forest that produced it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub struct InstanceRef {
    pub(super) scope: usize,
    pub index: InstanceId,
}

/// A slot in one forest. Shared slots can resolve to the same
/// [`Occurrence::reference`]. The scope is process-local.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub struct ObservationRef {
    pub(super) scope: usize,
    pub instance: InstanceId,
    pub event: usize,
}

impl InstanceRef {
    /// Select a slot in this result, including a shared prefix.
    /// [`Forest::occurrence`] checks the slot when resolving it.
    pub fn observation(self, event: usize) -> ObservationRef {
        ObservationRef {
            scope: self.scope,
            instance: self.index,
            event,
        }
    }
}

impl ObservationRef {
    pub fn instance_ref(self) -> InstanceRef {
        InstanceRef {
            scope: self.scope,
            index: self.instance,
        }
    }
}

impl Forest {
    /// The evaluation that supplied this result. Different incoming
    /// histories still own their individual states and prefixes.
    pub fn continuation_origin(&self, reference: InstanceRef) -> Option<InstanceRef> {
        self.resolve_instance(reference)?;
        self.instance_ref(
            self.reused
                .get(&reference.index)
                .copied()
                .unwrap_or(reference.index),
        )
    }

    /// Bind a local index to this forest, including results without observations.
    pub fn instance_ref(&self, instance: InstanceId) -> Option<InstanceRef> {
        self.instances.get(instance)?;
        Some(InstanceRef {
            scope: self.scope?,
            index: instance,
        })
    }

    pub(super) fn resolve_instance(&self, reference: InstanceRef) -> Option<&Instance> {
        if self.scope? != reference.scope {
            return None;
        }
        self.instances.get(reference.index)
    }

    /// Resolve a local slot. For shared occurrences, use the returned
    /// [`Occurrence::reference`] as the canonical identity.
    pub fn occurrence(&self, reference: ObservationRef) -> Option<&Occurrence> {
        let node = self.resolve_instance(reference.instance_ref())?;
        let occurrence = node.observations.get(reference.event)?;
        // A shared slot may be a separate allocation. Check the owner's
        // identity without requiring pointer equality or the same instance.
        let owner = occurrence.reference;
        if owner != reference {
            let original = self.resolve_instance(owner.instance_ref())?;
            if original.observations.get(owner.event)?.reference != owner {
                return None;
            }
        }
        Some(occurrence)
    }

    /// Resolve the immediately preceding occurrence at a physical slot.
    /// This also works at a shared copy before following its owner.
    pub(crate) fn previous_at(
        &self,
        id: InstanceId,
        index: usize,
    ) -> Result<Option<ObservationRef>, String> {
        let mut node = self
            .instances
            .get(id)
            .ok_or("missing observation instance")?;
        if index >= node.observations.len() {
            return Err("invalid observation slot".into());
        }
        if index != 0 {
            return Ok(Some(node.observations[index - 1].reference));
        }
        for _ in 0..self.instances.len() {
            let Some(inlet) = &node.predecessor else {
                return Ok(None);
            };
            node = self
                .instances
                .get(inlet.predecessor)
                .ok_or("missing predecessor result")?;
            if let Some(last) = node.observations.last() {
                return Ok(Some(last.reference));
            }
        }
        Err("cyclic forest predecessor".into())
    }
}
