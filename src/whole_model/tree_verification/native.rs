//! Read-only operations on the producer's original trees, occurrences and
//! Isla checkpoints. No second representation of the inference is required.
use isla_lib::smt::{Sym, smtlib::Def};
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Debug,
    hash::Hash,
};

use super::super::{
    Value, as_u64,
    ebpf::LogicalObject,
    inference::{
        GlobalRelation, Inference, ObservationKey, ObservationRef, ObservationTree, Occurrence,
    },
    observation::{self, covers},
};

/// Native symbols are local to a producer and a declaration scope.
pub trait NativeScope {
    type Id: Copy + Eq + Hash + Debug;
    fn inputs(&self) -> &BTreeMap<String, Value>;
    fn definitions(&self) -> impl Iterator<Item = &Def>;
    fn symbol_scope(&self, sym: Sym) -> Option<Self::Id>;
}

/// Implement directly on an inference result. The producer resolves each
/// reference in its own forest. Tree keys are local diagnostic coordinates.
pub trait ObservationIndex {
    type Scope: NativeScope;
    type Ref: Copy + Ord + Debug;
    type Tree;
    type Event;

    /// Check producer-specific integrity, including the pending index.
    fn validate(&self) -> Result<(), String>;
    fn entry(&self) -> Option<&Self::Scope>;
    /// Checked XDP entry packet and context bases, in that order. A producer
    /// with no layout evidence cannot establish pointer-field correspondence.
    fn xdp_layout(&self) -> Option<(u64, u64)> {
        None
    }
    /// The XDP environment gives this invocation exclusive use of one
    /// ordinary packet. Each packet event is a complete successful transfer.
    /// Other producers must supply that guarantee before using byte swaps.
    fn exclusive_packet(&self) -> bool {
        false
    }
    /// Include terminal faults and all pending prefixes.
    fn stops(&self) -> impl Iterator<Item = (&Self::Scope, String)>;
    /// Pending references in the same namespace as the producing forest.
    fn pending<'a>(&self, _tree: &'a Self::Tree) -> &'a [usize] {
        &[]
    }
    /// Subset whose structural continuations cannot be bounded by the graph.
    fn unclassified(&self) -> &[usize] {
        &[]
    }
    fn trees(&self) -> impl Iterator<Item = (ObservationKey, &Self::Tree)>;
    fn leaves<'a>(&'a self, tree: &'a Self::Tree) -> impl Iterator<Item = &'a [Self::Ref]>;
    /// Every canonical observation exactly once, independently of the index.
    fn references(&self) -> impl Iterator<Item = Self::Ref>;
    fn occurrence(&self, reference: Self::Ref) -> Option<&Self::Event>;
    fn site(event: &Self::Event) -> ObservationKey;
    fn prefix(event: &Self::Event) -> &Self::Scope;
    fn fields(event: &Self::Event) -> &BTreeMap<String, Value>;
    fn previous(&self, reference: Self::Ref) -> Result<Option<Self::Ref>, String>;
    /// Each successful key read at its own cut, with map ID and business key.
    fn helper_keys<'a>(
        &'a self,
        event: &'a Self::Event,
    ) -> impl Iterator<Item = (&'a Self::Scope, &'a Value, &'a Value)>;
}

impl NativeScope for GlobalRelation {
    type Id = usize;
    fn inputs(&self) -> &BTreeMap<String, Value> {
        &self.original
    }
    fn definitions(&self) -> impl Iterator<Item = &Def> {
        self.definitions()
    }
    fn symbol_scope(&self, sym: Sym) -> Option<usize> {
        self.symbols
            .get(&sym)
            .filter(|s| s.native == sym)
            .map(|s| s.scope)
    }
}

impl ObservationIndex for Inference {
    type Scope = GlobalRelation;
    type Ref = ObservationRef;
    type Tree = ObservationTree;
    type Event = Occurrence;

    fn validate(&self) -> Result<(), String> {
        let forest = &self.forest;
        self.validate_histories()?;
        let pending = (0..forest.pending.len()).collect();
        if !covers(&self.pending, &pending) {
            return Err("incomplete pending index".into());
        }
        let mut faults = BTreeSet::new();
        for (id, instance) in forest.instances.iter().enumerate() {
            if instance.fault.is_some() {
                faults.insert(id);
            }
            let source = &self.graph.sources[&instance.source];
            for (index, o) in instance.observations.iter().enumerate() {
                if !source
                    .ir
                    .iter()
                    .any(|slot| slot.pc == o.pc && slot.file_offset == o.event.file_offset)
                {
                    return Err(format!(
                        "observation {id}/{index} is outside source {:#x}",
                        instance.source
                    ));
                }
                let r = o.reference;
                let owner = forest.occurrence(r).ok_or("unresolved observation owner")?;
                if owner.reference != r
                    || forest.instances[r.instance].arrival != instance.arrival
                    || (r.instance != id
                        && forest.previous_at(r.instance, r.event)?
                            != forest.previous_at(id, index)?)
                    || owner.observation_key() != o.observation_key()
                    || owner.event.file_offset != o.event.file_offset
                    || owner.event.fields != o.event.fields
                    || owner.key != o.key
                    || owner.relation.mapping != o.relation.mapping
                    || (r.instance == id && r.event != index)
                {
                    return Err("inconsistent shared observation".into());
                }
                if o.relation.mapping != o.relation.global.symbols {
                    return Err("inconsistent native symbol mapping".into());
                }
                check_key(o)?;
            }
        }
        if !covers(&self.faults, &faults) {
            return Err("incomplete fault index".into());
        }
        observation::validate(
            &self.trees,
            forest.scope,
            &pending,
            &forest.targets,
            |r| {
                let o = forest.occurrence(r)?;
                (o.reference == r).then_some((o.observation_key(), r.instance))
            },
            |id| forest.tree_predecessor(id),
        )
    }

    fn entry(&self) -> Option<&GlobalRelation> {
        self.forest.entry.as_deref()
    }

    fn exclusive_packet(&self) -> bool {
        true
    }
    fn xdp_layout(&self) -> Option<(u64, u64)> {
        let state = &self.entry()?.state;
        Some((
            as_u64(state.get("xdp_packet_base")?)?,
            as_u64(state.get("xdp_ctx_base")?)?,
        ))
    }

    fn stops(&self) -> impl Iterator<Item = (&GlobalRelation, String)> {
        self.forest
            .pending
            .iter()
            .enumerate()
            .map(|(id, p)| {
                (
                    p.condition.global.as_ref(),
                    format!("pending at {:#x} (ref {id}): {}", p.location, p.detail),
                )
            })
            .chain(self.forest.instances.iter().filter_map(|node| {
                let fault = node.fault.as_ref()?;
                Some((
                    node.output.global.as_ref(),
                    format!("fault {} at {:#x}", fault.kind, fault.file_offset),
                ))
            }))
    }

    fn pending<'a>(&self, tree: &'a Self::Tree) -> &'a [usize] {
        &tree.pending
    }
    fn unclassified(&self) -> &[usize] {
        &self.forest.targets.unclassified
    }
    fn trees(&self) -> impl Iterator<Item = (ObservationKey, &ObservationTree)> {
        self.trees.iter().map(|(&site, t)| (site, t))
    }

    fn leaves<'a>(
        &'a self,
        tree: &'a ObservationTree,
    ) -> impl Iterator<Item = &'a [ObservationRef]> {
        tree.leaves.iter().map(|l| l.cases.as_slice())
    }

    fn references(&self) -> impl Iterator<Item = ObservationRef> {
        self.forest
            .instances
            .iter()
            .enumerate()
            .flat_map(|(id, node)| {
                node.observations
                    .iter()
                    .filter_map(move |o| (id == o.reference.instance).then_some(o.reference))
            })
    }

    fn occurrence(&self, reference: ObservationRef) -> Option<&Occurrence> {
        self.forest.occurrence(reference)
    }
    fn site(event: &Occurrence) -> ObservationKey {
        event.observation_key()
    }
    fn prefix(event: &Occurrence) -> &GlobalRelation {
        &event.relation.global
    }
    fn fields(event: &Occurrence) -> &BTreeMap<String, Value> {
        &event.event.fields
    }
    fn previous(&self, reference: ObservationRef) -> Result<Option<ObservationRef>, String> {
        let r = self
            .forest
            .occurrence(reference)
            .ok_or("missing prefix history")?
            .reference;
        if r != reference {
            return Err("expected a canonical occurrence".into());
        }
        self.forest.previous_at(r.instance, r.event)
    }
    fn helper_keys<'a>(
        &'a self,
        event: &'a Occurrence,
    ) -> impl Iterator<Item = (&'a GlobalRelation, &'a Value, &'a Value)> {
        self.forest
            .helper_keys
            .get(&event.reference)
            .into_iter()
            .flatten()
            .map(|key| (key.relation.global.as_ref(), &key.map_id, &key.read.value))
    }
}

fn check_key(o: &Occurrence) -> Result<(), String> {
    let kind = o.event.kind;
    if !kind.ends_with("_read") && !kind.ends_with("_write") {
        return Ok(());
    }
    let key = o.key.as_ref().ok_or("missing logical interval")?;
    let fields = &o.event.fields;
    let object = match &key.object {
        LogicalObject::Packet => "packet",
        LogicalObject::Context => "context",
        LogicalObject::ReadOnly => "rodata",
        LogicalObject::MapValue { id, business_key } => {
            if fields.get("key") != Some(business_key)
                || fields.get("map_id").and_then(as_u64) != Some(*id)
            {
                return Err("inconsistent map identity or business key".into());
            }
            "map"
        }
        LogicalObject::Stack => return Err("private access in the observation index".into()),
    };
    if kind.split_once('_').map(|(name, _)| name) != Some(object)
        || fields.get("offset") != Some(&key.start)
        || fields.get("width").and_then(as_u64) != Some(key.width.into())
    {
        return Err("inconsistent logical interval".into());
    }
    Ok(())
}
