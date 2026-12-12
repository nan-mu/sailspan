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

/// A supplied list must represent a set exactly once. Its traversal order
/// has no bearing on the event order in an individual history.
pub(crate) fn covers<T: Ord + Copy>(ids: &[T], expected: &BTreeSet<T>) -> bool {
    ids.len() == expected.len() && ids.iter().copied().collect::<BTreeSet<_>>() == *expected
}

fn validate_predecessors(forest: &super::super::inference::Forest) -> Result<(), String> {
    // Each predecessor walk joins a finished chain or reaches the entry.
    // Active nodes are precisely those on the current unfinished walk.
    let mut done = vec![false; forest.instances.len()];
    let mut active = vec![false; done.len()];
    for root in 0..done.len() {
        let mut path = Vec::new();
        let mut at = Some(root);
        while let Some(id) = at {
            let node = forest
                .instances
                .get(id)
                .ok_or("invalid forest predecessor")?;
            if done[id] {
                break;
            }
            if active[id] {
                return Err("cyclic forest predecessor".into());
            }
            active[id] = true;
            path.push(id);
            at = node.predecessor.as_ref().map(|e| e.predecessor);
        }
        for id in path {
            done[id] = true;
        }
    }
    Ok(())
}

impl ObservationIndex for Inference {
    type Scope = GlobalRelation;
    type Ref = ObservationRef;
    type Tree = ObservationTree;
    type Event = Occurrence;

    fn validate(&self) -> Result<(), String> {
        let forest = &self.forest;
        validate_predecessors(forest)?;
        let pending = (0..forest.pending.len()).collect();
        if !covers(&self.pending, &pending) {
            return Err("incomplete pending index".into());
        }
        let mut faults = BTreeSet::new();
        for (id, instance) in forest.instances.iter().enumerate() {
            if forest.arrivals.get(instance.arrival).is_none() {
                return Err("unknown arrival in forest".into());
            }
            if instance.fault.is_some() {
                faults.insert(id);
            }
            for (index, o) in instance.observations.iter().enumerate() {
                let r = o.reference;
                let owner = forest.occurrence(r).ok_or("unresolved observation owner")?;
                if owner.reference != r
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
        for (&site, tree) in &self.trees {
            if tree.leaves.len() != tree.cases.len() || !covers(&tree.pending, &pending) {
                return Err(format!("incomplete index for {site:?}"));
            }
            let mut arrivals = BTreeSet::new();
            let mut instances = BTreeSet::new();
            let mut ancestors = BTreeSet::new();
            for (leaf, alternatives) in tree.leaves.iter().zip(&tree.cases) {
                if !alternatives.contains(leaf) {
                    return Err(format!("invalid leaf for {site:?}"));
                }
                let mut arrival = None;
                for &r in alternatives {
                    let owner = forest.occurrence(r).ok_or("invalid tree reference")?;
                    let instance = &forest.instances[r.instance];
                    let mut at = Some(r.instance);
                    while let Some(id) = at {
                        if !instances.insert(id) {
                            break;
                        }
                        let node = &forest.instances[id];
                        ancestors.insert(node.arrival);
                        at = node.predecessor.as_ref().map(|p| p.predecessor);
                    }
                    if owner.reference != r
                        || arrival
                            .replace(instance.arrival)
                            .is_some_and(|a| a != instance.arrival)
                    {
                        return Err(format!("inconsistent arrival for {site:?}"));
                    }
                }
                if !arrivals.insert(arrival) {
                    return Err(format!("duplicate leaf for {site:?}"));
                }
            }
            if instances != tree.instances || ancestors != tree.arrivals {
                return Err(format!("inconsistent prefix index for {site:?}"));
            }
        }
        Ok(())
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
            .map(|p| {
                (
                    p.condition.global.as_ref(),
                    format!("pending at {:#x}: {}", p.location, p.detail),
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

    fn trees(&self) -> impl Iterator<Item = (ObservationKey, &ObservationTree)> {
        self.trees.iter().map(|(&site, t)| (site, t))
    }

    fn leaves<'a>(
        &'a self,
        tree: &'a ObservationTree,
    ) -> impl Iterator<Item = &'a [ObservationRef]> {
        tree.cases.iter().map(Vec::as_slice)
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
        let history = self
            .forest
            .history(reference)
            .ok_or("missing prefix history")?;
        if history.last() != Some(&reference) {
            return Err("inconsistent prefix cutoff".into());
        }
        Ok(history.into_iter().rev().nth(1))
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
