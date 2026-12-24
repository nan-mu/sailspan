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
        Forest, GlobalRelation, HelperKeyProjection, Inference, ObservationKey, ObservationRef,
        ObservationTree, Occurrence,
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

/// Stable coordinates in a producer's delivered index. A model fault is
/// a terminal outcome. A pending prefix still has an unknown continuation.
#[derive(Debug, serde::Serialize)]
pub enum StopPoint {
    Pending { reference: usize, location: u64 },
    Fault { instance: usize, location: u64 },
}

pub struct StopTrace<R> {
    pub point: StopPoint,
    /// None if the stop does not identify a unique issuing instance.
    pub history: Option<Vec<R>>,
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
    /// Optional provenance for the stop at this position in stops().
    /// A producer without it can still block coverage but cannot supply
    /// a replayable diagnostic for an unfinished history.
    fn stop_trace(&self, _position: usize) -> Result<Option<StopTrace<Self::Ref>>, String> {
        Ok(None)
    }
    /// Pending references in the same namespace as the producing forest.
    fn pending<'a>(&self, _tree: &'a Self::Tree) -> &'a [usize] {
        &[]
    }
    /// Resolve an indexed frontier before narrowing away its tree.
    fn pending_scope(&self, _reference: usize) -> Option<&Self::Scope> {
        None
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
        let mut stopped = BTreeSet::new();
        for cut in &forest.pending {
            if let Some(id) = cut.instance {
                let issued = forest.instances.get(id).ok_or("dangling pending result")?;
                if cut.arrival != Some(issued.arrival) || issued.terminated {
                    return Err("pending result disagrees with its arrival".into());
                }
                stopped.insert(id);
            }
        }
        check_helper_directory(forest)?;
        for (id, instance) in forest.instances.iter().enumerate() {
            if instance.fault.is_some() {
                faults.insert(id);
            }
            let (source, first) = self
                .graph
                .source_at(instance.source)
                .ok_or("missing source position")?;
            if instance.steps > source.ir.len() - first
                || (!instance.terminated
                    && instance.successors.is_empty()
                    && !stopped.contains(&id))
            {
                return Err(format!("incomplete source outcome {id}"));
            }
            let last = instance.observations.last();
            let finish = last.is_some_and(|o| o.event.kind == "finish");
            if instance.terminated != (finish || instance.fault.is_some())
                || finish && instance.fault.is_some()
            {
                return Err(format!("terminal outcome disagrees with result {id}"));
            }
            if let Some(fault) = &instance.fault {
                let slot = instance
                    .steps
                    .checked_sub(1)
                    .and_then(|n| source.ir.get(first + n));
                if slot.map(|s| s.file_offset) != Some(fault.file_offset)
                    || !matches!(
                        fault.kind,
                        "runtime_packet_bounds" | "runtime_uninitialized_stack"
                    )
                {
                    return Err(format!("fault outside retired prefix {id}"));
                }
            }
            let mut prior = None;
            for (index, o) in instance.observations.iter().enumerate() {
                if prior.is_some_and(|p| p >= (o.pc, o.ordinal))
                    || (o.event.kind == "finish" && index + 1 != instance.observations.len())
                {
                    return Err(format!("misordered source observations at {id}/{index}"));
                }
                prior = Some((o.pc, o.ordinal));
                let static_role = if let Some(roles) = self.graph.decode.roles.get(&o.pc) {
                    roles.contains(&o.observation_key())
                } else {
                    source.candidates.iter().any(|site| {
                        site.pc == o.pc
                            && match o.event.kind {
                                "helper_call" | "map_lookup" => site.helper,
                                "finish" => site.finish,
                                kind if kind.ends_with("_read") => {
                                    site.access.is_some() || site.helper
                                }
                                kind if kind.ends_with("_write") => site.access.is_some(),
                                _ => false,
                            }
                    })
                };
                if !static_role {
                    return Err(format!("undeclared observation at {id}/{index}"));
                }
                if !source
                    .ir
                    .iter()
                    .skip(first)
                    .take(instance.steps + usize::from(stopped.contains(&id)))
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
                if o.event.kind == "map_lookup" || o.helper_key.is_some() {
                    check_helper_use(forest, id, index, o)?;
                }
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

    fn stop_trace(&self, position: usize) -> Result<Option<StopTrace<ObservationRef>>, String> {
        let forest = &self.forest;
        let (point, instance) = if let Some(cut) = forest.pending.get(position) {
            (
                StopPoint::Pending {
                    reference: position,
                    location: cut.location,
                },
                cut.instance,
            )
        } else {
            let (instance, fault) = forest
                .instances
                .iter()
                .enumerate()
                .filter_map(|(i, node)| Some((i, node.fault.as_ref()?)))
                .nth(position - forest.pending.len())
                .ok_or("unknown fault position")?;
            (
                StopPoint::Fault {
                    instance,
                    location: fault.file_offset,
                },
                Some(instance),
            )
        };
        let history = instance
            .map(|id| {
                let mut at = Some(id);
                let mut remaining = forest.instances.len();
                let mut refs = vec![];
                while let Some(i) = at {
                    remaining = remaining.checked_sub(1).ok_or("cyclic stop predecessor")?;
                    let node = forest.instances.get(i).ok_or("unknown stop predecessor")?;
                    refs.extend(node.observations.iter().rev().map(|e| e.reference));
                    at = node.predecessor.as_ref().map(|p| p.predecessor);
                }
                refs.reverse();
                Ok::<_, String>(refs)
            })
            .transpose()?;
        Ok(Some(StopTrace { point, history }))
    }

    fn pending<'a>(&self, tree: &'a Self::Tree) -> &'a [usize] {
        &tree.pending
    }
    fn pending_scope(&self, reference: usize) -> Option<&Self::Scope> {
        Some(
            self.forest
                .pending
                .get(reference)?
                .condition
                .global
                .as_ref(),
        )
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

// Sail may evaluate the same offset twice. Raw native names need not
// coincide. Both expressions must agree at this cut, before later guards.
fn same_bits(scope: &GlobalRelation, a: &Value, b: &Value) -> Result<bool, String> {
    use crate::relation::value_smt;
    use isla_lib::{
        bitvector::BV,
        smt::{self, SmtResult, Solver, smtlib::Exp},
        source_loc::SourceLoc,
    };
    if a == b {
        return Ok(true);
    }
    let ctx = smt::Context::new(smt::Config::new());
    let mut solver = Solver::<isla_lib::bitvector::b129::B129>::new(&ctx);
    for def in scope.definitions() {
        solver.add(def.clone());
    }
    let mut width = |v: &Value| match v {
        Value::Bits(b) => Some(b.len()),
        Value::Symbolic(id) if scope.symbol_scope(*id).is_some() => solver.length(*id),
        _ => None,
    };
    let Some(w) = width(a) else { return Ok(false) };
    if width(b) != Some(w) {
        return Ok(false);
    }
    let different = Exp::Not(Exp::Eq(value_smt(a)?.into(), value_smt(b)?.into()).into());
    let loc = SourceLoc::unknown();
    if solver.check_sat(loc) != SmtResult::Sat {
        return Err("unconfirmed observation prefix".into());
    }
    match solver.check_sat_with(&different, loc) {
        SmtResult::Unsat => Ok(true),
        SmtResult::Sat => Ok(false),
        SmtResult::Unknown => Err("unresolved native field equality".into()),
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
        || !same_bits(
            &o.relation.global,
            &key.start,
            fields.get("offset").ok_or("missing memory offset")?,
        )?
        || fields.get("width").and_then(as_u64) != Some(key.width.into())
    {
        return Err(format!("inconsistent {kind} logical interval"));
    }
    Ok(())
}

fn check_helper_directory(f: &Forest) -> Result<(), String> {
    for (&call, keys) in &f.helper_keys {
        let request = f.occurrence(call).ok_or("dangling request")?;
        if request.reference != call || request.event.kind != "helper_call" || keys.is_empty() {
            return Err("unrelated helper key directory entry".into());
        }
        for key in keys {
            let scope = &key.relation.global;
            if key.read.key.width != 4
                || key.relation.mapping != scope.symbols
                || request
                    .relation
                    .mapping
                    .iter()
                    .any(|(id, name)| scope.symbols.get(id) != Some(name))
                || scope.original != request.relation.global.original
            {
                return Err("invalid lookup key evidence".into());
            }
        }
    }
    Ok(())
}

fn same_key(a: &HelperKeyProjection, b: &HelperKeyProjection) -> bool {
    std::ptr::eq(a, b)
        || (a.map_id == b.map_id
            && a.read.key == b.read.key
            && a.read.value == b.read.value
            && a.relation.mapping == b.relation.mapping
            && a.relation.global.symbols == b.relation.global.symbols
            && a.relation.global.state == b.relation.global.state
            && a.relation.global.original == b.relation.global.original
            && crate::whole_model::continuation::same_block(
                a.relation.global.definitions(),
                b.relation.global.definitions(),
            ))
}

// Resolve the request in this exact history. An ordinary public read
// of the same object later in the run cannot witness an earlier lookup.
fn check_helper_use(f: &Forest, id: usize, index: usize, o: &Occurrence) -> Result<(), String> {
    let key = o.helper_key.as_ref().ok_or("lookup without its key cut")?;
    let prior = &f.instances[id].observations[..index];
    let public = key.read.key.object != LogicalObject::Stack;
    let request = match o.event.kind {
        "map_lookup" => {
            let fields = &o.event.fields;
            let scope = &o.relation.global;
            if !same_bits(
                scope,
                &key.map_id,
                fields.get("map_id").ok_or("lookup without a map")?,
            )? || !same_bits(
                scope,
                &key.read.value,
                fields.get("key").ok_or("lookup without a key")?,
            )? {
                return Err("lookup did not use the submitted key".into());
            }
            let before = if public {
                let (read, earlier) = prior.split_last().ok_or("missing public helper read")?;
                if read.pc != o.pc
                    || !read.event.kind.ends_with("_read")
                    || read.key.as_ref() != Some(&key.read.key)
                {
                    return Err("unrelated helper read".into());
                }
                earlier
            } else {
                prior
            };
            before.last()
        }
        kind if kind.ends_with("_read") && public && o.key.as_ref() == Some(&key.read.key) => {
            prior.last()
        }
        _ => return Err("unrelated helper key projection".into()),
    }
    .ok_or("missing earlier request")?;
    if request.event.kind != "helper_call"
        || request.pc != o.pc
        || !f
            .helper_keys
            .get(&request.reference)
            .is_some_and(|keys| keys.iter().any(|candidate| same_key(key, candidate)))
    {
        return Err("wrong request for helper key".into());
    }
    Ok(())
}
