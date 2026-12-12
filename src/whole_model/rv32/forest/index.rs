//! Direct access to the RV32 producer's native prefixes and references.
use super::*;
use crate::whole_model::{
    inference::ObservationKey,
    tree_verification::{NativeScope as Scope, ObservationIndex},
};

impl Scope for NativeScope {
    type Id = ScopeId;

    fn inputs(&self) -> &BTreeMap<String, Value> {
        self.inputs()
    }
    fn definitions(&self) -> impl Iterator<Item = &Def> {
        self.definitions()
    }
    fn symbol_scope(&self, sym: Sym) -> Option<ScopeId> {
        self.symbol_scope(sym)
    }
}

fn covers<T: Ord + Copy>(ids: &[T], expected: &BTreeSet<T>) -> bool {
    ids.len() == expected.len() && ids.iter().copied().collect::<BTreeSet<_>>() == *expected
}

impl Inference {
    /// Check the producer's own ancestry against its recorded migrations.
    /// This reads references only, independently of their allocation order.
    fn validate_histories(&self) -> Result<(), String> {
        let f = &self.forest;
        let mut work = vec![(0, None, None)];
        let mut arrivals = BTreeSet::new();
        let mut edges = BTreeSet::new();
        let mut seen = BTreeSet::new();
        let mut ends = BTreeSet::new();
        let mut pending = BTreeSet::new();
        while let Some((id, incoming, previous)) = work.pop() {
            let at = f.arrivals.get(id).ok_or("missing RV32 arrival")?;
            if !arrivals.insert(id)
                || at.predecessor != incoming
                || at.results.is_empty()
                || (incoming.is_none() && at.pc != self.graph.entry)
            {
                return Err("invalid RV32 arrival or incomplete continuation".into());
            }
            for &edge in &at.results {
                let step = f.migrations.get(edge).ok_or("missing RV32 migration")?;
                if !edges.insert(edge) || step.from != id || step.output.forest != f.entry.forest {
                    return Err("inconsistent RV32 migration".into());
                }
                let mut last = previous;
                for &r in &step.observations {
                    let o = f.occurrence(r).ok_or("unresolved RV32 occurrence")?;
                    if o.arrival != id
                        || o.previous != last
                        || self.graph.instructions.get(&at.pc).map(|i| i.file_offset)
                            != Some(o.event.file_offset)
                    {
                        return Err("inconsistent RV32 observation history".into());
                    }
                    if seen.insert(r) {
                        for key in &o.helper_keys {
                            if o.event.kind != "helper_call"
                                || key.prefix.forest != f.entry.forest
                                || !key.fields.contains_key("map_id")
                                || !key.fields.contains_key("key")
                                || key.access.bytes != 4
                                || key.access.write
                                || !key.access.completed
                            {
                                return Err("invalid lookup key evidence".into());
                            }
                            match key.read {
                                Some(read) => {
                                    let actual = f.occurrence(read).ok_or("missing key read")?;
                                    if actual.previous != Some(r)
                                        || actual.arrival != id
                                        || actual.access.as_deref() != Some(&key.access)
                                        || !actual.event.kind.ends_with("_read")
                                    {
                                        return Err("unrelated lookup key read".into());
                                    }
                                }
                                None if key.access.object != Object::Stack => {
                                    return Err("missing public key read".into());
                                }
                                None => (),
                            }
                        }
                    }
                    last = Some(r);
                }
                match step.exit {
                    Exit::Next(next) => work.push((next, Some(edge), last)),
                    Exit::Stop(Outcome::Unresolved { .. }) => {
                        pending.insert(edge);
                    }
                    Exit::Stop(Outcome::Return | Outcome::Fault) => {
                        let terminal = step
                            .observations
                            .last()
                            .and_then(|&r| f.occurrence(r))
                            .ok_or("RV32 result lacks its terminal observation")?;
                        if !matches!(
                            (&step.exit, terminal.event.kind),
                            (Exit::Stop(Outcome::Return), "finish")
                                | (
                                    Exit::Stop(Outcome::Fault),
                                    "runtime_packet_bounds" | "runtime_uninitialized_stack"
                                )
                        ) {
                            return Err("RV32 result differs from its terminal observation".into());
                        }
                        ends.insert(edge);
                    }
                }
            }
        }
        if !covers(&f.ends, &ends)
            || !covers(&f.pending, &pending)
            || edges.len() != f.migrations.len()
            || arrivals.len() != f.arrivals.len()
            || seen.len() != f.occurrences.len()
        {
            return Err("incomplete RV32 frontier or observation index".into());
        }
        Ok(())
    }
}

impl ObservationIndex for Inference {
    type Scope = NativeScope;
    type Ref = ObservationRef;
    type Tree = ObservationTree;
    type Event = Occurrence;

    fn validate(&self) -> Result<(), String> {
        self.validate_histories()?;
        let f = &self.forest;
        let pending = f.pending.iter().copied().collect();
        for tree in &self.trees {
            let mut histories = BTreeSet::new();
            let mut ancestors = BTreeSet::new();
            for leaf in &tree.leaves {
                if !histories.insert(leaf.history) {
                    return Err("duplicate RV32 leaf".into());
                }
                for &r in &leaf.cases {
                    let mut at = f.occurrence(r).ok_or("foreign RV32 reference")?.arrival;
                    if f.arrivals[at].history != leaf.history {
                        return Err("inconsistent RV32 leaf history".into());
                    }
                    while ancestors.insert(at) {
                        let Some(id) = f.arrivals[at].predecessor else {
                            break;
                        };
                        at = f.migrations[id].from;
                    }
                }
            }
            if ancestors != tree.arrivals || !covers(&tree.pending, &pending) {
                return Err("incomplete RV32 tree ancestry or frontier".into());
            }
        }
        Ok(())
    }
    fn entry(&self) -> Option<&NativeScope> {
        Some(&self.forest.entry)
    }
    fn xdp_layout(&self) -> Option<(u64, u64)> {
        Some((self.binding.packet_base, self.binding.ctx_base))
    }
    fn stops(&self) -> impl Iterator<Item = (&NativeScope, String)> {
        self.forest.migrations.iter().filter_map(|m| {
            let reason = match &m.exit {
                Exit::Stop(Outcome::Fault) => {
                    format!("fault at {:#x}", self.forest.arrivals[m.from].pc)
                }
                Exit::Stop(Outcome::Unresolved { pc, reason }) => {
                    format!("pending at {pc:#x}: {reason}")
                }
                _ => return None,
            };
            Some((&m.output, reason))
        })
    }
    fn trees(&self) -> impl Iterator<Item = (ObservationKey, &ObservationTree)> {
        self.trees.iter().map(|t| {
            (
                ObservationKey {
                    pc: t.file_offset,
                    ordinal: t.ordinal,
                    kind: t.kind,
                },
                t,
            )
        })
    }
    fn leaves<'a>(
        &'a self,
        tree: &'a ObservationTree,
    ) -> impl Iterator<Item = &'a [ObservationRef]> {
        tree.leaves.iter().map(|leaf| leaf.cases.as_slice())
    }
    fn references(&self) -> impl Iterator<Item = ObservationRef> {
        self.forest.occurrences.iter().map(|o| o.reference)
    }
    fn occurrence(&self, r: ObservationRef) -> Option<&Occurrence> {
        self.forest.occurrence(r)
    }
    fn site(o: &Occurrence) -> ObservationKey {
        ObservationKey {
            pc: o.event.file_offset,
            ordinal: o.ordinal,
            kind: o.event.kind,
        }
    }
    fn prefix(o: &Occurrence) -> &NativeScope {
        &o.prefix
    }
    fn fields(o: &Occurrence) -> &BTreeMap<String, Value> {
        &o.event.fields
    }
    fn previous(&self, r: ObservationRef) -> Result<Option<ObservationRef>, String> {
        Ok(self
            .occurrence(r)
            .ok_or("invalid RV32 predecessor")?
            .previous)
    }
    fn helper_keys<'a>(
        &'a self,
        event: &'a Occurrence,
    ) -> impl Iterator<Item = (&'a NativeScope, &'a Value, &'a Value)> {
        event
            .helper_keys
            .iter()
            .map(|key| (&key.prefix, &key.fields["map_id"], &key.fields["key"]))
    }
}
