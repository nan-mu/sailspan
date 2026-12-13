//! Direct access to the RV32 producer's native prefixes and references.
use super::*;
use crate::whole_model::{
    control::history::Histories,
    observation::covers,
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

impl Inference {
    /// Check the producer's own ancestry against its recorded migrations.
    /// This reads references only, independently of their allocation order.
    fn validate_histories(&self) -> Result<(), String> {
        let f = &self.forest;
        let mut roots = f
            .arrivals
            .iter()
            .enumerate()
            .filter(|(_, a)| a.predecessor.is_none());
        let (entry, _) = roots.next().ok_or("missing RV32 root")?;
        if roots.next().is_some() {
            return Err("multiple RV32 roots".into());
        }
        let mut histories = Histories::default();
        let mut work = vec![(entry, None, None, 0)];
        let mut arrivals = BTreeSet::new();
        let mut edges = BTreeSet::new();
        let mut seen = BTreeSet::new();
        let mut ends = BTreeSet::new();
        let mut pending = BTreeSet::new();
        while let Some((id, incoming, previous, word)) = work.pop() {
            let at = f.arrivals.get(id).ok_or("missing RV32 arrival")?;
            if !arrivals.insert(id)
                || at.predecessor != incoming
                || at.results.is_empty()
                || (incoming.is_none() && at.pc != self.graph.entry)
            {
                return Err("invalid RV32 arrival or incomplete continuation".into());
            }
            histories.record(word, at.pc, at.history)?;
            for &edge in &at.results {
                let step = f.migrations.get(edge).ok_or("missing RV32 migration")?;
                if !edges.insert(edge) || step.from != id || step.output.forest != f.entry.forest {
                    return Err("inconsistent RV32 migration".into());
                }
                let mut last = previous;
                for &r in &step.observations {
                    let o = f.occurrence(r).ok_or("unresolved RV32 occurrence")?;
                    if o.arrival != id
                        || !self
                            .graph
                            .candidates
                            .get(&at.pc)
                            .is_some_and(|roles| roles.contains(&o.observation_key()))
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
                    Exit::Next(next) => {
                        let transition = step.step.as_ref().ok_or("missing RV32 transition")?;
                        let target = f.arrivals.get(next).ok_or("missing RV32 target")?.pc;
                        let edge_word = self
                            .graph
                            .direction(at.pc, transition.redirected, target)
                            .ok_or("RV32 transition is absent from static directions")?;
                        work.push((
                            next,
                            Some(edge),
                            last,
                            histories.words.extend(word, edge_word),
                        ));
                    }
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
        observation::validate(
            &self.trees,
            Some(f.entry.forest),
            &pending,
            &f.targets,
            |r| f.occurrence(r).map(|o| (o.observation_key(), o.arrival)),
            |id| f.tree_predecessor(id),
        )
    }
    fn entry(&self) -> Option<&NativeScope> {
        Some(&self.forest.entry)
    }
    fn exclusive_packet(&self) -> bool {
        true
    }
    fn xdp_layout(&self) -> Option<(u64, u64)> {
        Some((self.binding.packet_base, self.binding.ctx_base))
    }
    fn stops(&self) -> impl Iterator<Item = (&NativeScope, String)> {
        self.forest
            .migrations
            .iter()
            .enumerate()
            .filter_map(|(id, m)| {
                let reason = match &m.exit {
                    Exit::Stop(Outcome::Fault) => {
                        format!("fault at {:#x}", self.forest.arrivals[m.from].pc)
                    }
                    Exit::Stop(Outcome::Unresolved { pc, reason }) => {
                        format!("pending at {pc:#x} (ref {id}): {reason}")
                    }
                    _ => return None,
                };
                Some((&m.output, reason))
            })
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
        tree.leaves.iter().map(|leaf| leaf.cases.as_slice())
    }
    fn references(&self) -> impl Iterator<Item = ObservationRef> {
        self.forest.occurrences.iter().map(|o| o.reference)
    }
    fn occurrence(&self, r: ObservationRef) -> Option<&Occurrence> {
        self.forest.occurrence(r)
    }
    fn site(o: &Occurrence) -> ObservationKey {
        o.observation_key()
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
