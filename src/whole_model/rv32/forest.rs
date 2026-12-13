//! Forward inference over the linked program at native instruction cutoffs.
//! Arrival zero is the unique entry. Every other arrival borrows the output
//! of exactly one native migration, even at joins and on loop back edges.
use super::*;
use crate::whole_model::{
    continuation::{Continuations, Hit},
    forward, fresh_domains, observation,
};
pub use observation::ObservationKey;
use std::collections::{BTreeSet, HashMap};

#[cfg(test)]
mod continuation_tests;
mod dispatch;
mod index;
mod native;
use isla_lib::{
    ir::Name,
    smt::{Sym, smtlib::bits64},
};
pub use native::{NativeScope, ScopeId};

pub type ArrivalId = usize;
pub type MigrationId = usize;
/// Process-local reference. Only the issuing forest can resolve the index.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ObservationRef {
    forest: ScopeId,
    pub(super) index: usize,
}

#[derive(Debug)]
pub struct Inference {
    pub binding: Binding,
    pub limits: Limits,
    pub model_sha256: String,
    pub image_sha256: String,
    pub layout_sha256: Option<String>,
    pub graph: SourceGraph,
    pub forest: Forest,
    /// Static roles at file offsets, including empty trees reachable
    /// structurally from unresolved prefixes.
    pub trees: BTreeMap<ObservationKey, ObservationTree>,
}

#[derive(Debug)]
pub struct Forest {
    pub entry: NativeScope,
    pub gprs: HashMap<Name, u8>,
    pub arrivals: Vec<Arrival>,
    pub migrations: Vec<Migration>,
    pub occurrences: Vec<Occurrence>,
    /// Confirmed returns and faults, separate from unresolved results.
    pub ends: Vec<MigrationId>,
    pub pending: Vec<MigrationId>,
    targets: observation::Targets,
    reused: BTreeMap<MigrationId, MigrationId>,
}

#[derive(Debug)]
pub struct Arrival {
    pub pc: u64,
    /// Forest-local control word. Distinct arrivals may follow all the
    /// same directions while retaining separate frames and bindings.
    pub history: usize,
    pub predecessor: Option<MigrationId>,
    pub results: Vec<MigrationId>,
}

#[derive(Debug)]
pub struct Migration {
    pub from: ArrivalId,
    /// Present only when Sail produced a step. Observations are shared by
    /// reference and never copied from the completed step's diagnostics.
    pub step: Option<Transition>,
    pub observations: Vec<ObservationRef>,
    pub output: NativeScope,
    pub exit: Exit,
}

#[derive(Clone, Debug)]
pub struct Transition {
    /// Index in the source PC's native relations if one was applied.
    /// A live step has no such index.
    pub local_exit: Option<usize>,
    /// Sail distinguishes a taken branch even when its target equals the
    /// sequential PC.
    pub redirected: bool,
    pub dirty_gprs: u32,
    pub access: Option<Arc<Access>>,
}

#[derive(Debug)]
pub enum Exit {
    Next(ArrivalId),
    Stop(Outcome),
}

#[derive(Debug)]
pub struct Occurrence {
    pub reference: ObservationRef,
    pub arrival: ArrivalId,
    /// Static action slot within the instruction, including private key reads.
    pub ordinal: usize,
    pub event: NativeObservation,
    pub prefix: NativeScope,
    pub access: Option<Arc<Access>>,
    /// Successful key reads have their own conditions. A rejected request
    /// still exists, even when this list is empty.
    pub helper_keys: Vec<HelperKey>,
    /// Previous observation on this case's history, including within the step.
    pub previous: Option<ObservationRef>,
}

#[derive(Debug)]
pub struct HelperKey {
    pub fields: BTreeMap<String, Value>,
    pub access: Arc<Access>,
    /// Public read of this key, absent for a private stack dereference.
    pub read: Option<ObservationRef>,
    pub prefix: NativeScope,
}

pub type ObservationTree = observation::ObservationTree<ObservationRef>;

impl observation::Reference for ObservationRef {
    type Forest = ScopeId;
    fn forest(self) -> ScopeId {
        self.forest
    }
}

impl Occurrence {
    pub fn observation_key(&self) -> ObservationKey {
        ObservationKey {
            pc: self.event.file_offset,
            ordinal: self.ordinal,
            kind: self.event.kind,
        }
    }
}

impl Transition {
    // Markers and retirement have separately compacted projections. Only
    // borrow access payloads that already live in the common entry. The
    // shared trace checker also verifies each cutoff before admission.
    fn can_replay(
        &self,
        occurrences: &[Occurrence],
        output: &NativeScope,
        events: &[ObservationRef],
    ) -> bool {
        (self.access.is_none() && events.is_empty())
            || (!output.local_events().any(|e| e.defines().is_some())
                && events.iter().all(|id| {
                    let o = &occurrences[id.index];
                    o.access.is_some()
                        && o.helper_keys.is_empty()
                        && !o.prefix.local_events().any(|e| e.defines().is_some())
                }))
    }
}

impl Forest {
    /// Forest-local identifier of the evaluation used for this result.
    /// The result itself still belongs to its actual incoming history.
    pub fn continuation_origin(&self, result: MigrationId) -> Option<MigrationId> {
        self.migrations.get(result)?;
        Some(self.reused.get(&result).copied().unwrap_or(result))
    }

    // Use identity of the previous source output as a sufficient certificate.
    // Cross only pure control steps. A helper on a jump is a real effect.
    fn prior_output(&self, graph: &SourceGraph, mut from: ArrivalId) -> Option<MigrationId> {
        while let Some(id) = self.arrivals[from].predecessor {
            let m = &self.migrations[id];
            from = m.from;
            if !graph.migrations.contains_key(&self.arrivals[from].pc)
                || !m.observations.is_empty()
                || m.step.as_ref().is_none_or(|s| s.access.is_some())
            {
                return self.continuation_origin(id);
            }
        }
        None
    }

    pub fn occurrence(&self, r: ObservationRef) -> Option<&Occurrence> {
        if r.forest != self.entry.forest {
            return None;
        }
        self.occurrences
            .get(r.index)
            .filter(|o| o.reference == r && o.prefix.forest == self.entry.forest)
    }

    /// All operands of this instruction use the same post-migration state.
    pub fn input(&self, arrival: ArrivalId) -> Option<&NativeScope> {
        match self.arrivals.get(arrival)?.predecessor {
            Some(id) => Some(&self.migrations.get(id)?.output),
            None => Some(&self.entry),
        }
    }

    /// Complete migrations before the instruction containing the occurrence.
    pub fn migration_history(&self, leaf: ObservationRef) -> Option<Vec<MigrationId>> {
        self.arrival_history(self.occurrence(leaf)?.arrival)
    }

    /// Recover a full result, including the final step or unfinished attempt.
    /// Accepts identifiers from either `ends` or `pending`.
    pub fn result_history(&self, result: MigrationId) -> Option<Vec<MigrationId>> {
        let mut path = self.arrival_history(self.migrations.get(result)?.from)?;
        path.push(result);
        Some(path)
    }

    fn arrival_history(&self, mut at: ArrivalId) -> Option<Vec<MigrationId>> {
        let mut path = Vec::new();
        while let Some(id) = self.arrivals.get(at)?.predecessor {
            if path.len() >= self.migrations.len() {
                return None;
            }
            path.push(id);
            at = self.migrations.get(id)?.from;
        }
        path.reverse();
        Some(path)
    }

    pub fn history(&self, leaf: ObservationRef) -> Option<Vec<ObservationRef>> {
        let mut path = Vec::new();
        let mut current = Some(leaf);
        while let Some(id) = current {
            if path.len() >= self.occurrences.len() {
                return None;
            }
            path.push(id);
            current = self.occurrence(id)?.previous;
        }
        path.reverse();
        Some(path)
    }

    pub fn query(&self, file_offset: u64, ordinal: usize, kind: &'static str) -> ObservationTree {
        let site = ObservationKey {
            pc: file_offset,
            ordinal,
            kind,
        };
        self.collect_trees(|key| key == site)
            .remove(&site)
            .unwrap_or_else(|| {
                self.targets
                    .empty_at(Some(self.entry.forest), site, &self.pending)
            })
    }

    pub fn trees(&self) -> BTreeMap<ObservationKey, ObservationTree> {
        self.targets
            .include(Some(self.entry.forest), self.collect_trees(|_| true))
    }

    fn tree_predecessor(&self, id: ArrivalId) -> (ArrivalId, Option<ArrivalId>) {
        let at = &self.arrivals[id];
        (
            at.history,
            at.predecessor.map(|prev| self.migrations[prev].from),
        )
    }

    fn collect_trees(
        &self,
        select: impl Fn(ObservationKey) -> bool,
    ) -> BTreeMap<ObservationKey, ObservationTree> {
        observation::index(
            Some(self.entry.forest),
            &self.pending,
            self.occurrences.iter().filter_map(|o| {
                let site = o.observation_key();
                select(site).then_some((site, site, o.arrival, o.reference))
            }),
            |id| self.tree_predecessor(id),
        )
    }
}

/// Run Sail once and project all observation input trees from the resulting
/// forest. Pinned inputs retain their logical width as Isla literals.
pub fn infer(
    machine: &[u8],
    layout: Option<&str>,
    binding: &Binding,
    limits: &Limits,
    pins: &BTreeMap<String, u64>,
) -> Result<Inference, String> {
    let (graph, forest) = analyze(machine, layout, binding, limits, pins)?;
    let digest = |bytes: &[u8]| format!("{:x}", Sha256::digest(bytes));
    Ok(Inference {
        binding: binding.clone(),
        limits: limits.clone(),
        model_sha256: binding.isa.model_sha256(),
        image_sha256: digest(machine),
        layout_sha256: layout.map(|s| digest(s.as_bytes())),
        graph,
        trees: forest.trees(),
        forest,
    })
}

/// Expand the native forest without selecting any observation or building trees.
pub fn analyze(
    machine: &[u8],
    layout: Option<&str>,
    binding: &Binding,
    limits: &Limits,
    pins: &BTreeMap<String, u64>,
) -> Result<(SourceGraph, Forest), String> {
    graph::with_graph(
        machine,
        layout,
        binding,
        limits,
        Some(pins),
        false,
        |graph, engine, frame, checkpoint| expand(graph, engine, frame, checkpoint, pins),
    )
}

fn expand<'ir>(
    mut graph: SourceGraph,
    engine: &Engine<'_, 'ir>,
    frame: Frame<'ir>,
    checkpoint: Checkpoint<B129>,
    pins: &BTreeMap<String, u64>,
) -> Result<(SourceGraph, Forest), String> {
    // Build the operand interface before any arrival is explored.
    // Unused overlapping fetches still have their own decoded positions.
    let formals = relations::Formals::new(engine, &frame, &checkpoint)?;
    let mut forest = Forest {
        entry: NativeScope::entry(engine, pins, checkpoint)?,
        gprs: (1..=31)
            .map(|i| Ok((name(engine.shared, &format!("x{i}"))?, i)))
            .collect::<Result<_, String>>()?,
        arrivals: vec![Arrival {
            pc: graph.entry,
            history: 0,
            predecessor: None,
            results: vec![],
        }],
        migrations: vec![],
        occurrences: vec![],
        ends: vec![],
        pending: vec![],
        targets: observation::Targets::default(),
        reused: BTreeMap::new(),
    };
    let mut reuse: Continuations<usize> = Continuations::default();
    let initial = &frame;
    let tlb = engine.shared.symtab.get(&isla_lib::zencode::encode("_TLB"));
    let root = (
        0,
        isla_lib::executor::unfreeze_frame(&isla_lib::executor::freeze_frame(initial)),
        engine.limits.max_steps,
        None,
    );
    forward::explore(
        root,
        engine.limits.max_paths,
        |(from, mut frame, remaining, previous), queue| {
            let pc = forest.arrivals[from].pc;
            let incoming = forest.input(from).ok_or("missing RV32 arrival")?.clone();
            let stop = |reason: String| Exit::Stop(Outcome::Unresolved { pc, reason });
            let mut results = Vec::new();
            reuse.arrive(queue.incoming.as_ref());
            let mut tickets = Vec::new();
            let mut start = None;
            let issue = match queue.budget.begin(remaining, engine.fetch(pc)) {
                Err(detail) => Some(detail),
                Ok(insn) => {
                    graph.prepare(pc, &formals, engine);
                    // Static direct edges have concrete targets. Keep dispatch,
                    // helpers and incomplete steps on the live route.
                    let eligible = graph
                        .migrations
                        .get(&pc)
                        .is_none_or(|edges| edges.iter().all(|edge| edge.target.is_some()));
                    let hits = eligible
                        .then(|| {
                            reuse.find(pc, &frame, incoming.checkpoint(), remaining, |&id, _| {
                                let prior = &forest.migrations[id];
                                forest.prior_output(&graph, from)
                                    == forest.prior_output(&graph, prior.from)
                            })
                        })
                        .flatten();
                    if let Some(hits) = hits {
                        let mut recorder = Recorder::new(
                            &mut forest.occurrences,
                            from,
                            previous,
                            insn.file_offset,
                            &incoming,
                        );
                        let mut scopes = HashMap::new();
                        for (next, hit) in hits {
                            tickets.push(Some(hit.next.clone()));
                            let origin = hit.result;
                            let prior = &forest.migrations[origin];
                            let step = prior.step.clone().ok_or("missing cached instruction")?;
                            let (output, events) = recorder.replay(
                                &prior.observations,
                                &prior.output,
                                hit,
                                &mut scopes,
                            )?;
                            forest
                                .reused
                                .insert(forest.migrations.len() + results.len(), origin);
                            results.push(NativeStep {
                                result: Ok((next, step, None)),
                                output,
                                events,
                            });
                        }
                    } else {
                        // With no queued alternative, retirement normally
                        // changes the architectural instruction counter.
                        if eligible && queue.has_sibling() {
                            let join = graph.predecessors.get(&pc).is_some_and(|v| v.len() > 1);
                            start = reuse.begin(pc, join, &frame, incoming.checkpoint());
                        }
                        let mut recorder = Recorder::new(
                            &mut forest.occurrences,
                            from,
                            previous,
                            insn.file_offset,
                            &incoming,
                        );
                        engine.prepare_site(pc, &mut frame)?;
                        let prepared = graph.relations.get(&pc).filter(|arms| {
                            frame.memory().regions().is_empty()
                                && crate::whole_model::continuation::same_lets(initial, &frame)
                                // The pinned executor omits TLB reads from traces.
                                && tlb.is_none_or(|key| reg(initial, key) == reg(&frame, key))
                                && arms.iter().all(|exit| exit.accepts(initial, &frame))
                        });
                        results = match prepared {
                            Some(arms) => recorder.apply(engine, pc, arms, &frame)?,
                            None => recorder.execute(engine, pc, insn, &frame)?,
                        };
                    }
                    for id in results.iter().flat_map(|r| &r.events) {
                        let site = forest.occurrences[id.index].observation_key();
                        if !graph
                            .candidates
                            .get(&pc)
                            .is_some_and(|roles| roles.contains(&site))
                        {
                            return Err(format!("no static candidate for {site:?} at {pc:#x}"));
                        }
                    }
                    results.is_empty().then_some("no feasible Sail successor")
                }
            };
            if let Some(detail) = issue {
                forest.record(Migration {
                    from,
                    step: None,
                    observations: vec![],
                    output: incoming.unchanged(),
                    exit: stop(detail.into()),
                });
                return Ok(());
            }

            // Preserve even the observations made inside a step that exhausts
            // the frontier budget. Stop before expanding its successors.
            let results = dispatch::resolve(engine, pc, results, queue.budget.capacity())?;
            let exhausted = !queue.budget.admit(results.len());
            if !exhausted && let Some(mut prior) = start {
                for (i, branch) in results.iter().enumerate() {
                    if let Ok((next, step, None)) = &branch.result
                        && as_u64(field(engine.shared, next, "xdp_pc")?).is_some()
                        && (results.len() == 1 || branch.events.is_empty())
                        && step.can_replay(&forest.occurrences, &branch.output, &branch.events)
                    {
                        prior.record(
                            forest.migrations.len() + i,
                            next,
                            branch.output.checkpoint(),
                            branch
                                .events
                                .iter()
                                .map(|r| forest.occurrences[r.index].prefix.checkpoint()),
                        );
                    }
                }
                tickets = (0..results.len()).map(|i| prior.ticket(i)).collect();
                reuse.remember(prior, 1, results.len());
            }

            for (
                arm,
                NativeStep {
                    result,
                    output,
                    events,
                },
            ) in results.into_iter().enumerate()
            {
                let (step, exit) = match result {
                    Err(reason) => (None, stop(reason)),
                    Ok((next, step, outcome)) => {
                        let exit = if let Some(outcome) = outcome {
                            Exit::Stop(outcome)
                        } else if let Some(target) = as_u64(field(engine.shared, &next, "xdp_pc")?)
                        {
                            let direction = graph
                                .direction(pc, step.redirected, target)
                                .ok_or_else(|| {
                                    format!(
                                        "Sail transfer {pc:#x} to {target:#x} contradicts the graph"
                                    )
                                })?;
                            if exhausted {
                                Exit::Stop(Outcome::Unresolved {
                                    pc: target,
                                    reason: forward::PATH_LIMIT.into(),
                                })
                            } else {
                                let arrival = forest.arrivals.len();
                                let history =
                                    queue.words.extend(forest.arrivals[from].history, direction);
                                forest.arrivals.push(Arrival {
                                    pc: target,
                                    history,
                                    predecessor: Some(forest.migrations.len()),
                                    results: vec![],
                                });
                                queue.schedule(
                                    (
                                        arrival,
                                        next,
                                        remaining - 1,
                                        events.last().copied().or(previous),
                                    ),
                                    tickets.get(arm).cloned().flatten(),
                                );
                                Exit::Next(arrival)
                            }
                        } else {
                            stop("symbolic successor PC".into())
                        };
                        (Some(step), exit)
                    }
                };
                forest.record(Migration {
                    from,
                    step,
                    observations: events,
                    output,
                    exit,
                });
            }
            Ok(())
        },
    )?;
    // Runtime addresses determine control. Roles keep file offsets,
    // including when their fetch encodings overlap.
    forest.targets = observation::Targets::collect(
        forest.pending.iter().map(|&id| {
            let start = match &forest.migrations[id].exit {
                Exit::Stop(Outcome::Unresolved { pc, .. }) => Some(*pc),
                _ => None,
            };
            (id, start)
        }),
        graph
            .sources
            .values()
            .map(|s| (s.instructions.iter().copied(), s.exits.as_slice())),
        graph
            .migrations
            .iter()
            .map(|(&pc, edges)| (pc, edges.as_slice())),
        graph
            .candidates
            .iter()
            .flat_map(|(&pc, sites)| sites.iter().map(move |&s| (pc, s))),
        graph.unresolved.keys().copied(),
    );
    Ok((graph, forest))
}

impl Forest {
    fn record(&mut self, migration: Migration) {
        let id = self.migrations.len();
        self.arrivals[migration.from].results.push(id);
        match migration.exit {
            Exit::Next(_) => (),
            Exit::Stop(Outcome::Unresolved { .. }) => self.pending.push(id),
            Exit::Stop(_) => self.ends.push(id),
        }
        self.migrations.push(migration);
    }
}

struct NativeStep<'ir> {
    result: Result<(Frame<'ir>, Transition, Option<Outcome>), String>,
    output: NativeScope,
    events: Vec<ObservationRef>,
}

type Choices = Vec<(u32, u32)>;

#[derive(Default)]
struct Captured {
    ids: Vec<ObservationRef>,
    request: Option<ObservationRef>,
    map_read: Option<ObservationRef>,
    declarations: HashMap<Sym, ScopeId>,
}

/// Local to one expansion. A fork after a marker repeats the same trace
/// prefix in several Isla results. Its id depends only on earlier choices.
struct Recorder<'a> {
    occurrences: &'a mut Vec<Occurrence>,
    arrival: ArrivalId,
    previous: Option<ObservationRef>,
    offset: u64,
    seen: BTreeMap<(usize, Choices), Option<ObservationRef>>,
    incoming: &'a NativeScope,
    scopes: BTreeMap<Choices, ScopeId>,
}

enum Marker<'a> {
    Request(&'a Value),
    Key(&'a Value),
    Event(NativeObservation, usize),
    Load(&'a Value),
}

impl Marker<'_> {
    // Lookup's key operation occupies a slot even when it is private.
    fn ordinal(&self) -> usize {
        match self {
            Self::Load(_) | Self::Request(_) => 0,
            Self::Key(_) => 1,
            Self::Event(_, ordinal) => *ordinal,
        }
    }
}

impl<'a> Recorder<'a> {
    fn new(
        occurrences: &'a mut Vec<Occurrence>,
        arrival: ArrivalId,
        previous: Option<ObservationRef>,
        offset: u64,
        incoming: &'a NativeScope,
    ) -> Self {
        Self {
            occurrences,
            arrival,
            previous,
            offset,
            seen: BTreeMap::new(),
            incoming,
            scopes: BTreeMap::new(),
        }
    }

    fn scope(&mut self, choices: &Choices) -> Result<ScopeId, String> {
        if let Some(&scope) = self.scopes.get(choices) {
            return Ok(scope);
        }
        let id = ScopeId::fresh()?;
        self.scopes.insert(choices.clone(), id);
        Ok(id)
    }

    fn replay(
        &mut self,
        events: &[ObservationRef],
        origin: &NativeScope,
        hit: Hit,
        scopes: &mut HashMap<ScopeId, ScopeId>,
    ) -> Result<(NativeScope, Vec<ObservationRef>), String> {
        let declarations =
            hit.declarations(scopes, |sym| origin.symbol_scope(sym), ScopeId::fresh)?;
        let prefixes = hit.prefixes;
        if events.len() != prefixes.len() {
            return Err("missing replayed RV32 observation prefix".into());
        }
        let mut result = Vec::with_capacity(events.len());
        for (old, checkpoint) in events.iter().zip(prefixes) {
            let old = &self.occurrences[old.index];
            let reference = ObservationRef {
                forest: self.incoming.forest,
                index: self.occurrences.len(),
            };
            let occurrence = Occurrence {
                reference,
                arrival: self.arrival,
                ordinal: old.ordinal,
                event: old.event.clone(),
                prefix: self.incoming.replayed(checkpoint, &declarations)?,
                access: old.access.clone(),
                helper_keys: vec![],
                previous: result.last().copied().or(self.previous),
            };
            self.occurrences.push(occurrence);
            result.push(reference);
        }
        Ok((self.incoming.replayed(hit.output, &declarations)?, result))
    }

    fn apply<'ir>(
        &mut self,
        engine: &Engine<'_, 'ir>,
        pc: u64,
        exits: &[LocalExit],
        frame: &Frame<'ir>,
    ) -> Result<Vec<NativeStep<'ir>>, String> {
        let prefix = self.incoming.checkpoint();
        let checked = (self.arrival != 0).then(|| fresh_domains::sat_prefix(prefix));
        let mut steps = Vec::new();
        for (index, arm) in exits.iter().enumerate() {
            let ctx = smt::Context::new(smt::Config::new());
            let mut solver = Solver::from_checkpoint(&ctx, prefix.clone());
            let Some(next) = arm.instantiate(engine.shared, frame, &mut solver)? else {
                continue;
            };
            let result = match fresh_domains::check_extension(checked.as_deref(), &mut solver) {
                SmtResult::Unsat => continue,
                SmtResult::Unknown => Err("Isla solver returned unknown on local step".into()),
                SmtResult::Sat => {
                    let (mut step, stop) = engine.completed(&next, &mut solver, pc, &[], &[])?;
                    if stop.is_some()
                        || step.access.is_some()
                        || step.redirected != arm.redirected
                        || as_u64(field(engine.shared, &next, "xdp_pc")?) != Some(arm.target)
                    {
                        return Err("local step disposition changed after binding".into());
                    }
                    step.local_exit = Some(index);
                    Ok((next, step, None))
                }
            };
            // Use the same declaration scopes as live retirement. In
            // particular, two arms share the lazy fetch state before
            // their fork while retaining separate later definitions.
            let cut = smt::checkpoint(&mut solver);
            let trace = fresh_domains::suffix(prefix, &cut)?;
            let mut captured = Captured::default();
            self.capture(engine, frame, &trace, solver.fresh(), &mut captured)?;
            if !captured.ids.is_empty() {
                return Err("unexpected local observation".into());
            }
            steps.push(NativeStep {
                result,
                output: self.incoming.extend(&mut solver, &captured.declarations)?,
                events: vec![],
            });
        }
        Ok(steps)
    }

    fn execute<'ir>(
        &mut self,
        engine: &Engine<'_, 'ir>,
        pc: u64,
        insn: &crate::whole_model::image::Instruction,
        frame: &Frame<'ir>,
    ) -> Result<Vec<NativeStep<'ir>>, String> {
        let shared = engine.shared;
        // Only feasible retired steps or checked dispatch arms enter the
        // queue. Arrival zero has no such predecessor. Do not infer its
        // satisfiability from the absence of new instruction constraints.
        let checked =
            (self.arrival != 0).then(|| fresh_domains::sat_prefix(self.incoming.checkpoint()));
        let results = collect_model(
            shared,
            frame,
            &TaskState::new(),
            self.incoming.checkpoint().clone(),
            "xdp_step",
            &[bv(1, 8), bv(insn.word, 64), bv(insn.extra, 64)],
            |result, solver| {
                let result = match fresh_domains::check_extension(checked.as_deref(), solver) {
                    SmtResult::Unsat => return Ok(None),
                    SmtResult::Unknown => Err("Isla solver returned unknown".into()),
                    SmtResult::Sat => result,
                };
                let next = solver.fresh();
                let raw = smt::checkpoint(solver);
                let mut trace = raw.trace().as_ref().ok_or("missing Isla trace")?.to_vec();
                trace.truncate(
                    trace
                        .len()
                        .checked_sub(self.incoming.len)
                        .ok_or("short Isla trace")?,
                );
                let mut captured = Captured::default();
                let markers = self.capture(engine, frame, &trace, next, &mut captured);
                let result = (|| {
                    markers?;
                    let (ret, state) = result?;
                    if let Some((value, loc)) = state.get_exception() {
                        return Err(format!(
                            "Sail exception at {loc}: {}",
                            value.to_string(shared)
                        ));
                    }
                    if !matches!(ret, Value::Unit) {
                        return Err("xdp_step did not return unit".into());
                    }
                    let (step, outcome) =
                        engine.completed(&state, solver, pc, &captured.ids, self.occurrences)?;
                    Ok((state, step, outcome))
                })();
                let ctx = smt::Context::new(smt::Config::new());
                let mut reduced = Solver::from_checkpoint(&ctx, self.incoming.checkpoint().clone());
                let successor = result.as_ref().ok().map(|(state, ..)| state);
                checkpoint::append(shared, &mut reduced, trace, successor, engine.inputs, next);
                let output = self.incoming.extend(&mut reduced, &captured.declarations)?;
                Ok::<_, String>(Some(NativeStep {
                    result,
                    output,
                    events: captured.ids,
                }))
            },
        )?;
        results.into_iter().filter_map(Result::transpose).collect()
    }

    fn capture(
        &mut self,
        engine: &Engine,
        before: &Frame,
        trace: &[&Event<B129>],
        next: Sym,
        captured: &mut Captured,
    ) -> Result<(), String> {
        let shared = engine.shared;
        let mut choices = Vec::new();
        let mut scope = self.scope(&choices)?;
        let mut load = false;
        let mut cleared = false;
        let mut dirty_read = false;
        let mut helper = false;
        for i in (0..trace.len()).rev() {
            let (id, value) = match trace[i] {
                Event::Fork(fork, _, arm, _) => {
                    choices.push((*fork, *arm));
                    scope = self.scope(&choices)?;
                    continue;
                }
                Event::Smt(def, ..) => {
                    if let Some(sym) = native::binding(def) {
                        captured.declarations.insert(sym, scope);
                    }
                    continue;
                }
                Event::WriteReg(id, _, value) => (*id, value),
                _ => continue,
            };
            let marker = match shared.symtab.to_str(id) {
                // The dispatcher rejects a dirty read after try_step. Its
                // provisional accesses are already invalid at their markers.
                "zrv32_dirty_read" => {
                    let Value::Bool(dirty) = value else {
                        return Err("symbolic RV32 read validity".into());
                    };
                    dirty_read = *dirty;
                    continue;
                }
                _ if dirty_read => continue,
                "zxdp_helper_site" => {
                    helper = true;
                    Marker::Request(value)
                }
                "zxdp_helper_key" => Marker::Key(value),
                "zxdp_event" | "zxdp_event2" => {
                    match event_code(shared, value)? {
                        // The late helper acknowledgement is already represented
                        // by the earlier request, even on a rejected lookup.
                        0 | 6 => continue,
                        5 => {
                            load = false;
                            continue;
                        }
                        _ => (),
                    }
                    let Some((event, _)) = observation(shared, Some(value), self.offset)? else {
                        continue;
                    };
                    // A keyed map read or fault already has its own marker.
                    load = false;
                    let ordinal = match event.kind {
                        "map_lookup" => 2,
                        _ if helper => 1,
                        _ => 0,
                    };
                    Marker::Event(event, ordinal)
                }
                "zrv32_request_kind_reg" => {
                    let Value::Enum(kind) = value else {
                        return Err("symbolic RV32 request kind".into());
                    };
                    let member = shared.type_info.enums[&kind.enum_id.to_name()][kind.member];
                    load = member == name(shared, "RV32_Load")?;
                    cleared = false;
                    continue;
                }
                // rv32_begin_request clears data. The next assignment is
                // xdp_access's whole load, before the destination write.
                // The fragment mask itself can be symbolic.
                "zrv32_request_data" if load => {
                    if !cleared {
                        cleared = true;
                        continue;
                    }
                    load = false;
                    Marker::Load(value)
                }
                _ => continue,
            };
            // A prior public MapValue read and the later key assignment
            // share a logical ordinal, but only the latter attaches the
            // read to the request. They are distinct Sail markers.
            let key = (
                if matches!(marker, Marker::Key(_)) {
                    3
                } else {
                    marker.ordinal()
                },
                choices.clone(),
            );
            let reference = if let Some(&id) = self.seen.get(&key) {
                id
            } else {
                let id = self.record(engine, before, &trace[i..], next, marker, captured)?;
                self.seen.insert(key, id);
                id
            };
            if let Some(id) = reference {
                match self.occurrences[id.index].event.kind {
                    "helper_call" => {
                        captured.request = Some(id);
                        captured.map_read = None;
                    }
                    "map_read" if captured.request.is_some() => captured.map_read = Some(id),
                    _ => (),
                }
                captured.ids.push(id);
            }
        }
        Ok(())
    }

    fn record(
        &mut self,
        engine: &Engine,
        before: &Frame,
        trace: &[&Event<B129>],
        next: Sym,
        marker: Marker<'_>,
        captured: &Captured,
    ) -> Result<Option<ObservationRef>, String> {
        let shared = engine.shared;
        // Resolve only request registers written through this marker. A
        // persisting site from a previous instruction is never a new call.
        let get = |id: &str| {
            let register = name(shared, id)?;
            trace
                .iter()
                .find_map(|event| match event {
                    Event::WriteReg(r, _, value) if *r == register => Some(value),
                    _ => None,
                })
                .ok_or_else(|| format!("missing RV32 write to {id}"))
        };
        let ctx = smt::Context::new(smt::Config::new());
        let mut solver = Solver::from_checkpoint(&ctx, self.incoming.checkpoint().clone());
        checkpoint::append(
            shared,
            &mut solver,
            trace.to_vec(),
            None,
            engine.inputs,
            next,
        );
        if solver.check_sat(SourceLoc::unknown()) != SmtResult::Sat {
            return Err("unconfirmed RV32 observation prefix".into());
        }
        let id = ObservationRef {
            forest: self.incoming.forest,
            index: self.occurrences.len(),
        };
        let previous = captured.ids.last().copied();
        let mut key_prefix = None;
        let ordinal = marker.ordinal();
        let (event, access) = match marker {
            Marker::Request(site) => {
                let Value::Struct(site) = site else {
                    return Err("missing RV32 helper site".into());
                };
                let helper = site
                    .get(&name(shared, "id")?)
                    .ok_or("missing RV32 helper id")?;
                (
                    NativeObservation {
                        file_offset: self.offset,
                        kind: "helper_call",
                        fields: BTreeMap::from([("helper_id".into(), helper.clone())]),
                    },
                    None,
                )
            }
            Marker::Key(value) => {
                let call = captured.request.ok_or("RV32 key without request")?;
                let access = if let Some(earlier) = captured.map_read {
                    self.occurrences[earlier.index]
                        .access
                        .clone()
                        .ok_or("missing RV32 key read")?
                } else {
                    Arc::new(memory::lookup_key(
                        shared,
                        before,
                        &mut solver,
                        get("xdp_helper_site")?,
                        false,
                    )?)
                };
                let read = captured.map_read.or_else(|| access.read_kind().map(|_| id));
                let data = match (access.read_kind(), as_u64(value)) {
                    (Some(_), Some(key)) => bv(key, 64),
                    (Some(_), None) => Value::Symbolic(solver.define_const(
                        Exp::ZeroExtend(32, Box::new(value_smt(value)?)),
                        SourceLoc::unknown(),
                    )),
                    (None, _) => value.clone(),
                };
                let event = access.read(shared, before, &mut solver, self.offset, &data)?;
                let prefix = self.incoming.extend(&mut solver, &captured.declarations)?;
                key_prefix = Some(prefix.clone());
                self.occurrences[call.index].helper_keys.push(HelperKey {
                    read,
                    prefix,
                    access: access.clone(),
                    fields: BTreeMap::from([
                        (
                            "map_id".into(),
                            field(shared, before, "xdp_map_id")?.clone(),
                        ),
                        ("key".into(), value.clone()),
                    ]),
                });
                let Some(event) = event else { return Ok(None) };
                (event, Some(access))
            }
            Marker::Load(value) => {
                let read = memory::request(shared, before, &mut solver, get, None)?
                    .ok_or("missing RV32 load")?;
                let Some(event) = read.read(shared, before, &mut solver, self.offset, value)?
                else {
                    return Ok(None);
                };
                (event, Some(Arc::new(read)))
            }
            Marker::Event(event, _) => {
                let access = if event.kind == "map_read" && captured.request.is_some() {
                    if captured.map_read.is_some() || as_u64(&event.fields["width"]) != Some(4) {
                        return Err("invalid RV32 helper key access".into());
                    }
                    Some(Arc::new(memory::lookup_key(
                        shared,
                        before,
                        &mut solver,
                        get("xdp_helper_site")?,
                        true,
                    )?))
                } else {
                    memory::request(shared, before, &mut solver, get, Some(event.kind))?
                        .map(Arc::new)
                };
                (event, access)
            }
        };
        let prefix = match key_prefix {
            Some(scope) => scope,
            None => self.incoming.extend(&mut solver, &captured.declarations)?,
        };
        self.occurrences.push(Occurrence {
            reference: id,
            arrival: self.arrival,
            ordinal,
            event,
            prefix,
            access,
            helper_keys: Vec::new(),
            previous: previous.or(self.previous),
        });
        Ok(Some(id))
    }
}

/// Candidate writers in newest-first order. In the read's own SMT scope,
/// the first matching guard supplies this byte. Entry applies if none match.
#[derive(Debug, PartialEq)]
pub enum ByteSource {
    Write {
        migration: MigrationId,
        byte: u8,
        matches: Exp<Sym>,
    },
    Entry,
}

impl Forest {
    /// Explain a public read without issuing another request or choosing a
    /// concrete model. The observed value is always the original Sail term.
    pub fn byte_sources(&self, id: ObservationRef, byte: u8) -> Option<Vec<ByteSource>> {
        let occurrence = self.occurrence(id)?;
        self.writers(occurrence.arrival, occurrence.access.as_ref()?, byte)
    }

    /// A helper's key may reside on the private stack, where it has no
    /// public read leaf. Resolve it under the key prefix, not the request.
    pub fn key_sources(
        &self,
        request: ObservationRef,
        case: usize,
        byte: u8,
    ) -> Option<Vec<ByteSource>> {
        let call = self.occurrence(request)?;
        self.writers(call.arrival, &call.helper_keys.get(case)?.access, byte)
    }

    /// Includes private loads, which remain available on the migration.
    pub fn access_sources(&self, id: MigrationId, byte: u8) -> Option<Vec<ByteSource>> {
        let migration = self.migrations.get(id)?;
        self.writers(
            migration.from,
            migration.step.as_ref()?.access.as_ref()?,
            byte,
        )
    }

    fn writers(&self, mut at: ArrivalId, read: &Access, byte: u8) -> Option<Vec<ByteSource>> {
        if !read.completed || read.write || byte >= read.bytes {
            return None;
        }
        // Bind physical addresses within this one immutable layout. This
        // also distinguishes slots with identical map-relative offsets.
        let address = |access: &Access, i: u8| {
            Some(Exp::Bvadd(
                Box::new(value_smt(&access.address).ok()?),
                Box::new(bits64(i.into(), 64)),
            ))
        };
        let mut sources = Vec::new();
        while let Some(id) = self.arrivals.get(at)?.predecessor {
            let migration = self.migrations.get(id)?;
            at = migration.from;
            let Some(write) = migration.step.as_ref()?.access.as_ref() else {
                continue;
            };
            if !write.completed || !write.write || read.object != write.object {
                continue;
            }
            if read.address == write.address {
                if byte < write.bytes {
                    sources.push(ByteSource::Write {
                        migration: id,
                        byte,
                        matches: Exp::Bool(true),
                    });
                    return Some(sources);
                }
                continue;
            }
            for i in 0..write.bytes {
                sources.push(ByteSource::Write {
                    migration: id,
                    byte: i,
                    matches: Exp::Eq(Box::new(address(read, byte)?), Box::new(address(write, i)?)),
                });
            }
        }
        sources.push(ByteSource::Entry);
        Some(sources)
    }
}
