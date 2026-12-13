//! Inference over one linked program. Each source is one Sail instruction.
//! Arrival zero is the unique entry. Every other arrival borrows the output
//! of exactly one native migration, even at joins and on loop back edges.
use super::*;
use std::collections::{BTreeSet, HashMap};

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

/// Halfword-aligned fetch candidates, including overlapping instructions.
/// Actual targets and directions come from Sail during expansion.
#[derive(Debug)]
pub struct SourceGraph {
    pub entry: u64,
    pub instructions: BTreeMap<u64, Instruction>,
    pub unresolved: BTreeMap<u64, String>,
    /// Validated zero-based dispatcher sites in a portable image.
    pub zero_helper_calls: BTreeSet<u64>,
}

/// Inspect all legal fetch positions before choosing any input or history.
pub fn source_graph(
    machine: &[u8],
    layout: Option<&str>,
    binding: &Binding,
    limits: &Limits,
) -> Result<SourceGraph, String> {
    Ok(SourceGraph::build(&load(machine, layout, binding, limits)?))
}

impl SourceGraph {
    fn build(image: &Image) -> Self {
        let mut instructions = BTreeMap::new();
        let mut unresolved = BTreeMap::new();
        for (&pc, insn) in &image.instructions {
            if let Some(reason) = &insn.unresolved {
                unresolved.insert(pc, reason.clone());
            } else {
                instructions.insert(
                    pc,
                    Instruction {
                        file_offset: insn.file_offset,
                        width: insn.extra,
                        word: insn.word,
                    },
                );
            }
        }
        Self {
            entry: image.entry,
            instructions,
            unresolved,
            zero_helper_calls: image.zero_helper_calls.clone(),
        }
    }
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
    /// One tree for each observed (file offset, static ordinal, kind).
    pub trees: Vec<ObservationTree>,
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
    pub machine_steps: usize,
}

#[derive(Debug)]
pub struct Arrival {
    pub pc: u64,
    /// The first arrival with this control history. Distinct native cases
    /// can follow the same directions with different bindings.
    pub history: ArrivalId,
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

#[derive(Debug)]
pub struct Transition {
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

/// A tree owns only references. Follow arrival predecessors up to the root
/// and stop at the indicated event, before any later instruction effects.
#[derive(Debug, PartialEq, Eq)]
pub struct ObservationTree {
    pub file_offset: u64,
    pub ordinal: usize,
    pub kind: &'static str,
    pub arrivals: BTreeSet<ArrivalId>,
    pub leaves: Vec<Leaf>,
    /// Conservative scope, including every unresolved result in the forest.
    pub pending: Vec<MigrationId>,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Leaf {
    pub history: ArrivalId,
    /// Alternatives for this logical occurrence, each in its own SMT scope.
    pub cases: Vec<ObservationRef>,
}

impl Forest {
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
        let ids = self.occurrences.iter().filter_map(|o| {
            (o.event.file_offset == file_offset && o.ordinal == ordinal && o.event.kind == kind)
                .then_some(o.reference)
        });
        self.tree(file_offset, ordinal, kind, ids)
    }

    pub fn trees(&self) -> Vec<ObservationTree> {
        let mut groups = BTreeMap::<_, Vec<_>>::new();
        for o in &self.occurrences {
            groups
                .entry((o.event.file_offset, o.ordinal, o.event.kind))
                .or_default()
                .push(o.reference);
        }
        groups
            .into_iter()
            .map(|((pc, ordinal, kind), ids)| self.tree(pc, ordinal, kind, ids))
            .collect()
    }

    fn tree(
        &self,
        file_offset: u64,
        ordinal: usize,
        kind: &'static str,
        ids: impl IntoIterator<Item = ObservationRef>,
    ) -> ObservationTree {
        let mut arrivals = BTreeSet::new();
        let mut leaves = BTreeMap::<_, Vec<_>>::new();
        for id in ids {
            let occurrence = &self.occurrences[id.index];
            let mut at = occurrence.arrival;
            leaves
                .entry(self.arrivals[at].history)
                .or_default()
                .push(id);
            while arrivals.insert(at) {
                let Some(previous) = self.arrivals[at].predecessor else {
                    break;
                };
                at = self.migrations[previous].from;
            }
        }
        ObservationTree {
            file_offset,
            ordinal,
            kind,
            arrivals,
            leaves: leaves
                .into_iter()
                .map(|(history, cases)| Leaf { history, cases })
                .collect(),
            pending: self.pending.clone(),
        }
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
    let image = load(machine, layout, binding, limits)?;
    std::panic::catch_unwind(|| {
        with_initial(
            IR,
            &image,
            binding,
            limits,
            Some(pins),
            InitialMode::UpstreamVector,
            |shared, inputs, _, _, state| {
                let checkpoint =
                    entry_constraints(shared, &state.frame, state.checkpoint().clone(), limits)?;
                let checkpoint = checkpoint::entry(shared, inputs, &state.frame, checkpoint);
                let engine = Engine {
                    shared,
                    inputs,
                    image: &image,
                    limits,
                };
                expand(&engine, state.frame, checkpoint, pins)
            },
        )
    })
    .map_err(panic_detail)?
}

fn expand<'ir>(
    engine: &Engine<'_, 'ir>,
    frame: Frame<'ir>,
    checkpoint: Checkpoint<B129>,
    pins: &BTreeMap<String, u64>,
) -> Result<(SourceGraph, Forest), String> {
    let graph = SourceGraph::build(engine.image);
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
        machine_steps: 0,
    };
    let mut histories = BTreeMap::new();
    let mut ready = vec![(0, frame, 0, None)];
    while let Some((from, mut frame, depth, previous)) = ready.pop() {
        let pc = forest.arrivals[from].pc;
        let incoming = forest.input(from).ok_or("missing RV32 arrival")?.clone();
        let stop = |reason: String| Exit::Stop(Outcome::Unresolved { pc, reason });
        let mut results = Vec::new();
        let issue = match engine.fetch(pc, depth) {
            Err(detail) => Some(detail),
            Ok(insn) => {
                forest.machine_steps += 1;
                let mut recorder = Recorder::new(
                    &mut forest.occurrences,
                    from,
                    previous,
                    insn.file_offset,
                    &incoming,
                );
                results = recorder.step(engine, pc, insn, &mut frame)?;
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
            continue;
        }

        // Preserve even the observations made inside a step that exhausts
        // the frontier budget. Stop before expanding its successors.
        let exhausted = ready.len() + forest.ends.len() + forest.pending.len() + results.len()
            > engine.limits.max_paths;
        for NativeStep {
            result,
            output,
            events,
        } in results
        {
            let (step, exit) = match result {
                Err(reason) => (None, stop(reason)),
                Ok((next, step, outcome)) => {
                    let exit = if let Some(outcome) = outcome {
                        Exit::Stop(outcome)
                    } else if let Some(target) = as_u64(field(engine.shared, &next, "xdp_pc")?) {
                        if exhausted {
                            Exit::Stop(Outcome::Unresolved {
                                pc: target,
                                reason: "path budget exhausted".into(),
                            })
                        } else {
                            let arrival = forest.arrivals.len();
                            let direction =
                                (forest.arrivals[from].history, step.redirected, target);
                            let history = *histories.entry(direction).or_insert(arrival);
                            forest.arrivals.push(Arrival {
                                pc: target,
                                history,
                                predecessor: Some(forest.migrations.len()),
                                results: vec![],
                            });
                            ready.push((
                                arrival,
                                next,
                                depth + 1,
                                events.last().copied().or(previous),
                            ));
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
    }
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

    fn step<'ir>(
        &mut self,
        engine: &Engine<'_, 'ir>,
        pc: u64,
        insn: &crate::whole_model::image::Instruction,
        frame: &mut Frame<'ir>,
    ) -> Result<Vec<NativeStep<'ir>>, String> {
        let shared = engine.shared;
        if !engine.image.zero_helper_calls.is_empty() {
            for (id, at) in [
                ("rv32_zero_helper_site", pc),
                ("rv32_zero_helper_upper", pc + 4),
            ] {
                frame.regs_mut().assign(
                    name(shared, id)?,
                    Value::Bool(engine.image.zero_helper_calls.contains(&at)),
                    shared,
                );
            }
        }
        let results = collect_model(
            shared,
            frame,
            &TaskState::new(),
            self.incoming.checkpoint().clone(),
            "xdp_step",
            &[bv(1, 8), bv(insn.word, 64), bv(insn.extra, 64)],
            |result, solver| {
                let result = match solver.check_sat(SourceLoc::unknown()) {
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
