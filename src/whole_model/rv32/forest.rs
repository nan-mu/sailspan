//! Inference over one linked program. Each source is one Sail instruction.
//! Arrival zero is the unique entry. Every other arrival borrows the output
//! of exactly one native migration, even at joins and on loop back edges.
use super::*;
use std::collections::BTreeSet;

pub type ArrivalId = usize;
pub type MigrationId = usize;
pub type ObservationRef = usize;

/// Halfword-aligned fetch candidates, including overlapping instructions.
/// Actual targets and directions come from Sail during expansion.
#[derive(Debug, Serialize)]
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

#[derive(Debug, Serialize)]
pub struct Inference {
    pub binding: Binding,
    pub limits: Limits,
    pub model_sha256: String,
    pub image_sha256: String,
    pub layout_sha256: Option<String>,
    pub graph: SourceGraph,
    pub forest: Forest,
    /// One tree for each observed (file offset, kind) pair.
    pub trees: Vec<ObservationTree>,
}

/// All terms here and on the associated event use this relation's scope.
/// Symbol numbers on different arms can denote different definitions.
#[derive(Debug, Serialize)]
pub struct Snapshot {
    pub relation: Relation,
    pub state: PacketExit,
    pub dirty_gprs: u32,
    /// Offsets from the backing base. Omitted bytes retain the initial zero.
    pub stack: BTreeMap<usize, String>,
    pub dirty_stack_top: String,
}

#[derive(Debug, Serialize)]
pub struct Forest {
    pub entry: Snapshot,
    pub arrivals: Vec<Arrival>,
    pub migrations: Vec<Migration>,
    pub occurrences: Vec<Occurrence>,
    /// Confirmed returns and faults, separate from unresolved results.
    pub ends: Vec<MigrationId>,
    pub pending: Vec<MigrationId>,
    pub machine_steps: usize,
}

#[derive(Debug, Serialize)]
pub struct Arrival {
    pub pc: u64,
    /// The first arrival with this control history. Distinct native cases
    /// can follow the same directions with different bindings.
    pub history: ArrivalId,
    pub predecessor: Option<MigrationId>,
    pub results: Vec<MigrationId>,
}

#[derive(Debug, Serialize)]
pub struct Migration {
    pub from: ArrivalId,
    /// Present only when Sail produced a step. Observations are shared by
    /// reference and never copied from the completed step's diagnostics.
    pub step: Option<Transition>,
    pub attempt: Option<Attempt>,
    pub observations: Vec<ObservationRef>,
    pub output: Snapshot,
    pub exit: Exit,
}

#[derive(Debug, Serialize)]
pub struct Transition {
    pub pc: u64,
    pub next_pc: String,
    /// Sail's redirect callback distinguishes a taken branch even when
    /// its target equals the sequential PC.
    pub redirected: bool,
    pub guards: Vec<String>,
    pub registers: Vec<RegisterAccess>,
    pub access: Option<Access>,
}

#[derive(Debug, Serialize)]
pub enum Exit {
    Next(ArrivalId),
    Stop(Outcome),
}

#[derive(Debug, Serialize)]
pub struct Occurrence {
    pub arrival: ArrivalId,
    pub ordinal: usize,
    pub event: Observation,
    pub prefix: Snapshot,
    pub access: Option<Access>,
    pub helper: Option<HelperCallSite>,
    /// Successful key reads have their own conditions. A rejected request
    /// still exists, even when this list is empty.
    pub helper_keys: Vec<HelperKey>,
    /// Previous observation on this case's history, including within the step.
    pub previous: Option<ObservationRef>,
}

#[derive(Debug, Serialize)]
pub struct HelperKey {
    pub map_id: String,
    pub key: String,
    pub access: Access,
    /// Public read of this key, absent for a private stack dereference.
    pub read: Option<ObservationRef>,
    pub prefix: Snapshot,
}

/// A tree owns only references. Follow arrival predecessors up to the root
/// and stop at the indicated event, before any later instruction effects.
#[derive(Debug, PartialEq, Eq, Serialize)]
pub struct ObservationTree {
    pub file_offset: u64,
    pub kind: String,
    pub arrivals: BTreeSet<ArrivalId>,
    pub leaves: Vec<Leaf>,
    /// Conservative scope, including every unresolved result in the forest.
    pub pending: Vec<MigrationId>,
}

#[derive(Debug, PartialEq, Eq, Serialize)]
pub struct Leaf {
    pub history: ArrivalId,
    pub ordinal: usize,
    /// Alternatives for this logical occurrence, each in its own SMT scope.
    pub cases: Vec<ObservationRef>,
}

impl Forest {
    /// All operands of this instruction use the same post-migration state.
    pub fn input(&self, arrival: ArrivalId) -> Option<&Snapshot> {
        match self.arrivals.get(arrival)?.predecessor {
            Some(id) => Some(&self.migrations.get(id)?.output),
            None => Some(&self.entry),
        }
    }

    /// Complete migrations before the instruction containing the occurrence.
    pub fn migration_history(&self, leaf: ObservationRef) -> Option<Vec<MigrationId>> {
        self.arrival_history(self.occurrences.get(leaf)?.arrival)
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
            path.push(id);
            current = self.occurrences.get(id)?.previous;
        }
        path.reverse();
        Some(path)
    }

    pub fn query(&self, file_offset: u64, kind: &str) -> ObservationTree {
        let ids = self.occurrences.iter().enumerate().filter_map(|(id, o)| {
            (o.event.pc == file_offset && o.event.kind == kind).then_some(id)
        });
        self.tree(file_offset, kind, ids)
    }

    pub fn trees(&self) -> Vec<ObservationTree> {
        let mut groups = BTreeMap::<_, Vec<_>>::new();
        for (id, o) in self.occurrences.iter().enumerate() {
            groups
                .entry((o.event.pc, o.event.kind.as_str()))
                .or_default()
                .push(id);
        }
        groups
            .into_iter()
            .map(|((pc, kind), ids)| self.tree(pc, kind, ids))
            .collect()
    }

    fn tree(
        &self,
        file_offset: u64,
        kind: &str,
        ids: impl IntoIterator<Item = ObservationRef>,
    ) -> ObservationTree {
        let mut arrivals = BTreeSet::new();
        let mut leaves = BTreeMap::<_, Vec<_>>::new();
        for id in ids {
            let occurrence = &self.occurrences[id];
            let mut at = occurrence.arrival;
            leaves
                .entry((self.arrivals[at].history, occurrence.ordinal))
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
            kind: kind.into(),
            arrivals,
            leaves: leaves
                .into_iter()
                .map(|((history, ordinal), cases)| Leaf {
                    history,
                    ordinal,
                    cases,
                })
                .collect(),
            pending: self.pending.clone(),
        }
    }
}

/// Run Sail once and project all observation input trees from the resulting
/// forest. Pins are retained as equalities in every exported relation.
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
        model_sha256: digest(IR.as_bytes()),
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
    let ((graph, mut forest), bindings) = execute(machine, layout, binding, limits, pins, expand)?;
    bind_pins(&mut forest.entry.relation, &bindings);
    for migration in &mut forest.migrations {
        bind_pins(&mut migration.output.relation, &bindings);
    }
    for event in &mut forest.occurrences {
        bind_pins(&mut event.prefix.relation, &bindings);
        for key in &mut event.helper_keys {
            bind_pins(&mut key.prefix.relation, &bindings);
        }
    }
    Ok((graph, forest))
}

impl Engine<'_, '_> {
    fn snapshot(&self, frame: &Frame, solver: &Solver<B129>) -> Result<Snapshot, String> {
        let shared = self.shared;
        let Value::Vector(bytes) = field(shared, frame, "xdp_stack")? else {
            return Err("missing RV32 stack".into());
        };
        let stack = bytes
            .iter()
            .enumerate()
            .filter(|(_, byte)| as_u64(byte) != Some(0))
            .map(|(i, byte)| Ok((i, value_expr(byte)?)))
            .collect::<Result<_, String>>()?;
        Ok(Snapshot {
            relation: relation::capture(shared, solver, self.inputs, &registers(shared, frame)?)?,
            state: self.packet.capture(frame)?,
            dirty_gprs: dirty_gprs(shared, frame)?,
            stack,
            dirty_stack_top: value_expr(field(shared, frame, "rv32_dirty_stack_top")?)?,
        })
    }

    fn at_checkpoint(
        &self,
        frame: &Frame,
        checkpoint: &Checkpoint<B129>,
    ) -> Result<Snapshot, String> {
        let ctx = smt::Context::new(smt::Config::new());
        self.snapshot(frame, &Solver::from_checkpoint(&ctx, checkpoint.clone()))
    }
}

fn expand<'ir>(
    engine: &Engine<'_, 'ir>,
    frame: Frame<'ir>,
    checkpoint: Checkpoint<B129>,
) -> Result<(SourceGraph, Forest), String> {
    let graph = SourceGraph::build(engine.image);
    let mut forest = Forest {
        entry: engine.at_checkpoint(&frame, &checkpoint)?,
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
    let mut ready = vec![(0, frame, checkpoint, 0, None)];
    while let Some((from, mut frame, checkpoint, depth, previous)) = ready.pop() {
        let pc = forest.arrivals[from].pc;
        let stop = |reason: String| Exit::Stop(Outcome::Unresolved { pc, reason });
        let mut results = Vec::new();
        let issue = match engine.fetch(pc, depth) {
            Err(detail) => Some(detail),
            Ok(insn) => {
                forest.machine_steps += 1;
                let mut recorder =
                    Recorder::new(&mut forest.occurrences, from, previous, insn.file_offset);
                results = engine.step(
                    pc,
                    insn,
                    &mut frame,
                    checkpoint.clone(),
                    |before, solver, prefix, ids| {
                        recorder.capture(engine, before, solver, prefix, ids)
                    },
                )?;
                results.is_empty().then_some("no feasible Sail successor")
            }
        };
        if let Some(detail) = issue {
            forest.record(Migration {
                from,
                step: None,
                attempt: None,
                observations: vec![],
                output: engine.at_checkpoint(&frame, &checkpoint)?,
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
            checkpoint,
            attempt,
            events,
        } in results
        {
            let (step, output, exit) = match result {
                Err(reason) => (
                    None,
                    engine.at_checkpoint(&frame, &checkpoint)?,
                    stop(reason),
                ),
                Ok((next, step, outcome)) => {
                    let output = engine.at_checkpoint(&next, &checkpoint)?;
                    let Value::Bool(redirected) = *field(engine.shared, &next, "rv32_redirected")?
                    else {
                        return Err("symbolic RV32 redirect".into());
                    };
                    let step = Transition {
                        pc: step.pc,
                        next_pc: step.next_pc,
                        redirected,
                        guards: step.guards,
                        registers: step.registers,
                        access: step.access,
                    };
                    let exit = if let Some(outcome) = outcome {
                        Exit::Stop(outcome)
                    } else {
                        let target = as_u64(field(engine.shared, &next, "xdp_pc")?)
                            .ok_or("symbolic successor PC")?;
                        if exhausted {
                            Exit::Stop(Outcome::Unresolved {
                                pc: target,
                                reason: "path budget exhausted".into(),
                            })
                        } else {
                            let arrival = forest.arrivals.len();
                            let direction = (forest.arrivals[from].history, redirected, target);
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
                                checkpoint,
                                depth + 1,
                                events.last().copied().or(previous),
                            ));
                            Exit::Next(arrival)
                        }
                    };
                    (Some(step), output, exit)
                }
            };
            forest.record(Migration {
                from,
                step,
                attempt,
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

type MarkerPosition = (usize, Vec<(u32, u32)>);

/// Local to one expansion. A fork after a marker repeats the same trace
/// prefix in several Isla results. Its id depends only on earlier choices.
struct Recorder<'a> {
    occurrences: &'a mut Vec<Occurrence>,
    arrival: ArrivalId,
    previous: Option<ObservationRef>,
    offset: u64,
    seen: BTreeMap<MarkerPosition, Option<ObservationRef>>,
}

enum Marker<'a> {
    Request(&'a Value),
    Key(&'a Value),
    Event(Observation),
    Load,
}

impl<'a> Recorder<'a> {
    fn new(
        occurrences: &'a mut Vec<Occurrence>,
        arrival: ArrivalId,
        previous: Option<ObservationRef>,
        offset: u64,
    ) -> Self {
        Self {
            occurrences,
            arrival,
            previous,
            offset,
            seen: BTreeMap::new(),
        }
    }

    fn capture<'ir>(
        &mut self,
        engine: &Engine<'_, 'ir>,
        before: &Frame<'ir>,
        solver: &Solver<B129>,
        prefix: usize,
        ids: &mut Vec<ObservationRef>,
    ) -> Result<(), String> {
        let shared = engine.shared;
        let trace = solver.trace().to_vec();
        let n = trace.len().checked_sub(prefix).ok_or("short Isla trace")?;
        let mut choices = Vec::new();
        let mut load = false;
        let mut fragment = false;
        for i in (0..n).rev() {
            let (id, value) = match trace[i] {
                Event::Fork(fork, _, arm, _) => {
                    choices.push((*fork, *arm));
                    continue;
                }
                Event::WriteReg(id, _, value) => (*id, value),
                _ => continue,
            };
            let marker = match shared.symtab.to_str(id) {
                "zxdp_helper_site" => Marker::Request(value),
                "zxdp_helper_key" => Marker::Key(value),
                "zxdp_event" | "zxdp_event2" => {
                    let Value::Struct(fields) = value else {
                        return Err("invalid Sail observation".into());
                    };
                    let code = fields.get(&name(shared, "kind")?).and_then(as_u64);
                    match code {
                        // The late helper acknowledgement is already represented
                        // by the earlier request, even on a rejected lookup.
                        Some(0 | 6) => continue,
                        Some(5) => {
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
                    Marker::Event(event.render()?)
                }
                "zrv32_request_kind_reg" => {
                    let Value::Enum(kind) = value else {
                        return Err("symbolic RV32 request kind".into());
                    };
                    let member = shared.type_info.enums[&kind.enum_id.to_name()][kind.member];
                    load = member == name(shared, "RV32_Load")?;
                    continue;
                }
                "zrv32_request_mask" => {
                    fragment = as_u64(value).is_some_and(|mask| mask != 0);
                    continue;
                }
                // The first non-fetch fragment reads the entire request
                // before upstream writes the destination register.
                "zrv32_request_data" if load && fragment => {
                    load = false;
                    Marker::Load
                }
                _ => continue,
            };
            let key = (n - i, choices.clone());
            let reference = if let Some(&id) = self.seen.get(&key) {
                id
            } else {
                let id = self.record(engine, before, &trace[i..], n - i, marker, ids)?;
                self.seen.insert(key, id);
                id
            };
            ids.extend(reference);
        }
        Ok(())
    }

    fn record<'ir>(
        &mut self,
        engine: &Engine<'_, 'ir>,
        before: &Frame<'ir>,
        trace: &[&Event<B129>],
        count: usize,
        marker: Marker<'_>,
        ids: &[ObservationRef],
    ) -> Result<Option<ObservationRef>, String> {
        // Isla records each whole register value on assignment. Reconstruct
        // only writes through this marker, including memory vectors. Never
        // read the returning frame or consult the rest of this step's solver.
        let shared = engine.shared;
        let mut at = isla_lib::executor::unfreeze_frame(&isla_lib::executor::freeze_frame(before));
        for event in trace[..count].iter().rev() {
            if let Event::WriteReg(id, _, value) = event {
                at.regs_mut().assign(*id, value.clone(), shared);
            }
        }
        let ctx = smt::Context::new(smt::Config::new());
        let mut solver = Solver::new(&ctx);
        for event in checkpoint::live_events(shared, engine.inputs, &at, trace.to_vec())
            .into_iter()
            .rev()
        {
            if matches!(event, Event::Smt(..)) {
                solver.add_event(event.clone());
            }
        }

        // A later result can itself be unresolved. Only promote the
        // marker to a confirmed occurrence if its own prefix is feasible.
        if solver.check_sat(SourceLoc::unknown()) != SmtResult::Sat {
            return Err("unconfirmed RV32 observation prefix".into());
        }
        let mut helper = None;
        let mut access = None;
        let event = match marker {
            Marker::Request(site) => {
                let snapshot = helper::snapshot_value(shared, before, site, self.offset)?;
                let event = Observation {
                    pc: self.offset,
                    kind: "helper_call".into(),
                    fields: BTreeMap::from([(
                        "helper_id".into(),
                        value_expr(&bv(snapshot.id, 64))?,
                    )]),
                };
                helper = Some(snapshot);
                event
            }
            Marker::Key(value) => {
                let key = value_expr(value)?;
                let read = memory::lookup_key(shared, &at, &mut solver, &key)?;
                let request = *ids.last().ok_or("RV32 key without request")?;
                let public = read.observation(self.offset);
                let reference = public.as_ref().map(|_| self.occurrences.len());
                self.occurrences[request].helper_keys.push(HelperKey {
                    read: reference,
                    map_id: value_expr(field(shared, &at, "xdp_map_id")?)?,
                    key,
                    access: read.clone(),
                    prefix: engine.snapshot(&at, &solver)?,
                });
                let Some(event) = public else {
                    return Ok(None);
                };
                access = Some(read);
                event
            }
            Marker::Load => {
                let read = memory::request(shared, &at, &mut solver, &[])?.ok_or("missing load")?;
                let Some(event) = read.observation(self.offset) else {
                    return Ok(None);
                };
                access = Some(read);
                event
            }
            Marker::Event(event) => {
                access = memory::request(shared, &at, &mut solver, std::slice::from_ref(&event))?;
                if event.kind == "map_read"
                    && let Some(read) = &mut access
                {
                    // The data register receives this value after xdp_access returns.
                    read.value = event.fields["value"].clone();
                }
                event
            }
        };
        let id = self.occurrences.len();
        self.occurrences.push(Occurrence {
            arrival: self.arrival,
            ordinal: ids.len(),
            event,
            prefix: engine.snapshot(&at, &solver)?,
            access,
            helper,
            helper_keys: Vec::new(),
            previous: ids.last().copied().or(self.previous),
        });
        Ok(Some(id))
    }
}

/// Candidate writers in newest-first order. In the read's own SMT scope,
/// the first matching guard supplies this byte. Entry applies if none match.
#[derive(Debug, PartialEq, Eq, Serialize)]
pub enum ByteSource {
    Write {
        migration: MigrationId,
        byte: u8,
        matches: String,
    },
    Entry,
}

impl Forest {
    /// Explain a public read without issuing another request or choosing a
    /// concrete model. The observed value is always the original Sail term.
    pub fn byte_sources(&self, id: ObservationRef, byte: u8) -> Option<Vec<ByteSource>> {
        let occurrence = self.occurrences.get(id)?;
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
        let call = self.occurrences.get(request)?;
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
        let address = |access: &Access, i: u8| format!("(bvadd {} (_ bv{i} 64))", access.address);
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
                        matches: "true".into(),
                    });
                    return Some(sources);
                }
                continue;
            }
            for i in 0..write.bytes {
                sources.push(ByteSource::Write {
                    migration: id,
                    byte: i,
                    matches: format!("(= {} {})", address(read, byte), address(write, i)),
                });
            }
        }
        sources.push(ByteSource::Entry);
        Some(sources)
    }
}
