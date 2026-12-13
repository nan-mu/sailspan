//! Evaluate a local relation against an incoming symbolic machine state.
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::sync::Arc;

use isla_lib::{
    bitvector::b129::B129,
    executor::{TaskState, freeze_frame, unfreeze_frame},
    ir::Name,
    smt::{self, Checkpoint, Event, SmtResult, Solver},
    source_loc::SourceLoc,
};

use super::{
    Frame, NativeObservation, State, Value, as_u64, bv,
    ebpf::{BoundAccess, Direction, LogicalObject, MemoryKey, Registers},
    forward::{Budget, PATH_LIMIT},
    image::Image,
    name, reg,
};
use crate::model::collect_model;

use super::fresh_domains;
mod abi;
mod decode;
mod dispatch;
#[path = "inference.rs"]
pub mod inference;
mod live;
#[path = "local_native.rs"]
mod native;
pub(super) mod scopes;

/// The frame carries typed registers, object contents and call state. The
/// checkpoint is the immutable SMT prefix in which its symbols are defined.
/// A successor may allocate fresh symbols in that prefix. Sibling suffixes
/// are scoped by their separate checkpoints.
pub(super) struct MachineState<'a> {
    pub frame: Frame<'a>,
    checkpoint: Checkpoint<B129>,
    reachable: bool,
    pub(super) provenance: Option<Registers>,
}

impl<'a> MachineState<'a> {
    pub(super) fn new(frame: Frame<'a>, checkpoint: Checkpoint<B129>) -> Self {
        Self {
            frame,
            checkpoint,
            reachable: false,
            provenance: None,
        }
    }

    pub(super) fn checkpoint(&self) -> &Checkpoint<B129> {
        &self.checkpoint
    }

    fn install_bindings(&mut self, bound: &inference::InputRelation) -> Result<(), String> {
        if self.provenance.is_some() != bound.bindings().is_some() {
            return Err("native authority missing from incoming relation".into());
        }
        self.provenance = bound.bindings().cloned();
        Ok(())
    }

    /// This constructor is only for checkpoints just checked satisfiable.
    fn reachable(frame: Frame<'a>, checkpoint: Checkpoint<B129>) -> Self {
        Self {
            frame,
            checkpoint,
            reachable: true,
            provenance: None,
        }
    }
}

struct LocalInput<'a> {
    state: MachineState<'a>,
    remaining_steps: usize,
}

#[derive(Clone, Copy)]
struct ReachingInputs<'a> {
    entry: &'a inference::InputRelation,
    interface: &'a inference::OperandInterface,
    written: &'a BTreeSet<native::Slot>,
}

enum Transfer<'a> {
    Continue {
        state: Box<MachineState<'a>>,
        target: Option<u64>,
    },
    Terminate {
        checkpoint: Checkpoint<B129>,
        frame: Box<Frame<'a>>,
        provenance: Option<Box<Registers>>,
        fault: Option<NativeObservation>,
    },
    Unresolved {
        detail: String,
        checkpoint: Checkpoint<B129>,
        prefix: Option<Box<RelationState>>,
    },
}

struct LocalOutput<'a> {
    allocations: Vec<(*const Event<B129>, usize)>,
    transfer: Transfer<'a>,
    records: Vec<LocalRecord>,
    accesses: Vec<BoundAccess>,
    factors: Vec<native::FactorChoice>,
    attempted_factor: Option<native::FactorChoice>,
    consumed_steps: usize,
    location: u64,
}

#[derive(Clone)]
pub(super) enum LocalRecord {
    Observation(Arc<LocalObservation>),
    HelperKey(Arc<LocalHelperKey>),
}

impl LocalRecord {
    fn identity(&self) -> *const () {
        match self {
            Self::Observation(observation) => Arc::as_ptr(observation).cast(),
            Self::HelperKey(key) => Arc::as_ptr(key).cast(),
        }
    }
}

pub(super) struct LocalObservation {
    pub(super) pc: u64,
    pub(super) ordinal: usize,
    pub(super) event: NativeObservation,
    pub(super) key: Option<MemoryKey>,
    pub(super) helper_key: Option<Arc<LocalHelperKey>>,
    pub(super) snapshot: Arc<ObservationState>,
}

pub(super) struct LocalHelperKey {
    pub(super) call: Arc<LocalObservation>,
    pub(super) map_id: Value,
    pub(super) read: super::helper::HelperRead,
    pub(super) snapshot: Arc<ObservationState>,
}

#[derive(Default)]
struct ObservationPrefixes {
    observations: BTreeMap<*const Event<B129>, Arc<LocalObservation>>,
    keys: BTreeMap<*const Event<B129>, Arc<LocalHelperKey>>,
}

#[derive(Default)]
pub(super) struct ObservationTrace {
    pub(super) records: Vec<LocalRecord>,
    pub(super) last: Option<Arc<ObservationState>>,
    pub(super) unknown: Option<usize>,
    pub(super) access: Option<BoundAccess>,
    pub(super) lookup_hit: Option<bool>,
}

pub(super) struct ObservationState {
    pub(super) checkpoint: Checkpoint<B129>,
    pub(super) state: RelationState,
}

#[derive(Clone)]
pub(super) struct RelationState {
    pub(super) entities: BTreeMap<&'static str, Arc<Value>>,
    pub(super) provenance: Option<Registers>,
}

struct Evaluator<'a, 'b> {
    abi: abi::Abi<'a, 'b>,
    shared: &'b State<'a>,
    image: &'b Image,
    isa: u64,
    pc: Name,
    inference_interface: &'b inference::Entities,
    task: TaskState<B129>,
}

impl<'a> Evaluator<'a, '_> {
    fn node_steps<'r>(
        &mut self,
        budget: &mut Budget,
        steps: impl Iterator<Item = &'r inference::LocalStep>,
        input: LocalInput<'a>,
        entry: Option<(&inference::InputRelation, &inference::OperandInterface)>,
    ) -> Result<Vec<LocalOutput<'a>>, String> {
        let mut completed = Vec::new();
        let mut frontier = vec![(
            input,
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
            BTreeSet::new(),
            0,
        )];
        let mut steps = steps.peekable();
        while let Some(step) = steps.next() {
            let relation = step.relation.as_deref();
            let next_address = steps.peek().map(|step| step.instruction.pc);
            let mut next = Vec::new();
            for (input, records, accesses, factors, allocations, written, steps) in frontier {
                let remaining = input.remaining_steps;
                let reaching =
                    entry
                        .filter(|_| steps == factors.len())
                        .map(|(entry, interface)| ReachingInputs {
                            entry,
                            interface,
                            written: &written,
                        });
                for mut output in self.instruction_step(budget, step, input, reaching)? {
                    let mut written = written.clone();
                    if let (Some(relation), Some(choice)) = (relation, output.factors.last()) {
                        written.extend(
                            relation.cases[&choice.case].exits[choice.exit]
                                .writes
                                .keys()
                                .copied(),
                        );
                    }
                    output.records.splice(..0, records.iter().cloned());
                    output.accesses.splice(..0, accesses.iter().cloned());
                    output.allocations.splice(..0, allocations.iter().copied());
                    output.factors.splice(..0, factors.iter().copied());
                    let consumed_in_instruction = output.consumed_steps;
                    output.consumed_steps += steps;
                    match output.transfer {
                        Transfer::Continue {
                            state,
                            target: Some(target),
                        } if next_address == Some(target) => {
                            next.push((
                                LocalInput {
                                    state: *state,
                                    remaining_steps: remaining - consumed_in_instruction,
                                },
                                output.records,
                                output.accesses,
                                output.factors,
                                output.allocations,
                                written,
                                output.consumed_steps,
                            ));
                        }
                        _ => completed.push(output),
                    }
                }
            }
            frontier = next;
        }
        Ok(completed)
    }

    fn instruction_step(
        &mut self,
        budget: &mut Budget,
        step: &inference::LocalStep,
        mut input: LocalInput<'a>,
        reaching: Option<ReachingInputs<'_>>,
    ) -> Result<Vec<LocalOutput<'a>>, String> {
        let inference::SailInstruction {
            pc: address,
            word,
            extra,
            file_offset: location,
        } = step.instruction;
        let compiled = step.relation.as_deref();
        if reg(&input.state.frame, self.pc).and_then(as_u64) != Some(address) {
            return Err(format!(
                "local input PC does not identify instruction {address:#x}"
            ));
        }
        let fail = |detail, checkpoint, state: &MachineState<'a>| LocalOutput {
            allocations: Vec::new(),
            transfer: Transfer::Unresolved {
                detail,
                checkpoint,
                prefix: Some({
                    let entities = self.inference_interface;
                    Box::new(RelationState {
                        entities: entities.snapshot(&state.frame),
                        provenance: state.provenance.clone(),
                    })
                }),
            },
            records: Vec::new(),
            accesses: Vec::new(),
            factors: Vec::new(),
            attempted_factor: None,
            consumed_steps: 0,
            location,
        };
        if !input.state.reachable {
            let ctx = smt::Context::new(smt::Config::new());
            let mut solver = Solver::from_checkpoint(&ctx, input.state.checkpoint.clone());
            match solver.check_sat(SourceLoc::unknown()) {
                SmtResult::Unsat => return Ok(Vec::new()),
                SmtResult::Unknown => {
                    return Ok(vec![fail(
                        "Isla solver returned unknown".into(),
                        input.state.checkpoint.clone(),
                        &input.state,
                    )]);
                }
                SmtResult::Sat => {}
            }
        }
        let available = step.unresolved.as_deref().map_or(Ok(()), Err);
        if let Err(detail) = budget.begin(input.remaining_steps, available) {
            return Ok(vec![fail(
                detail.into(),
                input.state.checkpoint.clone(),
                &input.state,
            )]);
        }
        self.abi.select_site(address, &mut input.state.frame)?;
        let mut exits = if let Some(compiled) =
            compiled.filter(|r| self.abi.accepts(r, &input.state.frame))
        {
            let prepared = match &input.state.provenance {
                Some(provenance) => {
                    let selector = match reaching {
                        Some(reaching) => reaching.interface.selectors.get(&address).copied(),
                        None => step.operands.selectors.get(&address).copied(),
                    };
                    match provenance.prepare(
                        address,
                        word,
                        extra,
                        selector,
                        self.shared,
                        &mut input.state.frame,
                    ) {
                        Ok(prepared) => Some((provenance, prepared)),
                        Err(detail) => {
                            return Ok(vec![fail(
                                detail,
                                input.state.checkpoint.clone(),
                                &input.state,
                            )]);
                        }
                    }
                }
                None => None,
            };
            let operands = prepared.as_ref().map(|(_, step)| step);
            let prefix = fresh_domains::sat_prefix(&input.state.checkpoint);
            let mut observation_prefixes = ObservationPrefixes::default();
            let mut native_scopes = scopes::Scopes::default();
            let mut consume = |outcome: Result<Box<Frame<'a>>, String>,
                               solver: &mut Solver<B129>,
                               (exit, checkpoints): (
                &native::NativeExit,
                &native::PrefixCheckpoints,
            )|
             -> Result<Vec<LocalOutput<'a>>, String> {
                let status = fresh_domains::check_extension(Some(&prefix), solver);
                if status == SmtResult::Unsat {
                    return Ok(Vec::new());
                }
                let checkpoint = smt::checkpoint(solver);
                let trace = self.record_observations(
                    (address, location),
                    operands,
                    &input.state,
                    (exit, checkpoints),
                    status == SmtResult::Sat,
                    &mut observation_prefixes,
                )?;
                let fail = |detail, checkpoint: Checkpoint<B129>, state: &MachineState<'a>| {
                    let mut output = fail(detail, checkpoint.clone(), state);
                    output.records = trace.records.clone();
                    output.accesses.extend(trace.access.iter().cloned());
                    if let Transfer::Unresolved { prefix, .. } = &mut output.transfer {
                        let events = inference::suffix(state.checkpoint(), &checkpoint)?;
                        *prefix = Some(Box::new(self.relation_state(state, &events)));
                    }
                    Ok(vec![output])
                };
                if status == SmtResult::Unknown {
                    let detail = outcome.as_ref().err().map_or_else(
                        || "Isla solver returned unknown".into(),
                        |detail| {
                            format!("Isla solver returned unknown at unresolved exit: {detail}")
                        },
                    );
                    return fail(detail, checkpoint, &input.state);
                }
                let frame = match outcome {
                    Ok(frame) => *frame,
                    Err(detail) => {
                        return fail(detail, smt::checkpoint(solver), &input.state);
                    }
                };
                if let Some((value, loc)) = frame.get_exception() {
                    return fail(
                        format!("model exception at {loc}: {}", value.to_string(self.shared)),
                        smt::checkpoint(solver),
                        &input.state,
                    );
                }
                let mut allocations = Vec::new();
                let (terminal, fault) = if let Some(redirected) = exit.profile.redirected {
                    let trace = inference::suffix(input.state.checkpoint(), &checkpoint)?;
                    native_scopes.record(
                        input.state.checkpoint(),
                        &trace,
                        &checkpoint,
                        &mut allocations,
                    )?;
                    self.abi
                        .check_template_exit(&frame, location, redirected, exit.target)?;
                    (false, None)
                } else {
                    // XDP observations come from actual requests. Only the platform
                    // disposition decides whether control can advance.
                    let field = |id| {
                        reg(&frame, name(self.shared, id)?)
                            .cloned()
                            .ok_or_else(|| format!("missing XDP disposition field {id}"))
                    };
                    let status = as_u64(&field("xdp_status")?).ok_or("symbolic XDP disposition")?;
                    let fault = match status {
                        0 | 1 => None,
                        4 | 10 => Some(NativeObservation {
                            kind: if status == 4 {
                                "runtime_packet_bounds"
                            } else {
                                "runtime_uninitialized_stack"
                            },
                            file_offset: location,
                            fields: BTreeMap::from([
                                ("offset".into(), field("xdp_object_offset")?),
                                ("width".into(), field("xdp_fault_width")?),
                            ]),
                        }),
                        _ => {
                            let reason = native::refusal_reason(status)
                                .ok_or_else(|| format!("invalid XDP disposition {status}"))?;
                            return fail(
                                format!("{reason} for instruction {word:#018x} at {address:#x}"),
                                checkpoint,
                                &input.state,
                            );
                        }
                    };
                    (status != 0, fault)
                };
                let branches = match &prepared {
                    Some((provenance, prepared)) if fault.is_none() => {
                        match provenance.advance(
                            prepared,
                            self.shared,
                            (&input.state.frame, &frame),
                            trace.access.as_ref(),
                            trace.lookup_hit,
                            &checkpoint,
                        ) {
                            Ok(branches) => branches
                                .into_iter()
                                .map(|branch| {
                                    (branch.checkpoint, Some(branch.registers), branch.unresolved)
                                })
                                .collect::<Vec<_>>(),
                            Err(detail) => return fail(detail, checkpoint, &input.state),
                        }
                    }
                    _ => vec![(checkpoint, input.state.provenance.clone(), None)],
                };
                let mut results = Vec::with_capacity(branches.len());
                let mut last_frame = Some(frame);
                let count = branches.len();
                for (index, (checkpoint, provenance, unresolved)) in
                    branches.into_iter().enumerate()
                {
                    let frame = if index + 1 == count {
                        last_frame.take().unwrap()
                    } else {
                        unfreeze_frame(&freeze_frame(last_frame.as_ref().unwrap()))
                    };
                    let transfer = if let Some(detail) = unresolved {
                        // The instruction retired. Only the feasibility of this provenance
                        // case is unknown. Preserve the post-instruction register file.
                        Transfer::Unresolved {
                            detail,
                            checkpoint,
                            prefix: Some(Box::new(RelationState {
                                entities: self.inference_interface.snapshot(&frame),
                                provenance,
                            })),
                        }
                    } else if terminal {
                        Transfer::Terminate {
                            checkpoint,
                            frame: Box::new(frame),
                            provenance: provenance.map(Box::new),
                            fault: fault.clone(),
                        }
                    } else {
                        let target = reg(&frame, self.pc).and_then(as_u64);
                        let mut state = MachineState::reachable(frame, checkpoint);
                        state.provenance = provenance;
                        Transfer::Continue {
                            state: Box::new(state),
                            target,
                        }
                    };
                    results.push(LocalOutput {
                        allocations: allocations.clone(),
                        transfer,
                        records: trace.records.clone(),
                        accesses: trace.access.iter().cloned().collect(),
                        factors: Vec::new(),
                        attempted_factor: None,
                        consumed_steps: 1,
                        location,
                    });
                }
                Ok(results)
            };
            let native::NativeReplay {
                outputs,
                case,
                checkpoints,
            } = compiled.apply(
                address,
                self.shared,
                &input.state,
                reaching,
                |factor, outcome, exit, checkpoints, solver| {
                    let (outcome, finished) = match outcome {
                        native::ReplayedExit::Finished(outcome) => (outcome, true),
                        native::ReplayedExit::Incomplete(detail) => (
                            Err(format!(
                                "Sail case {} exit {} stopped during application: {detail}",
                                factor.case, factor.exit
                            )),
                            false,
                        ),
                    };
                    consume(outcome, solver, (exit, checkpoints)).map(|mut output| {
                        for output in &mut output {
                            if finished {
                                output.factors.push(factor);
                            } else {
                                output.attempted_factor = Some(factor);
                            }
                        }
                        output
                    })
                },
            )?;
            let mut exits = outputs
                .into_iter()
                .collect::<Result<Vec<_>, _>>()?
                .into_iter()
                .flatten()
                .collect::<Vec<_>>();
            if !checkpoints.is_empty() {
                let mut seen = exits
                    .iter()
                    .flat_map(|exit| exit.records.iter().map(LocalRecord::identity))
                    .collect::<HashSet<_>>();
                let mut seen_unknown = HashSet::new();
                for native in &case.exits {
                    let trace = self.record_observations(
                        (address, location),
                        operands,
                        &input.state,
                        (native, &checkpoints),
                        false,
                        &mut observation_prefixes,
                    )?;
                    let mut orphaned = false;
                    for record in &trace.records {
                        orphaned |= seen.insert(record.identity());
                    }
                    let unknown = trace
                        .unknown
                        .is_some_and(|marker| seen_unknown.insert(marker));
                    if (orphaned || unknown)
                        && let Some(last) = trace.last
                    {
                        let detail = if unknown {
                            "Isla solver returned unknown for the Sail observation prefix"
                        } else {
                            "reached Sail observation has no resolved exit"
                        };
                        let mut output = fail(detail.into(), last.checkpoint.clone(), &input.state);
                        if let Transfer::Unresolved { prefix, .. } = &mut output.transfer {
                            *prefix = Some(Box::new(last.state.clone()));
                        }
                        output.records = trace.records;
                        output.accesses.extend(trace.access);
                        exits.push(output);
                    }
                }
            }
            exits
        } else {
            self.live(address, &input.state)?
        };
        if exits.is_empty() {
            exits.push(fail(
                "reachable Sail instruction has no feasible successor".into(),
                input.state.checkpoint.clone(),
                &input.state,
            ));
        }
        let mut exits = self.resolve(exits, budget.capacity())?;
        if !budget.admit(exits.len()) {
            for output in &mut exits {
                if let Transfer::Continue { state, .. } = &output.transfer {
                    // The step has already executed on this guard. Keep its
                    // committed state and observations, even inside a segment.
                    output.transfer = Transfer::Unresolved {
                        detail: PATH_LIMIT.into(),
                        checkpoint: state.checkpoint.clone(),
                        prefix: Some(Box::new(RelationState {
                            entities: self.inference_interface.snapshot(&state.frame),
                            provenance: state.provenance.clone(),
                        })),
                    };
                }
            }
        }
        Ok(exits)
    }

    fn relation_state(&self, input: &MachineState<'a>, events: &[&Event<B129>]) -> RelationState {
        let entities = self.inference_interface;
        let mut state = entities.snapshot(&input.frame);
        for &event in events.iter().rev() {
            if let Event::WriteReg(register, path, value) = event
                && path.is_empty()
            {
                entities.apply_prefix_write(&mut state, *register, value);
            }
        }
        RelationState {
            entities: state,
            provenance: input.provenance.clone(),
        }
    }

    fn record_observations(
        &self,
        (pc, location): (u64, u64),
        operands: Option<&super::ebpf::Prepared>,
        input: &MachineState<'a>,
        (exit, checkpoints): (&native::NativeExit, &native::PrefixCheckpoints),
        known_sat: bool,
        shared: &mut ObservationPrefixes,
    ) -> Result<ObservationTrace, String> {
        let mut trace = ObservationTrace::default();
        if exit.markers.is_empty() {
            return Ok(trace);
        }
        let offset_reg = name(self.shared, "xdp_object_offset")?;
        let mut call = None;
        let mut helper_key = None;
        for marker in &exit.markers {
            let Some((checkpoint, value)) = checkpoints.get(&marker.event) else {
                break;
            };
            let events = inference::suffix(input.checkpoint(), checkpoint)?;
            let event = *events
                .first()
                .ok_or("missing native action at checkpoint")?;
            let candidate = marker.observation.map(|index| &exit.candidates[index]);
            let identity = std::ptr::from_ref(event);
            let status = if known_sat
                || shared.keys.contains_key(&identity)
                || shared.observations.contains_key(&identity)
            {
                SmtResult::Sat
            } else {
                let ctx = smt::Context::new(smt::Config::new());
                let mut solver = Solver::from_checkpoint(&ctx, checkpoint.clone());
                solver.check_sat(SourceLoc::unknown())
            };
            if status == SmtResult::Unsat {
                break;
            }
            if status == SmtResult::Sat && marker.key.is_some() {
                let offset = events
                    .iter()
                    .find_map(|&event| match event {
                        Event::WriteReg(register, path, value)
                            if *register == offset_reg && path.is_empty() =>
                        {
                            Some(value)
                        }
                        _ => None,
                    })
                    .ok_or("native request lacks its Sail offset")?;
                trace.access = Some(
                    operands
                        .ok_or("unbound request")?
                        .bind_access(location, offset, value)?,
                );
            }
            if let Some(hit) = marker.hit {
                trace.lookup_hit = Some(hit);
            }
            if let Some(projection) = shared.keys.get(&identity) {
                helper_key = Some(Arc::clone(projection));
                trace.last = Some(Arc::clone(&projection.snapshot));
                trace
                    .records
                    .push(LocalRecord::HelperKey(Arc::clone(projection)));
            }
            if let Some(observation) = shared.observations.get(&identity) {
                if observation.event.kind == "helper_call" {
                    call = Some(Arc::clone(observation));
                }
                trace.last = Some(Arc::clone(&observation.snapshot));
                trace
                    .records
                    .push(LocalRecord::Observation(Arc::clone(observation)));
                continue;
            }
            if shared.keys.contains_key(&identity) {
                continue;
            }

            let snapshot = Arc::new(ObservationState {
                checkpoint: checkpoint.clone(),
                state: self.relation_state(input, &events),
            });
            trace.last = Some(Arc::clone(&snapshot));
            if status != SmtResult::Sat {
                trace.unknown = Some(marker.event);
                break;
            }
            let key = marker
                .key
                .as_ref()
                .and_then(|_| trace.access.as_ref()?.memory_key());
            if marker.helper_key {
                let read = super::helper::HelperRead {
                    key: key.clone().ok_or("helper key marker lacks its interval")?,
                    value: value.clone(),
                };
                let map_id = snapshot
                    .state
                    .entities
                    .get("xdp_map_id")
                    .ok_or("helper key read lacks its Sail map identity")?;
                let projection = Arc::new(LocalHelperKey {
                    call: Arc::clone(call.as_ref().ok_or("key read without a helper request")?),
                    map_id: map_id.as_ref().clone(),
                    read,
                    snapshot: Arc::clone(&snapshot),
                });
                shared.keys.insert(identity, Arc::clone(&projection));
                helper_key = Some(Arc::clone(&projection));
                trace.records.push(LocalRecord::HelperKey(projection));
            }
            let Some(candidate) = candidate else {
                continue;
            };
            let mut fields = BTreeMap::new();
            match candidate.kind {
                "helper_call" => {
                    fields.insert("helper_id".into(), value.clone());
                    let source = (self.image.instructions[&pc].word >> 12) & 0xf;
                    if source == 2 {
                        fields.insert("btf".into(), bv(1, 1));
                    }
                }
                "map_lookup" => {
                    let hit = marker.hit.ok_or("lookup outcome lacks a hit decision")?;
                    let projection = helper_key.as_ref().ok_or("lookup without a key read")?;
                    fields.insert("map_id".into(), projection.map_id.clone());
                    fields.insert("key".into(), projection.read.value.clone());
                    fields.insert("hit".into(), bv(u64::from(hit), 8));
                }
                "finish" => {
                    fields.insert("action".into(), value.clone());
                }
                _ => {
                    let interval = key.as_ref().ok_or("memory action lacks its interval")?;
                    fields.insert("offset".into(), interval.start.clone());
                    fields.insert("width".into(), bv(interval.width.into(), 8));
                    fields.insert("value".into(), value.clone());
                    if let LogicalObject::MapValue { id, business_key } = &interval.object {
                        fields.insert("map_id".into(), bv(*id, 64));
                        fields.insert("key".into(), business_key.clone());
                    }
                }
            }
            let event = NativeObservation {
                kind: candidate.kind,
                file_offset: location,
                fields,
            };
            let observation = Arc::new(LocalObservation {
                pc,
                ordinal: candidate.ordinal,
                event,
                key,
                helper_key: helper_key.clone(),
                snapshot,
            });
            if observation.event.kind == "helper_call" {
                call = Some(Arc::clone(&observation));
            }
            shared
                .observations
                .insert(identity, Arc::clone(&observation));
            trace.records.push(LocalRecord::Observation(observation));
        }
        Ok(trace)
    }
}
