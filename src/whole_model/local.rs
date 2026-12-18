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
pub(super) mod blocks;
mod decode;
#[path = "inference.rs"]
pub mod inference;
use super::rv32;
#[path = "local_native.rs"]
mod native;
mod operands;
pub(super) use native::Formals;
pub(super) mod scopes;
pub(super) mod step;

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
    // Only present for a previously certified unique native prefix.
    sole: Option<native::FactorChoice>,
    cursor: Option<&'a native::Cursor>,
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
    cursor: Option<native::Cursor>,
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
    declarations: Arc<inference::Declarations>,
    bodies: &'a blocks::Bodies,
    abi: abi::Abi<'a, 'b>,
    shared: &'b State<'a>,
    image: &'b Image,
    binding: &'b crate::whole_model::Binding,
    limits: &'b crate::whole_model::Limits,
    isa: u64,
    pc: Name,
    inference_interface: &'b inference::Entities,
    task: TaskState<B129>,
}

impl<'a> Evaluator<'a, '_> {
    fn node_steps<'r>(
        &mut self,
        replay: &mut native::Replay<'_>,
        budget: &mut Budget,
        steps: impl Iterator<Item = &'r inference::LocalStep>,
        input: LocalInput<'a>,
        entry: (&inference::InputRelation, &inference::OperandInterface),
        prefix: &[native::FactorChoice],
    ) -> Result<(Vec<LocalOutput<'a>>, bool), String> {
        let mut unique = true;
        let mut completed = Vec::new();
        let mut frontier = vec![(
            input,
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
            BTreeSet::new(),
            None,
            0,
        )];
        let mut steps = steps.peekable();
        while let Some(step) = steps.next() {
            let relation = step.relation.as_deref();
            let next_address = steps.peek().map(|step| step.instruction.pc);
            let mut next = Vec::new();
            for (input, records, accesses, factors, allocations, written, cursor, steps) in frontier
            {
                let remaining = input.remaining_steps;
                let reaching = (steps == factors.len()).then(|| ReachingInputs {
                    sole: prefix.get(steps).copied(),
                    entry: entry.0,
                    interface: entry.1,
                    written: &written,
                    cursor: cursor.as_ref(),
                });
                let arms = self.instruction_step(replay, budget, step, input, reaching)?;
                // Record uniqueness before looking at any successor. An
                // arm dying later cannot justify excluding it here.
                unique &= arms.len() == 1;
                for mut output in arms {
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
                                output.cursor,
                                output.consumed_steps,
                            ));
                        }
                        _ => {
                            output.cursor = None;
                            completed.push(output)
                        }
                    }
                }
            }
            frontier = next;
        }
        Ok((completed, unique))
    }

    fn instruction_step(
        &mut self,
        replay: &mut native::Replay<'_>,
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
            cursor: None,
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
        let parent = reaching.and_then(|r| r.cursor.map(|c| c.choice));
        let fallback;
        let mut used_fallback = false;
        let mut active_reaching = reaching;
        let compiled = match compiled {
            Some(r) => {
                let has_parent = r
                    .cases
                    .values()
                    .flat_map(|c| &c.exits)
                    .any(|e| e.origin.parent == parent);
                let aligned_ok = parent.is_some()
                    || (alignment_holds(&r.aligned_regs, &input.state.frame, &input.state.checkpoint)
                        && dirty_mask_holds(
                            r.clean_dirty_mask,
                            self.shared,
                            &input.state.frame,
                            &input.state.checkpoint,
                        ));
                if has_parent
                    && aligned_ok
                    && self.abi.accepts(r, &input.state.frame, parent)
                {
                    Some(r)
                } else if (!aligned_ok || !has_parent) && matches!(self.abi, abi::Abi::Registers(_))
                {
                    // Lazy unspecialized single-step fallback when an arrival does not
                    // satisfy the block's entry guards (or follows an earlier fallback).
                    used_fallback = true;
                    fallback = if let Some(cached) = self
                        .bodies
                        .fallback
                        .get(&address)
                        .and_then(|cell| cell.get())
                    {
                        Arc::clone(cached)
                    } else {
                        let built = native::NativeRelation::compile(
                            self,
                            step.instruction,
                            false,
                            None,
                            &mut |_| {},
                        )?;
                        if let Some(cell) = self.bodies.fallback.get(&address) {
                            Arc::clone(cell.get_or_init(|| built))
                        } else {
                            built
                        }
                    };
                    if let Some(ref mut r_in) = active_reaching {
                        r_in.cursor = None;
                    }
                    self.abi
                        .accepts(&fallback, &input.state.frame, None)
                        .then_some(fallback.as_ref())
                } else {
                    None
                }
            }
            None => None,
        };
        let reaching = active_reaching;
        let mut exits = if let Some(compiled) = compiled {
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

            let mut consume = |cut: &mut Option<Checkpoint<B129>>,
                               outcome: Result<Box<Frame<'a>>, String>,
                               mut captured: super::xdp::Capture,
                               solver: &mut Solver<B129>,
                               (exit, _checkpoints): (
                &native::NativeExit,
                &native::PrefixCheckpoints,
            )|
             -> Result<Vec<LocalOutput<'a>>, String> {
                let status = fresh_domains::check_extension(Some(&prefix), solver);
                if status == SmtResult::Unsat {
                    return Ok(Vec::new());
                }
                let checkpoint = smt::checkpoint(solver);
                *cut = Some(checkpoint.clone());
                let trace_events = inference::suffix(input.state.checkpoint(), &checkpoint)?;

                let mut trace = ObservationTrace::default();
                trace.records = std::mem::take(&mut captured.records);
                trace.lookup_hit = captured.hit;
                if operands.is_some() {
                    trace.access = captured.accesses.pop();
                }
                let fail = |detail, checkpoint: Checkpoint<B129>, state: &MachineState<'a>| {
                    let mut output = fail(detail, checkpoint.clone(), state);
                    output.records = trace.records.clone();
                    output.accesses.extend(trace.access.iter().cloned());
                    output.accesses.extend(captured.accesses.iter().cloned());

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
                let disposition = match step::disposition(self.shared, &frame, step.instruction) {
                    Ok(d) => d,
                    Err(detail) => return fail(detail, checkpoint, &input.state),
                };
                if self.image.outer_exits.contains_key(&location) {
                    let actual = reg(&frame, self.pc).ok_or("missing return target")?;
                    if !super::outer_exit::agrees_with_return(actual, solver, location)? {
                        return fail(
                            format!("unconfirmed return contract at offset {location}"),
                            checkpoint,
                            &input.state,
                        );
                    }
                    if !matches!(disposition, std::ops::ControlFlow::Break(None)) {
                        return Err(format!(
                            "outer exit contract conflict at offset {location}: no return"
                        ));
                    }
                }
                if !matches!(disposition, std::ops::ControlFlow::Break(Some(_)))
                    && (Some(step::status(self.shared, &frame)?) != exit.disposition
                        || exit
                            .target
                            .is_some_and(|pc| Some(pc) != reg(&frame, self.pc).and_then(as_u64))
                        || (exit.taken.is_some()
                            && exit.taken != Some(step::direction(self.shared, &frame)?)))
                {
                    return Err(format!(
                        "local step disposition changed after binding at {address:#x}"
                    ));
                }

                let mut allocations = Vec::new();
                native_scopes.record(
                    input.state.checkpoint(),
                    &trace_events,
                    &checkpoint,
                    &mut allocations,
                )?;
                let branches = match &prepared {
                    Some((provenance, prepared))
                        if !matches!(disposition, std::ops::ControlFlow::Break(Some(_))) =>
                    {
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
                    let transfer = self.retire(
                        disposition.clone(),
                        frame,
                        checkpoint,
                        provenance,
                        unresolved,
                    );
                    results.push(LocalOutput {
                        cursor: None,
                        allocations: allocations.clone(),
                        transfer,
                        records: trace.records.clone(),
                        accesses: trace
                            .access
                            .iter()
                            .chain(&captured.accesses)
                            .cloned()
                            .collect(),
                        factors: Vec::new(),
                        attempted_factor: None,
                        consumed_steps: 1,
                        location,
                    });
                }
                Ok(results)
            };
            let native::NativeReplay {
                sole,
                outputs,
                case,
                checkpoints,
            } = compiled.apply(
                address,
                replay,
                self.shared,
                &input.state,
                reaching,
                match &self.abi {
                    abi::Abi::Registers(m) => Some((
                        native::Environment::Physical(&m.engine),
                        self.inference_interface,
                    )),
                    abi::Abi::Typed(_) => operands.map(|p| {
                        (
                            native::Environment::Typed(p, self.shared, location),
                            self.inference_interface,
                        )
                    }),
                },
                |factor, outcome, exit, checkpoints, solver, cut, captured| {
                    let (outcome, bindings) = match outcome {
                        native::ReplayedExit::Finished(outcome, bindings) => {
                            (outcome, Some(bindings))
                        }
                        native::ReplayedExit::Incomplete(detail) => (
                            Err(format!(
                                "Sail case {} exit {} stopped during application: {detail}",
                                factor.case, factor.exit
                            )),
                            None,
                        ),
                    };
                    let mut output = consume(cut, outcome, captured, solver, (exit, checkpoints))?;
                    {
                        for output in &mut output {
                            if let Some(bindings) = &bindings {
                                if !used_fallback {
                                    output.factors.push(factor);
                                    output.cursor = Some(native::Cursor {
                                        choice: factor,
                                        bindings: bindings.clone(),
                                    });
                                }
                            } else if !used_fallback {
                                output.attempted_factor = Some(factor);
                            }
                        }
                        Ok::<_, String>(output)
                    }
                },
            )?;
            let mut exits = outputs
                .into_iter()
                .collect::<Result<Vec<_>, _>>()?
                .into_iter()
                .flatten()
                .collect::<Vec<_>>();
            if !checkpoints.is_empty() && operands.is_none() {
                let mut seen = exits
                    .iter()
                    .flat_map(|exit| exit.records.iter().map(LocalRecord::identity))
                    .collect::<HashSet<_>>();
                let mut seen_unknown = HashSet::new();
                for (index, native) in case.exits.iter().enumerate() {
                    if sole.is_some_and(|f| f.exit != index) {
                        continue;
                    }
                    if native.origin.parent != reaching.and_then(|r| r.cursor.map(|c| c.choice)) {
                        continue;
                    }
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
            return Ok(vec![fail(
                format!("no applicable local relation at {address:#x}"),
                input.state.checkpoint.clone(),
                &input.state,
            )]);
        };
        if exits.is_empty() {
            exits.push(fail(
                "reachable Sail instruction has no feasible successor".into(),
                input.state.checkpoint.clone(),
                &input.state,
            ));
        }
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

fn dirty_mask_holds(
    mask: u32,
    shared: &State<'_>,
    frame: &Frame<'_>,
    checkpoint: &Checkpoint<B129>,
) -> bool {
    if mask == 0 {
        return true;
    }
    let Ok(dirty_id) = name(shared, "rv32_dirty_gprs") else {
        return false;
    };
    match reg(frame, dirty_id) {
        Some(Value::Symbolic(sym)) => {
            let ctx = smt::Context::new(smt::Config::new());
            let mut solver = Solver::from_checkpoint(&ctx, checkpoint.clone());
            if solver.length(*sym) != Some(32) {
                return false;
            }
            let bad = smt::smtlib::Exp::Not(Box::new(smt::smtlib::Exp::Eq(
                Box::new(smt::smtlib::Exp::Bvand(
                    Box::new(smt::smtlib::Exp::Var(*sym)),
                    Box::new(smt::smtlib::bits64(u64::from(mask), 32)),
                )),
                Box::new(smt::smtlib::bits64(0, 32)),
            )));
            solver.check_sat_with(&bad, SourceLoc::unknown()) == SmtResult::Unsat
        }
        Some(v) => as_u64(v).is_some_and(|bits| (bits & u64::from(mask)) == 0),
        None => false,
    }
}

fn alignment_holds(
    aligned_regs: &BTreeSet<Name>,
    frame: &Frame<'_>,
    checkpoint: &Checkpoint<B129>,
) -> bool {
    use isla_lib::bitvector::BV;
    if aligned_regs.is_empty() {
        return true;
    }
    let mut ctx = None;
    for &reg_id in aligned_regs {
        match reg(frame, reg_id) {
            Some(Value::Bits(b)) if b.len() >= 2 && (b.lower_u64() & 3) == 0 => {}
            Some(Value::Symbolic(sym)) => {
                let c = ctx.get_or_insert_with(|| smt::Context::new(smt::Config::new()));
                let mut solver = Solver::from_checkpoint(c, checkpoint.clone());
                if solver.length(*sym).is_none_or(|n| n < 2) {
                    return false;
                }
                let bad = smt::smtlib::Exp::Not(Box::new(smt::smtlib::Exp::Eq(
                    Box::new(smt::smtlib::Exp::Extract(
                        1,
                        0,
                        Box::new(smt::smtlib::Exp::Var(*sym)),
                    )),
                    Box::new(smt::smtlib::bits64(0, 2)),
                )));
                if solver.check_sat_with(&bad, SourceLoc::unknown()) != SmtResult::Unsat {
                    return false;
                }
            }
            _ => return false,
        }
    }
    true
}
