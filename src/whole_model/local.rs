//! Evaluate a local relation against an incoming symbolic machine state.
use std::collections::{BTreeMap, VecDeque};
use std::sync::Arc;

use isla_lib::{
    bitvector::b129::B129,
    executor::TaskState,
    ir::Name,
    smt::{self, Checkpoint, Event, SmtResult, Solver},
    source_loc::SourceLoc,
};

use super::{
    Frame, Limits, NativeObservation, State, Value, as_u64, bv,
    ebpf::{BoundAccess, Direction, LogicalObject, MemoryKey, ObjectId, Registers},
    image::{Image, Region},
    name, observation, reg,
};
use crate::{
    equivalence::{
        CapturedExecution, CompletedPath, HelperCallSite, Obligation, Observation, PacketExit, Path,
    },
    model::collect_model,
    relation::{self, Inputs},
};

#[path = "fresh_domains.rs"]
mod fresh_domains;
#[path = "inference.rs"]
pub mod inference;
#[path = "local_native.rs"]
mod native;
#[path = "ranked.rs"]
pub(super) mod ranked;
#[path = "termination.rs"]
pub(super) mod termination;

/// The frame carries typed registers, object contents and call state. The
/// checkpoint is the immutable SMT prefix in which its symbols are defined.
/// A successor may allocate fresh symbols in that prefix. Sibling suffixes
/// are scoped by their separate checkpoints and renamed on export.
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

enum Transfer<'a> {
    Continue {
        state: Box<MachineState<'a>>,
        target: Option<u64>,
    },
    Terminate {
        checkpoint: Checkpoint<B129>,
        frame: Box<Frame<'a>>,
        packet_exit: Option<PacketExit>,
        provenance: Option<Registers>,
        fault: Option<NativeObservation>,
    },
    Unresolved {
        detail: String,
        checkpoint: Checkpoint<B129>,
        prefix: Option<Box<RelationState>>,
        helper_attempt: Option<Box<super::helper::HelperSnapshot>>,
    },
}

struct LocalOutput<'a> {
    transfer: Transfer<'a>,
    observations: Vec<Observation>,
    native_observations: Vec<Arc<LocalObservation>>,
    helper_keys: Vec<Arc<LocalHelperKey>>,
    helper_calls: Vec<HelperCallSite>,
    accesses: Vec<BoundAccess>,
    factors: Vec<native::FactorChoice>,
    consumed_steps: usize,
    location: u64,
}

struct LocalObservation {
    pc: u64,
    ordinal: usize,
    event: NativeObservation,
    key: Option<MemoryKey>,
    helper: Option<super::helper::HelperSnapshot>,
    helper_read: Option<super::helper::HelperRead>,
    snapshot: Arc<ObservationState>,
}

struct LocalHelperKey {
    call: Arc<LocalObservation>,
    map_id: Value,
    read: super::helper::HelperRead,
    snapshot: Arc<ObservationState>,
}

#[derive(Default)]
struct HelperPrefixes {
    observations: BTreeMap<*const Event<B129>, Arc<LocalObservation>>,
    keys: BTreeMap<*const Event<B129>, Arc<LocalHelperKey>>,
}

#[derive(Default)]
struct HelperTrace {
    observations: Vec<Arc<LocalObservation>>,
    keys: Vec<Arc<LocalHelperKey>>,
}

struct ObservationState {
    checkpoint: Checkpoint<B129>,
    /// The native trace and the number of events after the observation retain
    /// the identity of shared definitions when the prefix is replayed.
    cut: Option<(Checkpoint<B129>, usize)>,
    state: RelationState,
}

struct RelationState {
    entities: BTreeMap<&'static str, Arc<Value>>,
    provenance: Option<Registers>,
}

pub(super) struct PacketRegisters {
    length: Name,
    bytes: Name,
    context: Name,
    initial_bytes: Vec<Value>,
    map: Option<([Name; 3], usize)>,
}

impl PacketRegisters {
    pub(super) fn new(
        shared: &State<'_>,
        limits: &Limits,
        inputs: &Inputs,
        pins: Option<&BTreeMap<String, u64>>,
    ) -> Result<Self, String> {
        let initial_bytes = (0..limits.packet_capacity)
            .map(|offset| {
                let key = format!("packet_{offset}");
                if let Some(value) = pins.and_then(|pins| pins.get(&key)) {
                    return Ok(bv(*value, 8));
                }
                inputs
                    .get(&key)
                    .copied()
                    .map(Value::Symbolic)
                    .ok_or_else(|| format!("missing original {key}"))
            })
            .collect::<Result<_, _>>()?;
        Ok(Self {
            length: name(shared, "xdp_len")?,
            bytes: name(shared, "xdp_packet")?,
            context: name(shared, "xdp_ctx_extra")?,
            initial_bytes,
            map: if let Some(contract) = &limits.map {
                Some((
                    [
                        name(shared, "xdp_map_present")?,
                        name(shared, "xdp_map_keys")?,
                        name(shared, "xdp_map_values")?,
                    ],
                    contract.entries,
                ))
            } else {
                None
            },
        })
    }

    fn capture(&self, frame: &Frame<'_>) -> Result<PacketExit, String> {
        let length = reg(frame, self.length).ok_or("missing final packet length")?;
        let Some(Value::Vector(bytes)) = reg(frame, self.bytes) else {
            return Err("missing final Sail packet vector".into());
        };
        let changed_bytes = bytes
            .get(..self.initial_bytes.len())
            .ok_or("final packet shorter than its configured capacity")?
            .iter()
            .zip(&self.initial_bytes)
            .enumerate()
            .filter(|(_, (actual, initial))| actual != initial)
            .map(|(offset, (actual, _))| Ok((offset, relation::value_expr(actual)?)))
            .collect::<Result<BTreeMap<_, _>, String>>()?;
        let Some(Value::Vector(context)) = reg(frame, self.context) else {
            return Err("missing final Sail context vector".into());
        };
        let context = (8..16)
            .map(|offset| {
                let value = context
                    .get(offset)
                    .ok_or("final context lacks a writable byte")?;
                Ok((offset, relation::value_expr(value)?))
            })
            .collect::<Result<BTreeMap<_, _>, String>>()?;
        let mut map = BTreeMap::new();
        if let Some((registers, count)) = self.map {
            let [present, keys, values] = registers.map(|id| match reg(frame, id) {
                Some(Value::Vector(entries)) => entries.get(..count),
                _ => None,
            });
            let (Some(present), Some(keys), Some(values)) = (present, keys, values) else {
                return Err("incomplete final Sail map".into());
            };
            for (i, ((p, k), v)) in present.iter().zip(keys).zip(values).enumerate() {
                let present = relation::value_expr(p)?;
                let key = relation::value_expr(k)?;
                let value = relation::value_expr(v)?;
                // Empty backing slots have no logical key or readable value.
                map.insert(
                    format!("map_key_{i}"),
                    format!("(ite (= {present} #b1) {key} (_ bv0 32))"),
                );
                map.insert(
                    format!("map_value_{i}"),
                    format!("(ite (= {present} #b1) {value} (_ bv0 64))"),
                );
                map.insert(format!("map_present_{i}"), present);
            }
        }
        Ok(PacketExit {
            length: relation::value_expr(length)?,
            capacity: self.initial_bytes.len(),
            changed_bytes,
            context,
            map,
        })
    }
}

struct Evaluator<'a, 'b> {
    shared: &'b State<'a>,
    image: &'b Image,
    isa: u64,
    pc: Name,
    events: [Name; 2],
    packet: Option<PacketRegisters>,
    inference_interface: Option<&'b inference::Entities>,
    task: TaskState<B129>,
    remaining_expansions: usize,
}

impl<'a> Evaluator<'a, '_> {
    fn boundary(
        &mut self,
        address: u64,
        input: LocalInput<'a>,
    ) -> Result<Vec<LocalOutput<'a>>, String> {
        self.instruction(address, input)
    }

    fn node(
        &mut self,
        addresses: &[u64],
        input: LocalInput<'a>,
    ) -> Result<Vec<LocalOutput<'a>>, String> {
        let image = self.image;
        self.node_steps(
            addresses.iter().map(|&address| {
                let instruction = &image.instructions[&address];
                ((address, instruction.word, instruction.extra), None)
            }),
            input,
        )
    }

    fn node_steps<'r>(
        &mut self,
        steps: impl Iterator<Item = ((u64, u64, u64), Option<&'r native::NativeRelation>)>,
        input: LocalInput<'a>,
    ) -> Result<Vec<LocalOutput<'a>>, String> {
        let mut completed = Vec::new();
        let mut frontier = vec![(
            input,
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
            0,
        )];
        let mut steps = steps.peekable();
        while let Some((step, relation)) = steps.next() {
            let next_address = steps.peek().map(|&((pc, _, _), _)| pc);
            let mut next = Vec::new();
            for (input, prefix, native, keys, calls, accesses, factors, steps) in frontier {
                let remaining = input.remaining_steps;
                for mut output in self.instruction_step(step, relation, input, |_, _| Ok(()))? {
                    output.observations.splice(..0, prefix.iter().cloned());
                    output
                        .native_observations
                        .splice(..0, native.iter().cloned());
                    output.helper_keys.splice(..0, keys.iter().cloned());
                    output.helper_calls.splice(..0, calls.iter().cloned());
                    output.accesses.splice(..0, accesses.iter().cloned());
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
                                output.observations,
                                output.native_observations,
                                output.helper_keys,
                                output.helper_calls,
                                output.accesses,
                                output.factors,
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

    fn instruction(
        &mut self,
        address: u64,
        input: LocalInput<'a>,
    ) -> Result<Vec<LocalOutput<'a>>, String> {
        self.instruction_observed(address, input, |_, _| Ok(()))
    }

    fn instruction_observed(
        &mut self,
        address: u64,
        input: LocalInput<'a>,
        observe: impl FnMut(&MachineState<'a>, &Solver<B129>) -> Result<(), String>,
    ) -> Result<Vec<LocalOutput<'a>>, String> {
        let instruction = &self.image.instructions[&address];
        self.instruction_step(
            (address, instruction.word, instruction.extra),
            None,
            input,
            observe,
        )
    }

    fn instruction_step(
        &mut self,
        (address, word, extra): (u64, u64, u64),
        compiled: Option<&native::NativeRelation>,
        mut input: LocalInput<'a>,
        mut observe: impl FnMut(&MachineState<'a>, &Solver<B129>) -> Result<(), String>,
    ) -> Result<Vec<LocalOutput<'a>>, String> {
        let instruction = &self.image.instructions[&address];
        if reg(&input.state.frame, self.pc).and_then(as_u64) != Some(address) {
            return Err(format!(
                "local input PC does not identify instruction {address:#x}"
            ));
        }
        let location = instruction.file_offset;
        let fail = |detail, checkpoint, state: &MachineState<'a>| LocalOutput {
            transfer: Transfer::Unresolved {
                detail,
                checkpoint,
                helper_attempt: None,
                prefix: self.inference_interface.map(|entities| {
                    Box::new(RelationState {
                        entities: entities.snapshot(&state.frame),
                        provenance: state.provenance.clone(),
                    })
                }),
            },
            observations: Vec::new(),
            native_observations: Vec::new(),
            helper_keys: Vec::new(),
            helper_calls: Vec::new(),
            accesses: Vec::new(),
            factors: Vec::new(),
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
        let issue = if self.remaining_expansions == 0 {
            Some("path exploration budget exhausted")
        } else if input.remaining_steps == 0 {
            Some("execution step budget exhausted at a reachable continuation")
        } else {
            instruction.unresolved.as_deref()
        };
        if let Some(detail) = issue {
            return Ok(vec![fail(
                detail.into(),
                input.state.checkpoint.clone(),
                &input.state,
            )]);
        }
        self.remaining_expansions -= 1;
        if !self.image.zero_helper_calls.is_empty() {
            let call = self.image.zero_helper_calls.contains(&address);
            let upper = address
                .checked_add(4)
                .is_some_and(|lower| self.image.zero_helper_calls.contains(&lower));
            for (register, value) in [
                ("rv32_zero_helper_site", call),
                ("rv32_zero_helper_upper", upper),
            ] {
                input.state.frame.regs_mut().assign(
                    name(self.shared, register)?,
                    Value::Bool(value),
                    self.shared,
                );
            }
        }
        let prepared = match &input.state.provenance {
            Some(provenance) => {
                match provenance.prepare(address, word, extra, self.shared, &mut input.state.frame)
                {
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
        let prefix = fresh_domains::sat_prefix(&input.state.checkpoint);
        let helper = self.inference_interface.is_some() && word as u8 == 0x85;
        let mut helper_prefixes = HelperPrefixes::default();
        let mut direct_prefixes = BTreeMap::new();
        let arguments = [bv(self.isa, 8), bv(word, 64), bv(extra, 64)];
        let mut consume = |outcome: Result<(Value, Frame<'a>), String>,
                           solver: &mut Solver<B129>,
                           formal: Option<&native::NativeExit>|
         -> Result<Option<LocalOutput<'a>>, String> {
            let status = if fresh_domains::extends_sat(&prefix, solver.trace()) {
                SmtResult::Sat
            } else {
                solver.check_sat(SourceLoc::unknown())
            };
            if status == SmtResult::Unsat {
                return Ok(None);
            }
            let checkpoint = smt::checkpoint(solver);
            let helper_trace = if helper {
                self.helper_observations(
                    address,
                    location,
                    &input.state,
                    &checkpoint,
                    status,
                    &mut helper_prefixes,
                )?
            } else {
                HelperTrace::default()
            };
            let fail = |detail, checkpoint, state: &MachineState<'a>| {
                let mut output = fail(detail, checkpoint, state);
                output.native_observations = helper_trace.observations.clone();
                output.helper_keys = helper_trace.keys.clone();
                output
            };
            if status == SmtResult::Unknown {
                return Ok(Some(fail(
                    "Isla solver returned unknown".into(),
                    checkpoint,
                    &input.state,
                )));
            }
            observe(&input.state, solver)?;
            let (ret, frame) = match outcome {
                Ok(pair) => pair,
                Err(detail) => {
                    return Ok(Some(fail(detail, smt::checkpoint(solver), &input.state)));
                }
            };
            if !matches!(ret, Value::Unit) {
                return Err("xdp_step did not return unit".into());
            }
            if let Some((value, loc)) = frame.get_exception() {
                return Ok(Some(fail(
                    format!("model exception at {loc}: {}", value.to_string(self.shared)),
                    smt::checkpoint(solver),
                    &input.state,
                )));
            }
            let events = self
                .events
                .into_iter()
                .map(|event| observation(self.shared, reg(&frame, event), location))
                .filter_map(Result::transpose)
                .collect::<Result<Vec<_>, _>>();
            let mut native = match events {
                Ok(events) => events,
                Err(detail) => {
                    return Ok(Some(fail(detail, smt::checkpoint(solver), &input.state)));
                }
            };
            let valid = match native.as_mut_slice() {
                [] => true,
                [(event, false)] if event.kind == "helper_call" => event
                    .fields
                    .get("helper_id")
                    .and_then(as_u64)
                    .is_some_and(|id| id != 1),
                [(event, _)] => !matches!(event.kind, "helper_call" | "map_lookup"),
                [(call, false), (result, false)] => {
                    // Preserve the public logical-argument projection. Sail's
                    // map helper resolves object identity and dereferences the
                    // key. The generic invocation carries the helper ID only.
                    if call.kind == "helper_call"
                        && result.kind == "map_lookup"
                        && call.fields.get("helper_id").and_then(as_u64) == Some(1)
                    {
                        for field in ["map_id", "key"] {
                            call.fields
                                .insert(field.into(), result.fields[field].clone());
                        }
                        true
                    } else {
                        false
                    }
                }
                _ => false,
            };
            if !valid {
                return Ok(Some(fail(
                    "invalid Sail observation sequence".into(),
                    smt::checkpoint(solver),
                    &input.state,
                )));
            }
            let mut helper_calls = Vec::new();
            if let Some((event, _)) = native.first_mut()
                && event.kind == "helper_call"
            {
                let snapshot = (|| {
                    let site = super::helper::snapshot(self.shared, &frame, location)?;
                    if as_u64(&event.fields["helper_id"]) != Some(site.id) {
                        return Err("Sail helper snapshot disagrees with observation".into());
                    }
                    for (index, value) in super::helper::logical_arguments(self.shared, &frame)?
                        .iter()
                        .enumerate()
                    {
                        event
                            .fields
                            .insert(format!("arg{}", index + 1), value.clone());
                    }
                    Ok(site)
                })();
                match snapshot {
                    Ok(site) => helper_calls.push(site),
                    Err(detail) => {
                        return Ok(Some(fail(detail, smt::checkpoint(solver), &input.state)));
                    }
                }
            }
            let fault = native
                .iter()
                .find(|(event, _)| event.is_fault())
                .map(|(event, _)| event.clone());
            let (provenance, access) = match &prepared {
                Some((provenance, _)) if fault.is_some() => (Some((*provenance).clone()), None),
                Some((provenance, prepared)) => match provenance.advance(
                    prepared,
                    self.shared,
                    &input.state.frame,
                    &frame,
                    location,
                    solver,
                ) {
                    Ok((next, access)) => (Some(next), access),
                    Err(detail) => return Ok(Some(fail(detail, checkpoint, &input.state))),
                },
                None => (None, None),
            };
            let observations = native
                .iter()
                .map(|(event, _)| event.render())
                .collect::<Result<_, _>>()?;
            let terminal = native.iter().any(|(_, terminal)| *terminal);
            let mut native_observations = helper_trace.observations.clone();
            if self.inference_interface.is_some() {
                native.retain(|(event, _)| !event.is_fault());
                if helper {
                    native.retain(|(event, _)| !matches!(event.kind, "helper_call" | "map_lookup"));
                }
                if let Some(event) = access.as_ref().and_then(inference_read) {
                    native.push((event, false));
                }
                for (event, _) in native {
                    let candidate = formal
                        .and_then(|exit| {
                            exit.candidates
                                .iter()
                                .find(|candidate| candidate.kind == event.kind)
                        })
                        .ok_or("observation lacks a fixed Sail candidate")?;
                    let key = access.as_ref().and_then(BoundAccess::memory_key);
                    native_observations.push(self.direct_observation(
                        address,
                        native_observations.len(),
                        event,
                        key,
                        candidate.marker,
                        &input.state,
                        &checkpoint,
                        &mut direct_prefixes,
                    )?);
                }
            }
            let transfer = if terminal {
                let packet_exit = match &self.packet {
                    Some(packet) => match packet.capture(&frame) {
                        Ok(exit) => Some(exit),
                        Err(error) => return Ok(Some(fail(error, checkpoint, &input.state))),
                    },
                    _ => None,
                };
                Transfer::Terminate {
                    checkpoint,
                    frame: Box::new(frame),
                    packet_exit,
                    provenance,
                    fault,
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
            Ok(Some(LocalOutput {
                transfer,
                observations,
                native_observations,
                helper_keys: helper_trace.keys,
                helper_calls,
                accesses: access.into_iter().collect(),
                factors: Vec::new(),
                consumed_steps: 1,
                location,
            }))
        };
        let outcomes = match compiled {
            Some(compiled) => compiled.apply(
                address,
                self.shared,
                &input.state,
                |factor, outcome, solver| {
                    let exit = &compiled.cases[&factor.case].exits[factor.exit];
                    consume(outcome, solver, Some(exit)).map(|mut output| {
                        if let Some(output) = &mut output {
                            output.factors.push(factor);
                        }
                        output
                    })
                },
            ),
            None => collect_model(
                self.shared,
                &input.state.frame,
                &self.task,
                input.state.checkpoint.clone(),
                self.inference_interface
                    .map_or("xdp_step", |io| io.interface.step),
                &arguments,
                |outcome, solver| consume(outcome, solver, None),
            ),
        }?;
        let mut exits = outcomes
            .into_iter()
            .filter_map(Result::transpose)
            .collect::<Result<Vec<_>, _>>()?;
        if exits.is_empty() {
            exits.push(fail(
                "reachable Sail instruction has no feasible successor".into(),
                input.state.checkpoint.clone(),
                &input.state,
            ));
        }
        Ok(exits)
    }

    fn direct_observation(
        &self,
        pc: u64,
        ordinal: usize,
        event: NativeObservation,
        key: Option<MemoryKey>,
        marker: Name,
        input: &MachineState<'a>,
        full: &Checkpoint<B129>,
        shared_prefixes: &mut BTreeMap<*const Event<B129>, Arc<LocalObservation>>,
    ) -> Result<Arc<LocalObservation>, String> {
        let entities = self.inference_interface.expect("inference observation");
        let events = inference::suffix(input.checkpoint(), full)?;
        let trailing = events.iter().position(|event| {
            matches!(event, Event::WriteReg(register, path, _) if *register == marker && path.is_empty())
        }).ok_or("missing native observation marker")?;
        let identity = std::ptr::from_ref(events[trailing]);
        if let Some(observation) = shared_prefixes.get(&identity) {
            return Ok(Arc::clone(observation));
        }
        let ctx = smt::Context::new(smt::Config::new());
        let mut solver = Solver::from_checkpoint(&ctx, input.checkpoint.clone());
        let mut state = entities.snapshot(&input.frame);
        for &event in events[trailing..].iter().rev() {
            match event {
                Event::Smt(..) => solver.add_event(event.clone()),
                Event::WriteReg(register, path, value) if path.is_empty() => {
                    entities.apply_write(&mut state, *register, value);
                }
                _ => {}
            }
        }
        let observation = Arc::new(LocalObservation {
            pc,
            ordinal,
            event,
            key,
            helper: None,
            helper_read: None,
            snapshot: Arc::new(ObservationState {
                checkpoint: smt::checkpoint(&mut solver),
                cut: Some((full.clone(), trailing)),
                state: RelationState {
                    entities: state,
                    provenance: input.provenance.clone(),
                },
            }),
        });
        shared_prefixes.insert(identity, Arc::clone(&observation));
        Ok(observation)
    }

    fn helper_observations(
        &self,
        pc: u64,
        location: u64,
        input: &MachineState<'a>,
        full: &Checkpoint<B129>,
        status: SmtResult,
        shared: &mut HelperPrefixes,
    ) -> Result<HelperTrace, String> {
        let entities = self.inference_interface.expect("inference helper");
        let site_reg = name(self.shared, "xdp_helper_site")?;
        let key_reg = name(self.shared, "xdp_helper_key")?;
        let offset_reg = name(self.shared, "xdp_object_offset")?;
        let object = reg(&input.frame, name(self.shared, "xdp_ebpf_object")?).and_then(as_u64);
        let events = inference::suffix(input.checkpoint(), full)?;
        let ctx = smt::Context::new(smt::Config::new());
        let mut solver = Solver::from_checkpoint(&ctx, input.checkpoint.clone());
        let mut state = entities.snapshot(&input.frame);
        let mut offset = None;
        let mut helper_read = None;
        let mut call = None;
        let mut trace = HelperTrace::default();
        for (index, &event) in events.iter().rev().enumerate() {
            if matches!(event, Event::Smt(..)) {
                solver.add_event(event.clone());
            }
            let Event::WriteReg(register, path, value) = event else {
                continue;
            };
            if !path.is_empty() {
                continue;
            }
            entities.apply_write(&mut state, *register, value);
            if *register == offset_reg {
                offset = Some(value);
            }
            if *register != site_reg && *register != key_reg && *register != self.events[1] {
                continue;
            }
            let identity = std::ptr::from_ref(event);
            if status != SmtResult::Sat
                && !shared.observations.contains_key(&identity)
                && !shared.keys.contains_key(&identity)
                && solver.check_sat(SourceLoc::unknown()) != SmtResult::Sat
            {
                continue;
            }
            let mut snapshot = || {
                Arc::new(ObservationState {
                    checkpoint: smt::checkpoint(&mut solver),
                    cut: Some((full.clone(), events.len() - index - 1)),
                    state: RelationState {
                        entities: state.clone(),
                        provenance: input.provenance.clone(),
                    },
                })
            };
            let mut read_snapshot = None;
            if *register == key_reg {
                let object = match object {
                    Some(1) => LogicalObject::Packet,
                    Some(3) => LogicalObject::Stack,
                    Some(4) => LogicalObject::ReadOnly,
                    _ => return Err("helper key read has no supported Sail object".into()),
                };
                let read = super::helper::HelperRead {
                    key: MemoryKey {
                        object,
                        start: offset
                            .ok_or("helper key read has no Sail object offset")?
                            .clone(),
                        width: 4,
                    },
                    value: value.clone(),
                };
                if let Some(call) = &call {
                    let projection = if let Some(projection) = shared.keys.get(&identity) {
                        Arc::clone(projection)
                    } else {
                        let map_id = state
                            .get("xdp_map_id")
                            .ok_or("helper key read lacks its Sail map identity")?;
                        let projection = Arc::new(LocalHelperKey {
                            call: Arc::clone(call),
                            map_id: map_id.as_ref().clone(),
                            read: read.clone(),
                            snapshot: snapshot(),
                        });
                        shared.keys.insert(identity, Arc::clone(&projection));
                        projection
                    };
                    read_snapshot = Some(Arc::clone(&projection.snapshot));
                    trace.keys.push(projection);
                }
                helper_read = Some(read);
            }
            if let Some(observation) = shared.observations.get(&identity) {
                if *register == site_reg {
                    call = Some(Arc::clone(observation));
                }
                trace.observations.push(Arc::clone(observation));
                continue;
            }
            let (event, key, helper) = if *register == site_reg {
                let site =
                    super::helper::native_snapshot(self.shared, value, input.provenance.as_ref())?;
                let mut fields = BTreeMap::from([("helper_id".into(), bv(site.id, 64))]);
                for (index, value) in site.arguments.iter().enumerate() {
                    fields.insert(format!("r{}", index + 1), value.clone());
                }
                (
                    NativeObservation {
                        kind: "helper_call",
                        file_offset: location,
                        fields,
                    },
                    None,
                    Some(site),
                )
            } else if *register == key_reg {
                let read = helper_read.as_ref().expect("native key marker");
                let kind = match read.key.object {
                    LogicalObject::Packet => "packet_read",
                    LogicalObject::ReadOnly => "rodata_read",
                    LogicalObject::Stack => continue,
                    _ => unreachable!("map key object checked at marker"),
                };
                let fields = BTreeMap::from([
                    ("offset".into(), read.key.start.clone()),
                    ("width".into(), bv(read.key.width.into(), 8)),
                    ("value".into(), read.value.clone()),
                ]);
                (
                    NativeObservation {
                        kind,
                        file_offset: location,
                        fields,
                    },
                    Some(read.key.clone()),
                    None,
                )
            } else if *register == self.events[1] {
                let Some((result, _)) = observation(self.shared, Some(value), location)? else {
                    continue;
                };
                (result, None, None)
            } else {
                continue;
            };
            let observation = Arc::new(LocalObservation {
                pc,
                ordinal: trace.observations.len(),
                event,
                key,
                helper,
                helper_read: helper_read.clone(),
                snapshot: read_snapshot.unwrap_or_else(snapshot),
            });
            if *register == site_reg {
                call = Some(Arc::clone(&observation));
            }
            shared.observations.insert(identity, Arc::clone(&observation));
            trace.observations.push(observation);
        }
        Ok(trace)
    }
}

fn inference_read(access: &BoundAccess) -> Option<NativeObservation> {
    if access.rule.direction != Direction::Read {
        return None;
    }
    let data = access.data.as_ref()?;
    let kind = match access.object {
        ObjectId::Packet => "packet_read",
        ObjectId::Context => "context_read",
        ObjectId::ReadOnly => "rodata_read",
        ObjectId::Stack | ObjectId::MapValue(_) => return None,
    };
    Some(NativeObservation {
        kind,
        file_offset: access.file_offset,
        fields: BTreeMap::from([
            ("offset".into(), access.offset.clone()),
            ("width".into(), bv(u64::from(access.rule.width), 8)),
            ("value".into(), data.clone()),
        ]),
    })
}

pub(super) struct Traversal {
    pub isa: u64,
    pub pc: Name,
    pub packet: Option<PacketRegisters>,
    pub record_regions: bool,
}

pub(super) fn compose<'a>(
    shared: &State<'a>,
    image: &Image,
    limits: &Limits,
    inputs: &Inputs,
    traversal: Traversal,
    initial: MachineState<'a>,
) -> Result<CapturedExecution, String> {
    compose_recording(shared, image, limits, inputs, traversal, initial).map(|(capture, _)| capture)
}

pub(super) fn compose_recording<'a>(
    shared: &State<'a>,
    image: &Image,
    limits: &Limits,
    inputs: &Inputs,
    Traversal {
        isa,
        pc,
        packet,
        record_regions,
    }: Traversal,
    initial: MachineState<'a>,
) -> Result<(CapturedExecution, Vec<Vec<BoundAccess>>), String> {
    let record_accesses = initial.provenance.is_some();
    let mut evaluator = Evaluator {
        shared,
        image,
        pc,
        isa,
        events: [name(shared, "xdp_event")?, name(shared, "xdp_event2")?],
        packet,
        inference_interface: None,
        task: TaskState::new().with_zero_announce_exit(false),
        remaining_expansions: limits.max_paths,
    };
    let capture_relation = |checkpoint| {
        let ctx = smt::Context::new(smt::Config::new());
        let solver = Solver::from_checkpoint(&ctx, checkpoint);
        relation::capture(shared, &solver, inputs, &BTreeMap::new())
    };
    let mut pending = VecDeque::from([(
        image.entry,
        LocalInput {
            state: initial,
            remaining_steps: limits.max_steps,
        },
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        None,
    )]);
    let mut capture = CapturedExecution::default();
    let mut completed_accesses = Vec::new();
    let execution = &mut capture.execution;
    while let Some((address, input, prefix, calls, mut regions, accesses, predecessor)) =
        pending.pop_front()
    {
        if record_regions {
            regions.push(address);
        }
        let remaining = input.remaining_steps;
        let outputs = match image.regions.get(&address) {
            Some(Region::Node(body)) => {
                execution.composition.node_evaluations += 1;
                let outputs = evaluator.node(body, input)?;
                execution.composition.node_relations += outputs.len();
                outputs
            }
            Some(Region::Boundary) => {
                execution.composition.boundary_evaluations += 1;
                let outputs = evaluator.boundary(address, input)?;
                execution.composition.boundary_relations += outputs.len();
                outputs
            }
            None => {
                execution.obligations.push(Obligation {
                    pc: predecessor,
                    detail: format!("program counter {address:#x} is not a node or boundary entry"),
                    relation: capture_relation(input.state.checkpoint).ok(),
                });
                continue;
            }
        };
        let mut branches = outputs.into_iter().peekable();
        while let Some(output) = branches.next() {
            let path_regions = if branches.peek().is_none() {
                std::mem::take(&mut regions)
            } else {
                regions.clone()
            };
            let mut observations = prefix.clone();
            observations.extend(output.observations);
            let mut helper_calls = calls.clone();
            helper_calls.extend(output.helper_calls);
            let mut path_accesses = accesses.clone();
            path_accesses.extend(output.accesses);
            match output.transfer {
                Transfer::Continue {
                    state,
                    target: Some(target),
                } => pending.push_back((
                    target,
                    LocalInput {
                        state: *state,
                        remaining_steps: remaining - output.consumed_steps,
                    },
                    observations,
                    helper_calls,
                    path_regions,
                    path_accesses,
                    Some(output.location),
                )),
                Transfer::Continue {
                    state,
                    target: None,
                } => execution.obligations.push(Obligation {
                    pc: Some(output.location),
                    detail: "symbolic program counter requires a target resolution proof".into(),
                    relation: capture_relation(state.checkpoint).ok(),
                }),
                Transfer::Terminate {
                    checkpoint,
                    packet_exit,
                    ..
                } => {
                    execution.paths.push(Path {
                        relation: capture_relation(checkpoint)?,
                        observations,
                        helper_calls,
                    });
                    capture.completed.push(CompletedPath {
                        regions: path_regions,
                        packet_exit,
                    });
                    if record_accesses {
                        completed_accesses.push(path_accesses);
                    }
                }
                Transfer::Unresolved {
                    detail, checkpoint, ..
                } => execution.obligations.push(Obligation {
                    pc: Some(output.location),
                    detail,
                    relation: capture_relation(checkpoint).ok(),
                }),
            }
        }
    }
    execution.composition.machine_steps = limits.max_paths - evaluator.remaining_expansions;
    Ok((capture, completed_accesses))
}

#[cfg(test)]
#[path = "loop_tests.rs"]
mod loop_tests;
