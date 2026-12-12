//! Evaluate a local relation against an incoming symbolic machine state.
use std::collections::{BTreeMap, BTreeSet, HashSet, VecDeque};
use std::sync::Arc;

use isla_lib::{
    bitvector::b129::B129,
    executor::{TaskState, freeze_frame, unfreeze_frame},
    ir::Name,
    smt::{self, Checkpoint, Event, SmtResult, Solver},
    source_loc::SourceLoc,
};

use super::{
    Frame, Limits, NativeObservation, State, Value, as_u64, bv,
    ebpf::{BoundAccess, Direction, LogicalObject, MemoryKey, Registers},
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
pub(super) mod fresh_domains;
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

#[derive(Clone, Copy)]
struct ReachingInputs<'a> {
    entry: &'a inference::InputRelation,
    interface: &'a inference::OperandInterface,
    written: &'a BTreeSet<native::Slot>,
    deferred: Option<&'a inference::Entities>,
}

impl ReachingInputs<'_> {
    fn value(&self, operand: native::InputOperand) -> Result<Value, String> {
        // A just-compiled factor inherits the very same segment entry as a
        // precompiled one. Only the time at which we bind its operand differs.
        let bound;
        let binding = if let Some(entities) = self.deferred {
            bound = inference::InputRelation::bind_operand(&self.entry.global, operand, entities)?;
            Some(&bound)
        } else {
            self.entry.operands.get(&operand)
        };
        match binding {
            Some(inference::BoundOperand::Value(value)) => Ok(value.as_ref().clone()),
            _ => Err("selected instruction operand has no reaching entry value".into()),
        }
    }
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
    records: Vec<LocalRecord>,
    helper_calls: Vec<HelperCallSite>,
    accesses: Vec<BoundAccess>,
    factors: Vec<native::FactorChoice>,
    attempted_factor: Option<native::FactorChoice>,
    consumed_steps: usize,
    location: u64,
}

#[derive(Clone)]
enum LocalRecord {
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
struct ObservationPrefixes {
    observations: BTreeMap<*const Event<B129>, Arc<LocalObservation>>,
    keys: BTreeMap<*const Event<B129>, Arc<LocalHelperKey>>,
}

#[derive(Default)]
struct ObservationTrace {
    records: Vec<LocalRecord>,
    last: Option<Arc<ObservationState>>,
    unknown: Option<usize>,
    access: Option<BoundAccess>,
    lookup_hit: Option<bool>,
}

struct ObservationState {
    checkpoint: Checkpoint<B129>,
    state: RelationState,
}

#[derive(Clone)]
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

    pub(super) fn capture(&self, frame: &Frame<'_>) -> Result<PacketExit, String> {
        self.capture_with(|id| reg(frame, id))
    }

    fn capture_with<'v>(
        &self,
        get: impl Fn(Name) -> Option<&'v Value>,
    ) -> Result<PacketExit, String> {
        let length = get(self.length).ok_or("missing final packet length")?;
        let Some(Value::Vector(bytes)) = get(self.bytes) else {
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
        let Some(Value::Vector(context)) = get(self.context) else {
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
            let [present, keys, values] = registers.map(|id| match get(id) {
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

struct Evaluator<'a, 'b, Events = [Name; 2]> {
    shared: &'b State<'a>,
    image: &'b Image,
    isa: u64,
    pc: Name,
    events: Events,
    packet: Option<PacketRegisters>,
    inference_interface: Option<&'b inference::Entities>,
    task: TaskState<B129>,
    remaining_expansions: usize,
}

impl<'a, Events: Copy + Into<Option<[Name; 2]>>> Evaluator<'a, '_, Events> {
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
            None,
            None,
        )
    }

    fn node_steps<'r>(
        &mut self,
        steps: impl Iterator<Item = ((u64, u64, u64), Option<&'r native::NativeRelation>)>,
        input: LocalInput<'a>,
        entry: Option<(&inference::InputRelation, &inference::OperandInterface)>,
        mut cache: Option<&mut native::RelationCache<'a>>,
    ) -> Result<Vec<LocalOutput<'a>>, String> {
        let mut completed = Vec::new();
        let mut frontier = vec![(
            input,
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
            BTreeSet::new(),
            0,
        )];
        let mut steps = steps.peekable();
        while let Some((step, relation)) = steps.next() {
            let next_address = steps.peek().map(|&((pc, _, _), _)| pc);
            let mut next = Vec::new();
            for (input, prefix, records, calls, accesses, factors, written, steps) in frontier {
                let remaining = input.remaining_steps;
                let reaching = entry.map(|(entry, interface)| ReachingInputs {
                    entry,
                    interface,
                    written: &written,
                    deferred: cache.as_ref().and(self.inference_interface),
                });
                for mut output in self.instruction_step(
                    step,
                    relation,
                    cache.as_deref_mut(),
                    input,
                    reaching,
                    |_, _| Ok(()),
                )? {
                    let mut written = written.clone();
                    if let Some(choice) = output.factors.last() {
                        let relation = relation
                            .or_else(|| cache.as_ref()?.get(choice).map(Arc::as_ref))
                            .ok_or("missing compiled factor")?;
                        written.extend(
                            relation.cases[&choice.case].exits[choice.exit]
                                .writes
                                .keys()
                                .copied(),
                        );
                    }
                    output.observations.splice(..0, prefix.iter().cloned());
                    output.records.splice(..0, records.iter().cloned());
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
                                output.records,
                                output.helper_calls,
                                output.accesses,
                                output.factors,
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
            None,
            input,
            None,
            observe,
        )
    }

    fn instruction_step(
        &mut self,
        (address, word, extra): (u64, u64, u64),
        compiled: Option<&native::NativeRelation>,
        cache: Option<&mut native::RelationCache<'a>>,
        mut input: LocalInput<'a>,
        reaching: Option<ReachingInputs<'_>>,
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
            records: Vec::new(),
            helper_calls: Vec::new(),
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
                let selector = match reaching {
                    Some(reaching) => reaching.interface.selectors.get(&address).copied(),
                    None => super::ebpf::AccessRule::decode(word),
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
        let arguments = [bv(self.isa, 8), bv(word, 64), bv(extra, 64)];
        // Resolve only after reachability, budgets, linkage and object preparation.
        let compiled = match cache {
            Some(cache) => Some(cache.resolve(
                self.shared,
                &self.task,
                &input.state,
                address,
                word,
                &arguments,
            )?),
            None if reaching.is_some() && compiled.is_none() => {
                return Err("typed instruction lacks its native relation".into());
            }
            None => compiled,
        };
        let mut consume = |outcome: Result<(Value, Frame<'a>), String>,
                           solver: &mut Solver<B129>,
                           formal: Option<(&native::NativeExit, &native::PrefixCheckpoints)>|
         -> Result<Vec<LocalOutput<'a>>, String> {
            let status = if fresh_domains::extends_sat(&prefix, solver.trace()) {
                SmtResult::Sat
            } else {
                solver.check_sat(SourceLoc::unknown())
            };
            if status == SmtResult::Unsat {
                return Ok(Vec::new());
            }
            let checkpoint = smt::checkpoint(solver);
            let trace = if let Some((exit, checkpoints)) = formal {
                self.record_observations(
                    (address, location),
                    operands,
                    &input.state,
                    exit,
                    checkpoints,
                    status == SmtResult::Sat,
                    &mut observation_prefixes,
                )?
            } else {
                ObservationTrace::default()
            };
            let fail = |detail, checkpoint: Checkpoint<B129>, state: &MachineState<'a>| {
                let mut output = fail(detail, checkpoint.clone(), state);
                output.records = trace.records.clone();
                output.accesses.extend(trace.access.iter().cloned());
                if formal.is_some()
                    && let Transfer::Unresolved { prefix, .. } = &mut output.transfer
                {
                    let events = inference::suffix(state.checkpoint(), &checkpoint)?;
                    *prefix = Some(Box::new(self.relation_state(state, &events)));
                }
                Ok(vec![output])
            };
            if status == SmtResult::Unknown {
                let detail = outcome.as_ref().err().map_or_else(
                    || "Isla solver returned unknown".into(),
                    |detail| format!("Isla solver returned unknown at unresolved exit: {detail}"),
                );
                return fail(detail, checkpoint, &input.state);
            }
            observe(&input.state, solver)?;
            let (ret, frame) = match outcome {
                Ok(pair) => pair,
                Err(detail) => {
                    return fail(detail, smt::checkpoint(solver), &input.state);
                }
            };
            if !matches!(ret, Value::Unit) {
                return Err("xdp_step did not return unit".into());
            }
            if let Some((value, loc)) = frame.get_exception() {
                return fail(
                    format!("model exception at {loc}: {}", value.to_string(self.shared)),
                    smt::checkpoint(solver),
                    &input.state,
                );
            }
            let (observations, helper_calls, terminal, fault) = if let Some(slots) =
                self.events.into()
            {
                // Legacy cross-ISA exporters retain their own event ABI.
                let events = slots
                    .into_iter()
                    .map(|event| observation(self.shared, reg(&frame, event), location))
                    .filter_map(Result::transpose)
                    .collect::<Result<Vec<_>, _>>();
                let mut native = match events {
                    Ok(events) => events,
                    Err(detail) => {
                        return fail(detail, smt::checkpoint(solver), &input.state);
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
                    return fail(
                        "invalid Sail observation sequence".into(),
                        smt::checkpoint(solver),
                        &input.state,
                    );
                }
                let mut helper_calls = Vec::new();
                if let Some((event, _)) = native.first_mut()
                    && event.kind == "helper_call"
                {
                    let snapshot = (|| {
                        let site = super::helper::snapshot(
                            self.shared,
                            &input.state.frame,
                            &frame,
                            location,
                        )?;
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
                            return fail(detail, smt::checkpoint(solver), &input.state);
                        }
                    }
                    match super::helper::map_read(self.shared, &frame, location) {
                        Ok(Some(read)) => native.insert(1, (read, false)),
                        Ok(None) => {}
                        Err(detail) => return fail(detail, checkpoint, &input.state),
                    }
                }
                let fault = native
                    .iter()
                    .find(|(event, _)| event.is_fault())
                    .map(|(event, _)| event.clone());

                let observations = native
                    .iter()
                    .map(|(event, _)| event.render())
                    .collect::<Result<_, _>>()?;
                (
                    observations,
                    helper_calls,
                    native.iter().any(|(_, terminal)| *terminal),
                    fault,
                )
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
                (Vec::new(), Vec::new(), status != 0, fault)
            };
            let branches = match &prepared {
                Some((provenance, prepared)) if fault.is_none() => {
                    match provenance.advance(
                        prepared,
                        self.shared,
                        &input.state.frame,
                        &frame,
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
            for (index, (checkpoint, provenance, unresolved)) in branches.into_iter().enumerate() {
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
                            entities: self
                                .inference_interface
                                .ok_or("provenance split without interface")?
                                .snapshot(&frame),
                            provenance,
                        })),
                        helper_attempt: None,
                    }
                } else if terminal {
                    let packet_exit = match &self.packet {
                        Some(packet) => match packet.capture(&frame) {
                            Ok(exit) => Some(exit),
                            Err(error) => return fail(error, checkpoint, &input.state),
                        },
                        _ => None,
                    };
                    Transfer::Terminate {
                        checkpoint,
                        frame: Box::new(frame),
                        packet_exit,
                        provenance,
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
                    transfer,
                    observations: observations.clone(),
                    records: trace.records.clone(),
                    helper_calls: helper_calls.clone(),
                    accesses: trace.access.iter().cloned().collect(),
                    factors: Vec::new(),
                    attempted_factor: None,
                    consumed_steps: 1,
                    location,
                });
            }
            Ok(results)
        };
        let (outcomes, replay) = match compiled {
            Some(compiled) => {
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
                        consume(outcome, solver, Some((exit, checkpoints))).map(|mut output| {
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
                (outputs, Some((case, checkpoints)))
            }
            None => (
                collect_model(
                    self.shared,
                    &input.state.frame,
                    &self.task,
                    input.state.checkpoint.clone(),
                    self.inference_interface
                        .map_or("xdp_step", |io| io.interface.step),
                    &arguments,
                    |outcome, solver| consume(outcome, solver, None),
                )?,
                None,
            ),
        };
        let mut exits = outcomes
            .into_iter()
            .collect::<Result<Vec<_>, _>>()?
            .into_iter()
            .flatten()
            .collect::<Vec<_>>();
        if let Some((case, checkpoints)) = replay
            && !checkpoints.is_empty()
        {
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
                    native,
                    &checkpoints,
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
        if exits.is_empty() {
            exits.push(fail(
                "reachable Sail instruction has no feasible successor".into(),
                input.state.checkpoint.clone(),
                &input.state,
            ));
        }
        Ok(exits)
    }

    fn relation_state(&self, input: &MachineState<'a>, events: &[&Event<B129>]) -> RelationState {
        let entities = self.inference_interface.expect("compiled relation state");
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
        exit: &native::NativeExit,
        checkpoints: &native::PrefixCheckpoints,
        known_sat: bool,
        shared: &mut ObservationPrefixes,
    ) -> Result<ObservationTrace, String> {
        let offset_reg = name(self.shared, "xdp_object_offset")?;
        let mut trace = ObservationTrace::default();
        let mut call = None;
        let mut helper_read = None;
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
                helper_read = Some(projection.read.clone());
                trace.last = Some(Arc::clone(&projection.snapshot));
                trace
                    .records
                    .push(LocalRecord::HelperKey(Arc::clone(projection)));
            }
            if let Some(observation) = shared.observations.get(&identity) {
                if observation.helper.is_some() {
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
                if let Some(call) = &call {
                    let map_id = snapshot
                        .state
                        .entities
                        .get("xdp_map_id")
                        .ok_or("helper key read lacks its Sail map identity")?;
                    let projection = Arc::new(LocalHelperKey {
                        call: Arc::clone(call),
                        map_id: map_id.as_ref().clone(),
                        read: read.clone(),
                        snapshot: Arc::clone(&snapshot),
                    });
                    shared.keys.insert(identity, Arc::clone(&projection));
                    trace.records.push(LocalRecord::HelperKey(projection));
                }
                helper_read = Some(read);
            }
            let Some(candidate) = candidate else {
                continue;
            };
            let mut fields = BTreeMap::new();
            let mut helper = None;
            match candidate.kind {
                "helper_call" => {
                    let site = super::helper::request(
                        self.shared,
                        &input.frame,
                        input.provenance.as_ref().ok_or("missing helper bindings")?,
                        value,
                    )?;
                    fields.insert("helper_id".into(), bv(site.id, 64));
                    // Physical argument slots stay on the snapshot. Only the
                    // helper identity and logical arguments enter comparison.
                    let source = (self.image.instructions[&pc].word >> 12) & 0xf;
                    if source == 2 {
                        fields.insert("btf".into(), bv(1, 1));
                    }
                    helper = Some(site);
                }
                "map_lookup" => {
                    let hit = marker.hit.ok_or("lookup outcome lacks a hit decision")?;
                    let read = helper_read.as_ref().ok_or("lookup without a key read")?;
                    let map_id = snapshot
                        .state
                        .entities
                        .get("xdp_map_id")
                        .ok_or("lookup without a map")?;
                    fields.insert("map_id".into(), map_id.as_ref().clone());
                    fields.insert("key".into(), read.value.clone());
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
                helper,
                helper_read: helper_read.clone(),
                snapshot,
            });
            if observation.helper.is_some() {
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
    Traversal {
        isa,
        pc,
        packet,
        record_regions,
    }: Traversal,
    initial: MachineState<'a>,
) -> Result<CapturedExecution, String> {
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
        None,
    )]);
    let mut capture = CapturedExecution::default();
    let execution = &mut capture.execution;
    while let Some((address, input, prefix, calls, mut regions, predecessor)) = pending.pop_front()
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
    Ok(capture)
}
