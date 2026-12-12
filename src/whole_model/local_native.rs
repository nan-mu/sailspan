//! Isla relations over a formal XDP frame, independent of any arrival.
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;

use isla_lib::{
    bitvector::BV,
    executor::{freeze_frame, unfreeze_frame},
    ir::BitsSegment,
    primop_util::i128_from_bits,
    smt::{
        Sym,
        smtlib::{Def, Exp, Ty},
    },
};

use super::*;
use crate::whole_model::{ebpf, maps, storage};

/// One formal location in the Sail register ABI. Arrays describe storage
/// values before or after their guarded native Select/Store operations.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Slot {
    pub register: Name,
    pub index: Option<usize>,
    pub width: u32,
    pub array: bool,
}

/// A direction of a fixed Isla relation. Expressions refer to formal inputs
/// and to definitions in this exit, in definition order.
pub struct NativeExit {
    pub definitions: Vec<Def>,
    pub reads: BTreeMap<Slot, Sym>,
    pub writes: BTreeMap<Slot, Value>,
    pub target: Option<u64>,
    pub taken: Option<bool>,
    pub fault: Option<String>,
    pub observation_code: Option<u8>,
    pub memory: Option<NativeMemory>,
    pub candidates: Vec<NativeCandidate>,
    pub(super) markers: Vec<NativeMarker>,
    events: Vec<usize>,
    frame_writes: BTreeMap<Name, Value>,
}

/// An observable Sail write at its own native prefix.
pub struct NativeCandidate {
    pub kind: &'static str,
    pub ordinal: usize,
    pub prefix_definitions: usize,
    pub payload: Value,
    pub marker: Name,
    pub key: Option<MemoryKey>,
}

pub(super) struct NativeMarker {
    pub event: usize,
    pub observation: Option<usize>,
    pub key: Option<MemoryKey>,
    pub helper_key: bool,
}

pub(super) type PrefixCheckpoints = BTreeMap<usize, Checkpoint<B129>>;

pub(super) struct NativeReplay<'a, T> {
    pub outputs: Vec<T>,
    pub case: &'a NativeCase,
    pub checkpoints: PrefixCheckpoints,
}

pub(super) enum ReplayedExit<'a> {
    Finished(Result<(Value, Frame<'a>), String>),
    Incomplete(String),
}

/// A successful access to a logical interval, under the exit's native guard.
pub struct NativeMemory {
    pub key: MemoryKey,
    pub rule: ebpf::AccessRule,
    pub value: Value,
}

impl NativeExit {
    /// P_o is interpreted in this exit's ordered Isla definitions.
    pub fn output_expression(&self, output: Slot) -> Option<Exp<Sym>> {
        relation::value_smt(self.writes.get(&output)?).ok()
    }

    pub fn free_inputs(&self, expression: &Exp<Sym>) -> Option<BTreeSet<Slot>> {
        let mut remaining = expression.variables();
        for definition in self.definitions.iter().rev() {
            if let Def::DefineConst(symbol, expression) = definition
                && remaining.remove(symbol)
            {
                remaining.extend(expression.variables());
            }
        }
        let inputs = self
            .reads
            .iter()
            .filter_map(|(&slot, symbol)| remaining.remove(symbol).then_some(slot))
            .collect();
        remaining.is_empty().then_some(inputs)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FactorChoice {
    pub pc: u64,
    pub case: u64,
    pub exit: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum LookupField {
    Result,
    BusinessKey,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct LookupOperand {
    pub register: usize,
    pub field: LookupField,
}

impl LookupOperand {
    pub(super) fn value(self, registers: Option<&Registers>) -> Option<&Value> {
        let Some(ebpf::Register::Pointer(pointer)) =
            registers.and_then(|gprs| gprs.binding(self.register))
        else {
            return None;
        };
        let ebpf::PointerOrigin::Lookup { key, result, .. } = pointer.origin.as_ref() else {
            return None;
        };
        Some(match self.field {
            LookupField::Result => result,
            LookupField::BusinessKey => key,
        })
    }
}

/// An instruction input's source in a frame version.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum InputOperand {
    Frame(Slot),
    Lookup { slot: Slot, pointer: LookupOperand },
}

impl InputOperand {
    pub fn slot(self) -> Slot {
        match self {
            Self::Frame(slot) | Self::Lookup { slot, .. } => slot,
        }
    }

    fn inherited(self, written: &BTreeSet<Slot>) -> bool {
        match self {
            Self::Frame(slot) => !written.contains(&slot),
            Self::Lookup { pointer, .. } => !written
                .iter()
                .any(|slot| slot.index == Some(pointer.register)),
        }
    }
}

pub struct NativeRelation {
    /// The provenanced object tag selects a disjoint operand interface.
    pub cases: BTreeMap<u64, NativeCase>,
}

pub struct NativeCase {
    pub inputs: BTreeMap<Slot, Sym>,
    pub exits: Vec<NativeExit>,
    pub lookup_operands: BTreeMap<Slot, LookupOperand>,
    register_names: BTreeMap<Name, String>,
    events: Vec<Event<B129>>,
    shared_prefixes: BTreeSet<usize>,
}

impl NativeRelation {
    pub(super) fn compile<'a>(
        shared: &State<'a>,
        template: &Frame<'a>,
        task: &TaskState<B129>,
        address: u64,
        word: u64,
        selector: Option<ebpf::AccessRule>,
        arguments: &[Value],
    ) -> Result<Arc<Self>, String> {
        use ebpf::{Direction, ObjectId::*};
        let objects: &[ebpf::ObjectId] = match selector {
            Some(rule) if rule.direction == Direction::LookupKey => &[Packet, Stack, ReadOnly],
            Some(_) => &[Packet, Context, Stack, ReadOnly, MapValue(0)],
            None => &[],
        };
        let cases = if objects.is_empty() {
            BTreeMap::from([(
                0,
                NativeCase::compile(
                    shared, template, task, address, word, 0, selector, arguments,
                )?,
            )])
        } else {
            objects
                .iter()
                .map(|object| {
                    let tag = object.tag();
                    Ok((
                        tag,
                        NativeCase::compile(
                            shared, template, task, address, word, tag, selector, arguments,
                        )?,
                    ))
                })
                .collect::<Result<_, String>>()?
        };
        Ok(Arc::new(Self { cases }))
    }

    pub(super) fn apply<'a, T>(
        &self,
        pc: u64,
        shared: &State<'a>,
        input: &MachineState<'a>,
        reaching: Option<ReachingInputs<'_>>,
        mut consume: impl FnMut(
            FactorChoice,
            ReplayedExit<'a>,
            &NativeExit,
            &PrefixCheckpoints,
            &mut Solver<B129>,
        ) -> T,
    ) -> Result<NativeReplay<'_, T>, String> {
        let tag = reg(&input.frame, name(shared, "xdp_ebpf_object")?)
            .and_then(as_u64)
            .ok_or("missing prepared XDP object tag")?;
        let case = self
            .cases
            .get(&tag)
            .ok_or("prepared XDP object has no fixed Isla relation")?;
        let (outputs, checkpoints) = case.apply(
            shared,
            input,
            reaching,
            |exit, outcome, checkpoints, solver| {
                consume(
                    FactorChoice {
                        pc,
                        case: tag,
                        exit,
                    },
                    outcome,
                    &case.exits[exit],
                    checkpoints,
                    solver,
                )
            },
        )?;
        Ok(NativeReplay {
            outputs,
            case,
            checkpoints,
        })
    }
}

impl NativeCase {
    fn compile<'a>(
        shared: &State<'a>,
        template: &Frame<'a>,
        task: &TaskState<B129>,
        address: u64,
        word: u64,
        tag: u64,
        selector: Option<ebpf::AccessRule>,
        arguments: &[Value],
    ) -> Result<Self, String> {
        let ctx = smt::Context::new(smt::Config::new());
        let mut solver = Solver::new(&ctx);
        let mut frame = unfreeze_frame(&freeze_frame(template));
        let gprs = name(shared, "xdp_regs")?;
        let dirty = name(shared, "ebpf_dirty_gprs")?;
        let dirty_read = name(shared, "ebpf_dirty_read")?;
        let pc = name(shared, "xdp_pc")?;
        let observe_gprs = name(shared, "ebpf_observe_gprs")?;
        let architectural_gprs = (0..11)
            .map(|index| Ok((name(shared, &format!("r{index}"))?, index)))
            .collect::<Result<BTreeMap<_, _>, String>>()?;
        let mut inputs = BTreeMap::new();
        let mut declare = |register, index, width, ty| {
            let array = matches!(ty, Ty::Array(..));
            let symbol = solver.declare_const(ty, SourceLoc::unknown());
            inputs.insert(
                Slot {
                    register,
                    index,
                    width,
                    array,
                },
                symbol,
            );
            Value::Symbolic(symbol)
        };
        let mut formal_gprs = match reg(template, gprs) {
            Some(Value::Vector(values)) => values.clone(),
            _ => return Err("missing XDP register vector".into()),
        };
        for (index, value) in formal_gprs.iter_mut().take(11).enumerate() {
            *value = declare(gprs, Some(index), 64, Ty::BitVec(64));
        }
        let formal_dirty = declare(dirty, None, 16, Ty::BitVec(16));
        frame.regs_mut().assign(pc, bv(address, 64), shared);
        frame
            .regs_mut()
            .assign(gprs, Value::Vector(formal_gprs), shared);
        frame.regs_mut().assign(dirty, formal_dirty, shared);
        frame
            .regs_mut()
            .assign(name(shared, "xdp_ebpf_object")?, bv(tag, 8), shared);
        let mut arrays = match tag {
            1 => vec![("xdp_packet", 8)],
            2 => vec![("xdp_ctx_extra", 8)],
            3 => vec![("xdp_stack", 8), ("xdp_stack_initialized", 1)],
            4 => vec![("xdp_rodata", 8)],
            5 => vec![("xdp_map_values", 64)],
            _ => Vec::new(),
        };
        if word as u8 == 0x85 {
            if tag != 3 {
                arrays.extend([("xdp_stack", 8), ("xdp_stack_initialized", 1)]);
            }
        }
        for (register, width) in arrays {
            let register = name(shared, register)?;
            let ty = Ty::Array(Box::new(Ty::BitVec(128)), Box::new(Ty::BitVec(width)));
            frame
                .regs_mut()
                .assign(register, declare(register, None, width, ty), shared);
        }
        if word as u8 == 0x85
            && reg(template, name(shared, "xdp_map_is_array")?) == Some(&Value::Bool(false))
            && reg(template, name(shared, "xdp_map_entries")?)
                .and_then(as_u64)
                .is_some_and(|size| size != 0)
        {
            for register in ["xdp_hash_base", "xdp_hash_filled"] {
                let register = name(shared, register)?;
                let array = declare(register, None, 64, maps::hash_index_type());
                frame.regs_mut().assign(register, array, shared);
            }
        }
        let scalars: &[(&str, u32)] = match tag {
            1 | 2 => &[("xdp_len", 64)],
            5 => &[("xdp_ebpf_map_pointer", 64), ("xdp_ebpf_map_key", 32)],
            _ => &[],
        };
        for &(register, width) in scalars {
            let register = name(shared, register)?;
            frame.regs_mut().assign(
                register,
                declare(register, None, width, Ty::BitVec(width)),
                shared,
            );
        }
        let start = smt::checkpoint(&mut solver);
        let mut trace_events = Vec::new();
        let mut event_ids = HashMap::new();
        let mut retained = Vec::new();

        let exits = collect_model(
            shared,
            &frame,
            task,
            start.clone(),
            "xdp_step",
            arguments,
            |outcome, solver| -> Result<NativeExit, String> {
                let end = smt::checkpoint(solver);
                let trace = inference::suffix(&start, &end)?;
                let taken = crate::model::comparison_taken_in(shared, trace.iter().copied());
                let invalidated = trace
                    .iter()
                    .find_map(|&event| match event {
                        Event::WriteReg(register, path, value)
                            if *register == dirty_read && path.is_empty() =>
                        {
                            Some(value == &Value::Bool(true))
                        }
                        _ => None,
                    })
                    .unwrap_or(false);
                let mut definitions = Vec::new();
                let mut registers = BTreeSet::new();
                let mut written_gprs = BTreeSet::new();
                let mut executed = false;
                let mut events = Vec::new();
                let mut used_inputs = Default::default();
                for &event in trace.iter().rev() {
                    match event {
                        Event::Smt(definition, ..) => {
                            if matches!(definition, Def::DeclareFun(..)) {
                                return Err(
                                    "unexpected function declaration in fixed XDP relation".into(),
                                );
                            }
                            if let Def::Assert(expression) | Def::DefineConst(_, expression) =
                                definition
                            {
                                for symbol in expression.variables() {
                                    Value::Symbolic(symbol)
                                        .collect_symbolic_variables(&mut used_inputs);
                                }
                            }
                            definitions.push(definition.clone());
                        }
                        Event::WriteReg(register, _, value) => {
                            registers.insert(*register);
                            if *register == observe_gprs && *value == Value::Bool(true) {
                                executed = true;
                            }
                            if executed && let Some(&index) = architectural_gprs.get(register) {
                                written_gprs.insert(index);
                            }
                            if !shared.symtab.to_str(*register).starts_with("zxdp_")
                                || *register == gprs
                            {
                                continue;
                            }
                            value.collect_symbolic_variables(&mut used_inputs);
                        }
                        Event::Function { name, .. }
                            if matches!(
                                shared.symtab.to_str(*name),
                                "zfinish_jmp_cmp"
                                    | "zjump_by_off16"
                                    | "zxdp_lookup"
                                    | "zobserve_helper"
                            ) => {}
                        Event::ReadMem { .. } | Event::WriteMem { .. } => {
                            return Err("unexpected native memory event in typed XDP step".into());
                        }
                        _ => continue,
                    }
                    let id = *event_ids
                        .entry(event as *const Event<B129>)
                        .or_insert_with(|| {
                            let id = trace_events.len();
                            trace_events.push(event.clone());
                            id
                        });
                    events.push(id);
                }
                retained.push(end);

                let mut writes = BTreeMap::new();
                let mut frame_writes = BTreeMap::new();
                let mut target = None;
                let mut observation_code = None;
                let mut memory = None;
                let fault = match outcome {
                    Ok((Value::Unit, after)) => {
                        target = reg(&after, pc).and_then(as_u64);
                        if let Some(Value::Struct(fields)) = reg(&after, name(shared, "xdp_event")?)
                        {
                            observation_code = fields
                                .get(&name(shared, "kind")?)
                                .and_then(as_u64)
                                .map(|kind| kind as u8);
                        }
                        if let Some(rule) = selector
                            && matches!(observation_code, Some(0 | 2 | 3 | 6 | 8 | 9))
                        {
                            let native = |register| {
                                reg(&after, name(shared, register)?)
                                    .cloned()
                                    .ok_or_else(|| format!("missing native {register}"))
                            };
                            let object = match tag {
                                1 => LogicalObject::Packet,
                                2 => LogicalObject::Context,
                                3 => LogicalObject::Stack,
                                4 => LogicalObject::ReadOnly,
                                5 => LogicalObject::MapValue {
                                    id: as_u64(&native("xdp_map_id")?)
                                        .ok_or("symbolic linked map identity")?,
                                    business_key: native("xdp_ebpf_map_key")?,
                                },
                                _ => {
                                    return Err("compiled memory rule has no logical object".into());
                                }
                            };
                            let key = MemoryKey {
                                object,
                                start: native("xdp_object_offset")?,
                                width: rule.width,
                            };
                            let value = native(if rule.direction == Direction::LookupKey {
                                "xdp_helper_key"
                            } else {
                                "xdp_ebpf_access_data"
                            })?;
                            memory = Some(NativeMemory { key, rule, value });
                        }
                        let saved = registers.remove(&gprs);
                        for register in registers {
                            if architectural_gprs.contains_key(&register) {
                                continue;
                            }
                            let value =
                                reg(&after, register).ok_or("missing written Sail register")?;
                            value.collect_symbolic_variables(&mut used_inputs);
                            frame_writes.insert(register, value.clone());
                        }
                        for (&slot, &symbol) in &inputs {
                            let value = slot.read(&after)?;
                            let written = if let Some(index) = slot.index {
                                saved && written_gprs.contains(&index)
                            } else {
                                *value != Value::Symbolic(symbol)
                            };
                            if written {
                                value.collect_symbolic_variables(&mut used_inputs);
                                writes.insert(slot, value.clone());
                            }
                        }
                        after.get_exception().map(|(value, loc)| {
                            format!("model exception at {loc}: {}", value.to_string(shared))
                        })
                    }
                    Ok(_) => Some("xdp_step did not return unit".into()),
                    Err(detail) => Some(detail),
                };
                let mut candidates = Vec::new();
                let mut markers = Vec::new();
                let access = selector;
                let mut access_failed = false;
                let mut offset = None;
                let mut prefix_definitions = 0;
                for &id in events.iter().filter(|_| !invalidated) {
                    let Event::WriteReg(register, accessors, payload) = &trace_events[id] else {
                        if matches!(trace_events[id], Event::Smt(..)) {
                            prefix_definitions += 1;
                        }
                        continue;
                    };
                    if !accessors.is_empty() {
                        continue;
                    }
                    let name = shared.symtab.to_str(*register);
                    let helper_key = name == "zxdp_helper_key";
                    let mut event_fields = None;
                    let kind = match name {
                        "zxdp_object_offset" => {
                            offset = Some(payload);
                            continue;
                        }
                        "zxdp_helper_site" => Some("helper_call"),
                        "zxdp_helper_key" => match tag {
                            1 => Some("packet_read"),
                            3 => None,
                            4 => Some("rodata_read"),
                            _ => return Err("helper key read has no supported Sail object".into()),
                        },
                        "zxdp_ebpf_access_data"
                            if !access_failed
                                && access.is_some_and(|rule| rule.direction == Direction::Read) =>
                        {
                            match tag {
                                1 => Some("packet_read"),
                                2 => Some("context_read"),
                                4 => Some("rodata_read"),
                                _ => continue,
                            }
                        }
                        "zxdp_event" | "zxdp_event2" => {
                            match observation(shared, Some(payload), address) {
                                Ok(Some((event, _))) if !event.is_fault() => {
                                    if event.kind == "helper_call" {
                                        continue;
                                    }
                                    let kind = event.kind;
                                    event_fields = Some(event.fields);
                                    Some(kind)
                                }
                                Ok(None) => {
                                    if name == "zxdp_event" {
                                        access_failed = false;
                                    }
                                    continue;
                                }
                                _ => {
                                    if name == "zxdp_event" {
                                        access_failed = true;
                                    }
                                    continue;
                                }
                            }
                        }
                        _ => continue,
                    };
                    let key = if helper_key
                        || matches!(
                            kind,
                            Some(
                                "packet_read"
                                    | "context_read"
                                    | "rodata_read"
                                    | "packet_write"
                                    | "context_write"
                                    | "map_read"
                                    | "map_write"
                            )
                        ) {
                        let rule = access.ok_or("observable access has no eBPF rule")?;
                        let object = match tag {
                            1 => LogicalObject::Packet,
                            2 => LogicalObject::Context,
                            3 => LogicalObject::Stack,
                            4 => LogicalObject::ReadOnly,
                            5 => {
                                let fields = event_fields
                                    .as_ref()
                                    .ok_or("map value access has no Sail fields")?;
                                LogicalObject::MapValue {
                                    id: as_u64(&fields["map_id"])
                                        .ok_or("symbolic linked map identity")?,
                                    business_key: fields["key"].clone(),
                                }
                            }
                            _ => return Err("observable access has no logical object".into()),
                        };
                        Some(MemoryKey {
                            object,
                            start: offset
                                .ok_or("observable access has no Sail offset")?
                                .clone(),
                            width: rule.width,
                        })
                    } else {
                        None
                    };
                    let observation = kind.map(|kind| {
                        let ordinal = candidates.len();
                        candidates.push(NativeCandidate {
                            kind,
                            ordinal,
                            prefix_definitions,
                            payload: payload.clone(),
                            marker: *register,
                            key: key.clone(),
                        });
                        ordinal
                    });
                    markers.push(NativeMarker {
                        event: id,
                        observation,
                        key,
                        helper_key,
                    });
                }
                Ok(NativeExit {
                    definitions,
                    reads: inputs
                        .iter()
                        .filter(|(_, symbol)| used_inputs.contains(symbol))
                        .map(|(slot, symbol)| (*slot, *symbol))
                        .collect(),
                    writes,
                    target,
                    taken,
                    fault,
                    observation_code,
                    memory,
                    candidates,
                    markers,
                    events,
                    frame_writes,
                })
            },
        )?
        .into_iter()
        .collect::<Result<Vec<_>, _>>()?;
        inputs.retain(|slot, _| exits.iter().any(|exit| exit.reads.contains_key(slot)));
        let register_names = inputs
            .keys()
            .chain(exits.iter().flat_map(|exit| exit.writes.keys()))
            .map(|slot| {
                (
                    slot.register,
                    isla_lib::zencode::decode(shared.symtab.to_str(slot.register)),
                )
            })
            .collect();
        let mut lookup_operands = BTreeMap::new();
        if tag == 5 {
            let register = selector
                .ok_or("map value case has no instruction access rule")?
                .base_register;
            for (entity, field) in [
                ("xdp_ebpf_map_pointer", LookupField::Result),
                ("xdp_ebpf_map_key", LookupField::BusinessKey),
            ] {
                let entity = name(shared, entity)?;
                if let Some(&slot) = inputs.keys().find(|slot| slot.register == entity) {
                    lookup_operands.insert(slot, LookupOperand { register, field });
                }
            }
        }
        let mut shared_prefixes = BTreeSet::new();
        for (index, exit) in exits.iter().enumerate() {
            for sibling in &exits[..index] {
                if let Some((&id, _)) = exit
                    .events
                    .iter()
                    .zip(&sibling.events)
                    .take_while(|(left, right)| left == right)
                    .last()
                {
                    shared_prefixes.insert(id);
                }
            }
        }
        Ok(Self {
            inputs,
            exits,
            lookup_operands,
            register_names,
            events: trace_events,
            shared_prefixes,
        })
    }

    pub fn entity(&self, slot: Slot) -> Option<&str> {
        self.register_names.get(&slot.register).map(String::as_str)
    }

    pub fn input_operand(&self, slot: Slot) -> InputOperand {
        match self.lookup_operands.get(&slot) {
            Some(&pointer) => InputOperand::Lookup { slot, pointer },
            None => InputOperand::Frame(slot),
        }
    }

    pub(super) fn apply<'a, T>(
        &self,
        shared: &State<'a>,
        input: &MachineState<'a>,
        reaching: Option<ReachingInputs<'_>>,
        mut consume: impl FnMut(usize, ReplayedExit<'a>, &PrefixCheckpoints, &mut Solver<B129>) -> T,
    ) -> Result<(Vec<T>, PrefixCheckpoints), String> {
        let bindings = self
            .inputs
            .iter()
            .map(|(&slot, &symbol)| {
                let operand = self.input_operand(slot);
                let value = if let Some(reaching) =
                    reaching.filter(|reaching| operand.inherited(reaching.written))
                {
                    reaching
                        .entry
                        .operands
                        .get(&operand)
                        .and_then(Option::as_deref)
                        .ok_or("selected instruction operand has no reaching entry value")?
                } else {
                    match operand {
                        InputOperand::Frame(slot) => slot.read(&input.frame)?,
                        InputOperand::Lookup { pointer, .. } => pointer
                            .value(input.provenance.as_ref())
                            .ok_or("map value operand has no reaching lookup")?,
                    }
                };
                Ok((symbol, value.clone()))
            })
            .collect::<Result<HashMap<_, _>, String>>()?;
        let checkpoint = input.checkpoint();
        let input = freeze_frame(&input.frame);
        let mut results = Vec::new();
        let mut prefixes = HashMap::new();
        let mut checkpoints = PrefixCheckpoints::new();
        for (exit_index, exit) in self.exits.iter().enumerate() {
            let (skip, start, mut values) = exit
                .events
                .iter()
                .enumerate()
                .rev()
                .find_map(|(index, id)| {
                    prefixes.get(id).map(
                        |(checkpoint, values): &(Checkpoint<B129>, HashMap<Sym, Value>)| {
                            (index + 1, checkpoint.clone(), values.clone())
                        },
                    )
                })
                .unwrap_or_else(|| (0, checkpoint.clone(), bindings.clone()));
            let ctx = smt::Context::new(smt::Config::new());
            let mut solver = Solver::from_checkpoint(&ctx, start);
            let mut frame = unfreeze_frame(&input);
            let outcome = (|| -> Result<Option<ReplayedExit<'a>>, String> {
                for &id in &exit.events[skip..] {
                    let event = &self.events[id];
                    match event {
                        Event::Smt(Def::DeclareConst(symbol, ty), _, loc) => {
                            let fresh = solver.declare_const(ty.clone(), *loc);
                            values.insert(*symbol, Value::Symbolic(fresh));
                        }
                        Event::Smt(Def::DefineConst(symbol, expr), _, loc) => {
                            let value = evaluate(expr, &values, &mut solver, &mut frame, *loc)?;
                            values.insert(*symbol, value);
                        }
                        Event::Smt(Def::Assert(guard), _, loc) => {
                            let guard = substitute(guard, &values)?;
                            if guard == Exp::Bool(false) {
                                return Ok(None);
                            }
                            solver.add_with_location(Def::Assert(guard), *loc);
                        }
                        Event::Smt(Def::DefineEnum(..), ..) => {}
                        Event::WriteReg(register, accessors, value) => {
                            solver.add_event(Event::WriteReg(
                                *register,
                                accessors.clone(),
                                substitute_value(value, &values)?,
                            ))
                        }
                        Event::Function { .. } => solver.add_event(event.clone()),
                        _ => unreachable!("invalid event in compiled XDP trace"),
                    }
                    if self.shared_prefixes.contains(&id) {
                        prefixes.insert(id, (smt::checkpoint(&mut solver), values.clone()));
                    }
                    if exit.markers.iter().any(|marker| marker.event == id) {
                        checkpoints
                            .entry(id)
                            .or_insert_with(|| smt::checkpoint(&mut solver));
                    }
                }
                if let Some(detail) = &exit.fault {
                    return Ok(Some(ReplayedExit::Finished(Err(detail.clone()))));
                }
                for (&register, value) in &exit.frame_writes {
                    frame
                        .regs_mut()
                        .assign(register, substitute_value(value, &values)?, shared);
                }
                for (&slot, value) in &exit.writes {
                    if let Some(index) = slot.index {
                        let Some(Value::Vector(mut vector)) = reg(&frame, slot.register).cloned()
                        else {
                            return Err("missing vector for Sail output".into());
                        };
                        let target = vector
                            .get_mut(index)
                            .ok_or("short vector for Sail output")?;
                        *target = substitute_value(value, &values)?;
                        frame
                            .regs_mut()
                            .assign(slot.register, Value::Vector(vector), shared);
                    }
                }
                Ok(Some(ReplayedExit::Finished(Ok((Value::Unit, frame)))))
            })();
            let outcome = match outcome {
                Ok(Some(outcome)) => outcome,
                Ok(None) => continue,
                Err(detail) => ReplayedExit::Incomplete(detail),
            };
            results.push(consume(exit_index, outcome, &checkpoints, &mut solver));
        }
        Ok((results, checkpoints))
    }
}

/// Interpret the array operations of the fixed relation over the arrival's
/// Sail storage. Indices retain the relation's full width and current guard.
fn evaluate(
    expression: &Exp<Sym>,
    values: &HashMap<Sym, Value>,
    solver: &mut Solver<B129>,
    frame: &mut Frame<'_>,
    loc: SourceLoc,
) -> Result<Value, String> {
    let location = |array: &Exp<Sym>, index: &Exp<Sym>, solver: &mut Solver<B129>| {
        let Exp::Var(array) = array else {
            return Err("expected a named Isla storage operand".to_string());
        };
        let value = values.get(array).ok_or("missing Isla storage binding")?;
        let Value::Vector(bytes) = value else {
            return Err("Isla storage binding is not a Sail vector".into());
        };
        let index = match substitute(index, values)? {
            Exp::Bits64(bits) => Value::I128(i128::from(bits.lower_u64())),
            Exp::Bits(bits) => Value::I128(i128_from_bits(&bits)),
            Exp::Var(symbol) => Value::Symbolic(symbol),
            expr => Value::Symbolic(solver.define_const(expr, loc)),
        };
        if let Value::I128(i) = index
            && usize::try_from(i).ok().is_none_or(|i| i >= bytes.len())
        {
            return Err("Isla relation index outside its Sail vector".into());
        }
        Ok((value.clone(), index))
    };
    match expression {
        Exp::Select(array, index) => {
            let (value, index) = location(array, index, solver)?;
            storage::read(value, index, solver, loc).map_err(|error| error.to_string())
        }
        Exp::Store(array, index, byte) => {
            let (value, index) = location(array, index, solver)?;
            let byte = scalar(substitute(byte, values)?, solver, loc)?;
            storage::write(vec![value, index, byte], solver, frame, loc)
                .map_err(|error| error.to_string())
        }
        _ => scalar(substitute(expression, values)?, solver, loc),
    }
}

fn scalar(expr: Exp<Sym>, solver: &mut Solver<B129>, loc: SourceLoc) -> Result<Value, String> {
    Ok(match expr {
        Exp::Bits64(bits) => Value::Bits(B129::new(bits.lower_u64(), bits.len())),
        Exp::Bits(ref bits) if bits.len() <= 129 => {
            Value::Bits(wide_bits(bits).ok_or("invalid bitvector")?)
        }
        Exp::Bool(value) => Value::Bool(value),
        Exp::Var(native) => Value::Symbolic(native),
        expr => Value::Symbolic(solver.define_const(expr, loc)),
    })
}

impl Slot {
    fn read<'f>(self, frame: &'f Frame<'_>) -> Result<&'f Value, String> {
        let value = reg(frame, self.register).ok_or("missing Sail relation input")?;
        self.select(value)
    }

    pub(super) fn select(self, value: &Value) -> Result<&Value, String> {
        match self.index {
            None => Ok(value),
            Some(index) => match value {
                Value::Vector(values) => values
                    .get(index)
                    .ok_or("short Sail relation input vector".into()),
                _ => Err("Sail relation input is not a vector".into()),
            },
        }
    }
}

fn substitute(expression: &Exp<Sym>, values: &HashMap<Sym, Value>) -> Result<Exp<Sym>, String> {
    let mut result = expression.map_var(&mut |symbol: &Sym| {
        relation::value_smt(
            values
                .get(symbol)
                .ok_or_else(|| format!("unbound local variable {symbol}"))?,
        )
    })?;
    result.modify(&mut |term| match term {
        Exp::Bvadd(left, right) | Exp::Bvsub(left, right) => {
            let (Some(left), Some(right)) = (literal(left), literal(right)) else {
                return;
            };
            let value = if matches!(term, Exp::Bvadd(..)) {
                left + right
            } else {
                left - right
            };
            *term = relation::value_smt(&Value::Bits(value)).expect("concrete bitvector");
        }
        Exp::Concat(left, right) => {
            if let Some(value) = literal(left).and_then(|left| left.append(literal(right)?)) {
                *term = relation::value_smt(&Value::Bits(value)).expect("concrete bitvector");
            }
        }
        Exp::Extract(..) | Exp::ZeroExtend(..) | Exp::SignExtend(..) => {
            *term = std::mem::replace(term, Exp::Bool(false)).eval();
        }
        _ => {}
    });
    Ok(result.eval())
}

fn literal(expression: &Exp<Sym>) -> Option<B129> {
    match expression {
        Exp::Bits64(bits) => Some(B129::new(bits.lower_u64(), bits.len())),
        Exp::Bits(bits) => wide_bits(bits),
        _ => None,
    }
}

fn wide_bits(bits: &[bool]) -> Option<B129> {
    let mut encoded = String::from("#b");
    encoded.extend(bits.iter().rev().map(|&bit| if bit { '1' } else { '0' }));
    B129::from_str(&encoded)
}

fn substitute_value(value: &Value, bindings: &HashMap<Sym, Value>) -> Result<Value, String> {
    Ok(match value {
        Value::Symbolic(symbol) => bindings
            .get(symbol)
            .cloned()
            .ok_or_else(|| format!("unbound local variable {symbol}"))?,
        Value::Vector(values) => Value::Vector(
            values
                .iter()
                .map(|value| substitute_value(value, bindings))
                .collect::<Result<_, _>>()?,
        ),
        Value::List(values) => Value::List(
            values
                .iter()
                .map(|value| substitute_value(value, bindings))
                .collect::<Result<_, _>>()?,
        ),
        Value::Struct(fields) => Value::Struct(
            fields
                .iter()
                .map(|(&field, value)| Ok((field, substitute_value(value, bindings)?)))
                .collect::<Result<_, String>>()?,
        ),
        Value::Ctor(ctor, body) => Value::Ctor(*ctor, Box::new(substitute_value(body, bindings)?)),
        Value::MixedBits(segments) => {
            let mut parts = Vec::new();
            for segment in segments {
                match substitute_value(&Value::from(segment), bindings)? {
                    Value::Symbolic(symbol) => parts.push(BitsSegment::Symbolic(symbol)),
                    Value::Bits(bits) => parts.push(BitsSegment::Concrete(bits)),
                    Value::MixedBits(more) => parts.extend(more),
                    _ => return Err("invalid bitvector binding".into()),
                }
            }
            Value::MixedBits(parts)
        }
        Value::SymbolicCtor(..) => return Err("symbolic constructor in fixed XDP relation".into()),
        value => value.clone(),
    })
}
