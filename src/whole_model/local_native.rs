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

#[path = "local_native/trace.rs"]
mod trace;

/// One formal location in the Sail register ABI. Arrays describe storage
/// values before or after their guarded native Select/Store operations.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Slot {
    pub register: Name,
    pub index: Option<usize>,
    pub width: u32,
    pub array: bool,
}

/// Corresponds to Xdp_stop in the environment and the instruction adapter.
pub(super) fn refusal_reason(status: u64) -> Option<&'static str> {
    Some(match status {
        0x05 => "unsupported or illegal instruction result",
        0x10 => "ISA mismatch",
        0x11 => "read of an uninitialized or clobbered register",
        0x12 => "write to the XDP frame pointer",
        0x13 => "EXIT with uninitialized R0",
        0x14 => "unsupported helper kind or ID",
        0x15 => "uninitialized helper argument register",
        0x16 => "missing map or mismatched handle",
        0x17 => "packet too short for the lookup key",
        0x20 => "unsupported memory request kind or width",
        0x21 => "missing or unauthorized object binding",
        0x22 => "packet address outside the allocation",
        0x23 => "context range or write permission violation",
        0x24 => "invalid XDP stack frame or range",
        0x25 => "read-only object range or write permission violation",
        0x26 => "invalid map value reference or range",
        0x27 => "memory address wrapped at the instruction displacement",
        _ => return None,
    })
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
    pub disposition: Option<u8>,
    pub memory: Option<NativeMemory>,
    pub candidates: Vec<NativeCandidate>,
    pub(super) markers: Vec<NativeMarker>,
    events: Vec<usize>,
    frame_writes: BTreeMap<Name, Value>,
}

/// An action at its own native prefix. A register marker identifies an
/// environment result. Memory actions use the native request itself.
pub struct NativeCandidate {
    pub kind: &'static str,
    pub ordinal: usize,
    pub prefix_definitions: usize,
    pub payload: Value,
    pub marker: Option<Name>,
    pub key: Option<MemoryKey>,
    pub hit: Option<bool>,
}

pub(super) struct NativeMarker {
    pub event: usize,
    pub observation: Option<usize>,
    pub key: Option<MemoryKey>,
    pub helper_key: bool,
    pub hit: Option<bool>,
    payload: Value,
}

pub(super) type PrefixCheckpoints = BTreeMap<usize, (Checkpoint<B129>, Value)>;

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
    pub address: Value,
    pub value: Value,
    /// For a helper dereference this identifies the map consuming `value`
    /// as its business key. `key` still locates the original buffer.
    pub lookup_map: Option<u64>,
}

impl NativeExit {
    /// Platform refusal is unresolved, distinct from an original runtime fault.
    pub fn refusal_reason(&self) -> Option<&'static str> {
        refusal_reason(self.disposition?.into())
    }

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
    /// All register bindings and the persistent stack spill chain at entry.
    /// This is a structured environment operand, independent of the GPR bits.
    Provenance,
    Frame(Slot),
    Lookup {
        slot: Slot,
        pointer: LookupOperand,
    },
}

impl InputOperand {
    pub fn slot(self) -> Option<Slot> {
        match self {
            Self::Provenance => None,
            Self::Frame(slot) | Self::Lookup { slot, .. } => Some(slot),
        }
    }

    fn inherited(self, written: &BTreeSet<Slot>) -> bool {
        match self {
            Self::Provenance => false,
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

/// A PC fixes the linked instruction within one capture. The prepared object
/// tag selects its interface. Rebind the operands and replay every exit on
/// each visit, even when the same PC and tag recur.
pub(super) struct RelationCache<'a> {
    template: Frame<'a>,
    relations: BTreeMap<(u64, u64), Arc<NativeRelation>>,
}

impl<'a> RelationCache<'a> {
    pub(super) fn new(template: &Frame<'a>) -> Self {
        Self {
            template: unfreeze_frame(&freeze_frame(template)),
            relations: BTreeMap::new(),
        }
    }

    #[cfg(test)]
    pub(super) fn compiled_cases(&self) -> impl Iterator<Item = (u64, u64)> + '_ {
        self.relations
            .iter()
            .flat_map(|(&(pc, _), relation)| relation.cases.keys().map(move |&tag| (pc, tag)))
    }

    pub(super) fn get(&self, choice: &FactorChoice) -> Option<&Arc<NativeRelation>> {
        self.relations.get(&(choice.pc, choice.case))
    }

    pub(super) fn resolve(
        &mut self,
        shared: &State<'a>,
        task: &TaskState<B129>,
        input: &MachineState<'a>,
        pc: u64,
        word: u64,
        arguments: &[Value],
    ) -> Result<&NativeRelation, String> {
        use std::collections::btree_map::Entry;
        let tag = NativeRelation::tag(shared, input)?;
        let relation = match self.relations.entry((pc, tag)) {
            Entry::Occupied(entry) => entry.into_mut(),
            Entry::Vacant(entry) => entry.insert(NativeRelation::compile(
                shared,
                &self.template,
                task,
                pc,
                word,
                Some(tag),
                arguments,
            )?),
        };
        Ok(relation)
    }
}

impl NativeRelation {
    fn tag(shared: &State<'_>, input: &MachineState<'_>) -> Result<u64, String> {
        reg(&input.frame, name(shared, "xdp_ebpf_object")?)
            .and_then(as_u64)
            .ok_or_else(|| "missing prepared XDP object tag".into())
    }

    pub(super) fn compile<'a>(
        shared: &State<'a>,
        template: &Frame<'a>,
        task: &TaskState<B129>,
        address: u64,
        word: u64,
        selected: Option<u64>,
        arguments: &[Value],
    ) -> Result<Arc<Self>, String> {
        use ebpf::{Direction, ObjectId::*};
        let selector = ebpf::AccessRule::decode(word);
        let objects: &[ebpf::ObjectId] = match selector {
            Some(rule) if rule.direction == Direction::LookupKey => {
                &[Packet, Stack, ReadOnly, MapValue(0)]
            }
            Some(_) => &[Packet, Context, Stack, ReadOnly, MapValue(0)],
            None => &[],
        };
        // A request still occurs when no supported map/key binding exists.
        let unbound = selector.is_none_or(|rule| rule.direction == Direction::LookupKey);
        let cases = objects
            .iter()
            .map(|object| object.tag())
            .chain(unbound.then_some(0))
            .filter(|&tag| selected.is_none_or(|requested| requested == tag))
            .map(|tag| {
                Ok((
                    tag,
                    NativeCase::compile(
                        shared, template, task, address, word, tag, selector, arguments,
                    )?,
                ))
            })
            .collect::<Result<_, String>>()?;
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
        let tag = Self::tag(shared, input)?;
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
        let pc = name(shared, "xdp_pc")?;
        let status = name(shared, "xdp_status")?;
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
        let mut arrays: Vec<_> = crate::model::memory::xdp_array(tag)?.into_iter().collect();
        if tag == 3 {
            arrays.push(("xdp_stack_initialized", 1));
        }
        if word as u8 == 0x85 && tag != 3 {
            arrays.push(("xdp_stack", 8));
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
            1 => &[("xdp_len", 64)],
            5 => &[("xdp_ebpf_map_pointer", 64)],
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
        // The pointer is an input to Sail's bounds check. The business
        // key is a projection operand bound from that same lookup.
        let business_key = if tag == 5 {
            Some(declare(
                name(shared, ebpf::LOOKUP_KEY)?,
                None,
                32,
                Ty::BitVec(32),
            ))
        } else {
            None
        };
        crate::model::memory::install_xdp(shared, &mut frame, tag)?;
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
                let mut callbacks = trace::Callbacks::new(&trace);
                let mut definitions = Vec::new();
                let mut registers = BTreeSet::new();
                let mut written_gprs = BTreeSet::new();
                let mut executing = false;
                let mut loaded = false;
                let mut events = Vec::new();
                let mut used_inputs = Default::default();
                let mut frame_writes = BTreeMap::new();
                let mut actions = trace::Actions::new(business_key.clone());
                for &raw in trace.iter().rev() {
                    let Some(event) = callbacks.normalize(raw)? else {
                        continue;
                    };
                    match event.as_ref() {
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
                        Event::ReadReg(register, _, value)
                            if executing && architectural_gprs.contains_key(register) =>
                        {
                            value.collect_symbolic_variables(&mut used_inputs);
                            continue;
                        }
                        Event::WriteReg(register, path, value) => {
                            registers.insert(*register);
                            if *register == observe_gprs {
                                executing = *value == Value::Bool(true);
                                loaded |= executing;
                            }
                            if loaded && let Some(&index) = architectural_gprs.get(register) {
                                // Includes the helper return after execute has finished.
                                written_gprs.insert(index);
                            }
                            if !shared.symtab.to_str(*register).starts_with("zxdp_")
                                || *register == gprs
                            {
                                continue;
                            }
                            if path.is_empty() {
                                // The callback records the committed array here. It
                                // cannot assign a register in Isla's calling frame.
                                frame_writes.insert(*register, value.clone());
                                if *register == status && as_u64(value) == Some(1) {
                                    // The adapter accepts Program_Exit only for a valid
                                    // R0. This projection belongs to that prefix alone.
                                    let r0 = Slot {
                                        register: gprs,
                                        index: Some(0),
                                        width: 64,
                                        array: false,
                                    };
                                    let input = inputs[&r0];
                                    let action = solver.fresh();
                                    let definition = Def::DefineConst(
                                        action,
                                        Exp::ZeroExtend(
                                            32,
                                            Box::new(Exp::Extract(
                                                31,
                                                0,
                                                Box::new(Exp::Var(input)),
                                            )),
                                        ),
                                    );
                                    used_inputs.insert(input);
                                    events.push(trace_events.len());
                                    trace_events.push(Event::Smt(
                                        definition.clone(),
                                        Default::default(),
                                        SourceLoc::unknown(),
                                    ));
                                    definitions.push(definition);
                                    actions.finish = Some(Value::Symbolic(action));
                                }
                            }
                            value.collect_symbolic_variables(&mut used_inputs);
                        }
                        Event::Function { name, .. }
                            if matches!(
                                shared.symtab.to_str(*name),
                                "zfinish_jmp_cmp" | "zjump_by_off16"
                            ) => {}
                        Event::ReadMem { .. } | Event::WriteMem { .. } => {
                            event.collect_memory_symbolic_variables(&mut used_inputs);
                        }
                        _ => continue,
                    }
                    // Siblings inherited from an Isla fork share event identity.
                    // Keep checkpoints alive until all of these IDs are interned.
                    let id = *event_ids.entry(std::ptr::from_ref(raw)).or_insert_with(|| {
                        let id = trace_events.len();
                        trace_events.push(event.into_owned());
                        id
                    });
                    events.push(id);
                    actions.record(
                        id,
                        &trace_events[id],
                        definitions.len(),
                        shared,
                        &frame,
                        tag,
                        selector,
                    )?;
                }
                retained.push(end);
                if actions.call {
                    // The request retains its pre-call evidence even when the
                    // environment subsequently rejects the handle or key.
                    let stack = name(shared, "xdp_stack")?;
                    for (slot, &symbol) in &inputs {
                        if slot.register == stack || matches!(slot.index, Some(1..=5 | 10)) {
                            used_inputs.insert(symbol);
                        }
                    }
                }
                if let Some(memory) = &actions.memory
                    && let LogicalObject::MapValue { business_key, .. } = &memory.key.object
                {
                    business_key.collect_symbolic_variables(&mut used_inputs);
                }

                let mut writes = BTreeMap::new();
                let mut target = None;
                let mut disposition = None;
                let fault = match outcome {
                    Ok((Value::Unit, after)) => {
                        target = reg(&after, pc).and_then(as_u64);
                        disposition = reg(&after, status)
                            .and_then(as_u64)
                            .and_then(|status| u8::try_from(status).ok());
                        let saved = registers.remove(&gprs);
                        for register in registers {
                            // A dirty source is detected after execute, before
                            // save_ebpf_state. The destination's tentative
                            // dirty-bit clear must not outlive its GPR write.
                            if architectural_gprs.contains_key(&register)
                                || (register == dirty && !saved)
                            {
                                continue;
                            }
                            if let std::collections::btree_map::Entry::Vacant(entry) =
                                frame_writes.entry(register)
                            {
                                let value =
                                    reg(&after, register).ok_or("missing written Sail register")?;
                                value.collect_symbolic_variables(&mut used_inputs);
                                entry.insert(value.clone());
                            }
                        }
                        for (&slot, &symbol) in &inputs {
                            let value = if let Some(index) = slot.index {
                                if !saved || !written_gprs.contains(&index) {
                                    continue;
                                }
                                slot.read(&after)?
                            } else {
                                let Some(value) = frame_writes.get(&slot.register) else {
                                    continue;
                                };
                                if value == &Value::Symbolic(symbol) {
                                    continue;
                                }
                                value
                            };
                            value.collect_symbolic_variables(&mut used_inputs);
                            writes.insert(slot, value.clone());
                        }
                        for (entity, width) in [
                            ("xdp_last_map_key", 32),
                            ("xdp_last_map_hit", 1),
                            ("xdp_last_map_ptr", 64),
                        ] {
                            let register = name(shared, entity)?;
                            if let Some(value) = frame_writes.get(&register) {
                                writes.insert(
                                    Slot {
                                        register,
                                        index: None,
                                        width,
                                        array: false,
                                    },
                                    value.clone(),
                                );
                            }
                        }
                        after.get_exception().map(|(value, loc)| {
                            format!("model exception at {loc}: {}", value.to_string(shared))
                        })
                    }
                    Ok(_) => Some("xdp_step did not return unit".into()),
                    Err(detail) => Some(detail),
                };
                let trace::Actions {
                    memory,
                    candidates,
                    markers,
                    ..
                } = actions;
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
                    disposition,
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
                (ebpf::LOOKUP_KEY, LookupField::BusinessKey),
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
                if let Some(reaching) =
                    reaching.filter(|reaching| operand.inherited(reaching.written))
                {
                    return Ok((symbol, reaching.value(operand)?));
                }
                let value = match operand {
                    InputOperand::Provenance => {
                        return Err("structured binding used as a Sail value".into());
                    }
                    InputOperand::Frame(slot) => slot.read(&input.frame)?,
                    InputOperand::Lookup { pointer, .. } => pointer
                        .value(input.provenance.as_ref())
                        .ok_or("map value operand has no reaching lookup")?,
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
                        Event::Smt(Def::DefineEnum(name, size), ..) => {
                            solver.get_enum(*name, *size);
                        }
                        Event::WriteReg(register, accessors, value) => {
                            solver.add_event(Event::WriteReg(
                                *register,
                                accessors.clone(),
                                substitute_value(value, &values)?,
                            ))
                        }
                        Event::Function { .. } => solver.add_event(event.clone()),
                        Event::ReadMem { .. } | Event::WriteMem { .. } => {
                            trace::replay_memory(event, &values, &mut solver)?;
                        }
                        _ => unreachable!("invalid event in compiled XDP trace"),
                    }
                    if self.shared_prefixes.contains(&id) {
                        prefixes.insert(id, (smt::checkpoint(&mut solver), values.clone()));
                    }
                    if let Some(marker) = exit.markers.iter().find(|marker| marker.event == id) {
                        let payload = substitute_value(&marker.payload, &values)?;
                        checkpoints
                            .entry(id)
                            .or_insert_with(|| (smt::checkpoint(&mut solver), payload));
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
