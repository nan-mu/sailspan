//! Isla relations over a formal XDP frame, independent of any arrival.
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;

use isla_lib::{
    executor::{freeze_frame, unfreeze_frame},
    smt::{
        Sym,
        smtlib::{Def, Exp, Ty},
    },
};

use super::*;
use crate::whole_model::ebpf;

#[path = "local_native/trace.rs"]
mod trace;

pub use crate::whole_model::local_relation::Slot;
use crate::whole_model::local_relation::{self, LocalRelation, substitute_value};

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
    pub(in crate::whole_model) markers: Vec<NativeMarker>,
    pub(in crate::whole_model) events: Vec<usize>,
    pub(in crate::whole_model) frame_writes: BTreeMap<Name, Value>,
    /// Reads specialized to the native initialization and machine profile.
    /// All exits must apply at the same arrival, or the live model is used.
    pub profile: Profile,
}

/// An action at its own native prefix. A register marker identifies an
/// environment result. Memory actions use the native request itself.
#[derive(Default)]
pub struct Profile {
    pub required: BTreeMap<Name, Value>,
    pub initialized: BTreeSet<Name>,
    pub lazy: BTreeSet<Name>,
    pub redirected: Option<bool>,
}

pub struct NativeCandidate {
    pub kind: &'static str,
    pub ordinal: usize,
    pub prefix_definitions: usize,
    pub payload: Value,
    pub marker: Option<Name>,
    pub key: Option<MemoryKey>,
    pub hit: Option<bool>,
}

pub(in crate::whole_model) struct NativeMarker {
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
    Finished(Result<Box<Frame<'a>>, String>),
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
    pub(in crate::whole_model) fn accepts(&self, initial: &Frame, frame: &Frame) -> bool {
        let profile = &self.profile;
        profile
            .initialized
            .iter()
            .all(|&id| reg(frame, id) == reg(initial, id))
            && self.reads.keys().all(|slot| {
                profile.lazy.contains(&slot.register)
                    || matches!(slot.read(frame), Ok(Value::Symbolic(_) | Value::Bits(_)))
            })
            && profile
                .required
                .iter()
                .all(|(&key, wanted)| reg(frame, key) == Some(wanted))
    }

    /// Platform refusal is unresolved, distinct from an original runtime fault.
    pub fn refusal_reason(&self) -> Option<&'static str> {
        refusal_reason(self.disposition?.into())
    }
}
impl LocalRelation for NativeExit {
    fn inputs(&self) -> &BTreeMap<Slot, Sym> {
        &self.reads
    }
    fn outputs(&self) -> &BTreeMap<Slot, Value> {
        &self.writes
    }
    fn definitions(&self) -> impl DoubleEndedIterator<Item = &Def> {
        self.definitions.iter()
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
    /// Identity of the GPR carrying the pointer, including the register file.
    pub source: Slot,
    pub field: LookupField,
}

impl LookupOperand {
    pub(super) fn value(self, registers: Option<&Registers>) -> Option<&Value> {
        let Some(ebpf::Register::Pointer(pointer)) =
            registers.and_then(|gprs| gprs.binding(self.source.index?))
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

    pub(super) fn inherited(self, written: &BTreeSet<Slot>) -> bool {
        match self {
            Self::Provenance => false,
            Self::Frame(slot) => !written.contains(&slot),
            Self::Lookup { pointer, .. } => !written.contains(&pointer.source),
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
        step: inference::SailInstruction,
        selector: Option<ebpf::AccessRule>,
        isa: u64,
    ) -> Result<Arc<Self>, String> {
        use ebpf::{Direction, ObjectId::*};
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
            .map(|tag| {
                Ok((
                    tag,
                    NativeCase::compile(shared, template, task, step, tag, selector, isa)?,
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
        let tag = if self.cases.len() == 1 && self.cases.contains_key(&0) {
            0
        } else {
            reg(&input.frame, name(shared, "xdp_ebpf_object")?)
                .and_then(as_u64)
                .ok_or("missing prepared XDP object tag")?
        };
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
    pub fn events<'a>(&'a self, exit: &'a NativeExit) -> impl Iterator<Item = &'a Event<B129>> {
        exit.events.iter().map(|&i| &self.events[i])
    }

    /// Finish a native untagged case. Operand identities and the trace are
    /// those of the model itself. No serialized formulas are introduced.
    pub(in crate::whole_model) fn plain(
        shared: &State<'_>,
        exits: Vec<NativeExit>,
        events: Vec<Event<B129>>,
    ) -> Result<Arc<NativeRelation>, String> {
        local_relation::check_partition(&exits)?;
        let mut inputs = BTreeMap::new();
        for exit in &exits {
            for (&slot, &symbol) in &exit.reads {
                if inputs.insert(slot, symbol).is_some_and(|old| old != symbol) {
                    return Err("inconsistent formal across Sail alternatives".into());
                }
            }
        }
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
        let case = Self {
            inputs,
            exits,
            events,
            register_names,
            lookup_operands: BTreeMap::new(),
            shared_prefixes: BTreeSet::new(),
        };
        Ok(Arc::new(NativeRelation {
            cases: BTreeMap::from([(0, case)]),
        }))
    }

    fn compile<'a>(
        shared: &State<'a>,
        template: &Frame<'a>,
        task: &TaskState<B129>,
        step: inference::SailInstruction,
        tag: u64,
        selector: Option<ebpf::AccessRule>,
        isa: u64,
    ) -> Result<Self, String> {
        let inference::SailInstruction {
            pc: address,
            word,
            extra,
            ..
        } = step;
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
        for (register, width) in arrays {
            let register = name(shared, register)?;
            let ty = Ty::Array(Box::new(Ty::BitVec(128)), Box::new(Ty::BitVec(width)));
            frame
                .regs_mut()
                .assign(register, declare(register, None, width, ty), shared);
        }
        if word as u8 == 0x85
            && reg(template, name(shared, "xdp_map_is_array")?) == Some(&Value::Bool(false))
            && let Some(size) = reg(template, name(shared, "xdp_map_entries")?).and_then(as_u64)
            && size != 0
        {
            // Membership depends on the business keys and presence flags.
            // The entry's value bytes only matter on a subsequent access.
            for (register, width) in [("xdp_map_keys", 32), ("xdp_map_present", 1)] {
                let register = name(shared, register)?;
                let Some(Value::Vector(values)) = reg(template, register) else {
                    return Err("missing hash table vector".into());
                };
                let mut formal = values.clone();
                for (index, element) in formal
                    .get_mut(..size as usize)
                    .ok_or("short hash table vector")?
                    .iter_mut()
                    .enumerate()
                {
                    *element = declare(register, Some(index), width, Ty::BitVec(width));
                }
                frame
                    .regs_mut()
                    .assign(register, Value::Vector(formal), shared);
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
            &[bv(isa, 8), bv(word, 64), bv(extra, 64)],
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
                let mut actions = trace::Actions::new(business_key.clone(), tag, selector);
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
                    actions.record(id, &trace_events[id], definitions.len(), shared, &frame)?;
                }
                retained.push(end);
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
                                if slot.register != gprs || !saved || !written_gprs.contains(&index)
                                {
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
                    profile: Profile::default(),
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
        local_relation::check_partition(&exits)
            .map_err(|e| format!("eBPF step {address:#x} object {tag}: {e}"))?;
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
                    let source = Slot {
                        register: gprs,
                        index: Some(register),
                        width: 64,
                        array: false,
                    };
                    lookup_operands.insert(slot, LookupOperand { source, field });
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
        // A lazy read creates its declaration in this application only.
        // Preserve the common allocation for all sibling alternatives.
        let mut prepared = None;
        if let Some(first) = self.exits.first()
            && !first.profile.lazy.is_empty()
        {
            let mut frame = unfreeze_frame(&freeze_frame(&input.frame));
            let ctx = smt::Context::new(smt::Config::new());
            let mut solver = Solver::from_checkpoint(&ctx, input.checkpoint.clone());
            for id in &first.profile.lazy {
                frame
                    .regs_mut()
                    .get(*id, shared, &mut solver, SourceLoc::unknown())
                    .map_err(|e| e.to_string())?
                    .ok_or("missing lazy Sail register")?;
            }
            prepared = Some((frame, smt::checkpoint(&mut solver)));
        }
        let (frame, checkpoint) = prepared
            .as_ref()
            .map_or((&input.frame, input.checkpoint()), |(frame, checkpoint)| {
                (frame, checkpoint)
            });
        let bindings = self
            .inputs
            .iter()
            .map(|(&slot, &symbol)| {
                let operand = self.input_operand(slot);
                let value = if let Some(reaching) = reaching.filter(|reaching| {
                    operand.inherited(reaching.written)
                        && !self
                            .exits
                            .iter()
                            .any(|e| e.profile.lazy.contains(&slot.register))
                }) {
                    reaching
                        .entry
                        .operand_value(operand)
                        .ok_or("selected instruction operand has no reaching entry value")?
                } else {
                    match operand {
                        InputOperand::Provenance => {
                            return Err("structured binding used as a Sail value".into());
                        }
                        InputOperand::Frame(slot) => slot.read(frame)?,
                        InputOperand::Lookup { pointer, .. } => pointer
                            .value(input.provenance.as_ref())
                            .ok_or("map value operand has no reaching lookup")?,
                    }
                };
                Ok((symbol, value.clone()))
            })
            .collect::<Result<HashMap<_, _>, String>>()?;
        let input = freeze_frame(frame);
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
                    if !local_relation::replay_event(event, &mut values, &mut solver, &mut frame)? {
                        return Ok(None);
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
                    if slot.index.is_some() || !exit.frame_writes.contains_key(&slot.register) {
                        slot.commit(&mut frame, shared, substitute_value(value, &values)?)?;
                    }
                }
                Ok(Some(ReplayedExit::Finished(Ok(Box::new(frame)))))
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
