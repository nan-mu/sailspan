//! Isla relations over a formal XDP frame, independent of any arrival.
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;

use isla_lib::{
    executor::{freeze_frame, unfreeze_frame},
    smt::{Sym, smtlib::Def},
};

use super::*;
use crate::whole_model::ebpf;

#[path = "local_native/formals.rs"]
mod formals;
#[path = "local_native/trace.rs"]
mod trace;
pub(in crate::whole_model) use formals::Formals;
#[path = "local_native/compile.rs"]
mod compile;
#[path = "local_native/contracts.rs"]
mod contracts;
#[path = "local_native/execution.rs"]
mod execution;
pub use execution::NativeCut;
#[path = "local_native/ground.rs"]
mod ground;
#[path = "local_native/replay.rs"]
mod replay;
pub(super) use replay::Replay;
#[path = "local_native/locations.rs"]
mod locations;
#[path = "local_native/request.rs"]
mod request;
pub(super) use locations::Roles;
pub use locations::{NativeRequest, Phase, RegisterAccess, RegisterUse, VectorItem};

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
#[derive(Clone)]
pub struct NativeExit {
    /// Additional projections describe outcomes of the same physical call.
    /// The arrival executes only its primary and selects the resolved postcondition.
    pub(super) projection: Option<usize>,
    pub(super) effects: BTreeMap<Slot, smt::smtlib::Exp<Sym>>,
    /// Local declarations and event positions are only meaningful in
    /// this alternative of this preparation, even on a reused model.
    pub(in crate::whole_model) scope: usize,
    pub origin: NativeCut,
    pub definitions: Vec<Def>,
    /// Entry names referenced by this slice of replay equations. A name
    /// may be reused through multiple copies of a register.
    pub reads: BTreeMap<Slot, Sym>,
    /// Values at this instruction, including concrete and previously
    /// defined intermediates. The individual accesses are in origin.
    pub operands: BTreeMap<Slot, Value>,
    pub writes: BTreeMap<Slot, Value>,
    pub target: Option<u64>,
    pub taken: Option<bool>,
    pub fault: Option<String>,
    pub disposition: Option<u8>,
    pub memory: Option<NativeMemory>,
    /// Map instance in scope for a flat access. The object itself is unknown.
    pub deferred: Option<u64>,
    pub candidates: Vec<NativeCandidate>,
    pub(in crate::whole_model) markers: Vec<NativeMarker>,
    first_marker: Option<usize>,
    pub(in crate::whole_model) events: Vec<usize>,
    pub(in crate::whole_model) frame_writes: BTreeMap<Name, Value>,
    /// Reads specialized to the native initialization and machine profile.
    /// The initialized hardware and bound site must agree at application.
    pub profile: Profile,
}

/// An action at its own native prefix. A register marker identifies an
/// environment result. Memory actions use the native request itself.
#[derive(Default, Clone)]
pub struct Profile {
    pub required: BTreeMap<Name, Value>,
    pub initialized: BTreeSet<Name>,
}

#[derive(Clone)]
pub struct NativeCandidate {
    /// Event in this local alternative at the observation cutoff.
    pub event: usize,
    pub kind: &'static str,
    pub ordinal: usize,
    pub prefix_definitions: usize,
    pub payload: Value,
    pub marker: Option<Name>,
    pub key: Option<MemoryKey>,
    pub hit: Option<bool>,
}

#[derive(Clone)]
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
    pub sole: Option<FactorChoice>,
    pub outputs: Vec<T>,
    pub case: &'a NativeCase,
    pub checkpoints: PrefixCheckpoints,
}

/// A continuation is only valid inside the segment in which the symbols
/// were declared. Never re-read an entry slot to interpret a retained value.
pub(super) struct Cursor {
    pub choice: FactorChoice,
    pub bindings: Arc<HashMap<Sym, Value>>,
}

pub(super) enum ReplayedExit<'a> {
    Finished(Result<Box<Frame<'a>>, String>, Arc<HashMap<Sym, Value>>),
    Incomplete(String),
}

/// A successful access to a logical interval, under the exit's native guard.
#[derive(Clone)]
pub struct NativeMemory {
    pub key: MemoryKey,
    pub rule: Option<ebpf::AccessRule>,
    pub direction: Direction,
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
                matches!(
                    slot.read(frame),
                    Ok(Value::Symbolic(_) | Value::Bits(_) | Value::Bool(_) | Value::Vector(_))
                )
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
    fn output_expression(&self, slot: Slot) -> Option<smt::smtlib::Exp<Sym>> {
        self.effects
            .get(&slot)
            .cloned()
            .or_else(|| crate::relation::value_smt(self.writes.get(&slot)?).ok())
    }
    fn inputs(&self) -> &BTreeMap<Slot, Sym> {
        &self.reads
    }
    fn free_inputs(&self, expression: &isla_lib::smt::smtlib::Exp<Sym>) -> Option<BTreeSet<Slot>> {
        use isla_lib::smt::smtlib::Exp;
        let mut needed = expression.variables();
        let mut callbacks = HashSet::new();
        for event in self.origin.prefix().rev() {
            match event {
                Event::ReadMem {
                    value: Value::Symbolic(symbol),
                    ..
                }
                | Event::WriteMem { value: symbol, .. } => {
                    callbacks.insert(*symbol);
                }
                Event::Smt(Def::DefineConst(name, term), ..) if needed.remove(name) => {
                    needed.extend(term.variables())
                }
                Event::Smt(Def::Assert(Exp::Eq(left, right)), ..) => {
                    if let Exp::Var(name) = &**left
                        && callbacks.remove(name)
                        && needed.remove(name)
                    {
                        needed.extend(right.variables());
                    }
                }
                _ => {}
            }
        }
        let inputs = self
            .origin
            .formal_inputs()
            .iter()
            .filter_map(|(&slot, id)| needed.remove(id).then_some(slot))
            .collect();
        needed.is_empty().then_some(inputs)
    }
    fn outputs(&self) -> &BTreeMap<Slot, Value> {
        &self.writes
    }
    fn definitions(&self) -> impl DoubleEndedIterator<Item = &Def> {
        self.definitions.iter()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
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
    /// Optional 4-byte alignment preconditions on block-entry RV32 registers.
    /// Reused only when UNSAT(reg[1..0] != 0) holds on the incoming arrival;
    /// otherwise arrival falls back lazily to an unspecialized single step.
    pub aligned_regs: BTreeSet<Name>,
    /// Optional block-entry precondition that `(rv32_dirty_gprs & mask) == 0`.
    /// Reused only when incoming `rv32_dirty_gprs` satisfies the mask check;
    /// otherwise arrival falls back lazily to an unspecialized single step.
    pub clean_dirty_mask: u32,
}

pub struct NativeCase {
    pub inputs: BTreeSet<Slot>,
    pub exits: Vec<NativeExit>,
    pub lookup_operands: BTreeMap<Slot, LookupOperand>,
    register_names: BTreeMap<Name, String>,
    events: Vec<Event<B129>>,
    shared_prefixes: BTreeSet<usize>,
    register_cuts: BTreeSet<usize>,
}

#[derive(Clone, Copy)]
pub(super) enum Environment<'a, 's, 'ir> {
    Physical(&'a rv32::Engine<'s, 'ir>),
    Typed(&'a ebpf::Prepared, &'a State<'ir>, u64),
}
impl<'ir> Environment<'_, '_, 'ir> {
    fn ports(self) -> (&'static str, &'static str) {
        match self {
            Self::Physical(_) => ("rv32_call_boundary", "rv32_helper_result"),
            Self::Typed(..) => ("ebpf_call_boundary", "ebpf_helper_result"),
        }
    }
    #[allow(clippy::too_many_arguments)]
    fn resolve(
        self,
        pc: u64,
        input: &MachineState<'ir>,
        frame: &mut Frame<'ir>,
        solver: &mut Solver<B129>,
        entities: &inference::Entities,
        capture: &mut crate::whole_model::xdp::Capture,
        pending: &mut crate::whole_model::xdp::Branches,
        events: &[&Event<B129>],
    ) -> Result<(), String> {
        use crate::whole_model::xdp;
        match self {
            Self::Physical(engine) => rv32::runtime::resolve(
                engine, pc, input, frame, solver, entities, capture, pending, events,
            ),
            Self::Typed(prepared, shared, file_offset) => {
                let top = reg(&input.frame, name(shared, "xdp_stack_top")?)
                    .and_then(as_u64)
                    .ok_or("missing stack top")?;
                let request = events
                    .first()
                    .map(|event| ebpf::runtime::request(shared, event, top))
                    .transpose()?;
                let site = xdp::Site {
                    shared,
                    event: events.first().copied(),
                    file_offset,
                    stack_pointer: None,
                    dirty_top: bv(0, 64),
                    authority: Some(prepared),
                    provenance: input.provenance.as_ref(),
                };
                xdp::resolve(
                    site, pc, input, frame, solver, entities, capture, pending, request,
                )
            }
        }
    }
}

impl NativeRelation {
    pub(super) fn compile(
        evaluator: &Evaluator<'_, '_>,
        step: inference::SailInstruction,
        conditional: bool,
        selector: Option<ebpf::AccessRule>,
        notify: &mut dyn FnMut(inference::PreparationEvent),
    ) -> Result<Arc<Self>, String> {
        let selectors = selector.map(|r| (step.pc, r)).into_iter().collect();
        Self::compile_block(evaluator, &[step], &selectors, conditional, notify)?
            .pop()
            .ok_or("no native control result".into())
    }

    pub(super) fn apply<'a, T>(
        &self,
        pc: u64,
        replay: &mut Replay<'_>,
        shared: &State<'a>,
        input: &MachineState<'a>,
        reaching: Option<ReachingInputs<'_>>,
        environment: Option<(Environment<'_, '_, 'a>, &inference::Entities)>,
        mut consume: impl FnMut(
            FactorChoice,
            ReplayedExit<'a>,
            &NativeExit,
            &PrefixCheckpoints,
            &mut Solver<B129>,
            &mut Option<Checkpoint<B129>>,
            crate::whole_model::xdp::Capture,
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
        let reaching = reaching.map(|mut r| {
            r.sole = r.sole.filter(|f| {
                f.pc == pc
                    && f.case == tag
                    && case
                        .exits
                        .get(f.exit)
                        .is_some_and(|e| e.origin.parent == r.cursor.map(|c| c.choice))
            });
            r
        });
        let (outputs, checkpoints) = case.apply(
            replay,
            shared,
            input,
            reaching,
            environment,
            |exit, outcome, checkpoints, solver, cut, capture| {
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
                    cut,
                    capture,
                )
            },
        )?;
        Ok(NativeReplay {
            sole: reaching.and_then(|r| r.sole),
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

    pub fn entity(&self, slot: Slot) -> Option<&str> {
        self.register_names.get(&slot.register).map(String::as_str)
    }

    /// A request is emitted before its successful key read. Locate that
    /// read by the callback or by the model's actual key publication.
    pub(in crate::whole_model) fn key_marker(&self, exit: &NativeExit) -> Option<(usize, usize)> {
        let ports = &exit.origin.declarations.checked().ok()?.ports;
        let read = exit.markers.iter().find(|m| m.helper_key).map(|m| m.event);
        let mut defs = 0;
        for &id in &exit.events {
            let e = &self.events[id];
            if let Event::Smt(..) = e {
                defs += 1;
            }
            if Some(id) == read
                || matches!(e,Event::WriteReg(r,_,_) if ports.role(*r)==Some(crate::whole_model::architecture::Port::Key))
            {
                return Some((id, defs));
            }
        }
        None
    }

    pub fn input_operand(&self, slot: Slot) -> InputOperand {
        match self.lookup_operands.get(&slot) {
            Some(&pointer) => InputOperand::Lookup { slot, pointer },
            None => InputOperand::Frame(slot),
        }
    }

    pub(super) fn apply<'a, T>(
        &self,
        replay: &mut Replay<'_>,
        shared: &State<'a>,
        input: &MachineState<'a>,
        reaching: Option<ReachingInputs<'_>>,
        environment: Option<(Environment<'_, '_, 'a>, &inference::Entities)>,
        mut consume: impl FnMut(
            usize,
            ReplayedExit<'a>,
            &PrefixCheckpoints,
            &mut Solver<B129>,
            &mut Option<Checkpoint<B129>>,
            crate::whole_model::xdp::Capture,
        ) -> T,
    ) -> Result<(Vec<T>, PrefixCheckpoints), String> {
        let frame = &input.frame;
        let checkpoint = input.checkpoint();
        let cursor = reaching.and_then(|r| r.cursor);
        let parent = cursor.map(|c| c.choice);
        let arms = self.exits.iter().enumerate().filter(|(i, arm)| {
            arm.projection.is_none()
                && arm.origin.parent == parent
                && reaching
                    .and_then(|r| r.sole)
                    .is_none_or(|f| self.exits[f.exit].projection.unwrap_or(f.exit) == *i)
        });
        let mut bindings = cursor.map(|c| (*c.bindings).clone()).unwrap_or_default();
        for &id in arms.clone().flat_map(|(_, e)| &e.profile.initialized) {
            let value = reg(frame, id).ok_or("missing model initialization")?;
            for symbol in value.symbolic_variables() {
                bindings.entry(symbol).or_insert(Value::Symbolic(symbol));
            }
        }
        for (&slot, &symbol) in arms.clone().flat_map(|(_, e)| &e.reads) {
            if let std::collections::hash_map::Entry::Vacant(place) = bindings.entry(symbol) {
                let operand = self.input_operand(slot);
                let value = if slot.index == Some(10)
                    && slot.register == name(shared, "xdp_regs")?
                    && matches!(environment, Some((Environment::Typed(..), _)))
                {
                    slot.read(frame)?
                } else if let Some(reaching) =
                    reaching.filter(|reaching| operand.inherited(reaching.written))
                {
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
                place.insert(value.clone());
            }
        }
        let input_state = input;
        let input = freeze_frame(frame);
        let mut results = Vec::new();
        let mut prefixes = HashMap::new();
        // A platform stop at the request precedes all suffix forks. Its
        // continuation is empty, so publish it once per interned prefix
        // and environment arm, even when several physical exits share it.
        let mut stopped = std::collections::BTreeSet::new();
        let mut checkpoints = PrefixCheckpoints::new();
        let context = std::cell::OnceCell::new();
        let mut ground = arms
            .clone()
            .nth(1)
            .map(|_| ground::Prefix::new(&context, &bindings));
        for (exit_index, exit) in arms {
            if ground
                .as_mut()
                .is_some_and(|p| p.refuted(exit, &self.events).is_some())
            {
                continue;
            }
            let (skip, start, values) = exit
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
            // A flat result is an operand supplied by the arrival. Do not
            // introduce an independent existential and constrain it later:
            // that would make the defining equality a branch predicate.
            let port = environment.and_then(|(engine, _)| name(shared, engine.ports().0).ok());
            let request = environment
                .filter(|_| matches!(exit.disposition, Some(0 | 0x25)))
                .and_then(|_| {
                    exit.events
                        .iter()
                        .enumerate()
                        .find_map(|(i, &id)| match &self.events[id] {
                            Event::ReadMem {
                                value: Value::Symbolic(sym),
                                ..
                            }
                            | Event::WriteMem { value: sym, .. } => Some((i, *sym)),
                            Event::WriteReg(key, ..) if Some(*key) == port => {
                                let result = name(shared, environment?.0.ports().1).ok()?;
                                exit.origin.arguments.iter().find_map(|(slot, &v)| {
                                    (slot.register == result).then_some((i, v))
                                })
                            }
                            _ => None,
                        })
                });
            let mut pending = Vec::new();
            let mut resume_values = None;
            let mut run =
                |solver: &mut Solver<B129>,
                 cut: &mut Option<Checkpoint<B129>>,
                 mut values: HashMap<Sym, Value>,
                 start_at: usize,
                 mut capture: crate::whole_model::xdp::Capture,
                 pending: &mut crate::whole_model::xdp::Branches,
                 resume_values: &mut Option<HashMap<Sym, Value>>| {
                    let mut frame = unfreeze_frame(&input);
                    let outcome = (|| -> Result<Option<ReplayedExit<'a>>, String> {
                        for (index, &id) in exit.events.iter().enumerate().skip(start_at) {
                            let event = &self.events[id];
                            if let Some((at, _)) = request
                                && index > at
                                && matches!(&self.events[exit.events[at]], Event::WriteReg(..))
                            {
                                if let Event::Smt(Def::DefineConst(witness,_),..)=event
                                    && exit.events.iter().any(|&i|matches!(&self.events[i], Event::ReadMem{value:Value::Symbolic(v),..}if v==witness)){
                                    let key=capture.accesses.last().and_then(|a|a.data.clone()).ok_or("helper key not defined")?;
                                    values.insert(*witness,key);
                                    continue;
                                }
                            }
                            if let Some((at, symbol)) = request {
                                if matches!(event,Event::Smt(Def::DeclareConst(s,_) | Def::DefineConst(s,_),..) if *s==symbol)
                                    || matches!(
                                        event,
                                        Event::Smt(
                                            Def::DefineConst(
                                                _,
                                                smt::smtlib::Exp::Store(..)
                                                    | smt::smtlib::Exp::Select(..)
                                            ),
                                            ..
                                        )
                                    )
                                    || matches!(event,Event::WriteReg(id,..) if exit.origin.storage.is_some_and(|(reg,_)|reg==*id))
                                {
                                    continue;
                                }
                                if at == index {
                                    let (engine, entities) = environment.unwrap();
                                    match solver.check_sat(SourceLoc::unknown()) {
                                        SmtResult::Unsat => return Ok(None),
                                        SmtResult::Unknown => {
                                            return Err("unresolved request prefix".into());
                                        }
                                        SmtResult::Sat => (),
                                    }
                                    let mut bound = event.clone();
                                    match &mut bound {
                                        Event::ReadMem { address, .. } => {
                                            *address = substitute_value(address, &values)?
                                        }
                                        Event::WriteMem { address, data, .. } => {
                                            *address = substitute_value(address, &values)?;
                                            *data = substitute_value(data, &values)?;
                                        }
                                        Event::WriteReg(_, _, site) => {
                                            *site = substitute_value(site, &values)?
                                        }
                                        _ => unreachable!(),
                                    }
                                    resume_values.get_or_insert_with(|| values.clone());
                                    let resolved = engine.resolve(
                                        exit.origin.instruction.pc,
                                        input_state,
                                        &mut frame,
                                        solver,
                                        entities,
                                        &mut capture,
                                        pending,
                                        &[&bound],
                                    );
                                    if (resolved.is_err() || capture.fault)
                                        && !stopped.insert((id, capture.decisions.clone()))
                                    {
                                        return Ok(None);
                                    }
                                    resolved?;
                                    if capture.fault {
                                        return Ok(Some(ReplayedExit::Finished(
                                            Ok(Box::new(frame)),
                                            Arc::new(values),
                                        )));
                                    }
                                    values.insert(
                                        symbol,
                                        capture
                                            .result
                                            .take()
                                            .ok_or("missing request definition")?,
                                    );
                                }
                            }
                            // The arrival published the bound memory event at
                            // its own cut, before any consumer of the result.
                            if request.is_some_and(|(at, _)| at == index)
                                && matches!(event, Event::ReadMem { .. } | Event::WriteMem { .. })
                            {
                                continue;
                            }
                            if !local_relation::replay_event(
                                event,
                                &mut values,
                                solver,
                                &mut frame,
                            )? {
                                return Ok(None);
                            }
                            if request.is_none_or(|(at, _)| index < at)
                                && self.shared_prefixes.contains(&id)
                            {
                                prefixes.insert(id, (smt::checkpoint(solver), values.clone()));
                            }
                            // Keep the actual bound prefix at a platform marker. Copying
                            // a compact trace later would create different declarations.
                            if self.register_cuts.contains(&id) {
                                checkpoints
                                    .entry(id)
                                    .or_insert_with(|| (smt::checkpoint(solver), Value::Unit));
                            }
                            if let Some(marker) =
                                exit.markers.iter().find(|marker| marker.event == id)
                            {
                                let payload = substitute_value(&marker.payload, &values)?;
                                checkpoints
                                    .entry(id)
                                    .or_insert_with(|| (smt::checkpoint(solver), payload));
                            }
                        }
                        if let Some(detail) = &exit.fault {
                            return Ok(Some(ReplayedExit::Finished(
                                Err(detail.clone()),
                                Arc::new(values),
                            )));
                        }
                        for (&register, value) in &exit.frame_writes {
                            frame.regs_mut().assign(
                                register,
                                substitute_value(value, &values)?,
                                shared,
                            );
                        }
                        for (&slot, value) in &exit.writes {
                            if slot.array
                                || exit.effects.contains_key(&slot) && slot.index.is_none()
                            {
                                continue;
                            }
                            if slot.index.is_some()
                                || !exit.frame_writes.contains_key(&slot.register)
                            {
                                slot.commit(&mut frame, shared, substitute_value(value, &values)?)?;
                            }
                        }
                        if let Some((engine, entities)) = environment
                            && exit.disposition == Some(1)
                        {
                            engine.resolve(
                                exit.origin.instruction.pc,
                                input_state,
                                &mut frame,
                                solver,
                                entities,
                                &mut capture,
                                pending,
                                &[],
                            )?;
                        }
                        Ok(Some(ReplayedExit::Finished(
                            Ok(Box::new(frame)),
                            Arc::new(values),
                        )))
                    })();
                    let outcome = match outcome {
                        Ok(Some(outcome)) => outcome,
                        Ok(None) => return,
                        Err(detail) => ReplayedExit::Incomplete(detail),
                    };
                    let selected = if matches!(environment, Some((Environment::Typed(..), _))) {
                        self.exits
                            .iter()
                            .position(|item| {
                                item.projection == Some(exit_index)
                                    && (capture.fault && matches!(item.disposition, Some(4 | 10))
                                        || capture.hit == Some(true)
                                            && item
                                                .candidates
                                                .last()
                                                .is_some_and(|c| c.hit == Some(true))
                                        || matches!(&outcome, ReplayedExit::Incomplete(_))
                                            && item.disposition.is_some_and(|n| n >= 0x20))
                            })
                            .unwrap_or(exit_index)
                    } else {
                        exit_index
                    };
                    let outcome = match outcome {
                        ReplayedExit::Incomplete(detail) if selected != exit_index => {
                            ReplayedExit::Finished(Err(detail), Arc::new(HashMap::new()))
                        }
                        other => other,
                    };
                    results.push(consume(
                        selected,
                        outcome,
                        &checkpoints,
                        solver,
                        cut,
                        capture,
                    ));
                };
            replay.apply(start, |solver, cut| {
                run(
                    solver,
                    cut,
                    values,
                    skip,
                    Default::default(),
                    &mut pending,
                    &mut resume_values,
                )
            });
            while let Some((point, guard, prior)) = pending.pop() {
                let before = resume_values.as_ref().unwrap().clone();
                Replay::sibling(point, |s| {
                    s.add(Def::Assert(guard));
                    run(
                        s,
                        &mut None,
                        before,
                        request.unwrap().0,
                        prior,
                        &mut pending,
                        &mut resume_values,
                    );
                });
            }
        }
        Ok((results, checkpoints))
    }
}
