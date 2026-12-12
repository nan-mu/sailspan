//! Per-history execution of the upstream RV32IMC Sail model.
//!
//! Each call to xdp_step fetches, decodes, executes and retires in Sail.
//! The host supplies the linked bytes at the current PC and retains the
//! resulting Isla frame and SMT checkpoint together across instructions.
use std::collections::BTreeMap;

use isla_lib::{
    bitvector::b129::B129,
    executor::TaskState,
    ir::UVal,
    simplify::{WriteOpts, write_events_with_opts},
    smt::{
        self, Checkpoint, Event, SmtResult, Solver,
        smtlib::{Def, Exp},
    },
    source_loc::SourceLoc,
};
use serde::Serialize;
use sha2::{Digest, Sha256};

pub use super::{Binding, Isa, Limits, MapBinding, MapContract, MapKind};
use super::{
    Frame, InitialMode, State, Value, as_u64, bv, checked_image, helper, image::Image,
    local::PacketRegisters, name, observation, reg, with_initial,
};
use crate::{
    equivalence::{HelperCallSite, Observation, PacketExit},
    model::{collect_model, panic_detail},
    relation::{self, Inputs, Relation, value_expr},
};

mod checkpoint;
mod forest;
mod memory;
pub use forest::*;
pub use memory::{Access, Object};

const IR: &str = include_str!("../../model/rv32-xdp.ir");

#[derive(Debug, Serialize)]
pub struct Trace {
    pub binding: Binding,
    pub limits: Limits,
    pub model_sha256: String,
    pub image_sha256: String,
    pub layout_sha256: Option<String>,
    /// Fetched instructions keyed by their runtime PC. An aligned branch can
    /// start a new instruction at the upper halfword of a prior fetch.
    pub instructions: BTreeMap<u64, Instruction>,
    pub paths: Vec<Path>,
}

#[derive(Debug, Serialize)]
pub struct Instruction {
    pub file_offset: u64,
    pub width: u64,
    /// Little-endian instruction after applying any portable image fixups.
    pub word: u64,
}

#[derive(Debug, Serialize)]
pub struct Path {
    pub steps: Vec<Step>,
    /// Effects observed during a failed step, separate from the completed prefix.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub attempt: Option<Attempt>,
    pub outcome: Outcome,
    /// XDP objects at the end of the recorded prefix, taken from Sail.
    pub state: PacketExit,
    /// All SMT terms in this path share this scope. Scopes are independent
    /// even when sibling histories use the same local variable numbers.
    pub relation: Relation,
}

#[derive(Debug, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Outcome {
    Return { action: String },
    Fault { reason: String },
    Unresolved { pc: u64, reason: String },
}

#[derive(Debug, Serialize)]
pub struct Attempt {
    pub registers: Vec<RegisterAccess>,
    pub guards: Vec<String>,
    pub helper: Option<HelperCallSite>,
}

#[derive(Clone, Debug, Serialize)]
pub struct Step {
    pub pc: u64,
    pub next_pc: String,
    /// Conditions for actual Isla forks in this step, in execution order.
    /// The complete conjunction, including entry assumptions, is in relation.
    pub guards: Vec<String>,
    pub registers: Vec<RegisterAccess>,
    /// Bit i marks x[i] as caller-clobbered after this step.
    pub dirty_gprs: u32,
    /// Data request issued by the instruction itself.
    pub access: Option<Access>,
    /// Dereference by the dispatched helper, independent of instruction loads.
    pub helper_read: Option<Access>,
    pub observations: Vec<Observation>,
    pub helper: Option<HelperCallSite>,
}

#[derive(Clone, Debug, Serialize)]
pub struct RegisterAccess {
    pub index: u8,
    pub write: bool,
    pub value: String,
}

/// Execute a little-endian raw image or a portable XPost image with its layout.
/// Unpinned inputs are symbolic. Budgets leave explicit unresolved prefixes.
pub fn run(
    machine: &[u8],
    layout: Option<&str>,
    binding: &Binding,
    limits: &Limits,
    pins: &BTreeMap<String, u64>,
) -> Result<Trace, String> {
    let ((instructions, mut paths), bindings) =
        execute(machine, layout, binding, limits, pins, walk)?;
    for path in &mut paths {
        bind_pins(&mut path.relation, &bindings);
    }
    let digest = |bytes: &[u8]| format!("{:x}", Sha256::digest(bytes));
    Ok(Trace {
        binding: binding.clone(),
        limits: limits.clone(),
        model_sha256: digest(IR.as_bytes()),
        image_sha256: digest(machine),
        layout_sha256: layout.map(|s| digest(s.as_bytes())),
        instructions,
        paths,
    })
}

fn bind_pins(relation: &mut Relation, (pinned, declarations, conditions): &super::Pins) {
    if !pinned.is_empty() {
        relation.inputs.extend(pinned.clone());
        relation.smtlib.push_str(declarations);
        relation.predicate = format!("(and {}{conditions})", relation.predicate);
    }
}

struct Engine<'s, 'ir> {
    shared: &'s State<'ir>,
    image: &'s Image,
    limits: &'s Limits,
    inputs: &'s Inputs,
    packet: PacketRegisters,
}

fn load(
    machine: &[u8],
    layout: Option<&str>,
    binding: &Binding,
    limits: &Limits,
) -> Result<Image, String> {
    if !matches!(binding.isa, Isa::Rv32) {
        return Err("RV32 execution requires an RV32 binding".into());
    }
    if limits.packet_capacity > super::MAX_PACKET_LENGTH {
        return Err("packet capacity exceeds the Sail model".into());
    }
    checked_image(machine, binding, limits, layout)
}

fn execute<T>(
    machine: &[u8],
    layout: Option<&str>,
    binding: &Binding,
    limits: &Limits,
    pins: &BTreeMap<String, u64>,
    evaluate: impl for<'ir> FnOnce(&Engine<'_, 'ir>, Frame<'ir>, Checkpoint<B129>) -> Result<T, String>
    + std::panic::UnwindSafe,
) -> Result<(T, super::Pins), String> {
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
                let engine = Engine {
                    shared,
                    inputs,
                    image: &image,
                    limits,
                    packet: PacketRegisters::new(shared, limits, inputs, Some(pins))?,
                };
                evaluate(&engine, state.frame, checkpoint)
            },
        )
    })
    .map_err(panic_detail)?
}

fn field<'a>(shared: &State, frame: &'a Frame, id: &str) -> Result<&'a Value, String> {
    reg(frame, name(shared, id)?).ok_or_else(|| format!("missing RV32 register {id}"))
}

pub(super) fn dirty_gprs(shared: &State, frame: &Frame) -> Result<u32, String> {
    as_u64(field(shared, frame, "rv32_dirty_gprs")?)
        .and_then(|mask| u32::try_from(mask).ok())
        .ok_or_else(|| "invalid RV32 caller-save mask".into())
}

fn project(
    shared: &State,
    frame: &Frame,
    pc: u64,
    offset: u64,
    solver: &mut Solver<B129>,
    attempt: &mut Option<Attempt>,
) -> Result<(Step, Option<Outcome>), String> {
    let mut observations = Vec::new();
    let mut outcome = None;
    for id in ["xdp_event", "xdp_event2"] {
        if let Some((event, terminal)) =
            observation(shared, Some(field(shared, frame, id)?), offset)?
        {
            let event = event.render()?;
            if terminal {
                outcome = Some(if event.kind == "finish" {
                    Outcome::Return {
                        action: event.fields["action"].clone(),
                    }
                } else {
                    Outcome::Fault {
                        reason: event.kind.clone(),
                    }
                });
            }
            observations.push(event);
        }
    }
    let mut helper_read = None;
    if let [call, lookup] = observations.as_mut_slice()
        && call.kind == "helper_call"
        && lookup.kind == "map_lookup"
    {
        let site = attempt
            .as_ref()
            .and_then(|a| a.helper.as_ref())
            .ok_or("lookup without a fresh helper request")?;
        let map_read = helper::map_read(shared, frame, offset)?
            .map(|read| read.render())
            .transpose()?;
        helper_read = Some(memory::lookup_key(
            shared,
            frame,
            solver,
            site,
            map_read.as_ref(),
        )?);
        for key in ["map_id", "key"] {
            call.fields.insert(key.into(), lookup.fields[key].clone());
        }
        if let Some(read) = map_read {
            observations.insert(1, read);
        }
    }
    let access = memory::request(shared, frame, solver, &observations)?;
    if let Some(read) = helper_read.as_ref().or(access.as_ref())
        && let Some(event) = read.observation(offset)
    {
        // A helper reads its key between the request and lookup result.
        observations.insert(usize::from(helper_read.is_some()), event);
    }
    let next = field(shared, frame, "xdp_pc")?;
    if as_u64(next).is_none() && outcome.is_none() {
        outcome = Some(Outcome::Unresolved {
            pc,
            reason: "symbolic successor PC".into(),
        });
    }
    let next_pc = value_expr(next)?;
    let Attempt {
        registers,
        guards,
        helper,
    } = attempt.take().ok_or("missing step trace")?;
    Ok((
        Step {
            pc,
            next_pc,
            registers,
            dirty_gprs: dirty_gprs(shared, frame)?,
            guards,
            access,
            helper_read,
            observations,
            helper,
        },
        outcome,
    ))
}

fn registers(shared: &State, frame: &Frame) -> Result<BTreeMap<String, Value>, String> {
    // The upstream register file represents x0 by a Sail let binding.
    let Some(UVal::Init(zero)) = frame.lets().get(&name(shared, "zero_reg")?) else {
        return Err("missing RV32 zero register".into());
    };
    let mut outputs = BTreeMap::from([("x0".into(), zero.clone())]);
    // The backing register file still contains bits for invalid slots.
    // Never export them as established outputs, even on a stopped prefix.
    let dirty = dirty_gprs(shared, frame)?;
    for register in (1..=31)
        .filter(|i| dirty & (1 << i) == 0)
        .map(|i| format!("x{i}"))
        .chain(["PC".into()])
    {
        outputs.insert(register.clone(), field(shared, frame, &register)?.clone());
    }
    Ok(outputs)
}

fn finish(
    packet: &PacketRegisters,
    shared: &State,
    inputs: &Inputs,
    frame: &Frame,
    checkpoint: Checkpoint<B129>,
    steps: Vec<Step>,
    outcome: Outcome,
) -> Result<Path, String> {
    let ctx = smt::Context::new(smt::Config::new());
    let solver = Solver::from_checkpoint(&ctx, checkpoint);
    let outputs = registers(shared, frame)?;
    let relation = relation::capture(shared, &solver, inputs, &outputs)?;
    Ok(Path {
        state: packet.capture(frame)?,
        steps,
        attempt: None,
        outcome,
        relation,
    })
}

struct NativeStep<'ir, T> {
    result: Result<(Frame<'ir>, Step, Option<Outcome>), String>,
    checkpoint: Checkpoint<B129>,
    attempt: Option<Attempt>,
    events: T,
}

impl<'ir> Engine<'_, 'ir> {
    fn fetch(&self, pc: u64, depth: usize) -> Result<&super::image::Instruction, &str> {
        if depth >= self.limits.max_steps {
            return Err("instruction budget exhausted");
        }
        if self.limits.max_paths == 0 {
            return Err("path budget exhausted");
        }
        let insn = self
            .image
            .instructions
            .get(&pc)
            .ok_or("PC outside executable code")?;
        match &insn.unresolved {
            Some(reason) => Err(reason),
            None => Ok(insn),
        }
    }

    /// Inspect each native result before compaction discards instruction-local events.
    fn step<T: Default>(
        &self,
        pc: u64,
        insn: &super::image::Instruction,
        frame: &mut Frame<'ir>,
        checkpoint: Checkpoint<B129>,
        mut observe: impl FnMut(&Frame<'ir>, &Solver<B129>, usize, &mut T) -> Result<(), String>,
    ) -> Result<Vec<NativeStep<'ir, T>>, String> {
        let (shared, image, inputs) = (self.shared, self.image, self.inputs);
        if !image.zero_helper_calls.is_empty() {
            for (id, at) in [
                ("rv32_zero_helper_site", pc),
                ("rv32_zero_helper_upper", pc + 4),
            ] {
                frame.regs_mut().assign(
                    name(shared, id)?,
                    Value::Bool(image.zero_helper_calls.contains(&at)),
                    shared,
                );
            }
        }
        let prefix = checkpoint.trace().as_ref().map_or(0, |t| t.to_vec().len());
        Ok(collect_model(
            shared,
            frame,
            &TaskState::new(),
            checkpoint,
            "xdp_step",
            &[bv(1, 8), bv(insn.word, 64), bv(insn.extra, 64)],
            |result, solver| {
                let result = match solver.check_sat(SourceLoc::unknown()) {
                    SmtResult::Unsat => return None,
                    SmtResult::Unknown => Err("Isla solver returned unknown".into()),
                    SmtResult::Sat => result,
                };
                let mut events = T::default();
                let captured = observe(frame, solver, prefix, &mut events);
                let mut attempt = None;
                let result = (|| {
                    attempt = Some(effects(shared, frame, solver, prefix, insn.file_offset)?);
                    captured?;
                    let (ret, next) = result?;
                    if let Some((value, loc)) = next.get_exception() {
                        return Err(format!(
                            "Sail exception at {loc}: {}",
                            value.to_string(shared)
                        ));
                    }
                    if !matches!(ret, Value::Unit) {
                        return Err("xdp_step did not return unit".into());
                    }
                    let (step, outcome) =
                        project(shared, &next, pc, insn.file_offset, solver, &mut attempt)?;
                    Ok((next, step, outcome))
                })();
                let checkpoint = match &result {
                    Ok((next, ..)) => checkpoint::compact(shared, inputs, next, solver),
                    Err(_) => smt::checkpoint(solver),
                };
                Some(NativeStep {
                    result,
                    checkpoint,
                    attempt,
                    events,
                })
            },
        )?
        .into_iter()
        .flatten()
        .collect())
    }
}

fn walk<'a>(
    engine: &Engine<'_, 'a>,
    frame: Frame<'a>,
    checkpoint: Checkpoint<B129>,
) -> Result<(BTreeMap<u64, Instruction>, Vec<Path>), String> {
    let (packet, shared, inputs, limits) =
        (&engine.packet, engine.shared, engine.inputs, engine.limits);
    let mut instructions = BTreeMap::new();
    let mut paths = Vec::new();
    let mut pending = vec![(frame, checkpoint, Vec::new())];
    while let Some((mut frame, checkpoint, steps)) = pending.pop() {
        let pc = as_u64(field(shared, &frame, "xdp_pc")?).ok_or("non-concrete fetch PC")?;
        let unresolved = |reason: String| Outcome::Unresolved { pc, reason };
        let insn = match engine.fetch(pc, steps.len()) {
            Ok(insn) => insn,
            Err(reason) => {
                paths.push(finish(
                    packet,
                    shared,
                    inputs,
                    &frame,
                    checkpoint,
                    steps,
                    unresolved(reason.into()),
                )?);
                continue;
            }
        };
        instructions.entry(pc).or_insert(Instruction {
            file_offset: insn.file_offset,
            width: insn.extra,
            word: insn.word,
        });
        let results = engine.step(
            pc,
            insn,
            &mut frame,
            checkpoint.clone(),
            |_, _, _, _: &mut ()| Ok(()),
        )?;
        if results.is_empty() || results.len() + paths.len() + pending.len() > limits.max_paths {
            let reason = if results.is_empty() {
                "no feasible Sail successor"
            } else {
                "path budget exhausted"
            };
            paths.push(finish(
                packet,
                shared,
                inputs,
                &frame,
                checkpoint,
                steps,
                unresolved(reason.into()),
            )?);
            continue;
        }
        let mut prefix = Some(steps);
        let n = results.len();
        for (
            i,
            NativeStep {
                result,
                checkpoint,
                attempt,
                ..
            },
        ) in results.into_iter().enumerate()
        {
            let mut steps = if i + 1 == n {
                prefix.take().unwrap()
            } else {
                prefix.as_ref().unwrap().clone()
            };
            match result {
                Ok((next, step, outcome)) => {
                    steps.push(step);
                    if let Some(outcome) = outcome {
                        paths.push(finish(
                            packet, shared, inputs, &next, checkpoint, steps, outcome,
                        )?);
                    } else {
                        pending.push((next, checkpoint, steps));
                    }
                }
                Err(reason) => {
                    let mut path = finish(
                        packet,
                        shared,
                        inputs,
                        &frame,
                        checkpoint,
                        steps,
                        unresolved(reason),
                    )?;
                    path.attempt = attempt;
                    paths.push(path);
                }
            }
        }
    }
    Ok((instructions, paths))
}

/// Hash lookup in the pinned RV image uses distinct present keys. Empty
/// slots impose no restrictions on their backing key bytes.
fn entry_constraints(
    shared: &State,
    frame: &Frame,
    checkpoint: Checkpoint<B129>,
    limits: &Limits,
) -> Result<Checkpoint<B129>, String> {
    let Some(map) = &limits.map else {
        return Ok(checkpoint);
    };
    if !matches!(map.kind, MapKind::Hash) || map.entries < 2 {
        return Ok(checkpoint);
    }
    let (Value::Vector(keys), Value::Vector(present)) = (
        field(shared, frame, "xdp_map_keys")?,
        field(shared, frame, "xdp_map_present")?,
    ) else {
        return Err("missing Sail hash table".into());
    };
    // A known empty slot has its own tag, disjoint from every other
    // tag for every assignment. Including hundreds of such slots can
    // make even a single symbolic lookup expensive to query downstream.
    let tags = (0..map.entries)
        .filter(|&i| as_u64(&present[i]) != Some(0))
        .map(|i| super::maps::hash_address(i, &keys[i], &present[i]))
        .collect::<Result<Vec<_>, _>>()?;
    if tags.len() < 2 {
        return Ok(checkpoint);
    }
    let ctx = smt::Context::new(smt::Config::new());
    let mut solver = Solver::from_checkpoint(&ctx, checkpoint);
    solver.assert(Exp::Distinct(tags));
    match solver.check_sat(SourceLoc::unknown()) {
        SmtResult::Sat => Ok(smt::checkpoint(&mut solver)),
        SmtResult::Unsat => Err("inconsistent initial hash map".into()),
        SmtResult::Unknown => Err("could not establish hash map consistency".into()),
    }
}

/// Only architectural GPR accesses inside try_step belong to the instruction.
/// The adapter also inspects the link register after every retirement.
fn effects(
    shared: &State,
    before: &Frame,
    solver: &Solver<B129>,
    prefix: usize,
    offset: u64,
) -> Result<Attempt, String> {
    let trace = solver.trace().to_vec();
    let n = trace.len().checked_sub(prefix).ok_or("short Isla trace")?;
    let mut registers = Vec::new();
    let mut guards = Vec::new();
    let mut helper = None;
    let mut active = false;
    let mut events = trace[..n].iter().rev().copied();
    while let Some(event) = events.next() {
        match event {
            // The site register persists across steps. Only an actual write
            // in this instruction establishes a fresh helper request.
            Event::WriteReg(id, _, site) if shared.symtab.to_str(*id) == "zxdp_helper_site" => {
                helper = Some(helper::snapshot_value(shared, before, site, offset)?);
            }
            Event::WriteReg(id, _, Value::Bool(enabled))
                if shared.symtab.to_str(*id) == "zrv32_observe_gprs" =>
            {
                active = *enabled
            }
            Event::ReadReg(id, _, v) | Event::WriteReg(id, _, v) if active => {
                if let Some(index) = shared
                    .symtab
                    .to_str(*id)
                    .strip_prefix("zx")
                    .and_then(|s| s.parse().ok())
                {
                    registers.push(RegisterAccess {
                        index,
                        write: matches!(event, Event::WriteReg(..)),
                        value: value_expr(v)?,
                    });
                }
            }
            Event::Fork(..) => {
                let Some(assertion @ Event::Smt(Def::Assert(_), ..)) = events.next() else {
                    return Err("Isla fork without its assertion".into());
                };
                let mut bytes = Vec::new();
                write_events_with_opts(
                    &mut bytes,
                    std::slice::from_ref(assertion),
                    shared,
                    &WriteOpts::smtlib(),
                )
                .map_err(|err| err.to_string())?;
                let clause = std::str::from_utf8(&bytes)
                    .map_err(|err| err.to_string())?
                    .trim();
                guards.push(
                    clause
                        .strip_prefix("(assert ")
                        .and_then(|s| s.strip_suffix(')'))
                        .ok_or("malformed fork assertion")?
                        .to_owned(),
                );
            }
            _ => {}
        }
    }
    Ok(Attempt {
        registers,
        guards,
        helper,
    })
}
