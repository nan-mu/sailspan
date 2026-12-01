//! Executes a linked machine image one instruction at a time using the XDP Jib ABI.
use std::collections::{BTreeMap, VecDeque};

use isla_lib::{
    bitvector::{BV, b129::B129},
    executor::{LocalFrame, TaskState},
    init::initialize_architecture,
    ir::{AssertionMode, IRTypeInfo, Name, SharedState, Symtab, Val},
    ir_lexer::new_ir_lexer,
    ir_parser::IrParser,
    smt::{
        self, Checkpoint, SmtResult, Solver,
        smtlib::{Exp, Ty, bits64},
    },
    source_loc::SourceLoc,
    zencode,
};
use serde::{Deserialize, Serialize};

use crate::{
    equivalence::{Execution, Input, Obligation, Observation, Path},
    model::{call_model, local_config, name, panic_detail},
    relation::{self, Inputs},
};

pub(crate) mod image;
mod maps;
mod portable;
mod vector;
pub use maps::{MapBinding, MapContract, MapKind};

#[derive(Clone, Copy, Debug, Deserialize, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Isa {
    Ebpf,
    Rv32,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Binding {
    pub isa: Isa,
    pub entry: String,
    #[serde(default = "packet_base")]
    pub packet_base: u64,
    #[serde(default = "ctx_base")]
    pub ctx_base: u64,
    #[serde(default = "stack_top")]
    pub stack_top: u64,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub map: Option<MapBinding>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub lookup_target: Option<u64>,
    #[serde(default)]
    pub code_base: u64,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub parameter_registers: BTreeMap<String, usize>,
}

const fn packet_base() -> u64 {
    0x1000
}
const fn ctx_base() -> u64 {
    0x2000
}
const fn stack_top() -> u64 {
    0x4000
}

impl Binding {
    pub fn new(isa: Isa, entry: String) -> Self {
        Self {
            isa,
            entry,
            packet_base: packet_base(),
            ctx_base: ctx_base(),
            stack_top: stack_top(),
            map: None,
            lookup_target: None,
            code_base: 0,
            parameter_registers: BTreeMap::new(),
        }
    }
}

pub const MAX_PACKET_LENGTH: usize = 4096;
const STACK_SIZE: usize = 1024;

#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(default, deny_unknown_fields)]
pub struct Limits {
    pub packet_capacity: usize,
    pub parameters: BTreeMap<String, u32>,
    pub max_steps: usize,
    pub max_paths: usize,
    pub map: Option<MapContract>,
}

impl Default for Limits {
    fn default() -> Self {
        Self {
            packet_capacity: 64,
            parameters: BTreeMap::new(),
            max_steps: 256,
            max_paths: 4096,
            map: None,
        }
    }
}

pub fn inputs(limits: &Limits) -> Vec<Input> {
    std::iter::once(Input {
        name: "packet_length".into(),
        width: 64,
    })
    .chain((0..limits.packet_capacity).map(|i| Input {
        name: format!("packet_{i}"),
        width: 8,
    }))
    .chain((8..16).map(|i| Input {
        name: format!("ctx_{i}"),
        width: 8,
    }))
    .chain(limits.parameters.iter().map(|(name, width)| Input {
        name: format!("arg_{name}"),
        width: *width,
    }))
    .chain(limits.map.iter().flat_map(MapContract::inputs))
    .collect()
}

type Value = Val<B129>;
type State<'a> = SharedState<'a, B129>;
type Frame<'a> = LocalFrame<'a, B129>;

struct Branch<'a> {
    frame: Frame<'a>,
    checkpoint: Checkpoint<B129>,
    observations: Vec<Observation>,
    steps: usize,
    predecessor: Option<u64>,
}

fn bv(value: u64, width: u32) -> Value {
    Val::Bits(B129::new(value, width))
}

pub fn execute(
    ir: &str,
    machine: &[u8],
    binding: &Binding,
    limits: &Limits,
    concrete: Option<&BTreeMap<String, u64>>,
) -> Result<Execution, String> {
    execute_with_layout(ir, machine, binding, limits, concrete, None)
}

pub fn execute_with_layout(
    ir: &str,
    machine: &[u8],
    binding: &Binding,
    limits: &Limits,
    concrete: Option<&BTreeMap<String, u64>>,
    layout: Option<&str>,
) -> Result<Execution, String> {
    std::panic::catch_unwind(|| execute_inner(ir, machine, binding, limits, concrete, layout))
        .map_err(panic_detail)?
}

fn validate_binding(binding: &Binding, limits: &Limits, machine_len: usize) -> Result<(), String> {
    if limits.packet_capacity > MAX_PACKET_LENGTH {
        return Err(format!(
            "model packet capacity is at most {MAX_PACKET_LENGTH} bytes"
        ));
    }
    if limits
        .parameters
        .keys()
        .ne(binding.parameter_registers.keys())
    {
        return Err("every logical parameter needs a register binding".into());
    }
    let mut occupied = std::collections::BTreeSet::new();
    for (name, &width) in &limits.parameters {
        let reg = binding.parameter_registers[name];
        let available = match binding.isa {
            Isa::Ebpf => (2..10).contains(&reg) && (1..=64).contains(&width),
            Isa::Rv32 => (3..32).contains(&reg) && reg != 10 && (1..=32).contains(&width),
        };
        if name.is_empty()
            || !name.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
            || !available
            || !occupied.insert(reg)
        {
            return Err(format!("invalid scalar parameter binding for {name}"));
        }
    }
    let stack_base = binding
        .stack_top
        .checked_sub(STACK_SIZE as u64)
        .ok_or("stack base underflows")?;
    let packet_end = binding
        .packet_base
        .checked_add(MAX_PACKET_LENGTH as u64)
        .ok_or("packet end overflows")?;
    let ctx_end = binding
        .ctx_base
        .checked_add(16)
        .ok_or("context end overflows")?;
    let mut objects = vec![
        (stack_base, binding.stack_top),
        (binding.packet_base, packet_end),
        (binding.ctx_base, ctx_end),
    ];
    match (&limits.map, &binding.map) {
        (Some(contract), Some(map)) => {
            contract.validate(map)?;
            let values = contract.value_range(map)?;
            if objects
                .iter()
                .chain(std::iter::once(&values))
                .any(|&(start, end)| (start..end).contains(&map.handle))
            {
                return Err("map handle overlaps an XDP object".into());
            }
            if matches!(binding.isa, Isa::Rv32) && map.handle > u64::from(u32::MAX) {
                return Err("map handle exceeds the RV32 address range".into());
            }
            objects.push(values);
        }
        (None, None) => {}
        _ => {
            return Err("shared map contract and machine map binding must both be provided".into());
        }
    }
    objects.sort_unstable();
    if objects[0].0 == 0 || objects.windows(2).any(|pair| pair[0].1 > pair[1].0) {
        return Err("entry objects overlap or use the null address".into());
    }
    if packet_end > u64::from(u32::MAX) {
        return Err("packet bounds exceed the context pointer width".into());
    }
    if matches!(binding.isa, Isa::Rv32) && objects.last().unwrap().1 > u64::from(u32::MAX) {
        return Err("entry object addresses exceed the RV32 address range".into());
    }
    if matches!(binding.isa, Isa::Rv32) {
        let image_end = binding
            .code_base
            .checked_add(machine_len as u64)
            .ok_or("RV32 image end overflows")?;
        if objects
            .iter()
            .any(|&(start, end)| binding.code_base < end && start < image_end)
        {
            return Err("RV32 image overlaps an XDP object".into());
        }
        if binding.lookup_target.is_some_and(|target| {
            objects
                .iter()
                .any(|&(start, end)| (start..end).contains(&target))
        }) {
            return Err("RV32 helper target overlaps an XDP object".into());
        }
    }
    Ok(())
}

fn execute_inner(
    ir: &str,
    machine: &[u8],
    binding: &Binding,
    limits: &Limits,
    concrete: Option<&BTreeMap<String, u64>>,
    layout: Option<&str>,
) -> Result<Execution, String> {
    validate_binding(binding, limits, machine.len())?;
    let image = image::Image::load_with_layout(machine, binding, layout, limits.map.as_ref())?;
    let mut symbols = Symtab::new();
    let mut defs = IrParser::new()
        .parse(&mut symbols, new_ir_lexer(ir))
        .map_err(|e| e.to_string())?;
    vector::install(&mut defs);
    let types = IRTypeInfo::new(&defs);
    let pc = symbols
        .get(&zencode::encode("xdp_pc"))
        .ok_or("model lacks xdp_pc")?;
    let arch = initialize_architecture(
        &mut defs,
        symbols,
        types,
        &local_config(pc),
        AssertionMode::Pessimistic,
        true,
    );
    let shared = &arch.shared_state;
    let entry = name(shared, "xdp_step")?;
    let (params, ty, body) = shared
        .functions
        .get(&entry)
        .ok_or("missing xdp_step body")?;
    let mut frame = Frame::new(entry, params, ty, None, body);
    frame.add_regs(&arch.regs).add_lets(&arch.lets);
    let ctx = smt::Context::new(smt::Config::new());
    let mut solver = Solver::new(&ctx);
    let mut shared_inputs = Inputs::new();
    let input_layout = inputs(limits);
    if concrete.is_some_and(|input| input.len() != input_layout.len()) {
        return Err("concrete replay input has a different shape from the contract".into());
    }
    for input in &input_layout {
        let var = solver.declare_const(Ty::BitVec(input.width), SourceLoc::unknown());
        if let Some(concrete) = concrete {
            let value = *concrete
                .get(&input.name)
                .ok_or_else(|| format!("missing concrete input {}", input.name))?;
            if input.width < 64 && value >= 1u64 << input.width {
                return Err(format!(
                    "concrete input {} exceeds its bit width",
                    input.name
                ));
            }
            solver.assert(Exp::Eq(
                Box::new(Exp::Var(var)),
                Box::new(bits64(value, input.width)),
            ));
        }
        shared_inputs.insert(input.name.clone(), var);
    }
    let value = |key: &str| match concrete {
        Some(values) => bv(values[key], if key == "packet_length" { 64 } else { 8 }),
        None => Val::Symbolic(shared_inputs[key]),
    };
    let length = shared_inputs["packet_length"];
    solver.assert(Exp::Bvule(
        Box::new(Exp::Var(length)),
        Box::new(bits64(limits.packet_capacity as u64, 64)),
    ));
    let mut packet = vec![bv(0, 8); MAX_PACKET_LENGTH];
    for (i, slot) in packet.iter_mut().take(limits.packet_capacity).enumerate() {
        *slot = value(&format!("packet_{i}"));
    }
    let mut context = vec![bv(0, 8); 16];
    for (i, slot) in context.iter_mut().enumerate().skip(8) {
        *slot = value(&format!("ctx_{i}"));
    }
    let mut regs = vec![bv(0, 64); 32];
    let (isa, ctx_reg, stack_reg) = match binding.isa {
        Isa::Ebpf => (0, 1, 10),
        Isa::Rv32 => {
            regs[1] = bv(u64::from(u32::MAX), 64);
            (1, 10, 2)
        }
    };
    for (name, &reg) in &binding.parameter_registers {
        let key = format!("arg_{name}");
        let width = limits.parameters[name];
        regs[reg] = if let Some(values) = concrete {
            bv(values[&key], 64)
        } else if width == 64 {
            Val::Symbolic(shared_inputs[&key])
        } else {
            Val::Symbolic(solver.define_const(
                Exp::ZeroExtend(64 - width, Box::new(Exp::Var(shared_inputs[&key]))),
                SourceLoc::unknown(),
            ))
        };
    }
    regs[ctx_reg] = bv(binding.ctx_base, 64);
    regs[stack_reg] = bv(binding.stack_top, 64);
    for (register, val) in [
        ("xdp_pc", bv(image.entry, 64)),
        ("xdp_regs", Val::Vector(regs)),
        ("xdp_packet_base", bv(binding.packet_base, 64)),
        ("xdp_ctx_base", bv(binding.ctx_base, 64)),
        ("xdp_stack_top", bv(binding.stack_top, 64)),
        ("xdp_len", value("packet_length")),
        ("xdp_packet", Val::Vector(packet)),
        ("xdp_ctx_extra", Val::Vector(context)),
        ("xdp_stack", Val::Vector(vec![bv(0, 8); STACK_SIZE])),
    ] {
        frame
            .regs_mut()
            .assign(name(shared, register)?, val, shared);
    }

    maps::init(
        shared,
        &mut frame,
        &mut solver,
        binding,
        limits.map.as_ref(),
        &shared_inputs,
        concrete,
    )?;
    let mut data = vec![bv(0, 8); 512];
    let (data_base, data_len) = if let Some((base, bytes)) = &image.rodata {
        if bytes.len() > data.len() {
            return Err("portable read-only data exceeds model capacity".into());
        }
        for (val, &byte) in data.iter_mut().zip(bytes) {
            *val = bv(byte.into(), 8);
        }
        (*base, bytes.len() as u64)
    } else {
        (0, 0)
    };
    for (ident, value) in [
        ("xdp_rodata_base", bv(data_base, 64)),
        ("xdp_rodata_len", bv(data_len, 64)),
        ("xdp_rodata", Value::Vector(data)),
    ] {
        match name(shared, ident) {
            Ok(reg) => frame.regs_mut().assign(reg, value, shared),
            Err(_) if data_len == 0 => {}
            Err(err) => return Err(err),
        }
    }

    let event = name(shared, "xdp_event")?;
    let second_event = name(shared, "xdp_event2").ok();
    let task_state = TaskState::new();
    let mut pending = VecDeque::from([Branch {
        frame,
        checkpoint: smt::checkpoint(&mut solver),
        observations: vec![],
        steps: 0,
        predecessor: None,
    }]);
    let mut execution = Execution {
        paths: vec![],
        obligations: vec![],
    };
    let mut expanded = 0;
    while let Some(branch) = pending.pop_front() {
        let Branch {
            frame,
            checkpoint,
            observations,
            steps,
            predecessor,
        } = branch;
        let ctx = smt::Context::new(smt::Config::new());
        let mut solver = Solver::from_checkpoint(&ctx, checkpoint);
        let address = reg(&frame, pc).and_then(as_u64);
        let instruction = address.and_then(|address| image.instructions.get(&address));
        let location = instruction.map(|i| i.file_offset).or(predecessor);
        let unresolved = |detail, solver: &Solver<B129>| Obligation {
            pc: location,
            detail,
            relation: relation::capture(shared, solver, &shared_inputs, &BTreeMap::new()).ok(),
        };
        match solver.check_sat(SourceLoc::unknown()) {
            SmtResult::Unsat => continue,
            SmtResult::Unknown => {
                execution
                    .obligations
                    .push(unresolved("Isla solver returned unknown".into(), &solver));
                continue;
            }
            SmtResult::Sat => {}
        }
        if expanded >= limits.max_paths || steps >= limits.max_steps {
            let detail = if expanded >= limits.max_paths {
                "path exploration budget exhausted"
            } else {
                "execution step budget exhausted at a reachable continuation"
            };
            execution
                .obligations
                .push(unresolved(detail.into(), &solver));
            continue;
        }
        let Some(instruction) = instruction else {
            let detail = match address {
                None => "symbolic program counter requires a target resolution proof".into(),
                Some(addr) => format!("program counter {addr:#x} has no instruction in the image"),
            };
            execution.obligations.push(unresolved(detail, &solver));
            continue;
        };
        if let Some(reason) = &instruction.unresolved {
            execution
                .obligations
                .push(unresolved(reason.clone(), &solver));
            continue;
        }
        expanded += 1;
        let outcomes = call_model(
            shared,
            &frame,
            &task_state,
            smt::checkpoint(&mut solver),
            "xdp_step",
            &[
                bv(isa, 8),
                bv(instruction.word, 64),
                bv(instruction.extra, 64),
            ],
        )?;
        for (outcome, checkpoint) in outcomes {
            let ctx = smt::Context::new(smt::Config::new());
            let mut solver = Solver::from_checkpoint(&ctx, checkpoint);
            let mut observations = observations.clone();
            match solver.check_sat(SourceLoc::unknown()) {
                SmtResult::Unsat => continue,
                SmtResult::Unknown => {
                    execution
                        .obligations
                        .push(unresolved("Isla solver returned unknown".into(), &solver));
                    continue;
                }
                SmtResult::Sat => {}
            }
            let (ret, frame) = match outcome {
                Ok(pair) => pair,
                Err(detail) => {
                    execution.obligations.push(unresolved(detail, &solver));
                    continue;
                }
            };
            if !matches!(ret, Val::Unit) {
                return Err("xdp_step did not return unit".into());
            }
            if let Some((v, loc)) = frame.get_exception() {
                execution.obligations.push(unresolved(
                    format!("model exception at {loc}: {}", v.to_string(shared)),
                    &solver,
                ));
                continue;
            }
            let events = [Some(event), second_event]
                .into_iter()
                .flatten()
                .map(|event| observation(shared, reg(&frame, event), instruction.file_offset))
                .filter_map(Result::transpose)
                .collect::<Result<Vec<_>, _>>();
            let events = match events {
                Ok(events) => events,
                Err(detail) => {
                    execution.obligations.push(unresolved(detail, &solver));
                    continue;
                }
            };
            let terminal = events.iter().any(|(_, terminal)| *terminal);
            observations.extend(events.into_iter().map(|(event, _)| event));
            if terminal {
                execution.paths.push(Path {
                    relation: relation::capture(shared, &solver, &shared_inputs, &BTreeMap::new())?,
                    observations,
                });
                continue;
            }
            pending.push_back(Branch {
                frame,
                checkpoint: smt::checkpoint(&mut solver),
                observations,
                steps: steps + 1,
                predecessor: Some(instruction.file_offset),
            });
        }
    }
    Ok(execution)
}

fn reg<'a>(frame: &'a Frame<'_>, register: Name) -> Option<&'a Value> {
    frame.regs().get_last_if_initialized(register)
}

fn as_u64(value: &Value) -> Option<u64> {
    match value {
        Val::Bits(bits) if bits.len() <= 64 => Some(bits.lower_u64()),
        _ => None,
    }
}

fn observation(
    shared: &State,
    value: Option<&Value>,
    pc: u64,
) -> Result<Option<(Observation, bool)>, String> {
    let Some(Val::Struct(fields)) = value else {
        return Err("missing xdp_event record".into());
    };
    let field = |ident| {
        fields
            .get(&name(shared, ident)?)
            .ok_or_else(|| format!("xdp_event lacks {ident}"))
    };
    let code = as_u64(field("kind")?).ok_or("xdp_event kind is symbolic")?;
    let (kind, terminal, members): (_, _, &[(&str, &str)]) = match code {
        0 => return Ok(None),
        1 => ("finish", true, &[("action", "value")]),
        2 => (
            "packet_write",
            false,
            &[("offset", "offset"), ("width", "width"), ("value", "value")],
        ),
        3 => (
            "context_write",
            false,
            &[("offset", "offset"), ("width", "width"), ("value", "value")],
        ),
        4 => (
            "runtime_packet_bounds",
            true,
            &[("offset", "offset"), ("width", "width")],
        ),
        5 => {
            return Err(format!(
                "unsupported Sail operation {}",
                relation::value_expr(field("value")?)?
            ));
        }
        6 => (
            "helper_call",
            false,
            &[("helper_id", "value"), ("map_id", "map_id"), ("key", "key")],
        ),
        7 => (
            "map_lookup",
            false,
            &[("map_id", "map_id"), ("key", "key"), ("hit", "width")],
        ),
        8 | 9 => (
            if code == 8 { "map_read" } else { "map_write" },
            false,
            &[
                ("map_id", "map_id"),
                ("key", "key"),
                ("offset", "offset"),
                ("width", "width"),
                ("value", "value"),
            ],
        ),
        _ => return Err(format!("unrecognized Sail event kind {code}")),
    };
    let fields = members
        .iter()
        .map(|&(key, ident)| Ok((key.into(), relation::value_expr(field(ident)?)?)))
        .collect::<Result<_, String>>()?;
    Ok(Some((
        Observation {
            kind: kind.into(),
            pc,
            fields,
        },
        terminal,
    )))
}
