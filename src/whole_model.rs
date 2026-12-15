//! Native Sail execution contracts and shared Isla initialization.
use std::collections::BTreeMap;

use isla_lib::{
    bitvector::{BV, b129::B129},
    executor::{LocalFrame, TaskState},
    init::initialize_architecture,
    ir::{AssertionMode, IRTypeInfo, Name, SharedState, Symtab, Val},
    ir_lexer::new_ir_lexer,
    ir_parser::IrParser,
    smt::{
        self, Solver,
        smtlib::{Exp, Ty, bits64},
    },
    source_loc::SourceLoc,
    zencode,
};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use crate::{
    model::{call_model, local_config, name, panic_detail},
    relation::{self, Inputs},
};

pub mod access;
#[cfg(test)]
#[path = "../tests/common/assembly.rs"]
mod assembly;
#[cfg(test)]
mod binding_tests;
mod continuation;
pub mod control;
pub mod ebpf;
mod forward;
mod fresh_domains;
mod helper;
pub(crate) mod image;
pub use image::entries::TrustedRv32Entries;
pub use image::rv32::{InternalJump, LinkedPair, Rv32Format, Rv32Input};
mod local;
pub mod local_relation;
pub use local::inference;
mod maps;
pub mod observation;
mod outer_exit;
pub use outer_exit::{ExitSubject, TrustedOuterExits};
mod pmp;
mod portable;
mod remainder;
mod rv32;
mod storage;
pub mod tree_verification;
mod vector;
pub use maps::{MapBinding, MapContract, MapKind};
#[derive(Clone, Copy, Debug, Deserialize, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Isa {
    Ebpf,
    Rv32,
}

impl Isa {
    fn model(&self) -> &'static str {
        match self {
            Isa::Ebpf => ebpf::IR,
            Isa::Rv32 => rv32::IR,
        }
    }
    /// Digest of the actual Sail IR compiled into this library.
    pub fn model_sha256(&self) -> String {
        let ir = self.model();
        format!("{:x}", Sha256::digest(ir.as_bytes()))
    }
}

#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Binding {
    pub isa: Isa,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub rv32: Option<Rv32Input>,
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
    #[serde(skip)]
    outer_exits: Option<outer_exit::Certificate>,
    #[serde(skip)]
    rv32_entries: Option<image::entries::EntryRecord>,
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
            rv32: None,
            entry,
            packet_base: packet_base(),
            ctx_base: ctx_base(),
            stack_top: stack_top(),
            map: None,
            lookup_target: None,
            code_base: 0,
            parameter_registers: BTreeMap::new(),
            outer_exits: None,
            rv32_entries: None,
        }
    }
}

pub const MAX_PACKET_LENGTH: usize = 8258;
const MIN_PACKET_EXTENT: usize = 4096;
pub(crate) const STACK_SIZE: usize = 1024;

#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(default, deny_unknown_fields)]
pub struct Limits {
    pub packet_capacity: usize,
    pub parameters: BTreeMap<String, u32>,
    /// Maximum native instructions on any one path.
    pub max_steps: usize,
    /// Maximum admitted paths, including completed ones. A step whose
    /// results cannot all fit retains its newly stopped prefixes as evidence.
    pub max_paths: usize,
    pub map: Option<MapContract>,
}

impl Limits {
    fn packet_extent(&self) -> u64 {
        self.packet_capacity.max(MIN_PACKET_EXTENT) as u64
    }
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

/// A logical scalar in the joint XDP input domain.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Input {
    pub name: String,
    pub width: u32,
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

fn bv(value: u64, width: u32) -> Value {
    Val::Bits(B129::new(value, width))
}

fn validate_binding(binding: &Binding, limits: &Limits, machine_len: usize) -> Result<(), String> {
    match (&binding.isa, &binding.rv32) {
        (Isa::Rv32, None) => return Err("RV32 input requires an explicit mode and format".into()),
        (Isa::Ebpf, _) if binding.rv32_entries.is_some() => {
            return Err("RV32 entry proof on an eBPF program".into());
        }
        (Isa::Ebpf, Some(_)) => return Err("RV32 release binding on an eBPF program".into()),
        _ => {}
    }
    // eBPF PCs are linked from zero and helper calls use static IDs.
    if matches!(binding.isa, Isa::Ebpf)
        && (binding.code_base != 0 || binding.lookup_target.is_some())
    {
        return Err("eBPF requires code_base zero and no lookup_target".into());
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
    let reserved_end = binding
        .packet_base
        .checked_add(limits.packet_extent())
        .ok_or("packet end overflows")?;
    let ctx_end = binding
        .ctx_base
        .checked_add(16)
        .ok_or("context end overflows")?;
    let mut objects = vec![
        (stack_base, binding.stack_top),
        (binding.packet_base, reserved_end),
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
    // Half-open ranges may include byte 0xffff_ffff. The actual data_end
    // and RV32 stack top must themselves fit in 32-bit fields.
    const END_32: u64 = 1 << 32;
    // The checked reservation covers every permitted packet length.
    let max_data_end = binding.packet_base + limits.packet_capacity as u64;
    if reserved_end > END_32 || max_data_end >= END_32 {
        return Err("packet bounds exceed the context pointer width".into());
    }
    if matches!(binding.isa, Isa::Rv32) {
        if binding.stack_top >= END_32 || objects.iter().any(|&(_, end)| end > END_32) {
            return Err("entry object addresses exceed the RV32 address range".into());
        }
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
            binding.map.as_ref().is_some_and(|map| map.handle == target)
                || objects
                    .iter()
                    .any(|&(start, end)| (start..end).contains(&target))
        }) {
            return Err("RV32 helper target overlaps an XDP object".into());
        }
    }
    Ok(())
}

fn checked_image(
    machine: &[u8],
    binding: &Binding,
    limits: &Limits,
    layout: Option<&str>,
) -> Result<image::Image, String> {
    validate_binding(binding, limits, machine.len())?;
    let mut image = image::Image::load_with_layout(machine, binding, layout, limits.map.as_ref())?;
    outer_exit::check(machine, binding, limits, layout, &mut image)?;
    Ok(image)
}

fn with_initial<T>(
    image: &image::Image,
    binding: &Binding,
    limits: &Limits,
    concrete: Option<&BTreeMap<String, u64>>,
    run: impl for<'ir> FnOnce(
        &State<'ir>,
        &Inputs,
        u64,
        Name,
        local::MachineState<'ir>,
        &'ir local::blocks::Bodies,
    ) -> Result<T, String>,
) -> Result<T, String> {
    let ebpf = matches!(binding.isa, Isa::Ebpf);
    let ir = binding.isa.model();
    let lookup_key = zencode::encode(ebpf::LOOKUP_KEY);
    let mut symbols = Symtab::new();
    let mut defs = IrParser::new()
        .parse(&mut symbols, new_ir_lexer(ir))
        .map_err(|e| e.to_string())?;
    let storage = storage::consumers(&symbols);
    vector::install(
        &mut defs,
        true,
        &storage,
        symbols.intern("zsailspan_vector_item"),
    );
    if ebpf {
        symbols.intern(&lookup_key);
    } else {
        rv32::specialize_fragments(&mut defs, &symbols)?;
    }
    pmp::install(&mut defs, &symbols);
    remainder::install(&mut defs);
    let types = IRTypeInfo::new(&defs);
    let pc = symbols
        .get(&zencode::encode("xdp_pc"))
        .ok_or("model lacks xdp_pc")?;
    let mut config = local_config(pc);
    let step = symbols
        .get(&zencode::encode("xdp_step"))
        .ok_or("model lacks xdp_step")?;
    config.trace_functions.insert(step);
    for role in ["zload_ebpf_state", "zsave_ebpf_state"] {
        if let Some(id) = symbols.get(role) {
            config.trace_functions.insert(id);
        }
    }
    let bodies = local::blocks::Bodies::new(image, &mut symbols);
    let arch = initialize_architecture(
        &mut defs,
        symbols,
        types,
        &config,
        AssertionMode::Pessimistic,
        true,
    );
    let shared = &arch.shared_state;
    let initializer = "xdp_initialize";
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
    let pinned = |key: &str| concrete.and_then(|values| values.get(key)).copied();
    for input in &input_layout {
        if let Some(value) = pinned(&input.name) {
            if input.width < 64 && value >= 1u64 << input.width {
                return Err(format!(
                    "concrete input {} exceeds its bit width",
                    input.name
                ));
            }
        } else {
            let var = solver.declare_const(Ty::BitVec(input.width), SourceLoc::unknown());
            shared_inputs.insert(input.name.clone(), var);
        }
    }
    if concrete.is_some_and(|values| input_layout.len() - shared_inputs.len() != values.len()) {
        return Err("unknown pinned logical input".into());
    }
    let value = |key: &str| match pinned(key) {
        Some(value) => bv(value, if key == "packet_length" { 64 } else { 8 }),
        None if key == "packet_length" && limits.packet_capacity == 0 => {
            // The contract already equates the logical packet length to zero.
            // Keep that binding in the solver while executing with the literal.
            bv(0, 64)
        }
        None => Val::Symbolic(shared_inputs[key]),
    };
    match pinned("packet_length") {
        Some(length) if length > limits.packet_capacity as u64 => {
            return Err("pinned packet length exceeds model packet capacity".into());
        }
        Some(_) => {}
        None => solver.assert(Exp::Bvule(
            Box::new(Exp::Var(shared_inputs["packet_length"])),
            Box::new(bits64(limits.packet_capacity as u64, 64)),
        )),
    }
    let packet = {
        let mut bytes = vec![bv(0, 8); MAX_PACKET_LENGTH];
        for (i, slot) in bytes.iter_mut().take(limits.packet_capacity).enumerate() {
            *slot = value(&format!("packet_{i}"));
        }
        Val::Vector(bytes)
    };
    let mut context = vec![bv(0, 8); 16];
    for (i, slot) in context.iter_mut().enumerate().skip(8) {
        *slot = value(&format!("ctx_{i}"));
    }
    // The native XDP memory callback reads ctx bytes from the same backing
    // as stores. Its read-only pointer fields are derived, never fresh inputs.
    if ebpf {
        let length = value("packet_length");
        let end = Exp::Bvadd(
            Box::new(bits64(binding.packet_base, 64)),
            Box::new(relation::value_smt(&length)?),
        );
        for i in 0..4 {
            let lo = 8 * i as u32;
            context[i] = bv((binding.packet_base >> lo) & 0xff, 8);
            context[4 + i] = match as_u64(&length) {
                Some(n) => bv(((binding.packet_base + n) >> lo) & 0xff, 8),
                None => Val::Symbolic(solver.define_const(
                    Exp::Extract(lo + 7, lo, Box::new(end.clone())),
                    SourceLoc::unknown(),
                )),
            };
        }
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
        regs[reg] = if let Some(value) = pinned(&key) {
            bv(value, 64)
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
        ("xdp_packet", packet),
        ("xdp_ctx_extra", Val::Vector(context)),
        ("xdp_stack", Val::Vector(vec![bv(0, 8); STACK_SIZE])),
    ] {
        frame
            .regs_mut()
            .assign(name(shared, register)?, val, shared);
    }

    frame.regs_mut().assign(
        name(shared, "xdp_packet_extent")?,
        bv(limits.packet_extent(), 64),
        shared,
    );
    frame.regs_mut().assign(
        name(shared, "xdp_stack_initialized")?,
        Val::Vector(vec![bv(0, 1); STACK_SIZE]),
        shared,
    );
    if !image.zero_helper_calls.is_empty() {
        for (register, value) in [
            ("rv32_zero_helper_enabled", true),
            ("rv32_zero_helper_site", false),
            ("rv32_zero_helper_upper", false),
            ("rv32_zero_helper_prepared", false),
        ] {
            let id = name(shared, register)?;
            if reg(&frame, id).is_none() {
                return Err(format!(
                    "zero-based helper requires the {register} model register"
                ));
            }
            frame.regs_mut().assign(id, Val::Bool(value), shared);
        }
    }
    if image.jit_frame && binding.lookup_target.is_some() {
        frame
            .regs_mut()
            .assign(name(shared, "xdp_jit_frame")?, Val::Bool(true), shared);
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
            return Err("read-only data exceeds model capacity".into());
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

    let mut checkpoint = smt::checkpoint(&mut solver);
    {
        let mut initialized = call_model(
            shared,
            &frame,
            &TaskState::new(),
            checkpoint,
            initializer,
            &[bv(isa, 8)],
        )?;
        if initialized.len() != 1 {
            return Err("XDP initialization did not produce a single state".into());
        }
        let (outcome, next) = initialized.pop().unwrap();
        let (value, mut state) = outcome?;
        if state.get_exception().is_some() {
            return Err("XDP initialization raised a Sail exception".into());
        }
        if !matches!(value, Value::Bool(true)) {
            return Err("XDP model refused the ISA or entry binding".into());
        }
        if ebpf {
            if !binding.parameter_registers.is_empty() {
                let dirty = name(shared, "ebpf_dirty_gprs")?;
                let initialized = reg(&state, dirty)
                    .and_then(as_u64)
                    .ok_or("missing eBPF entry register initialization mask")?;
                let mask = binding
                    .parameter_registers
                    .values()
                    .fold(initialized, |mask, register| mask & !(1 << register));
                state.regs_mut().assign(dirty, bv(mask, 16), shared);
            }
            // The upstream eBPF exporter represents the empty list literal as an
            // uninitialized Jib local. Materialize its initial Isla value,
            // as the single-object evaluator does at an empty call boundary.
            let control_id = name(shared, "runtime_control")?;
            let Some(Value::Struct(mut control)) = reg(&state, control_id).cloned() else {
                return Err("eBPF initializer did not construct runtime_control".into());
            };
            let stack = name(shared, "internal_call_stack")?;
            match control.get(&stack) {
                Some(Value::Poison) => {
                    control.insert(stack, Value::List(vec![]));
                    state
                        .regs_mut()
                        .assign(control_id, Value::Struct(control), shared);
                }
                Some(Value::List(frames)) if frames.is_empty() => {}
                _ => return Err("eBPF initializer did not leave an empty call stack".into()),
            }
        }
        frame = state;
        checkpoint = next;
    }
    run(
        shared,
        &shared_inputs,
        isa,
        pc,
        local::MachineState::new(frame, checkpoint),
        &bodies,
    )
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

#[derive(Clone, Debug)]
pub struct NativeObservation {
    pub kind: &'static str,
    pub file_offset: u64,
    pub fields: BTreeMap<String, Value>,
}

fn observation(
    shared: &State,
    value: Option<&Value>,
    pc: u64,
) -> Result<Option<(NativeObservation, bool)>, String> {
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
                field("value")?.to_string(shared)
            ));
        }
        6 => ("helper_call", false, &[("helper_id", "value")]),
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
        10 => (
            "runtime_uninitialized_stack",
            true,
            &[("offset", "offset"), ("width", "width")],
        ),
        _ => return Err(format!("unrecognized Sail event kind {code}")),
    };
    let fields = members
        .iter()
        .map(|&(key, ident)| Ok((key.into(), field(ident)?.clone())))
        .collect::<Result<_, String>>()?;
    Ok(Some((
        NativeObservation {
            kind,
            file_offset: pc,
            fields,
        },
        terminal,
    )))
}
