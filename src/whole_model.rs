//! Executes a linked machine image one instruction at a time using the XDP Jib ABI.
use std::collections::BTreeMap;
use std::fmt::Write;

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
    equivalence::{CapturedExecution, Execution, Input, Observation},
    model::{call_model, local_config, name, panic_detail},
    relation::{self, Inputs},
};

#[cfg(test)]
mod binding_tests;
pub mod ebpf;
mod helper;
mod identity;
pub(crate) mod image;
mod jit;
pub use jit::{JitMemory, JitRule, JitValidation, validate_jit_steps};
mod local;
pub use identity::{EqualStep, equal_ebpf_steps};
pub use local::inference;
mod maps;
mod pmp;
mod portable;
pub mod rv32;
mod storage;
pub mod tree_verification;
mod vector;
mod verify;
pub use local::ranked::{RankedCertificate, RankedProof, prove_ranked_ebpf};
pub use local::termination::{LoopInvariant, Termination, prove_ebpf_termination};
use local::{ranked::prove_ranked_ebpf_for_jit, termination::prove_ebpf_termination_for_jit};
pub use maps::{MapBinding, MapContract, MapKind};
pub use verify::{run as verify_pair, run_coverage as packet_length_coverage, summary};

fn is_reviewed_model(ir: &str) -> bool {
    // The induction cut replaces part of this model's register state. Bind
    // its frame and observation invariants to the reviewed transition system.
    const REVIEWED_IR_SHA256: &str =
        "151e903c9bccbf39d05fcf8a853b2b01ff619e50bb72a8a22e8966a0e77fd6d5";
    format!("{:x}", Sha256::digest(ir.as_bytes())) == REVIEWED_IR_SHA256
}

#[derive(Clone, Copy, Debug, Deserialize, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Isa {
    Ebpf,
    Rv32,
}

impl Isa {
    /// Digest of the actual Sail IR compiled into this library.
    pub fn model_sha256(&self) -> String {
        let ir = match self {
            Isa::Ebpf => ebpf::IR,
            Isa::Rv32 => rv32::IR,
        };
        format!("{:x}", Sha256::digest(ir.as_bytes()))
    }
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

pub const MAX_PACKET_LENGTH: usize = 8258;
const LEGACY_PACKET_EXTENT: usize = 4096;
pub(crate) const STACK_SIZE: usize = 1024;

#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(default, deny_unknown_fields)]
pub struct Limits {
    pub packet_capacity: usize,
    pub parameters: BTreeMap<String, u32>,
    pub max_steps: usize,
    pub max_paths: usize,
    pub map: Option<MapContract>,
}

impl Limits {
    fn packet_extent(&self) -> u64 {
        self.packet_capacity.max(LEGACY_PACKET_EXTENT) as u64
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

pub fn inputs(limits: &Limits) -> Vec<Input> {
    inputs_with_packet_offsets(limits, 0..limits.packet_capacity)
}

/// Build the shared input vocabulary using the specified packet-byte offsets.
/// A contract-only query needs declarations only for the bytes it constrains.
pub fn inputs_with_packet_offsets(
    limits: &Limits,
    offsets: impl IntoIterator<Item = usize>,
) -> Vec<Input> {
    std::iter::once(Input {
        name: "packet_length".into(),
        width: 64,
    })
    .chain(offsets.into_iter().map(|i| Input {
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
    if limits.packet_capacity <= MAX_PACKET_LENGTH
        && concrete.is_some_and(|values| values.len() != inputs(limits).len())
    {
        return Err("concrete replay input has a different shape from the contract".into());
    }
    execute_with_pins(ir, machine, binding, limits, concrete, layout)
}

/// Execute with selected logical inputs bound to concrete initial values.
pub fn execute_with_pins(
    ir: &str,
    machine: &[u8],
    binding: &Binding,
    limits: &Limits,
    pins: Option<&BTreeMap<String, u64>>,
    layout: Option<&str>,
) -> Result<Execution, String> {
    execute_for(
        ir,
        machine,
        binding,
        limits,
        pins,
        layout,
        ExecutionProfile::Trace,
    )
    .map(|capture| capture.execution)
}

#[derive(Clone, Copy)]
enum ExecutionProfile {
    Trace,
    LengthCoverage,
    PacketDelivery,
}

fn execute_for(
    ir: &str,
    machine: &[u8],
    binding: &Binding,
    limits: &Limits,
    pins: Option<&BTreeMap<String, u64>>,
    layout: Option<&str>,
    profile: ExecutionProfile,
) -> Result<CapturedExecution, String> {
    std::panic::catch_unwind(|| execute_inner(ir, machine, binding, limits, pins, layout, profile))
        .map_err(panic_detail)?
}

fn validate_binding(binding: &Binding, limits: &Limits, machine_len: usize) -> Result<(), String> {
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

fn execute_inner(
    ir: &str,
    machine: &[u8],
    binding: &Binding,
    limits: &Limits,
    concrete: Option<&BTreeMap<String, u64>>,
    layout: Option<&str>,
    profile: ExecutionProfile,
) -> Result<CapturedExecution, String> {
    if limits.packet_capacity > MAX_PACKET_LENGTH {
        return Err(format!(
            "model packet capacity is at most {MAX_PACKET_LENGTH} bytes"
        ));
    }
    if ir == ebpf::IR {
        return execute_typed_recording(
            machine,
            binding,
            limits,
            concrete,
            layout,
            matches!(profile, ExecutionProfile::PacketDelivery),
        )
        .map(|(capture, _)| capture);
    }
    let image = checked_image(machine, binding, limits, layout)?;
    let mut capture = with_initial(
        ir,
        &image,
        binding,
        limits,
        concrete,
        match profile {
            ExecutionProfile::Trace => InitialMode::Vector,
            ExecutionProfile::LengthCoverage | ExecutionProfile::PacketDelivery => {
                InitialMode::UpstreamVector
            }
        },
        |shared, inputs, isa, pc, state| {
            let packet = if matches!(profile, ExecutionProfile::PacketDelivery) {
                Some(local::PacketRegisters::new(
                    shared, limits, inputs, concrete,
                )?)
            } else {
                None
            };
            let configuration = local::Traversal {
                isa,
                pc,
                packet,
                record_regions: matches!(profile, ExecutionProfile::LengthCoverage),
            };
            local::compose(shared, &image, limits, inputs, configuration, state)
        },
    )?;
    bind_pins(&mut capture.execution, limits, concrete);
    Ok(capture)
}

fn execute_typed(
    machine: &[u8],
    binding: &Binding,
    limits: &Limits,
    concrete: Option<&BTreeMap<String, u64>>,
) -> Result<ebpf::TypedExecution, String> {
    let (capture, accesses) =
        execute_typed_recording(machine, binding, limits, concrete, None, false)?;
    Ok(ebpf::TypedExecution {
        execution: capture.execution,
        accesses,
    })
}

fn execute_typed_recording(
    machine: &[u8],
    binding: &Binding,
    limits: &Limits,
    concrete: Option<&BTreeMap<String, u64>>,
    layout: Option<&str>,
    capture_packet: bool,
) -> Result<(CapturedExecution, Vec<Vec<ebpf::BoundAccess>>), String> {
    std::panic::catch_unwind(|| {
        if limits.packet_capacity > MAX_PACKET_LENGTH {
            return Err(format!(
                "model packet capacity is at most {MAX_PACKET_LENGTH} bytes"
            ));
        }
        let image = checked_image(machine, binding, limits, layout)?;
        let (mut capture, accesses) = with_initial(
            ebpf::IR,
            &image,
            binding,
            limits,
            concrete,
            InitialMode::VectorBranches,
            |shared, inputs, isa, pc, state| {
                inference::capture_linked(
                    shared,
                    &image,
                    binding,
                    limits,
                    inputs,
                    concrete,
                    isa,
                    pc,
                    state,
                    capture_packet,
                )
            },
        )?;
        bind_pins(&mut capture.execution, limits, concrete);
        Ok((capture, accesses))
    })
    .map_err(panic_detail)?
}

fn bind_pins(execution: &mut Execution, limits: &Limits, concrete: Option<&BTreeMap<String, u64>>) {
    let Some(pins) = concrete.filter(|pins| !pins.is_empty()) else {
        return;
    };
    let mut pinned_conditions = String::new();
    let mut pinned_declarations = String::new();
    let mut pinned_inputs = BTreeMap::new();
    for (index, input) in inputs(limits).into_iter().enumerate() {
        if let Some(&value) = pins.get(&input.name) {
            // Carry bindings in the exported path condition. The executor reads
            // their literals and needs no solver declarations for these inputs.
            let symbol = format!("pinned_{index}");
            writeln!(
                pinned_declarations,
                "(declare-const {symbol} (_ BitVec {}))",
                input.width
            )
            .unwrap();
            write!(
                pinned_conditions,
                " (= {symbol} (_ bv{value} {}))",
                input.width
            )
            .unwrap();
            pinned_inputs.insert(input.name, symbol);
        }
    }

    let relations = execution
        .paths
        .iter_mut()
        .map(|path| &mut path.relation)
        .chain(
            execution
                .obligations
                .iter_mut()
                .filter_map(|path| path.relation.as_mut()),
        );
    for relation in relations {
        relation.smtlib.push_str(&pinned_declarations);
        relation.predicate = format!("(and {}{pinned_conditions})", relation.predicate);
        relation.inputs.extend(pinned_inputs.clone());
    }
}

fn checked_image(
    machine: &[u8],
    binding: &Binding,
    limits: &Limits,
    layout: Option<&str>,
) -> Result<image::Image, String> {
    validate_binding(binding, limits, machine.len())?;
    image::Image::load_with_layout(machine, binding, layout, limits.map.as_ref())
}

#[derive(Clone, Copy)]
enum InitialMode {
    Vector,
    VectorBranches,
    UpstreamVector,
    VectorJit,
    Ranked,
    RankedJit,
}

fn with_initial<T>(
    ir: &str,
    image: &image::Image,
    binding: &Binding,
    limits: &Limits,
    concrete: Option<&BTreeMap<String, u64>>,
    mode: InitialMode,
    run: impl for<'ir> FnOnce(
        &State<'ir>,
        &Inputs,
        u64,
        Name,
        local::MachineState<'ir>,
    ) -> Result<T, String>,
) -> Result<T, String> {
    let array_packet = matches!(mode, InitialMode::Ranked | InitialMode::RankedJit);
    if array_packet && concrete.is_some() {
        return Err("the ranked packet array requires unpinned inputs".into());
    }
    let lookup_key = zencode::encode(ebpf::LOOKUP_KEY);
    let mut symbols = Symtab::new();
    let mut defs = IrParser::new()
        .parse(&mut symbols, new_ir_lexer(ir))
        .map_err(|e| e.to_string())?;
    let storage = storage::consumers(&symbols);
    vector::install(
        &mut defs,
        array_packet,
        matches!(mode, InitialMode::VectorBranches),
        &storage,
    );
    if matches!(mode, InitialMode::VectorBranches) {
        symbols.intern(&lookup_key);
        vector::install_hash_lookup(&mut defs, &symbols)?;
    }
    pmp::install(&mut defs, &symbols);
    if matches!(mode, InitialMode::VectorJit | InitialMode::RankedJit) {
        jit::install_access_trace(&mut defs, &mut symbols)?;
    }
    let extent_register = symbols.get(&zencode::encode("xdp_packet_extent"));
    if extent_register.is_none() && limits.packet_capacity > LEGACY_PACKET_EXTENT {
        return Err("model lacks extended packet storage".into());
    }
    let types = IRTypeInfo::new(&defs);
    let pc = symbols
        .get(&zencode::encode("xdp_pc"))
        .ok_or("model lacks xdp_pc")?;
    let mut config = local_config(pc);
    if matches!(mode, InitialMode::VectorBranches) {
        crate::model::trace_comparisons(&symbols, &mut config);
    }
    let arch = initialize_architecture(
        &mut defs,
        symbols,
        types,
        &config,
        AssertionMode::Pessimistic,
        true,
    );
    let shared = &arch.shared_state;
    let mut initializers = ["xdp_initialize_ebpf", "xdp_initialize"]
        .into_iter()
        .filter(|name_str| {
            name(shared, name_str).is_ok_and(|id| shared.functions.contains_key(&id))
        });
    let initializer = initializers.next();
    if matches!(mode, InitialMode::UpstreamVector) && initializer.is_none() {
        return Err("this analysis requires an upstream XDP model initializer".into());
    }
    if initializers.next().is_some() {
        return Err("model exports more than one XDP initializer".into());
    }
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
    let input_layout = if array_packet {
        inputs_with_packet_offsets(limits, [])
    } else {
        inputs(limits)
    };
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
        None if initializer.is_some() && key == "packet_length" && limits.packet_capacity == 0 => {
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
    let packet = if array_packet {
        // Each live byte starts free in the original entry domain. The length
        // constraint and Sail's access checks exclude bytes beyond the capacity.
        vector::arbitrary_packet(&mut solver)
    } else {
        let mut bytes = vec![
            bv(0, 8);
            if extent_register.is_some() {
                MAX_PACKET_LENGTH
            } else {
                LEGACY_PACKET_EXTENT
            }
        ];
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
    if matches!(mode, InitialMode::VectorBranches) {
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

    if let Some(reg) = extent_register {
        frame
            .regs_mut()
            .assign(reg, bv(limits.packet_extent(), 64), shared);
    }
    if let Ok(id) = name(shared, "xdp_stack_initialized") {
        frame
            .regs_mut()
            .assign(id, Val::Vector(vec![bv(0, 1); STACK_SIZE]), shared);
    }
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
        matches!(mode, InitialMode::VectorBranches),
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
    if let Some(initializer) = initializer {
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
        if initializer == "xdp_initialize_ebpf" {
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

impl NativeObservation {
    fn is_fault(&self) -> bool {
        matches!(
            self.kind,
            "runtime_packet_bounds" | "runtime_uninitialized_stack"
        )
    }

    pub fn render(&self) -> Result<Observation, String> {
        Ok(Observation {
            kind: self.kind.into(),
            pc: self.file_offset,
            fields: self
                .fields
                .iter()
                .map(|(key, value)| Ok((key.clone(), relation::value_expr(value)?)))
                .collect::<Result<_, String>>()?,
        })
    }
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
                relation::value_expr(field("value")?)?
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
