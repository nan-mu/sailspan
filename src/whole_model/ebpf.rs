//! Operand provenance for the XDP Sail access interface.
//!
//! A rule is decoded from the linked instruction independently of path
//! feasibility. Its address operand is resolved against the incoming facts.
//! Sail supplies the actual request. Bindings constrain its object, not its value.
use std::{collections::BTreeMap, sync::Arc};

use isla_lib::{bitvector::b129::B129, smt::Checkpoint};

use super::image::{Image, map_relocations};
use super::{
    Binding, Frame, Isa, MapBinding, MapContract, MapKind, State, Value, as_u64, bv, name, reg,
};
use crate::program;

mod bindings;
pub(super) mod runtime;
pub(crate) mod storage;

/// Formal name for the business key carried by a lookup reference. It has
/// no address in the ISA register file and is never written by Sail.
pub(super) const LOOKUP_KEY: &str = "sailspan_lookup_key";

pub(super) const IR: &str = include_str!("../../model/ebpf-typed-xdp.ir");

pub fn xdp_binding(machine: &[u8]) -> Result<(Binding, Option<MapContract>), String> {
    let program = program::inspect(machine).map_err(|error| format!("{error:#}"))?;
    let elf = object::File::parse(machine).map_err(|error| error.to_string())?;
    let mut entries = program
        .sections
        .iter()
        .filter(|section| section.name == "xdp" || section.name.starts_with("xdp/"));
    let entry = match (entries.next(), entries.next()) {
        (Some(entry), None) => entry.name.clone(),
        (None, _) if program.sections.len() == 1 && program.sections[0].entries.len() == 1 => {
            program.sections[0].entries[0].name.clone()
        }
        _ => return Err("expected a single eBPF XDP entry".into()),
    };
    let mut binding = Binding::new(Isa::Ebpf, entry);
    binding.packet_base = 0x10000;
    // Use the lowest referenced symbol ID as the logical ID for aliases.
    let mut symbols = map_relocations(&elf, &program)?.into_iter();
    let Some((id, relocation)) = symbols.next() else {
        return Ok((binding, None));
    };
    let shape = |reloc| program::elf_map_shape(machine, reloc).map_err(|e| format!("{e:#}"));
    let fields = shape(relocation)?;
    for (_, alias) in symbols {
        if shape(alias)? != fields {
            return Err("ELF map aliases disagree on the map declaration".into());
        }
    }
    let [kind, key, value, entries] = fields;
    let kind = match kind {
        1 => MapKind::Hash,
        2 => MapKind::Array,
        _ => return Err("XDP map must be an array or hash".into()),
    };
    if key != 4 {
        return Err("XDP map keys must be 32 bits".into());
    }
    binding.map = Some(MapBinding {
        symbol: Some(relocation.symbol.clone()),
        handle: 0x8000,
        values_base: 0x9000,
    });
    let map = MapContract {
        id: id as u64,
        kind,
        entries: entries as usize,
        value_bytes: value,
    };
    Ok((binding, Some(map)))
}

pub use super::access::{
    AccessRule, BoundAccess, Direction, LogicalObject, MemoryKey, ObjectId, OffsetTerm,
    PointerOrigin,
};

use super::inference::SailInterface;
pub(super) static INTERFACE: SailInterface = SailInterface {
    alignment: 8,
    architectural_pc: None,
    entities: &[
        "xdp_pc",
        "xdp_redirected",
        "xdp_regs",
        "xdp_len",
        "xdp_packet",
        "xdp_ctx_extra",
        "xdp_stack",
        "xdp_stack_initialized",
        "xdp_packet_base",
        "xdp_packet_extent",
        "xdp_ctx_base",
        "xdp_stack_top",
        "xdp_map_keys",
        "xdp_map_values",
        "xdp_map_present",
        "xdp_map_base",
        "xdp_map_values_base",
        "xdp_map_entries",
        "xdp_map_id",
        "xdp_map_is_array",
        "xdp_map_value_width",
        "xdp_last_map_ptr",
        "xdp_last_map_key",
        "xdp_last_map_hit",
        "ebpf_helper_result",
        "xdp_check_stack_initialization",
        "xdp_lookup_target",
        "xdp_rodata_base",
        "xdp_rodata_len",
        "xdp_rodata",
        "host_endian",
        "rax",
        "runtime_control",
        "tail_call_map_max_entries",
        "probe_load_active",
        "ebpf_dirty_gprs",
    ],
};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pointer {
    pub object: ObjectId,
    pub origin: Arc<PointerOrigin>,
    /// A relocation plus at most usize::MAX signed 32-bit immediates.
    /// Keep the mathematical sum separate from Sail's 64-bit register value.
    pub constant: i128,
    pub terms: Vec<OffsetTerm>,
    pub packet_end: bool,
}

impl Pointer {
    pub(super) fn sources(&self) -> impl Iterator<Item = &Value> {
        let lookup = match self.origin.as_ref() {
            PointerOrigin::Lookup { key, result, .. } => Some([key, result]),
            _ => None,
        };
        self.terms
            .iter()
            .map(|term| &term.operand)
            .chain(lookup.into_iter().flatten())
    }

    fn new(object: ObjectId, origin: PointerOrigin) -> Self {
        Self {
            object,
            origin: Arc::new(origin),
            constant: 0,
            terms: Vec::new(),
            packet_end: false,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Register {
    Scalar(Option<i64>),
    Map(u64),
    Pointer(Pointer),
}

/// A committed stack write on one path. Its offset is relative to R10 and
/// uses the symbols of that path's relation. Links preserve execution order.
pub struct StackWrite {
    pub instruction: u64,
    pub offset: Value,
    pub width: u8,
    /// The bytes committed by the native request, in the same scope as offset.
    pub data: Value,
    pub binding: Option<Register>,
    previous: Option<Arc<StackWrite>>,
}

#[derive(Clone)]
/// Joint object bindings at an instruction boundary. A pointer carries its
/// original lookup key and result through moves, arithmetic and intact spills.
/// The linked map and read-only relocation identities are fixed for this image.
pub struct Registers {
    gpr: [Register; 11],
    stack_writes: Option<Arc<StackWrite>>,
    map: Option<(u64, u64)>,
    read_only_loads: Arc<BTreeMap<u64, u64>>,
}

pub(super) struct Prepared {
    address: u64,
    word: u64,
    extra: u64,
    access: Option<(AccessRule, Pointer, Value)>,
}

impl Prepared {
    pub(super) fn object(&self) -> Option<ObjectId> {
        self.access.as_ref().map(|(_, p, _)| p.object)
    }
    pub(super) fn pointer(&self) -> Option<(&Value, &Value)> {
        match self.access.as_ref()?.1.origin.as_ref() {
            PointerOrigin::Lookup { result, key, .. } => Some((result, key)),
            _ => None,
        }
    }
    /// A memory action can complete before a later refusal in this instruction.
    pub(super) fn bind_access(
        &self,
        file_offset: u64,
        effective_offset: &Value,
        data: &Value,
    ) -> Result<BoundAccess, String> {
        let (rule, pointer, base) = self
            .access
            .as_ref()
            .ok_or("native access without prepared operands")?;
        let offset = pointer.constant + i128::from(rule.displacement);
        let key = match (rule.direction, pointer.origin.as_ref()) {
            (Direction::LookupKey, _) => Some(data.clone()),
            (_, PointerOrigin::Lookup { key, .. }) => Some(key.clone()),
            _ => None,
        };
        Ok(BoundAccess {
            instruction: self.address,
            file_offset,
            rule: Some(*rule),
            width: rule.width,
            direction: rule.direction,
            object: pointer.object,
            origin: Arc::clone(&pointer.origin),
            constant_offset: Some(offset),
            variable_offset: pointer.terms.clone(),
            base: base.clone(),
            offset: effective_offset.clone(),
            data: Some(data.clone()),
            key,
        })
    }
}

/// A completed native step may have several disjoint provenance cases.
/// Unknown feasibility belongs to the individual guarded checkpoint.
pub(super) struct Advance {
    pub checkpoint: Checkpoint<B129>,
    pub registers: Registers,
    pub unresolved: Option<String>,
}

impl Advance {
    fn resolved(registers: Registers, checkpoint: &Checkpoint<B129>) -> Self {
        Self {
            checkpoint: checkpoint.clone(),
            registers,
            unresolved: None,
        }
    }
}

fn gprs<'a>(shared: &State<'_>, frame: &'a Frame<'_>) -> Result<&'a [Value], String> {
    match reg(frame, name(shared, "xdp_regs")?) {
        Some(Value::Vector(v)) if v.len() >= 11 => Ok(&v[..11]),
        _ => Err("missing eBPF GPR vector".into()),
    }
}

impl Registers {
    /// A common stack lineage is a sufficient witness for byte provenance.
    /// A separate but equivalent write history can always be re-evaluated.
    pub(super) fn same_bindings(&self, other: &Self) -> bool {
        let same_writes = match (&self.stack_writes, &other.stack_writes) {
            (None, None) => true,
            (Some(x), Some(y)) => Arc::ptr_eq(x, y),
            _ => false,
        };
        same_writes
            && self.gpr == other.gpr
            && self.map == other.map
            && self.read_only_loads == other.read_only_loads
    }

    pub fn binding(&self, register: usize) -> Option<&Register> {
        self.gpr.get(register)
    }

    pub fn stack_writes(&self) -> impl Iterator<Item = &StackWrite> {
        std::iter::successors(self.stack_writes.as_deref(), |write| {
            write.previous.as_deref()
        })
    }

    pub(super) fn entry(image: &Image, binding: &Binding, map: Option<&MapContract>) -> Self {
        let mut gpr = std::array::from_fn(|_| Register::Scalar(None));
        for (index, object) in [(1, ObjectId::Context), (10, ObjectId::Stack)] {
            gpr[index] =
                Register::Pointer(Pointer::new(object, PointerOrigin::EntryRegister(index)));
        }
        Self {
            gpr,
            stack_writes: None,
            read_only_loads: Arc::new(
                image
                    .instructions
                    .iter()
                    .filter_map(|(&pc, inst)| inst.read_only_offset.map(|offset| (pc, offset)))
                    .collect(),
            ),
            map: binding
                .map
                .as_ref()
                .zip(map)
                .map(|(binding, map)| (binding.handle, map.id)),
        }
    }

    pub(super) fn prepare<'a>(
        &self,
        address: u64,
        word: u64,
        extra: u64,
        selector: Option<AccessRule>,
        shared: &State<'a>,
        frame: &mut Frame<'a>,
    ) -> Result<Prepared, String> {
        if word as u8 == 0x85 && (word >> 12) & 0xf == 1 {
            return Err(format!(
                "internal eBPF call at {address:#x} is outside the typed model"
            ));
        }
        // A call is observable even when the environment cannot resolve its arguments.
        // Tag zero dispatches to the refusal path after the native request.
        let selector = selector.filter(|rule| {
            rule.direction != Direction::LookupKey
                || matches!(self.gpr[1], Register::Map(_))
                    && matches!(&self.gpr[2], Register::Pointer(p)
                        if !p.packet_end && matches!(p.object, ObjectId::Stack | ObjectId::Packet
                            | ObjectId::ReadOnly | ObjectId::MapValue(_)))
        });
        let access = selector
            .map(|rule| {
                let Some(Register::Pointer(pointer)) = self.gpr.get(rule.base_register) else {
                    return Err(format!(
                        "no XDP pointer provenance for r{} at {address:#x}",
                        rule.base_register
                    ));
                };
                if pointer.packet_end {
                    return Err(format!(
                        "packet end is not an access operand at {address:#x}"
                    ));
                }
                Ok((
                    rule,
                    pointer.clone(),
                    gprs(shared, frame)?[rule.base_register].clone(),
                ))
            })
            .transpose()?;
        let tag = access
            .as_ref()
            .map_or(0, |(_, pointer, _)| pointer.object.tag());
        frame
            .regs_mut()
            .assign(name(shared, "xdp_ebpf_object")?, bv(tag, 8), shared);
        if let Some((_, pointer, _)) = &access
            && let PointerOrigin::Lookup { result, .. } = pointer.origin.as_ref()
        {
            frame.regs_mut().assign(
                name(shared, "xdp_ebpf_map_pointer")?,
                result.clone(),
                shared,
            );
        }
        Ok(Prepared {
            address,
            word,
            extra,
            access,
        })
    }

    pub(super) fn advance(
        &self,
        step: &Prepared,
        shared: &State<'_>,
        (before, after): (&Frame<'_>, &Frame<'_>),
        access: Option<&BoundAccess>,
        lookup_hit: Option<bool>,
        checkpoint: &Checkpoint<B129>,
    ) -> Result<Vec<Advance>, String> {
        let mut next = self.clone();
        let opcode = step.word as u8;
        let dst = ((step.word >> 8) & 0xf) as usize;
        let src = ((step.word >> 12) & 0xf) as usize;
        if dst >= next.gpr.len() || src >= next.gpr.len() {
            return Err(format!(
                "invalid eBPF register operand at {:#x}",
                step.address
            ));
        }
        let post = &gprs(shared, after)?[dst];
        let scalar = Register::Scalar(as_u64(post).map(|v| v as i64));
        if let Some((rule, pointer, _)) = &step.access {
            let access = access.ok_or("successful operation lacks a native request")?;
            let data = access.data.as_ref().ok_or("missing native request value")?;
            match rule.direction {
                Direction::Read => {
                    let branches = bindings::bind(
                        next,
                        dst,
                        step.address,
                        post,
                        bindings::Source::Load(access),
                        checkpoint,
                    )?;
                    return Ok(branches);
                }
                Direction::Write if pointer.object == ObjectId::Stack => {
                    next.stack_writes = Some(Arc::new(StackWrite {
                        instruction: step.address,
                        offset: access.offset.clone(),
                        width: rule.width,
                        data: data.clone(),
                        binding: (rule.width == 8 && opcode & 7 == 3)
                            .then(|| self.gpr[src].clone()),
                        previous: self.stack_writes.clone(),
                    }));
                }
                Direction::Write => {}
                Direction::LookupKey => {
                    let Register::Map(id) = self.gpr[1] else {
                        return Err("missing typed map handle".into());
                    };
                    next.gpr[1..6].fill(Register::Scalar(None));
                    next.gpr[0] = match lookup_hit {
                        Some(false) => Register::Scalar(Some(0)),
                        Some(true) => Register::Pointer(Pointer::new(
                            ObjectId::MapValue(id),
                            PointerOrigin::Lookup {
                                instruction: step.address,
                                key: data.clone(),
                                result: gprs(shared, after)?[0].clone(),
                            },
                        )),
                        _ => return Err("Sail lookup result has no definite hit or miss".into()),
                    };
                }
            }
        } else {
            match opcode {
                0x18 => {
                    let value = (step.word >> 32) | (step.extra & 0xffff_ffff_0000_0000);
                    next.gpr[dst] = if let Some(&offset) = self.read_only_loads.get(&step.address) {
                        let mut pointer = Pointer::new(
                            ObjectId::ReadOnly,
                            PointerOrigin::ReadOnlyRelocation {
                                instruction: step.address,
                            },
                        );
                        pointer.constant = i128::from(offset);
                        Register::Pointer(pointer)
                    } else if src == 1 {
                        let Some((_, id)) = self.map.filter(|&(handle, _)| handle == value) else {
                            return Err(format!("unbound map FD at {:#x}", step.address));
                        };
                        Register::Map(id)
                    } else {
                        scalar
                    };
                }
                0xbf if (step.word >> 16) as u16 == 0 => next.gpr[dst] = self.gpr[src].clone(),
                0x07 | 0x17 | 0x0f | 0x1f => {
                    // Read both ADD64 operands before writing dst. Only SUB64
                    // with a pointer on the left can retain a binding.
                    let operands = match (opcode, &self.gpr[dst], &self.gpr[src]) {
                        (0x07 | 0x17, Register::Pointer(p), _) => Some((p, dst, None)),
                        (_, Register::Pointer(p), Register::Scalar(_)) => Some((p, dst, Some(src))),
                        (0x0f, Register::Scalar(_), Register::Pointer(p)) => {
                            Some((p, src, Some(dst)))
                        }
                        _ => None,
                    };
                    if let Some((pointer, base, offset)) = operands {
                        let mut pointer = pointer.clone();
                        let subtract = opcode & 0x10 != 0;
                        let pre = gprs(shared, before)?;
                        let displacement = if let Some(register) = offset {
                            let operand = pre[register].clone();
                            pointer.terms.push(OffsetTerm {
                                instruction: step.address,
                                register,
                                subtract,
                                operand: operand.clone(),
                            });
                            operand
                        } else {
                            let imm = (step.word >> 32) as i32;
                            let delta = i128::from(imm);
                            pointer.constant += if subtract { -delta } else { delta };
                            bv(imm as u64, 64)
                        };
                        let source = bindings::Source::Arithmetic {
                            pointer,
                            base: &pre[base],
                            displacement,
                            subtract,
                        };
                        let branches =
                            bindings::bind(next, dst, step.address, post, source, checkpoint)?;
                        return Ok(branches);
                    }
                    next.gpr[dst] = scalar;
                }
                _ if matches!(opcode & 7, 4 | 7) => next.gpr[dst] = scalar,
                _ => {}
            }
        }
        Ok(vec![Advance::resolved(next, checkpoint)])
    }
}
