//! Operand provenance for the XDP Sail access interface.
//!
//! A rule is decoded from the linked instruction independently of path
//! feasibility. Its address operand is resolved against the incoming facts.
//! Sail supplies the actual request. Bindings constrain its object, not its value.
use std::{collections::BTreeMap, sync::Arc};

use isla_lib::{
    bitvector::b129::B129,
    smt::{
        SmtResult, Solver,
        smtlib::{Exp, bits64},
    },
    source_loc::SourceLoc,
};
use object::{Object, ObjectSection, SectionIndex};

use super::image::Image;
use super::{
    Binding, Frame, Isa, Limits, MapBinding, MapContract, MapKind, State, Value, as_u64, bv, name,
    reg,
};
use crate::{equivalence::Execution, program, relation::value_smt};

#[cfg(test)]
pub(crate) mod tests;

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
    let mut map = None;
    for relocation in program
        .instructions
        .iter()
        .flat_map(|inst| &inst.relocations)
    {
        let Some(section) = relocation
            .symbol_section
            .and_then(|index| elf.section_by_index(SectionIndex(index)).ok())
            .and_then(|section| section.name().ok())
        else {
            continue;
        };
        if !matches!(section, ".maps" | "maps") {
            continue;
        }
        let id = relocation
            .symbol_index
            .ok_or("map relocation has no ELF symbol ID")? as u64;
        if let Some(contract) = &map {
            let contract: &MapContract = contract;
            if contract.id != id {
                return Err("the XDP model supports one bound map".into());
            }
            continue;
        }
        let [kind, key, value, entries] =
            program::elf_map_shape(machine, relocation).map_err(|error| format!("{error:#}"))?;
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
        map = Some(MapContract {
            id,
            kind,
            entries: entries as usize,
            value_bytes: value,
        });
    }
    Ok((binding, map))
}

/// Run the typed Sail model on an ELF XDP entry. Map identity and shape come
/// from the ELF relocation and map declaration.
pub fn execute_xdp(
    machine: &[u8],
    limits: &Limits,
    pins: Option<&BTreeMap<String, u64>>,
) -> Result<TypedExecution, String> {
    let (binding, map) = xdp_binding(machine)?;
    if limits.map.is_some() {
        return Err("execute_xdp derives the map contract from the object".into());
    }
    let mut limits = limits.clone();
    limits.map = map;
    super::execute_typed(machine, &binding, &limits, pins)
}

/// Access operands are scoped by the Isla relation of the corresponding
/// completed path. Stack accesses are evidence even when they emit no event.
#[derive(Debug)]
pub struct TypedExecution {
    pub execution: Execution,
    pub accesses: Vec<Vec<BoundAccess>>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ObjectId {
    Packet,
    Context,
    Stack,
    ReadOnly,
    MapValue(u64),
}

impl ObjectId {
    pub(super) fn tag(self) -> u64 {
        match self {
            Self::Packet => 1,
            Self::Context => 2,
            Self::Stack => 3,
            Self::ReadOnly => 4,
            Self::MapValue(_) => 5,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize)]
pub enum Direction {
    Read,
    Write,
    LookupKey,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize)]
pub struct AccessRule {
    pub base_register: usize,
    pub displacement: i16,
    pub width: u8,
    pub direction: Direction,
}

impl AccessRule {
    pub(super) fn decode(word: u64) -> Option<Self> {
        let opcode = word as u8;
        let class = opcode & 7;
        if opcode == 0x85 && (word >> 32) == 1 && (word >> 12) & 0xf == 0 {
            return Some(Self {
                base_register: 2,
                displacement: 0,
                width: 4,
                direction: Direction::LookupKey,
            });
        }
        if !((opcode & 0xe0 == 0x60 && matches!(class, 1..=3))
            || (opcode & 0xe0 == 0x80 && class == 1))
        {
            return None;
        }
        let (base_register, direction) = if class == 1 {
            ((word >> 12) & 0xf, Direction::Read)
        } else {
            ((word >> 8) & 0xf, Direction::Write)
        };
        Some(Self {
            base_register: base_register as usize,
            displacement: (word >> 16) as i16,
            width: match opcode & 0x18 {
                0 => 4,
                8 => 2,
                16 => 1,
                _ => 8,
            },
            direction,
        })
    }
}

#[derive(Clone, Debug)]
pub enum PointerOrigin {
    EntryRegister(usize),
    ContextField {
        instruction: u64,
        offset: i64,
    },
    ReadOnlyRelocation {
        instruction: u64,
    },
    Lookup {
        instruction: u64,
        key: Value,
        result: Value,
    },
}

#[derive(Clone, Debug)]
pub struct OffsetTerm {
    pub instruction: u64,
    pub register: usize,
    pub subtract: bool,
    pub operand: Value,
}

#[derive(Clone, Debug)]
pub struct BoundAccess {
    pub instruction: u64,
    pub file_offset: u64,
    pub rule: AccessRule,
    pub object: ObjectId,
    pub origin: Arc<PointerOrigin>,
    pub constant_offset: i64,
    pub variable_offset: Vec<OffsetTerm>,
    pub base: Value,
    pub offset: Value,
    /// Effective data in Sail's trace scope. A failed packet read has no data.
    pub data: Option<Value>,
    pub key: Option<Value>,
}

/// The map business key identifies a value object and is captured by lookup.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LogicalObject {
    Packet,
    Context,
    Stack,
    ReadOnly,
    MapValue { id: u64, business_key: Value },
}

/// A byte interval [start, start + width) in a logical object. The start is
/// a native value in the associated checkpoint, signed for the stack frame.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MemoryKey {
    pub object: LogicalObject,
    pub start: Value,
    pub width: u8,
}

impl BoundAccess {
    pub fn memory_key(&self) -> Option<MemoryKey> {
        let object = match self.object {
            ObjectId::Packet => LogicalObject::Packet,
            ObjectId::Context => LogicalObject::Context,
            ObjectId::Stack => LogicalObject::Stack,
            ObjectId::ReadOnly => LogicalObject::ReadOnly,
            ObjectId::MapValue(id) => LogicalObject::MapValue {
                id,
                business_key: self.key.clone()?,
            },
        };
        Some(MemoryKey {
            object,
            start: self.offset.clone(),
            width: self.rule.width,
        })
    }
}

#[derive(Clone, Debug)]
pub struct Pointer {
    pub object: ObjectId,
    pub origin: Arc<PointerOrigin>,
    pub constant: i64,
    pub terms: Vec<OffsetTerm>,
    pub packet_end: bool,
}

impl Pointer {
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

#[derive(Clone, Debug)]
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
    pub binding: Option<Register>,
    previous: Option<Arc<StackWrite>>,
}

#[derive(Clone)]
pub(super) struct Registers {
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

fn gprs<'a>(shared: &State<'_>, frame: &'a Frame<'_>) -> Result<&'a [Value], String> {
    match reg(frame, name(shared, "xdp_regs")?) {
        Some(Value::Vector(v)) if v.len() >= 11 => Ok(&v[..11]),
        _ => Err("missing eBPF GPR vector".into()),
    }
}

impl Registers {
    pub(super) fn binding(&self, register: usize) -> Option<&Register> {
        self.gpr.get(register)
    }

    pub(super) fn stack_writes(&self) -> impl Iterator<Item = &StackWrite> {
        std::iter::successors(self.stack_writes.as_deref(), |write| {
            write.previous.as_deref()
        })
    }

    fn stack_binding(
        &self,
        offset: &Value,
        solver: &mut Solver<B129>,
    ) -> Result<Option<&Register>, String> {
        let start = value_smt(offset)?;
        let end = Exp::Bvadd(Box::new(start.clone()), Box::new(bits64(8, 64)));
        let mut uncovered = Exp::Bool(true);
        let loc = SourceLoc::unknown();
        for write in self.stack_writes() {
            if uncovered == Exp::Bool(false) {
                break;
            }
            // Signed offsets lie in the active frame on this successful path.
            let (same_start, disjoint) = if offset == &write.offset {
                (Exp::Bool(true), Exp::Bool(false))
            } else if let (Some(start), Some(write_start)) = (as_u64(offset), as_u64(&write.offset))
            {
                let start = start as i64;
                let write_start = write_start as i64;
                (
                    Exp::Bool(false),
                    Exp::Bool(
                        start + 8 <= write_start || write_start + i64::from(write.width) <= start,
                    ),
                )
            } else {
                let write_start = value_smt(&write.offset)?;
                let write_end = Exp::Bvadd(
                    Box::new(write_start.clone()),
                    Box::new(bits64(write.width.into(), 64)),
                );
                (
                    Exp::Eq(Box::new(start.clone()), Box::new(write_start.clone())),
                    Exp::Or(
                        Box::new(Exp::Bvsle(Box::new(end.clone()), Box::new(write_start))),
                        Box::new(Exp::Bvsle(Box::new(write_end), Box::new(start.clone()))),
                    ),
                )
            };
            if let Some(binding) = &write.binding {
                let reaches = Exp::And(Box::new(uncovered.clone()), Box::new(same_start)).eval();
                if reaches != Exp::Bool(false) {
                    let excluded = Exp::Not(Box::new(reaches.clone()));
                    if reaches == Exp::Bool(true)
                        || solver.check_sat_with(&excluded, loc) == SmtResult::Unsat
                    {
                        return Ok(Some(binding));
                    }
                    if !matches!(binding, Register::Scalar(_))
                        && solver.check_sat_with(&reaches, loc) != SmtResult::Unsat
                    {
                        return Err(format!(
                            "stack load might recover the binding written at {:#x}",
                            write.instruction
                        ));
                    }
                }
            }
            uncovered = Exp::And(Box::new(uncovered), Box::new(disjoint)).eval();
        }
        Ok(None)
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
        let selector = selector.filter(|rule| rule.direction != Direction::LookupKey ||
            matches!(self.gpr[1], Register::Map(_)) && matches!(&self.gpr[2], Register::Pointer(p)
                if !p.packet_end && matches!(p.object, ObjectId::Stack | ObjectId::Packet | ObjectId::ReadOnly)));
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
            && let PointerOrigin::Lookup { key, result, .. } = pointer.origin.as_ref()
        {
            for (register, value) in [("xdp_ebpf_map_pointer", result), ("xdp_ebpf_map_key", key)] {
                frame
                    .regs_mut()
                    .assign(name(shared, register)?, value.clone(), shared);
            }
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
        before: &Frame<'_>,
        after: &Frame<'_>,
        file_offset: u64,
        memory: Option<&Value>,
        lookup_hit: Option<bool>,
        solver: &mut Solver<B129>,
    ) -> Result<(Self, Option<BoundAccess>), String> {
        let mut next = self.clone();
        let opcode = step.word as u8;
        let dst = ((step.word >> 8) & 0xf) as usize;
        let src = ((step.word >> 12) & 0xf) as usize;
        let imm = (step.word >> 32) as i32 as i64;
        if dst >= next.gpr.len() || src >= next.gpr.len() {
            return Err(format!(
                "invalid eBPF register operand at {:#x}",
                step.address
            ));
        }
        let scalar = Register::Scalar(None);
        let native = |register| -> Result<Value, String> {
            reg(after, name(shared, register)?)
                .cloned()
                .ok_or_else(|| format!("Sail did not supply {register}"))
        };
        let mut access = None;
        if let Some((rule, pointer, base)) = &step.access {
            let offset = pointer.constant.wrapping_add(i64::from(rule.displacement));
            let effective_offset = native("xdp_object_offset")?;
            let key = match (rule.direction, pointer.origin.as_ref()) {
                (Direction::LookupKey, _) => Some(native("xdp_last_map_key")?),
                (_, PointerOrigin::Lookup { key, .. }) => Some(key.clone()),
                _ => None,
            };
            access = Some(BoundAccess {
                instruction: step.address,
                file_offset,
                rule: *rule,
                object: pointer.object,
                origin: Arc::clone(&pointer.origin),
                constant_offset: offset,
                variable_offset: pointer.terms.clone(),
                base: base.clone(),
                offset: effective_offset.clone(),
                data: Some(
                    memory
                        .ok_or("successful memory operation lacks a native request")?
                        .clone(),
                ),
                key: key.clone(),
            });
            match rule.direction {
                Direction::Read => {
                    next.gpr[dst] = match pointer.object {
                        ObjectId::Context if rule.width == 4 => {
                            match context_pointer_offset(&effective_offset, solver)? {
                                Some(offset) => {
                                    let mut p = Pointer::new(
                                        ObjectId::Packet,
                                        PointerOrigin::ContextField {
                                            instruction: step.address,
                                            offset,
                                        },
                                    );
                                    p.packet_end = offset == 4;
                                    Register::Pointer(p)
                                }
                                None => scalar,
                            }
                        }
                        ObjectId::Stack if rule.width == 8 => self
                            .stack_binding(&effective_offset, solver)?
                            .cloned()
                            .unwrap_or(scalar),
                        _ => scalar,
                    };
                }
                Direction::Write if pointer.object == ObjectId::Stack => {
                    next.stack_writes = Some(Arc::new(StackWrite {
                        instruction: step.address,
                        offset: effective_offset,
                        width: rule.width,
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
                                key: key.ok_or("missing Sail lookup key")?,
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
                        pointer.constant = offset as i64;
                        Register::Pointer(pointer)
                    } else if let Some((handle, id)) = self.map
                        && src == 1
                        && handle == value
                    {
                        Register::Map(id)
                    } else {
                        Register::Scalar(Some(value as i64))
                    };
                }
                0xbf if (step.word >> 16) as u16 == 0 => next.gpr[dst] = self.gpr[src].clone(),
                0xbf => {
                    next.gpr[dst] =
                        Register::Scalar(as_u64(&gprs(shared, after)?[dst]).map(|v| v as i64));
                }
                0xb7 => next.gpr[dst] = Register::Scalar(Some(imm)),
                0xb4 => next.gpr[dst] = Register::Scalar(Some(i64::from(imm as u32))),
                0x07 | 0x0f | 0x17 | 0x1f => {
                    let subtract = opcode & 0x10 != 0;
                    // ADD64 is commutative. The verifier also permits a scalar
                    // destination and pointer source. Read both before overwriting dst.
                    let (base, offset) = if opcode == 0x0f
                        && matches!(self.gpr[dst], Register::Scalar(_))
                        && matches!(self.gpr[src], Register::Pointer(_))
                    {
                        (src, dst)
                    } else {
                        (dst, src)
                    };
                    let constant = if opcode & 8 == 0 {
                        Some(imm)
                    } else if let Register::Scalar(constant) = self.gpr[offset] {
                        constant
                    } else {
                        next.gpr[dst] = scalar;
                        return Ok((next, access));
                    };
                    next.gpr[dst] = match (&self.gpr[base], constant) {
                        (Register::Pointer(pointer), constant) => {
                            let mut pointer = pointer.clone();
                            if let Some(constant) = constant {
                                pointer.constant = pointer.constant.wrapping_add(if subtract {
                                    constant.wrapping_neg()
                                } else {
                                    constant
                                });
                            } else {
                                pointer.terms.push(OffsetTerm {
                                    instruction: step.address,
                                    register: offset,
                                    subtract,
                                    operand: gprs(shared, before)?[offset].clone(),
                                });
                            }
                            Register::Pointer(pointer)
                        }
                        (Register::Scalar(Some(left)), Some(right)) => {
                            Register::Scalar(Some(if subtract {
                                left.wrapping_sub(right)
                            } else {
                                left.wrapping_add(right)
                            }))
                        }
                        _ => scalar,
                    };
                }
                _ if matches!(opcode & 7, 4 | 7) => next.gpr[dst] = scalar,
                _ => {}
            }
        }
        Ok((next, access))
    }
}

fn context_pointer_offset(
    offset: &Value,
    solver: &mut Solver<B129>,
) -> Result<Option<i64>, String> {
    if let Some(offset) = as_u64(offset) {
        return Ok(matches!(offset, 0 | 4).then_some(offset as i64));
    }
    let offset = value_smt(offset)?;
    let loc = SourceLoc::unknown();
    let mut possible_field = false;
    for field in [0, 4] {
        let is_field = Exp::Eq(Box::new(offset.clone()), Box::new(bits64(field, 64)));
        if solver.check_sat_with(&is_field, loc) != SmtResult::Unsat {
            if solver.check_sat_with(&Exp::Not(Box::new(is_field)), loc) == SmtResult::Unsat {
                return Ok(Some(field as i64));
            }
            possible_field = true;
        }
    }
    if possible_field {
        return Err("context load has no determined packet pointer field".into());
    }
    Ok(None)
}
