use std::collections::{BTreeMap, BTreeSet};

use object::{Object, ObjectSection, ObjectSymbol, SectionFlags, SectionIndex, SymbolIndex};

use super::{Binding, Isa, MAX_PACKET_LENGTH, MapContract, portable};
use crate::program;

#[cfg(test)]
mod tests;

pub(crate) struct Instruction {
    pub word: u64,
    pub extra: u64,
    pub file_offset: u64,
    pub unresolved: Option<String>,
    pub read_only_offset: Option<u64>,
}

pub(super) enum Region {
    Node(Vec<u64>),
    Boundary,
}

pub(crate) struct Image {
    pub entry: u64,
    pub instructions: BTreeMap<u64, Instruction>,
    pub(super) regions: BTreeMap<u64, Region>,
    pub rodata: Option<(u64, Vec<u8>)>,
    pub(super) jit_frame: bool,
    pub(super) zero_helper_calls: BTreeSet<u64>,
}

/// One handle represents a single named map at a single ELF extent. Local
/// names can repeat at different offsets. Conversely, loaders that index by
/// map name allocate different maps even for symbols at identical offsets.
/// Only symbols used by instruction relocations participate in the binding.
pub(super) fn map_relocations<'a>(
    elf: &object::File<'_>,
    program: &'a program::Program,
) -> Result<BTreeMap<usize, &'a program::ElfRelocation>, String> {
    let mut symbols = BTreeMap::new();
    let mut declaration = None;
    for reloc in program
        .instructions
        .iter()
        .flat_map(|inst| &inst.relocations)
    {
        let Some(section) = reloc
            .symbol_section
            .and_then(|index| elf.section_by_index(SectionIndex(index)).ok())
            .filter(|section| matches!(section.name(), Ok(".maps" | "maps")))
        else {
            continue;
        };
        let id = reloc
            .symbol_index
            .ok_or("map relocation has no ELF symbol ID")?;
        let symbol = elf
            .symbol_by_index(SymbolIndex(id))
            .map_err(|e| e.to_string())?;
        let name = symbol.name().map_err(|e| e.to_string())?;
        if name.is_empty() || name != reloc.symbol {
            return Err("map relocation lacks a consistent loader name".into());
        }
        let identity = (name, section.index().0, symbol.address(), symbol.size());
        let first = *declaration.get_or_insert(identity);
        if first != identity {
            return Err(format!(
                "the XDP model supports one bound map but found distinct ELF declarations \
                 (name, section, address, size) {first:?} and {identity:?}"
            ));
        }
        symbols.insert(id, reloc);
    }
    Ok(symbols)
}

fn read_only_base(binding: &Binding, size: u64) -> Result<u64, String> {
    let packet_end = binding.packet_base.checked_add(MAX_PACKET_LENGTH as u64);
    let context_end = binding.ctx_base.checked_add(16);
    let map_end = match &binding.map {
        Some(map) => map
            .values_base
            .checked_add(2048)
            .and_then(|end| Some(end.max(map.handle.checked_add(1)?))),
        None => Some(0),
    };
    [packet_end, context_end, map_end, Some(binding.stack_top)]
        .into_iter()
        .try_fold(0, |highest, end| Some(u64::max(highest, end?)))
        .and_then(|end| end.checked_next_multiple_of(8))
        .filter(|end| end.checked_add(size).is_some())
        .ok_or_else(|| "read-only data address overflows".into())
}

impl Image {
    pub fn load(machine: &[u8], binding: &Binding) -> Result<Self, String> {
        Self::load_with_layout(machine, binding, None, None)
    }

    pub(super) fn load_with_layout(
        machine: &[u8],
        binding: &Binding,
        layout: Option<&str>,
        map: Option<&MapContract>,
    ) -> Result<Self, String> {
        match (binding.isa, layout) {
            (Isa::Ebpf, None) => Self::ebpf(machine, binding, map),
            (Isa::Ebpf, Some(layout)) => portable::ebpf_image(layout, machine, binding, map),
            (Isa::Rv32, _) => Self::rv32(machine, binding, layout, map),
        }
    }

    fn ebpf(
        machine: &[u8],
        binding: &Binding,
        contract: Option<&MapContract>,
    ) -> Result<Self, String> {
        let entry = &binding.entry;
        let elf = object::File::parse(machine).map_err(|e| e.to_string())?;
        let object = program::inspect(machine).map_err(|e| format!("{e:#}"))?;
        let mut section_bases = Vec::new();
        let mut next = 0u64;
        for section in &object.sections {
            section_bases.push(next);
            // Leave a guard slot between sections so implicit fallthrough
            // cannot silently cross a section boundary.
            next = next
                .checked_add(section.slots as u64 * 8 + 8)
                .ok_or("image is too large")?;
        }
        let address =
            |inst: &program::Instruction| section_bases[inst.section] + inst.slot as u64 * 8;
        let mut candidates: Vec<_> = object
            .sections
            .iter()
            .flat_map(|section| {
                section
                    .entries
                    .iter()
                    .filter(move |symbol| symbol.name == *entry)
            })
            .map(|symbol| address(&object.instructions[symbol.instruction]))
            .chain(
                object
                    .sections
                    .iter()
                    .filter(|section| section.name == *entry)
                    .map(|section| section_bases[section.index]),
            )
            .collect();
        candidates.sort_unstable();
        candidates.dedup();
        let &[entry] = candidates.as_slice() else {
            return Err(if candidates.is_empty() {
                format!("no eBPF entry `{entry}`")
            } else {
                format!("ambiguous eBPF entry `{entry}`")
            });
        };
        let boundaries: BTreeMap<_, _> = object
            .boundaries
            .iter()
            .map(|b| (b.instruction, b))
            .collect();
        let mut instructions = BTreeMap::new();
        let mut read_only = None;
        let map_symbols = map_relocations(&elf, &object)?;
        let bound_map = binding.map.as_ref().filter(|map| {
            map_symbols
                .values()
                .any(|reloc| map.symbol.as_deref() == Some(&reloc.symbol))
        });
        for inst in &object.instructions {
            let pc = address(inst);
            let mut word = u64::from_le_bytes(inst.bytes[..8].try_into().unwrap());
            let mut extra = inst
                .bytes
                .get(8..16)
                .map_or(0, |bytes| u64::from_le_bytes(bytes.try_into().unwrap()));
            let mut unresolved = None;
            let mut read_only_offset = None;
            match inst.core_relocations.as_slice() {
                [] => {}
                [reloc] if matches!(word & 0xff, 0x61..=0x63 | 0x69..=0x6b | 0xb7) => {
                    match program::xdp_core_offsets(machine, reloc) {
                        Ok((local, offset, _))
                            if word & 0xff == 0xb7
                                && word & 0xffff_f000 == 0
                                && (word >> 32) as i32 == i32::from(local) =>
                        {
                            word = (word & 0xffff_ffff) | (u64::from(offset as u16) << 32);
                        }
                        Ok((local, offset, width))
                            if word & 0xff != 0xb7
                                && width == (if word & 8 == 0 { 4 } else { 2 })
                                && (word >> 16) as i16 == local =>
                        {
                            word = (word & !(0xffff << 16)) | (u64::from(offset as u16) << 16);
                        }
                        Ok((local, _, _)) => {
                            unresolved = Some(format!(
                                "CO-RE instruction encoding or width disagrees with local BTF field at {local} (encoded displacement {})",
                                (word >> 16) as i16
                            ))
                        }
                        Err(error) => unresolved = Some(format!("CO-RE field binding: {error:#}")),
                    }
                }
                _ => unresolved = Some("unresolved CO-RE binding".into()),
            }
            if let [reloc] = inst.relocations.as_slice()
                && let Some(map) = bound_map
                && reloc
                    .symbol_index
                    .is_some_and(|id| map_symbols.contains_key(&id))
                && reloc.kind == object::elf::R_BPF_64_64
                && reloc.offset == inst.slot as u64 * 8
                && reloc.addend == 0
                && (word & 0xff == 0x18)
                && (word >> 12 & 0xf) <= 1
                && word & 0xffff_0000 == 0
                && word >> 32 == 0
                && extra == 0
            {
                if let Some(contract) = contract {
                    let kind = match contract.kind {
                        super::MapKind::Array => 2,
                        super::MapKind::Hash => 1,
                    };
                    match program::elf_map_shape(machine, reloc) {
                        Ok([ty, key, value, entries])
                            if ty == kind
                                && key == 4
                                && value == contract.value_bytes
                                && entries as usize == contract.entries => {}
                        Ok(shape) => {
                            unresolved = Some(format!(
                                "map {} ELF declaration {shape:?} disagrees with contract",
                                reloc.symbol
                            ))
                        }
                        Err(error) => {
                            unresolved =
                                Some(format!("map {} ELF declaration: {error:#}", reloc.symbol))
                        }
                    }
                }
                // ELF links the map handle as a pseudo LDDW operand.
                word = (word & 0x0000_0fff) | 0x1000 | (map.handle << 32);
                extra = map.handle & 0xffff_ffff_0000_0000;
            } else if let [reloc] = inst.relocations.as_slice()
                && reloc.kind == object::elf::R_BPF_64_64
                && let Some(section) = reloc
                    .symbol_section
                    .and_then(|index| elf.section_by_index(SectionIndex(index)).ok())
                && section
                    .name()
                    .is_ok_and(|name| name == ".rodata" || name.starts_with(".rodata."))
                && matches!(section.flags(), SectionFlags::Elf { sh_flags }
                    if sh_flags & u64::from(object::elf::SHF_ALLOC) != 0
                    && sh_flags & u64::from(object::elf::SHF_WRITE | object::elf::SHF_EXECINSTR) == 0)
            {
                let linked = (|| -> Result<(u64, u64), String> {
                    if reloc.offset != inst.slot as u64 * 8
                        || word & 0xffff_f0ff != 0x18
                        || extra as u32 != 0
                    {
                        return Err("read-only relocation does not identify a plain LDDW".into());
                    }
                    let encoded = ((word >> 32) | (extra & 0xffff_ffff_0000_0000)) as i64;
                    let addend = if reloc.implicit_addend {
                        encoded
                    } else {
                        reloc.addend
                    };
                    let offset = reloc
                        .symbol_value
                        .checked_sub(section.address())
                        .and_then(|offset| offset.checked_add_signed(addend))
                        .filter(|&offset| offset < section.size())
                        .ok_or("read-only relocation is outside its section")?;
                    if read_only.is_none() {
                        let data = section.data().map_err(|error| error.to_string())?;
                        if data.len() > 512 {
                            return Err("read-only data exceeds XDP model capacity".into());
                        }
                        let base = read_only_base(binding, data.len() as u64)?;
                        read_only = Some((section.index(), base, data.to_vec()));
                    }
                    let (index, base, _) = read_only.as_ref().unwrap();
                    if *index != section.index() {
                        return Err("the XDP model has one read-only object".into());
                    }
                    Ok((*base + offset, offset))
                })();
                match linked {
                    Ok((address, offset)) => {
                        word = (word & 0xffff_ffff) | (address << 32);
                        extra = address & 0xffff_ffff_0000_0000;
                        read_only_offset = Some(offset);
                    }
                    Err(error) => unresolved = Some(error),
                }
            } else if let [reloc] = inst.relocations.as_slice()
                && let Some(boundary) = boundaries.get(&inst.id)
                && matches!(boundary.kind, program::BoundaryKind::Call)
                && reloc.kind == object::elf::R_BPF_64_32
                && let Some(target) = boundary.target
            {
                let dest = address(&object.instructions[target]);
                let delta = (i128::from(dest) - i128::from(pc)) / 8 - 1;
                if let Ok(imm) = i32::try_from(delta) {
                    word = (word & 0xffff_ffff) | (u64::from(imm as u32) << 32);
                } else {
                    unresolved = Some("eBPF call relocation exceeds the immediate range".into());
                }
            } else if !inst.relocations.is_empty() {
                let names = inst
                    .relocations
                    .iter()
                    .map(|r| r.symbol.as_str())
                    .collect::<Vec<_>>()
                    .join(", ");
                unresolved = Some(format!("unresolved ELF binding for {names}"));
            } else if word & 0xf0ff == 0x1018 {
                // Only a linked pseudo LDDW conveys authority over this map.
                unresolved = Some("pseudo map handle has no ELF relocation".into());
            }
            instructions.insert(
                pc,
                Instruction {
                    word,
                    extra,
                    file_offset: inst.file_offset,
                    unresolved,
                    read_only_offset,
                },
            );
        }
        let mut regions = BTreeMap::new();
        for node in &object.nodes {
            let body: Vec<_> = node
                .instructions
                .iter()
                .map(|&id| address(&object.instructions[id]))
                .collect();
            regions.insert(body[0], Region::Node(body));
        }
        for boundary in &object.boundaries {
            regions.insert(
                address(&object.instructions[boundary.instruction]),
                Region::Boundary,
            );
        }
        Ok(Self {
            entry,
            instructions,
            regions,
            rodata: read_only.map(|(_, base, data)| (base, data)),
            jit_frame: false,
            zero_helper_calls: BTreeSet::new(),
        })
    }

    fn rv32(
        machine: &[u8],
        binding: &Binding,
        layout: Option<&str>,
        map: Option<&MapContract>,
    ) -> Result<Self, String> {
        let entry = if let Some(hex) = binding.entry.strip_prefix("0x") {
            u64::from_str_radix(hex, 16)
        } else {
            binding.entry.parse()
        }
        .map_err(|_| "RV32 entry must be a raw image byte offset")?;
        if !entry.is_multiple_of(2) || entry >= machine.len() as u64 {
            return Err("RV32 entry is outside the raw image or misaligned".into());
        }
        let end = binding
            .code_base
            .checked_add(machine.len() as u64)
            .ok_or("RV32 image end overflows")?;
        if !machine.len().is_multiple_of(2)
            || !binding.code_base.is_multiple_of(2)
            || end > 0xfffffffe
        {
            return Err(
                "RV32 image must be halfword aligned and fit below the return sentinel".into(),
            );
        }
        // Raw images are entirely executable. Portable layouts bind the
        // handle to a checked placeholder in a separate maps region.
        if layout.is_none()
            && let Some(map) = &binding.map
            && (binding.code_base..end).contains(&map.handle)
        {
            return Err("RV32 map handle overlaps executable code".into());
        }
        if let Some(target) = binding.lookup_target
            && (if target == 0 {
                binding.code_base != 0 || layout.is_none()
            } else {
                !target.is_multiple_of(2)
                    || target >= 0xfffffffe
                    || (binding.code_base..end).contains(&target)
            })
        {
            return Err(
                "RV32 helper target must be external or zero with a zero-based portable slot"
                    .into(),
            );
        }
        // The C extension permits a halfword-aligned PC. If control transfers
        // into the second half of a word, the bytes at that new PC are fetched.
        let parsed = layout
            .map(|layout| portable::bind(layout, machine, binding, map, entry))
            .transpose()?;
        let zero_helper_calls = parsed
            .as_ref()
            .map(|bound| bound.zero_helper_calls.clone())
            .unwrap_or_default();
        if binding.lookup_target == Some(0) && zero_helper_calls.is_empty() {
            return Err("zero helper target requires a validated dispatcher relocation".into());
        }
        let fallback_code = std::iter::once(0..machine.len()).collect::<Vec<_>>();
        let (code, machine, rodata) = match &parsed {
            Some(bound) => (
                bound.code.as_slice(),
                bound.image.as_slice(),
                bound.rodata.as_ref().map(|range| {
                    (
                        binding.code_base + range.start as u64,
                        bound.image[range.clone()].to_vec(),
                    )
                }),
            ),
            None => (fallback_code.as_slice(), machine, None),
        };
        let instructions: BTreeMap<_, _> = code
            .iter()
            .flat_map(|range| {
                range.clone().step_by(2).map(move |offset| {
                    let file_offset = offset as u64;
                    let low = u16::from_le_bytes(machine[offset..offset + 2].try_into().unwrap());
                    let (word, unresolved) = if low & 3 != 3 {
                        (u64::from(low), None)
                    } else if offset + 4 <= range.end {
                        (
                            u64::from(u32::from_le_bytes(
                                machine[offset..offset + 4].try_into().unwrap(),
                            )),
                            None,
                        )
                    } else {
                        (
                            u64::from(low),
                            Some("truncated RV32 instruction fetch".into()),
                        )
                    };
                    (
                        binding.code_base + file_offset,
                        Instruction {
                            word,
                            extra: if low & 3 != 3 { 2 } else { 4 },
                            file_offset,
                            unresolved,
                            read_only_offset: None,
                        },
                    )
                })
            })
            .collect();
        Ok(Self {
            entry: binding.code_base + entry,
            regions: instructions
                .keys()
                .map(|&pc| (pc, Region::Boundary))
                .collect(),
            instructions,
            rodata,
            jit_frame: parsed.as_ref().is_some_and(|bound| bound.jit_frame),
            zero_helper_calls,
        })
    }
}
