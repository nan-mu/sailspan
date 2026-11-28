use crate::artifact::{SLOT_BYTES, VERSION};
use crate::{
    Addend, Entry, Instruction, InstructionTable, Node, ProgramSection, Relocation, Source, Symbol,
    ebpf, sha256,
};
use anyhow::{Context, Result, bail, ensure};
use object::{
    Architecture, Object, ObjectKind, ObjectSection, ObjectSymbol, RelocationFlags,
    RelocationTarget, SectionFlags, SymbolKind,
};
use std::collections::BTreeMap;

/// Read and disassemble an original little-endian ELF64 eBPF relocatable object.
pub fn disassemble(bytes: &[u8], source: Source) -> Result<InstructionTable> {
    let mut sections = Vec::new();
    let mut instructions = Vec::new();
    scan_object(
        bytes,
        |section| {
            sections.push(section);
            Ok(())
        },
        |instruction| {
            instructions.push(instruction);
            Ok(())
        },
    )?;
    Ok(InstructionTable {
        schema_version: VERSION,
        architecture: "ebpf".into(),
        endianness: "little".into(),
        source,
        object_sha256: sha256(bytes),
        sections,
        instructions,
    })
}

fn scan_object(
    bytes: &[u8],
    mut visit_section: impl FnMut(ProgramSection) -> Result<()>,
    mut visit_instruction: impl FnMut(Instruction) -> Result<()>,
) -> Result<()> {
    let file = parse_object(bytes)?;

    let mut executable = file.sections().filter(is_executable).collect::<Vec<_>>();
    executable.sort_by_key(|section| section.index().0);
    ensure!(!executable.is_empty(), "no nonempty executable sections");

    let mut core = core_relocations(&file)?;
    let mut next_id = 0;
    for section in executable {
        let index = section.index().0;
        let name = section.name()?.to_owned();
        let data = section.data()?;
        let (file_offset, _) = section
            .file_range()
            .context("executable section is not file-backed")?;
        ensure!(
            data.len() as u64 == section.size() && section.size() % SLOT_BYTES == 0,
            "invalid instruction bytes in section {name}"
        );
        let mut relocations = core.remove(&name).unwrap_or_default();
        for (offset, relocation) in section.relocations() {
            relocations.push(elf_relocation(&file, data, offset, relocation)?);
        }
        relocations.sort_by_key(Relocation::byte_offset);
        let mut relocations = relocations.into_iter().peekable();

        let mut start = 0;
        while start < data.len() {
            let slot = start as u64 / SLOT_BYTES;
            let (slot_count, mut assembly, flow) = ebpf::decode(&data[start..])
                .with_context(|| format!("decode section {name} slot {slot}"))?;
            let end = start + usize::from(slot_count) * SLOT_BYTES as usize;
            let mut attached = Vec::new();
            while let Some(relocation) = relocations.next_if(|r| r.byte_offset() < end as u64) {
                if let Relocation::Elf {
                    symbol:
                        Some(Symbol {
                            name: Some(symbol), ..
                        }),
                    ..
                } = &relocation
                {
                    assembly.push_str(&format!(" <{symbol}>"));
                }
                attached.push(relocation);
            }
            visit_instruction(Instruction {
                id: next_id,
                section_index: index,
                slot,
                slot_count,
                assembly,
                flow,
                relocations: attached,
            })?;
            next_id += 1;
            start = end;
        }
        ensure!(
            relocations.next().is_none(),
            "relocation outside section {name}"
        );

        let entries = section_entries(&file, section.index())?;
        visit_section(ProgramSection {
            index,
            name,
            file_offset,
            slot_count: section.size() / SLOT_BYTES,
            entries,
        })?;
    }
    ensure!(
        core.is_empty(),
        "CO-RE relocation references an unknown or empty executable section"
    );

    Ok(())
}

fn parse_object(bytes: &[u8]) -> Result<object::read::elf::ElfFile64<'_, object::Endianness>> {
    let file = object::read::elf::ElfFile64::<object::Endianness>::parse(bytes)
        .context("parse ELF64 object")?;
    ensure!(
        file.architecture() == Architecture::Bpf && file.kind() == ObjectKind::Relocatable,
        "expected a relocatable eBPF object"
    );
    ensure!(file.is_little_endian(), "big-endian eBPF is unsupported");
    Ok(file)
}

fn is_executable<'data>(section: &impl ObjectSection<'data>) -> bool {
    matches!(section.flags(), SectionFlags::Elf { sh_flags }
        if sh_flags & u64::from(object::elf::SHF_EXECINSTR) != 0)
        && section.size() > 0
}

fn section_entries<'data>(
    file: &impl Object<'data>,
    index: object::SectionIndex,
) -> Result<Vec<Entry>> {
    let mut entries = Vec::new();
    for symbol in file
        .symbols()
        .filter(|symbol| symbol.kind() == SymbolKind::Text && symbol.section_index() == Some(index))
    {
        ensure!(
            symbol.address() % SLOT_BYTES == 0,
            "unaligned function symbol"
        );
        entries.push(Entry {
            slot: symbol.address() / SLOT_BYTES,
            symbol: describe_symbol(file, &symbol)?,
        });
    }
    entries.sort_by_key(|entry| (entry.slot, entry.symbol.index));
    Ok(entries)
}

pub(crate) fn node_bytes<'a>(
    bytes: &'a [u8],
    table: &InstructionTable,
    node: &Node,
) -> Result<Vec<&'a [u8]>> {
    ensure!(
        sha256(bytes) == table.object_sha256,
        "eBPF Object digest mismatch"
    );
    let file = parse_object(bytes)?;
    ensure!(
        file.sections().filter(is_executable).count() == table.sections.len(),
        "invalid executable section count"
    );
    for saved in &table.sections {
        let index = object::SectionIndex(saved.index);
        let section = file.section_by_index(index)?;
        let size = saved.slot_count * SLOT_BYTES;
        ensure!(
            is_executable(&section)
                && section.name()? == saved.name
                && section.size() == size
                && section.file_range() == Some((saved.file_offset, size))
                && section.data()?.len() as u64 == size
                && section_entries(&file, index)? == saved.entries,
            "Instruction Table section {} does not match the object",
            saved.index
        );
    }

    // The published table decides which records are Boundaries. Check their
    // encoded kind and target operand without disassembling ordinary slots.
    let locations: BTreeMap<_, _> = table.sections.iter().map(|s| (s.index, s)).collect();
    for record in table.instructions.iter().filter(|item| item.flow.is_some()) {
        let section = locations[&record.section_index];
        ensure!(
            ebpf::boundary_flow(instruction_bytes(bytes, section, record)?)? == record.flow,
            "Boundary encoding differs from the object at ID {}",
            record.id
        );
    }

    let first = &table.instructions[node.instruction_ids[0]];
    let section = file.section_by_index(object::SectionIndex(first.section_index))?;
    let saved = locations[&first.section_index];
    let data = section.data()?;
    let mut relocations = core_relocations(&file)?
        .remove(section.name()?)
        .unwrap_or_default();
    for (offset, reloc) in section.relocations() {
        relocations.push(elf_relocation(&file, data, offset, reloc)?);
    }
    relocations.sort_by_key(Relocation::byte_offset);

    node.instruction_ids
        .iter()
        .map(|&id| {
            let instruction = &table.instructions[id];
            let start = instruction.slot * SLOT_BYTES;
            let end = start + u64::from(instruction.slot_count) * SLOT_BYTES;
            let raw = instruction_bytes(bytes, saved, instruction)?;
            ensure!(
                ebpf::encoding_slots(raw)? == instruction.slot_count
                    && !matches!(raw[0] & 7, 5 | 6),
                "invalid ordinary instruction encoding at ID {id}"
            );
            ensure!(
                relocations
                    .iter()
                    .filter(|r| (start..end).contains(&r.byte_offset()))
                    .eq(instruction.relocations.iter()),
                "instruction relocations differ from the object at ID {id}"
            );
            Ok(raw)
        })
        .collect()
}

fn instruction_bytes<'a>(
    object: &'a [u8],
    section: &ProgramSection,
    instruction: &Instruction,
) -> Result<&'a [u8]> {
    let start = section
        .file_offset
        .checked_add(instruction.slot * SLOT_BYTES)
        .context("instruction offset overflow")?;
    let start = usize::try_from(start)?;
    let width = usize::from(instruction.slot_count) * SLOT_BYTES as usize;
    object
        .get(
            start
                ..start
                    .checked_add(width)
                    .context("instruction range overflow")?,
        )
        .context("truncated instruction in object")
}

fn describe_symbol<'data>(
    file: &impl Object<'data>,
    symbol: &impl ObjectSymbol<'data>,
) -> Result<Symbol> {
    let section_index = symbol.section_index();
    let name = if !symbol.name()?.is_empty() {
        Some(symbol.name()?.to_owned())
    } else if symbol.kind() == SymbolKind::Section {
        section_index
            .map(|index| -> Result<String> { Ok(file.section_by_index(index)?.name()?.to_owned()) })
            .transpose()?
    } else {
        None
    };
    Ok(Symbol {
        index: symbol.index().0,
        name,
        section_index: section_index.map(|index| index.0),
        value: symbol.address(),
    })
}

fn elf_relocation<'data>(
    file: &impl Object<'data>,
    data: &[u8],
    byte_offset: u64,
    relocation: object::Relocation,
) -> Result<Relocation> {
    let RelocationFlags::Elf { r_type: elf_type } = relocation.flags() else {
        bail!("expected an ELF relocation");
    };
    let symbol = match relocation.target() {
        RelocationTarget::Symbol(index) => {
            Some(describe_symbol(file, &file.symbol_by_index(index)?)?)
        }
        RelocationTarget::Absolute => None,
        other => bail!("unsupported ELF relocation target {other:?}"),
    };
    let addend = if !relocation.has_implicit_addend() {
        Addend::Explicit {
            value: relocation.addend(),
        }
    } else if matches!(
        elf_type,
        object::elf::R_BPF_64_64 | object::elf::R_BPF_64_32
    ) {
        let start = usize::try_from(byte_offset)?;
        let first = data
            .get(start..)
            .and_then(|tail| tail.get(..8))
            .context("relocation outside section")?;
        let encoded = first[4..8].try_into()?;
        let value = if elf_type == object::elf::R_BPF_64_64 {
            ensure!(first[0] == 0x18, "R_BPF_64_64 must refer to LDDW");
            i64::from(u32::from_le_bytes(encoded))
        } else {
            ensure!(first[0] == 0x85, "R_BPF_64_32 must refer to a call");
            (i64::from(i32::from_le_bytes(encoded)) + 1) * SLOT_BYTES as i64
        };
        Addend::Implicit { value }
    } else {
        Addend::Unknown
    };
    Ok(Relocation::Elf {
        byte_offset,
        elf_type,
        symbol,
        addend,
    })
}

// CO-RE records reference strings by offset in .BTF and instructions by byte offset
// in the named executable section. The original type ID and access path are retained.
const BTF_HEADER_SIZE: usize = 24;
const BTF_STRING_SUBSECTION: usize = 16;
const BTF_EXT_HEADER_WITHOUT_CORE: usize = 24;
const BTF_EXT_HEADER_WITH_CORE: usize = 32;
const BTF_EXT_CORE_SUBSECTION: usize = 24;
const CORE_RECORD_MIN_SIZE: usize = 16;

fn core_relocations<'data>(file: &impl Object<'data>) -> Result<BTreeMap<String, Vec<Relocation>>> {
    let mut result = BTreeMap::<String, Vec<Relocation>>::new();
    let Some(extension) = file.section_by_name(".BTF.ext") else {
        return Ok(result);
    };
    let extension = extension.data()?;
    let header = btf_header_size(extension)?;
    if header == BTF_EXT_HEADER_WITHOUT_CORE {
        return Ok(result); // The original header predated the CO-RE subsection.
    }
    ensure!(
        header >= BTF_EXT_HEADER_WITH_CORE,
        "invalid .BTF.ext header length"
    );
    let mut records = subsection(extension, header, BTF_EXT_CORE_SUBSECTION)?;
    if records.is_empty() {
        return Ok(result);
    }

    let btf = file
        .section_by_name(".BTF")
        .context("CO-RE records require .BTF strings")?
        .data()?;
    let btf_header = btf_header_size(btf)?;
    ensure!(btf_header >= BTF_HEADER_SIZE, "invalid .BTF header length");
    let strings = subsection(btf, btf_header, BTF_STRING_SUBSECTION)?;
    let record_size = le_u32(records, 0)? as usize;
    ensure!(
        record_size >= CORE_RECORD_MIN_SIZE,
        "invalid CO-RE record size"
    );
    records = &records[4..];
    while !records.is_empty() {
        let name_offset = le_u32(records, 0)?;
        let count = le_u32(records, 4)? as usize;
        let length = count
            .checked_mul(record_size)
            .context("CO-RE record count overflow")?;
        let (group, rest) = records[8..]
            .split_at_checked(length)
            .context("truncated CO-RE records")?;
        records = rest;
        let section = btf_string(strings, name_offset)?.to_owned();
        let entries = result.entry(section).or_default();
        for record in group.chunks_exact(record_size) {
            let access_string_offset = le_u32(record, 8)?;
            entries.push(Relocation::Core {
                byte_offset: u64::from(le_u32(record, 0)?),
                kind: le_u32(record, 12)?,
                type_id: le_u32(record, 4)?,
                access_string_offset,
                access_string: btf_string(strings, access_string_offset)?.to_owned(),
            });
        }
    }
    Ok(result)
}

fn btf_header_size(bytes: &[u8]) -> Result<usize> {
    ensure!(
        bytes.starts_with(&[0x9f, 0xeb, 1]),
        "invalid BTF magic or version"
    );
    let header = le_u32(bytes, 4)? as usize;
    ensure!(header <= bytes.len(), "truncated BTF header");
    Ok(header)
}

fn le_u32(bytes: &[u8], offset: usize) -> Result<u32> {
    let field = bytes
        .get(offset..offset + 4)
        .context("truncated BTF field")?;
    Ok(u32::from_le_bytes(field.try_into()?))
}

fn subsection(bytes: &[u8], header: usize, field: usize) -> Result<&[u8]> {
    let offset = le_u32(bytes, field)? as usize;
    let length = le_u32(bytes, field + 4)? as usize;
    bytes[header..]
        .get(offset..)
        .and_then(|tail| tail.get(..length))
        .context("BTF subsection outside section")
}

fn btf_string(strings: &[u8], offset: u32) -> Result<&str> {
    let tail = strings
        .get(offset as usize..)
        .context("BTF string offset outside table")?;
    let string = std::ffi::CStr::from_bytes_until_nul(tail).context("unterminated BTF string")?;
    Ok(string.to_str()?)
}

#[cfg(test)]
mod tests {
    use super::disassemble;
    use crate::{Addend, Relocation, Source, test_support::call_example};
    use object::write::Object;
    use object::{Architecture, BinaryFormat, Endianness, SectionKind};

    #[test]
    fn local_call_relocations_distinguish_symbol_value_and_implicit_addend() {
        let table = disassemble(&call_example(), Source::Synthetic).unwrap();
        // R_BPF_64_32 targets can use either a section symbol and an implicit
        // displacement or a function symbol at a nonzero offset and zero addend.
        for (index, expected_addend, expected_symbol_value) in [(0, 8, 0), (1, 0, 8)] {
            let [
                Relocation::Elf {
                    addend: Addend::Implicit { value },
                    symbol: Some(symbol),
                    ..
                },
            ] = table.instructions[index].relocations.as_slice()
            else {
                panic!("missing call relocation at instruction {index}");
            };
            assert_eq!(
                (*value, symbol.value),
                (expected_addend, expected_symbol_value)
            );
        }
    }

    #[test]
    fn truncated_core_relocations_are_rejected() {
        let mut elf = Object::new(BinaryFormat::Elf, Architecture::Bpf, Endianness::Little);
        let text = elf.add_section(Vec::new(), b"xdp".to_vec(), SectionKind::Text);
        elf.append_section_data(text, &[0x95, 0, 0, 0, 0, 0, 0, 0], 8);
        let btf = elf.add_section(Vec::new(), b".BTF".to_vec(), SectionKind::ReadOnlyData);
        let mut btf_data = [0x0001_eb9fu32, 24, 0, 0, 0, 5]
            .map(u32::to_le_bytes)
            .concat();
        btf_data.extend(b"\0xdp\0");
        elf.append_section_data(btf, &btf_data, 4);

        let ext = elf.add_section(Vec::new(), b".BTF.ext".to_vec(), SectionKind::ReadOnlyData);
        let ext_data = [
            0x0001_eb9fu32,
            32,
            0,
            0,
            0,
            0,
            0,
            12, // CO-RE subsection follows header
            16,
            1,
            1, // xdp group declares one record but has no record bytes
        ]
        .map(u32::to_le_bytes)
        .concat();
        elf.append_section_data(ext, &ext_data, 4);
        let err = disassemble(&elf.write().unwrap(), Source::Synthetic).unwrap_err();
        assert!(err.to_string().contains("truncated CO-RE records"));
    }
}
