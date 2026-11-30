//! Attach the relocations to their owning logical instructions.
use super::*;
use anyhow::bail;
use object::read::elf::SectionHeader;
use object::{RelocationFlags, RelocationTarget, SectionIndex};

pub(super) fn attach(
    elf: &ElfFile64<'_>,
    p: &mut Program,
    starts: &BTreeMap<(usize, usize), usize>,
) -> Result<()> {
    // ObjectSection::relocations skips malformed tables. For program and BTF
    // references that could turn linker placeholders into literal operands.
    let mut targets: BTreeSet<_> = p.sections.iter().map(|s| s.elf_index).collect();
    targets.extend(elf.section_by_name(".BTF.ext").map(|s| s.index().0));
    let endian = elf.endian();
    for (index, header) in elf.elf_section_table().enumerate() {
        let kind = header.sh_type(endian);
        if !targets.contains(&(header.sh_info(endian) as usize))
            || !matches!(
                kind,
                object::elf::SHT_REL | object::elf::SHT_RELA | object::elf::SHT_CREL
            )
        {
            continue;
        }
        let name = elf.section_by_index(index)?.name()?;
        let entry_bytes = match kind {
            object::elf::SHT_REL => {
                header
                    .rel(endian, elf.data())
                    .with_context(|| format!("invalid {name}"))?;
                16
            }
            object::elf::SHT_RELA => {
                header
                    .rela(endian, elf.data())
                    .with_context(|| format!("invalid {name}"))?;
                24
            }
            _ => bail!("unsupported compact relocation table {name}"),
        };
        ensure!(
            header.link(endian) == elf.elf_symbol_table().section(),
            "{name}: relocation table uses a different symbol table"
        );
        ensure!(
            header.sh_entsize(endian) == entry_bytes && header.sh_size(endian) % entry_bytes == 0,
            "invalid relocation record size in {name}"
        );
    }
    for s in &p.sections {
        let section = elf.section_by_index(SectionIndex(s.elf_index))?;
        for (offset, reloc) in section.relocations() {
            ensure!(
                offset < section.size(),
                "{}: relocation outside section at {offset:#x}",
                s.name
            );
            // Some relocators point to the operand rather than the instruction.
            let slot = usize::try_from(offset / 8)?;
            let id = *starts
                .range((s.elf_index, 0)..=(s.elf_index, slot))
                .next_back()
                .context("missing relocation owner")?
                .1;
            let RelocationFlags::Elf { r_type: kind } = reloc.flags() else {
                bail!("expected ELF relocation")
            };
            let (symbol, symbol_index, symbol_section, symbol_value) = match reloc.target() {
                RelocationTarget::Symbol(idx) => {
                    let sym = elf.symbol_by_index(idx)?;
                    let section = sym.section_index();
                    let name = if sym.kind() == SymbolKind::Section
                        && let Some(sec) = section
                    {
                        elf.section_by_index(sec)?.name()?
                    } else {
                        sym.name()?
                    };
                    (
                        name.to_owned(),
                        Some(idx.0),
                        section.map(|s| s.0),
                        sym.address(),
                    )
                }
                RelocationTarget::Absolute => ("ABS".into(), None, None, 0),
                _ => bail!("{} byte {offset:#x}: unsupported relocation target", s.name),
            };
            p.instructions[id].relocations.push(ElfRelocation {
                offset,
                kind,
                symbol,
                symbol_index,
                symbol_section,
                symbol_value,
                addend: reloc.addend(),
                implicit_addend: reloc.has_implicit_addend(),
            });
        }
    }
    attach_core(elf, p, starts)
}

fn word(data: &[u8], off: usize) -> Result<u32> {
    let bytes = data
        .get(off..)
        .and_then(|tail| tail.first_chunk::<4>())
        .with_context(|| format!("truncated BTF record at byte {off:#x}"))?;
    Ok(u32::from_le_bytes(*bytes))
}

fn header(data: &[u8], minimum: usize) -> Result<usize> {
    ensure!(
        data.starts_with(&[0x9f, 0xeb, 1, 0]),
        "unsupported BTF header"
    );
    let size = word(data, 4)? as usize;
    ensure!(
        size >= minimum && size <= data.len(),
        "invalid BTF header size {size}"
    );
    Ok(size)
}

fn string(strings: &[u8], pos: u32) -> Result<&str> {
    let tail = strings
        .get(pos as usize..)
        .with_context(|| format!("invalid BTF string offset {pos}"))?;
    let end = tail
        .iter()
        .position(|b| *b == 0)
        .context("unterminated BTF string")?;
    Ok(std::str::from_utf8(&tail[..end])?)
}

fn attach_core(
    elf: &ElfFile64<'_>,
    p: &mut Program,
    starts: &BTreeMap<(usize, usize), usize>,
) -> Result<()> {
    let Some(ext_sec) = elf.section_by_name(".BTF.ext") else {
        return Ok(());
    };
    let data = ext_sec.data()?;
    let hdr = header(data, 24).context(".BTF.ext header")?;
    if hdr == 24 {
        return Ok(());
    } // Version 1 headers predating CO-RE.
    ensure!(hdr >= 32, "truncated .BTF.ext CO-RE header");
    let len = word(data, 28)? as usize;
    if len == 0 {
        return Ok(());
    }
    let begin = hdr + word(data, 24)? as usize;
    let records = data
        .get(begin..begin + len)
        .context("invalid CO-RE range in .BTF.ext")?;
    let size = word(records, 0)? as usize;
    ensure!(size >= 16, "CO-RE record size {size} is too small");

    let btf = elf
        .section_by_name(".BTF")
        .context("CO-RE records require .BTF")?
        .data()?;
    let btf_hdr = header(btf, 24).context(".BTF header")?;
    let string_start = btf_hdr + word(btf, 16)? as usize;
    let string_len = word(btf, 20)? as usize;
    let strings = btf
        .get(string_start..string_start + string_len)
        .context("invalid BTF string range")?;
    let ext_relocations: BTreeMap<_, _> = ext_sec.relocations().collect();
    let mut cursor = 4;
    while cursor < records.len() {
        let name = string(strings, word(records, cursor)?)?;
        let count = word(records, cursor + 4)? as usize;
        cursor += 8;
        ensure!(
            count <= (records.len() - cursor) / size,
            "truncated CO-RE records for {name}"
        );
        for _ in 0..count {
            let raw_offset = word(records, cursor)?;
            let mut named = p.sections.iter().filter(|s| s.name == name);
            let (elf_index, offset) =
                if let Some(reloc) = ext_relocations.get(&((begin + cursor) as u64)) {
                    let RelocationTarget::Symbol(idx) = reloc.target() else {
                        bail!("{name}: CO-RE instruction reference has no symbol")
                    };
                    ensure!(
                        matches!(reloc.flags(), RelocationFlags::Elf { r_type: 4 }),
                        "{name}: unsupported CO-RE instruction relocation"
                    );
                    let sym = elf.symbol_by_index(idx)?;
                    let sec = sym
                        .section_index()
                        .context("undefined CO-RE instruction reference")?;
                    ensure!(
                        elf.section_by_index(sec)?.name()? == name,
                        "CO-RE section name disagrees with relocation"
                    );
                    let addend = if reloc.has_implicit_addend() {
                        i64::from(raw_offset)
                    } else {
                        reloc.addend()
                    };
                    (
                        sec.0,
                        sym.address()
                            .checked_add_signed(addend)
                            .context("invalid relocated CO-RE offset")?,
                    )
                } else {
                    let sec = named.next().with_context(|| {
                        format!("CO-RE refers to missing program section {name}")
                    })?;
                    ensure!(named.next().is_none(), "ambiguous CO-RE section {name}");
                    (sec.elf_index, u64::from(raw_offset))
                };
            let slot = usize::try_from(offset / 8)?;
            ensure!(
                offset % 8 == 0,
                "{name}: unaligned CO-RE instruction offset {offset}"
            );
            let id = *starts.get(&(elf_index, slot)).with_context(|| {
                format!("CO-RE refers to invalid instruction at {name} slot {slot}")
            })?;
            p.instructions[id].core_relocations.push(CoreRelocation {
                type_id: word(records, cursor + 4)?,
                access: string(strings, word(records, cursor + 8)?)?.to_owned(),
                kind: word(records, cursor + 12)?,
            });
            cursor += size;
        }
    }
    Ok(())
}
