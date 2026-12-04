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

/// Resolve a field byte offset against the XDP context layout used by the Sail
/// model. A CO-RE access string indexes the *local* BTF struct. Resolve the
/// member name before translating it to the target context's byte offset.
pub fn xdp_core_offset(bytes: &[u8], reloc: &CoreRelocation) -> Result<i16> {
    Ok(xdp_core_offsets(bytes, reloc)?.1)
}

/// Local and target offsets, plus the target scalar access width in bytes.
pub(crate) fn xdp_core_offsets(bytes: &[u8], reloc: &CoreRelocation) -> Result<(i16, i16, u32)> {
    ensure!(reloc.kind == 0, "expected BPF_CORE_FIELD_BYTE_OFFSET");
    let path = reloc
        .access
        .strip_prefix("0:")
        .context("expected a structure member")?;
    let elf: ElfFile64 = ElfFile64::parse(bytes)?;
    let data = elf
        .section_by_name(".BTF")
        .context("missing .BTF")?
        .data()?;
    let table = BtfTable::parse(data)?;
    let mut record = table.get(reloc.type_id)?;
    ensure!(btf_kind(record)? == 4, "expected a BTF structure");
    let root = string(table.strings, word(record, 0)?)?;
    let mut local = 0u32;
    let mut names = Vec::new();
    for component in path.split(':') {
        ensure!(
            matches!(btf_kind(record)?, 4 | 5),
            "expected a struct or union"
        );
        let index: usize = component.parse()?;
        let member = record[12..]
            .as_chunks::<12>()
            .0
            .get(index)
            .context("field outside local type")?;
        let offset = word(member, 8)?;
        ensure!(
            word(record, 4)? >> 31 == 0 || offset >> 24 == 0,
            "unsupported bitfield"
        );
        ensure!(offset.is_multiple_of(8), "non-byte field offset");
        let name = string(table.strings, word(member, 0)?)?;
        if !name.is_empty() {
            names.push(name);
        }
        let child = table.underlying(word(member, 4)?)?;
        ensure!(
            matches!(btf_kind(child)?, 1 | 4 | 5),
            "unsupported field type"
        );
        ensure!(
            u64::from(offset / 8) + u64::from(word(child, 8)?) <= u64::from(word(record, 8)?),
            "invalid field extent"
        );
        local = local
            .checked_add(offset / 8)
            .context("field offset overflow")?;
        record = child;
    }
    let (target, width) = match (root, names.as_slice()) {
        ("xdp_md", ["data"]) => (0, 4),
        ("xdp_md", ["data_end"]) => (4, 4),
        ("xdp_md", ["data_meta"]) => (8, 4),
        ("xdp_md", ["ingress_ifindex"]) => (12, 4),
        ("ethhdr", ["h_proto"]) => (12, 2),
        ("iphdr", ["saddr"]) => (12, 4),
        _ => bail!("unmodeled field in {root}"),
    };
    ensure!(
        btf_kind(record)? == 1 && word(record, 8)? == width && word(record, 12)? == width * 8,
        "expected a {}-bit unsigned integer",
        width * 8
    );
    Ok((i16::try_from(local)?, target, width))
}

struct BtfTable<'a> {
    records: Vec<&'a [u8]>,
    strings: &'a [u8],
}

impl<'a> BtfTable<'a> {
    fn parse(data: &'a [u8]) -> Result<Self> {
        let hdr = header(data, 24)?;
        let section = |field| -> Result<&[u8]> {
            let start = hdr + word(data, field)? as usize;
            data.get(start..start + word(data, field + 4)? as usize)
                .context("invalid BTF section bounds")
        };
        let strings = section(16)?;
        let mut body = section(8)?;
        let mut records = Vec::new();
        while !body.is_empty() {
            let record = btf_record(body)?;
            records.push(record);
            body = &body[record.len()..];
        }
        Ok(Self { records, strings })
    }

    fn get(&self, id: u32) -> Result<&'a [u8]> {
        id.checked_sub(1)
            .and_then(|i| self.records.get(i as usize))
            .copied()
            .context("unknown BTF type ID")
    }

    fn underlying(&self, mut id: u32) -> Result<&'a [u8]> {
        for _ in 0..self.records.len() {
            let record = self.get(id)?;
            if !matches!(btf_kind(record)?, 8..=11) {
                return Ok(record);
            }
            id = word(record, 8)?;
        }
        bail!("cyclic BTF type alias")
    }
}

fn btf_kind(record: &[u8]) -> Result<u32> {
    Ok((word(record, 4)? >> 24) & 31)
}

fn btf_record(types: &[u8]) -> Result<&[u8]> {
    let info = word(types, 4)?;
    let members = (info & 0xffff) as usize;
    let kind = (info >> 24) & 0x1f;
    let payload = match kind {
        1 | 14 | 17 => 4,
        3 => 12,
        4 | 5 | 15 | 19 => members * 12,
        6 | 13 => members * 8,
        2 | 7..=12 | 16 | 18 => 0,
        _ => bail!("unsupported BTF type kind {kind}"),
    };
    types.get(..12 + payload).context("truncated BTF type")
}

mod maps;
pub(crate) use maps::elf_map_shape;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn core_field_requires_the_modeled_unsigned_word_type() {
        let bytes =
            include_bytes!("../../tests/fixtures/xdp/v0.1.3/case_swap/objects/case_swap_bpf.o");
        let image = inspect(bytes).unwrap();
        let reloc = image
            .instructions
            .iter()
            .flat_map(|i| &i.core_relocations)
            .next()
            .unwrap();
        assert!(xdp_core_offsets(bytes, reloc).is_ok());
        let elf: ElfFile64 = ElfFile64::parse(bytes.as_slice()).unwrap();
        let section = elf.section_by_name(".BTF").unwrap();
        let data = section.data().unwrap();
        let table = BtfTable::parse(data).unwrap();
        let record = table.get(reloc.type_id).unwrap();
        let member: usize = reloc.access.strip_prefix("0:").unwrap().parse().unwrap();
        let scalar = table
            .underlying(word(record, 12 + 12 * member + 4).unwrap())
            .unwrap();
        let offset = scalar.as_ptr() as usize - data.as_ptr() as usize
            + section.file_range().unwrap().0 as usize;
        let mut changed = bytes.to_vec();
        changed[offset + 8..offset + 12].copy_from_slice(&8u32.to_le_bytes());
        changed[offset + 12..offset + 16].copy_from_slice(&64u32.to_le_bytes());
        assert!(
            xdp_core_offsets(&changed, reloc)
                .unwrap_err()
                .to_string()
                .contains("32-bit unsigned")
        );
    }
}
