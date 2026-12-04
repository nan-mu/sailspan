//! Static ownership of eBPF instruction slots in a relocatable ELF object.
use anyhow::{Context, Result, ensure};
use object::read::elf::ElfFile64;
use object::{
    Architecture, Object, ObjectKind, ObjectSection, ObjectSymbol, SectionKind, SymbolKind,
};
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};

mod listing;
mod metadata;
pub use metadata::xdp_core_offset;
pub(crate) use metadata::{elf_map_shape, xdp_core_offsets};
#[cfg(test)]
mod tests;

#[derive(Debug, Serialize)]
pub struct Program {
    pub object_sha256: String,
    pub sections: Vec<Section>,
    pub instructions: Vec<Instruction>,
    pub nodes: Vec<Node>,
    pub boundaries: Vec<Boundary>,
}

#[derive(Debug, Serialize)]
pub struct Section {
    pub index: usize,
    pub elf_index: usize,
    pub name: String,
    pub file_offset: u64,
    pub slots: usize,
    pub entries: Vec<Entry>,
}

#[derive(Debug, Serialize)]
pub struct Entry {
    pub name: String,
    pub instruction: usize,
}

#[derive(Debug, Serialize)]
pub struct Instruction {
    pub id: usize,
    pub section: usize,
    pub slot: usize,
    pub file_offset: u64,
    pub bytes: Vec<u8>,
    pub disassembly: String,
    pub relocations: Vec<ElfRelocation>,
    pub core_relocations: Vec<CoreRelocation>,
}

#[derive(Debug, Serialize)]
pub struct ElfRelocation {
    pub offset: u64,
    pub kind: u32,
    pub symbol: String,
    pub symbol_index: Option<usize>,
    pub symbol_section: Option<usize>,
    pub symbol_value: u64,
    pub addend: i64,
    pub implicit_addend: bool,
}

#[derive(Debug, Serialize)]
pub struct CoreRelocation {
    pub type_id: u32,
    pub access: String,
    pub kind: u32,
}

#[derive(Debug, Serialize)]
pub struct Node {
    pub id: usize,
    pub section: usize,
    pub instructions: Vec<usize>,
}

#[derive(Debug, Serialize, Clone, Copy, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum BoundaryKind {
    Conditional,
    Jump,
    Call,
    Exit,
    Indirect,
    Unsupported,
}

#[derive(Debug, Serialize)]
pub struct Boundary {
    pub id: usize,
    pub section: usize,
    pub instruction: usize,
    pub kind: BoundaryKind,
    /// Static code destination, when it is known inside this object.
    pub target: Option<usize>,
    /// The instruction at the next sequential slot, regardless of reachability.
    pub next: Option<usize>,
    pub unresolved: Option<String>,
}

fn off(bytes: &[u8]) -> i16 {
    i16::from_le_bytes([bytes[2], bytes[3]])
}
fn imm(bytes: &[u8]) -> i32 {
    i32::from_le_bytes(bytes[4..8].try_into().unwrap())
}

pub fn inspect(bytes: &[u8]) -> Result<Program> {
    let elf = ElfFile64::parse(bytes).context("expected ELF64 object")?;
    ensure!(
        elf.architecture() == Architecture::Bpf
            && elf.is_little_endian()
            && elf.kind() == ObjectKind::Relocatable,
        "expected a little-endian ELF64 relocatable EM_BPF object"
    );
    let mut program = Program {
        object_sha256: format!("{:x}", Sha256::digest(bytes)),
        sections: vec![],
        instructions: vec![],
        nodes: vec![],
        boundaries: vec![],
    };
    let mut starts = BTreeMap::new();
    for section in elf
        .sections()
        .filter(|s| s.kind() == SectionKind::Text && s.size() > 0)
    {
        let name = section.name()?;
        let data = section.data().with_context(|| format!("section {name}"))?;
        ensure!(
            data.len() % 8 == 0,
            "section {name} ends in a partial instruction at slot {}",
            data.len() / 8
        );
        let index = program.sections.len();
        let slots = data.len() / 8;
        let (file_offset, _) = section
            .file_range()
            .context("executable section has no file offset")?;
        let mut slot = 0;
        while slot < slots {
            let start = slot * 8;
            let len = if data[start] == 0x18 { 16 } else { 8 };
            let raw = data
                .get(start..start + len)
                .with_context(|| format!("{name} slot {slot}: truncated LDDW"))?;
            if len == 16 {
                ensure!(
                    raw[8..12] == [0; 4],
                    "{name} slot {slot}: invalid second slot of LDDW"
                );
            }
            let id = program.instructions.len();
            starts.insert((section.index().0, slot), id);
            program.instructions.push(Instruction {
                id,
                section: index,
                slot,
                file_offset: file_offset + start as u64,
                bytes: raw.to_vec(),
                disassembly: listing::disassemble(raw),
                relocations: vec![],
                core_relocations: vec![],
            });
            slot += len / 8;
        }
        let mut entries = Vec::new();
        for sym in elf
            .symbols()
            .filter(|s| s.section_index() == Some(section.index()) && s.kind() == SymbolKind::Text)
        {
            let address = sym.address();
            let slot = usize::try_from(address / 8)?;
            ensure!(
                address % 8 == 0,
                "{name}: unaligned function entry at byte {address}"
            );
            let instruction = *starts
                .get(&(section.index().0, slot))
                .with_context(|| format!("{name}: invalid function entry at slot {slot}"))?;
            entries.push(Entry {
                name: sym.name()?.to_owned(),
                instruction,
            });
        }
        let first = starts[&(section.index().0, 0)];
        if !entries.iter().any(|e| e.instruction == first) {
            entries.push(Entry {
                name: name.to_owned(),
                instruction: first,
            });
        }
        entries.sort_by_key(|e| e.instruction);
        program.sections.push(Section {
            index,
            elf_index: section.index().0,
            name: name.into(),
            file_offset,
            slots,
            entries,
        });
    }
    ensure!(
        !program.sections.is_empty(),
        "object has no nonempty executable program sections"
    );
    metadata::attach(&elf, &mut program, &starts)?;
    partition(&mut program, &starts)?;
    Ok(program)
}

// Known relative destinations are resolved only against *logical starts*. This
// catches jumps into an LDDW continuation even if the target looks like an opcode.
fn partition(p: &mut Program, starts: &BTreeMap<(usize, usize), usize>) -> Result<()> {
    let mut leaders: BTreeSet<usize> = p
        .sections
        .iter()
        .flat_map(|s| s.entries.iter().map(|e| e.instruction))
        .collect();
    let mut boundary_ids = BTreeSet::new();
    for i in &p.instructions {
        let op = i.bytes[0];
        if !matches!(op & 7, 5 | 6) {
            continue;
        }
        let section = &p.sections[i.section];
        let next = starts.get(&(section.elf_index, i.slot + 1)).copied();
        let kind = match op {
            0x05 | 0x06 => BoundaryKind::Jump,
            0x85 => BoundaryKind::Call,
            0x95 => BoundaryKind::Exit,
            0x8d | 0xf5 | 0x0d => BoundaryKind::Indirect,
            x if matches!(x>>4,1..=7|10..=13) => BoundaryKind::Conditional,
            _ => BoundaryKind::Unsupported,
        };
        let mut target = None;
        let mut unresolved = None;
        let relative = match kind {
            BoundaryKind::Conditional => Some(i64::from(off(&i.bytes))),
            BoundaryKind::Jump if op == 0x06 => Some(i64::from(imm(&i.bytes))),
            BoundaryKind::Jump => Some(i64::from(off(&i.bytes))),
            BoundaryKind::Call if i.bytes[1] >> 4 == 1 => Some(i64::from(imm(&i.bytes))),
            BoundaryKind::Indirect => {
                unresolved = Some("runtime target".into());
                None
            }
            BoundaryKind::Unsupported => {
                unresolved = Some(format!("unsupported control opcode {op:#04x}"));
                None
            }
            _ => None,
        };
        if let Some(reloc) = i.relocations.first() {
            if let [r] = i.relocations.as_slice()
                && kind == BoundaryKind::Call
                && i.bytes[1] >> 4 == 1
                && r.kind == object::elf::R_BPF_64_32
                && r.offset == i.slot as u64 * 8
                && let Some(dest_section) = r.symbol_section
                && starts.contains_key(&(dest_section, 0))
            {
                // LLVM stores the implicit call addend as A/8 - 1. Resolve
                // S + A against the symbol's section, not the caller's PC.
                let addend = if r.implicit_addend {
                    (i64::from(imm(&i.bytes)) + 1) * 8
                } else {
                    r.addend
                };
                let dest = r.symbol_value.checked_add_signed(addend).with_context(|| {
                    format!(
                        "{} slot {}: invalid call relocation addend",
                        section.name, i.slot
                    )
                })?;
                let slot = usize::try_from(dest / 8)?;
                ensure!(
                    dest % 8 == 0,
                    "{} slot {}: unaligned call target",
                    section.name,
                    i.slot
                );
                target = Some(*starts.get(&(dest_section, slot)).with_context(|| {
                    format!(
                        "{} slot {}: relocation {} targets invalid slot {slot}",
                        section.name, i.slot, r.symbol
                    )
                })?);
            } else {
                // The immediate in a relocatable object can be a linker placeholder.
                unresolved = Some(format!(
                    "target requires ELF relocation for {}",
                    reloc.symbol
                ));
            }
        } else if let Some(delta) = relative {
            let slot = i.slot as i64 + 1 + delta;
            target = Some(
                usize::try_from(slot)
                    .ok()
                    .and_then(|s| starts.get(&(section.elf_index, s)))
                    .copied()
                    .with_context(|| {
                        format!(
                            "{} slot {}: target slot {slot} is not an instruction start",
                            section.name, i.slot
                        )
                    })?,
            );
        }
        if matches!(kind, BoundaryKind::Conditional) {
            ensure!(
                next.is_some(),
                "{} slot {}: conditional fallthrough leaves the section",
                section.name,
                i.slot
            );
        }
        leaders.extend(target);
        boundary_ids.insert(i.id);
        p.boundaries.push(Boundary {
            id: p.boundaries.len(),
            section: i.section,
            instruction: i.id,
            kind,
            target,
            next,
            unresolved,
        });
    }
    for i in &p.instructions {
        if boundary_ids.contains(&i.id) {
            continue;
        }
        let new = leaders.contains(&i.id) || i.id == 0 || boundary_ids.contains(&(i.id - 1));
        if new {
            p.nodes.push(Node {
                id: p.nodes.len(),
                section: i.section,
                instructions: vec![],
            });
        }
        p.nodes
            .last_mut()
            .expect("section entry starts a node")
            .instructions
            .push(i.id);
    }
    Ok(())
}
