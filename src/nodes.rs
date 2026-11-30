use crate::artifact::{SLOT_BYTES, VERSION};
use crate::{
    Addend, Boundary, BoundaryKind, Flow, Instruction, InstructionTable, Node, NodeArtifact,
    Relocation, Source, sha256,
};
use anyhow::{Context, Result, ensure};
use std::collections::{BTreeMap, BTreeSet};

type Location = (usize, u64);
type Locations = BTreeMap<Location, usize>;

/// Partition a validated instruction table without evaluating program behavior.
pub fn generate_nodes(table: &InstructionTable) -> Result<NodeArtifact> {
    let locations = index_instructions(table)?;
    let mut starts = BTreeSet::new();
    for section in &table.sections {
        for entry in &section.entries {
            starts.insert(locations[&(section.index, entry.slot)]);
        }
    }

    let mut boundaries = Vec::new();
    for instruction in &table.instructions {
        if let Some(flow) = &instruction.flow {
            let boundary = classify(instruction, flow, &locations, boundaries.len());
            starts.extend(boundary.targets.iter().copied());
            boundaries.push(boundary);
        }
    }

    let mut nodes: Vec<Node> = Vec::new();
    let mut previous = None;
    for instruction in &table.instructions {
        if instruction.flow.is_some() {
            previous = None;
            continue;
        }
        if previous != Some(instruction.section_index) || starts.contains(&instruction.id) {
            nodes.push(Node {
                id: format!("n{}", nodes.len()),
                instruction_ids: Vec::new(),
            });
        }
        nodes
            .last_mut()
            .expect("ordinary instruction starts or extends a node")
            .instruction_ids
            .push(instruction.id);
        previous = Some(instruction.section_index);
    }

    Ok(NodeArtifact {
        schema_version: VERSION,
        instruction_table_sha256: sha256(&table.json()?),
        nodes,
        boundaries,
    })
}

fn index_instructions(table: &InstructionTable) -> Result<Locations> {
    ensure!(
        table.schema_version == VERSION,
        "unsupported instruction table version"
    );
    ensure!(
        table.architecture == "ebpf" && table.endianness == "little",
        "unsupported architecture or endianness"
    );
    ensure!(
        table.object_sha256.len() == 64
            && table.object_sha256.bytes().all(|b| b.is_ascii_hexdigit()),
        "invalid object SHA-256"
    );
    if let Source::Release { tag, asset, member } = &table.source {
        ensure!(
            !tag.is_empty() && !asset.is_empty() && !member.is_empty(),
            "incomplete release identity"
        );
    }
    ensure!(!table.sections.is_empty(), "no executable instructions");

    let mut locations = Locations::new();
    let mut instructions = table.instructions.iter().enumerate().peekable();
    let mut previous_section = 0;
    for section in &table.sections {
        ensure!(
            section.index > previous_section && section.slot_count > 0,
            "invalid executable section order or size"
        );
        previous_section = section.index;
        let mut slot = 0;
        while let Some((id, instruction)) =
            instructions.next_if(|(_, i)| i.section_index == section.index)
        {
            let width = u64::from(instruction.slot_count);
            ensure!(
                instruction.id == id
                    && instruction.slot == slot
                    && (1..=2).contains(&width)
                    && (width == 1 || instruction.flow.is_none()),
                "invalid instruction {id} in section {}",
                section.index
            );
            let end_slot = slot
                .checked_add(width)
                .context("instruction slot overflow")?;
            ensure!(
                end_slot <= section.slot_count && end_slot <= u64::MAX / SLOT_BYTES,
                "instruction outside section"
            );
            for relocation in &instruction.relocations {
                ensure!(
                    (slot * SLOT_BYTES..end_slot * SLOT_BYTES).contains(&relocation.byte_offset()),
                    "relocation outside instruction {id}"
                );
            }
            locations.insert((section.index, slot), id);
            slot = end_slot;
        }
        ensure!(
            slot == section.slot_count,
            "incomplete instruction coverage in section {}",
            section.index
        );
        for entry in &section.entries {
            ensure!(
                entry.symbol.section_index == Some(section.index)
                    && entry.symbol.value
                        == entry
                            .slot
                            .checked_mul(SLOT_BYTES)
                            .context("entry slot overflow")?
                    && locations.contains_key(&(section.index, entry.slot)),
                "invalid entry in section {} at slot {}",
                section.index,
                entry.slot
            );
        }
    }
    ensure!(
        instructions.next().is_none(),
        "instructions outside ordered executable sections"
    );
    Ok(locations)
}

/// Check the published ownership and control references in place.
pub(crate) fn validate_partition(table: &InstructionTable, artifact: &NodeArtifact) -> Result<()> {
    let locations = index_instructions(table)?;
    let mut starts = BTreeSet::new();
    for section in &table.sections {
        for entry in &section.entries {
            starts.insert(locations[&(section.index, entry.slot)]);
        }
    }

    let mut owners = vec![false; table.instructions.len()];
    let mut boundaries = artifact.boundaries.iter().enumerate();
    for instruction in &table.instructions {
        if let Some(flow) = &instruction.flow {
            let (index, boundary) = boundaries.next().context("missing Boundary reference")?;
            let expected = classify(instruction, flow, &locations, index);
            ensure!(*boundary == expected, "invalid Boundary references or kind");
            starts.extend(boundary.targets.iter().copied());
            owners[instruction.id] = true;
        }
    }
    ensure!(boundaries.next().is_none(), "unexpected Boundary reference");

    let mut previous_node_end = None;
    for (index, node) in artifact.nodes.iter().enumerate() {
        ensure!(node.id == format!("n{index}"), "invalid Node ID");
        let mut previous: Option<usize> = None;
        for &id in &node.instruction_ids {
            let instruction = table
                .instructions
                .get(id)
                .context("invalid Node reference")?;
            ensure!(!owners[id], "duplicate instruction ownership at ID {id}");
            ensure!(instruction.flow.is_none(), "Boundary in Node");
            if let Some(prior) = previous {
                ensure!(
                    id == prior + 1
                        && instruction.section_index == table.instructions[prior].section_index
                        && !starts.contains(&id),
                    "noncontiguous Node or interior entry at ID {id}"
                );
            } else {
                ensure!(
                    previous_node_end.is_none_or(|end| id > end),
                    "out-of-order Node"
                );
                let needs_start = id == 0
                    || table.instructions[id - 1].section_index != instruction.section_index
                    || table.instructions[id - 1].flow.is_some()
                    || starts.contains(&id);
                ensure!(needs_start, "unexpected Node split at ID {id}");
            }
            owners[id] = true;
            previous = Some(id);
        }
        ensure!(previous.is_some(), "empty Node");
        previous_node_end = previous;
    }
    ensure!(
        owners.into_iter().all(|owned| owned),
        "unowned instruction ID"
    );
    Ok(())
}

fn classify(
    instruction: &Instruction,
    flow: &Flow,
    locations: &Locations,
    index: usize,
) -> Boundary {
    use BoundaryKind::*;
    let next = instruction.slot + 1;
    let location = |slot| locations.get(&(instruction.section_index, slot)).copied();
    let mut boundary = Boundary {
        id: format!("b{index}"),
        kind: Exit,
        instruction_ids: vec![instruction.id],
        targets: Vec::new(),
        fallthrough: None,
        unresolved: None,
    };

    match *flow {
        Flow::Exit => {}
        Flow::Jump {
            offset,
            conditional,
        } => {
            boundary.kind = if conditional {
                ConditionalJump
            } else {
                UnconditionalJump
            };
            let slot = next.checked_add_signed(i64::from(offset));
            if let Some(id) = slot.and_then(location) {
                boundary.targets.push(id);
            } else {
                boundary.unresolved = Some(match slot {
                    Some(slot) => format!("jump target slot {slot} is not an instruction start"),
                    None => format!(
                        "jump from slot {} with offset {offset} is outside the section",
                        instruction.slot
                    ),
                });
            }
        }
        Flow::Call { mode: 0, .. } => boundary.kind = Helper,
        Flow::Call { mode: 1, immediate } => {
            boundary.kind = LocalCall;
            if let Some(id) = local_call_target(instruction, immediate, locations) {
                boundary.targets.push(id);
            } else {
                boundary.unresolved =
                    Some("local call target is unavailable or is not an instruction start".into());
            }
        }
        Flow::Call { mode: 2, .. } => {
            boundary.kind = KernelCall;
            boundary.unresolved =
                Some("kernel function target requires external resolution".into());
        }
        Flow::Call { mode, .. } => {
            boundary.kind = UnsupportedCall;
            boundary.unresolved = Some(format!("unsupported call source {mode}"));
        }
        Flow::IndirectCall => {
            boundary.kind = UnsupportedCall;
            boundary.unresolved = Some("indirect call target is dynamic".into());
        }
    }
    if !matches!(boundary.kind, Exit | UnconditionalJump) {
        boundary.fallthrough = location(next);
    }
    boundary
}

fn local_call_target(
    instruction: &Instruction,
    immediate: i32,
    locations: &Locations,
) -> Option<usize> {
    for relocation in &instruction.relocations {
        if let Relocation::Elf {
            elf_type: object::elf::R_BPF_64_32,
            symbol,
            addend,
            ..
        } = relocation
        {
            let symbol = symbol.as_ref()?;
            let (Addend::Implicit { value } | Addend::Explicit { value }) = addend else {
                return None;
            };
            let byte_offset = symbol.value.checked_add_signed(*value)?;
            if byte_offset % SLOT_BYTES != 0 {
                return None;
            }
            return locations
                .get(&(symbol.section_index?, byte_offset / SLOT_BYTES))
                .copied();
        }
    }
    let slot = (instruction.slot + 1).checked_add_signed(i64::from(immediate))?;
    locations.get(&(instruction.section_index, slot)).copied()
}

#[cfg(test)]
mod tests {
    use super::generate_nodes;
    use crate::{
        BoundaryKind, Source, disassemble,
        test_support::{call_example, jump_example},
    };
    use object::write::Object;
    use object::{Architecture, BinaryFormat, Endianness, SectionKind};

    #[test]
    fn jump_slot_resolves_to_instruction_id_across_a_wide_instruction() {
        let table = disassemble(&jump_example(2), Source::Synthetic).unwrap();
        let nodes = generate_nodes(&table).unwrap();

        // From slot 2, +2 reaches slot 5 (ID 4), even though LDDW takes two slots.
        assert_eq!(table.instructions[3].slot, 3);
        assert_eq!(table.instructions[3].slot_count, 2);
        assert_eq!(table.instructions[3].assembly, "r1 = 4294967296 ll");
        assert_eq!(table.instructions[4].slot, 5);
        assert_eq!(nodes.boundaries[0].targets, [4]);
        assert_eq!(nodes.boundaries[0].fallthrough, Some(3));
        // The target at ID 4 splits the ordinary run after the LDDW.
        assert_eq!(
            nodes
                .nodes
                .iter()
                .map(|node| node.instruction_ids.as_slice())
                .collect::<Vec<_>>(),
            [&[0, 1][..], &[3], &[4]]
        );
    }

    #[test]
    fn jump_into_lddw_continuation_is_reported_without_inventing_a_target() {
        // Offset +1 lands in the LDDW continuation, which has no instruction ID.
        let table = disassemble(&jump_example(1), Source::Synthetic).unwrap();
        let artifact = generate_nodes(&table).unwrap();
        let jump = &artifact.boundaries[0];
        assert!(jump.targets.is_empty());
        assert_eq!(jump.fallthrough, Some(3));
        assert!(jump.unresolved.as_deref().unwrap().contains("slot 4"));
    }

    #[test]
    fn jmp32_uses_its_immediate_and_resolves_only_within_its_section() {
        let mut elf = Object::new(BinaryFormat::Elf, Architecture::Bpf, Endianness::Little);
        let first = elf.add_section(Vec::new(), b"xdp".to_vec(), SectionKind::Text);
        let second = elf.add_section(Vec::new(), b".text".to_vec(), SectionKind::Text);
        let exit = [0x95, 0, 0, 0, 0, 0, 0, 0];
        // Both sections have slot 0. Only the second contains the JMP32 and its target.
        elf.append_section_data(first, &exit, 8);
        elf.append_section_data(
            second,
            &[
                [0x06, 0, 0, 0, 1, 0, 0, 0], // goto32 +1 from slot 0
                [0xb7, 0, 0, 0, 2, 0, 0, 0],
                exit,
            ]
            .concat(),
            8,
        );
        let table = disassemble(&elf.write().unwrap(), Source::Synthetic).unwrap();
        let nodes = generate_nodes(&table).unwrap();
        assert_eq!(table.instructions[0].slot, table.instructions[1].slot);
        assert_ne!(
            table.instructions[0].section_index,
            table.instructions[1].section_index
        );
        assert_eq!(nodes.boundaries[1].instruction_ids, [1]);
        assert_eq!(nodes.boundaries[1].targets, [3]);
        assert_eq!(nodes.boundaries[1].fallthrough, None);
        assert_eq!(nodes.nodes[0].instruction_ids, [2]); // Unreachable, but still owned.
    }

    #[test]
    fn calls_and_ja_are_boundaries_with_section_local_successors() {
        let table = disassemble(&call_example(), Source::Synthetic).unwrap();
        let nodes = generate_nodes(&table).unwrap();
        // Both local calls reach slot 1 in the callee via different ELF encodings.
        for index in [0, 1] {
            assert_eq!(nodes.boundaries[index].kind, BoundaryKind::LocalCall);
            assert_eq!(nodes.boundaries[index].targets, [9]); // slot 1 in the callee
            assert_eq!(nodes.boundaries[index].fallthrough, Some(index + 1));
        }
        // Unsupported or dynamic targets still retain their sequential successor.
        for (index, kind, diagnostic) in [
            (2, BoundaryKind::KernelCall, "external resolution"),
            (3, BoundaryKind::UnsupportedCall, "source 3"),
            (4, BoundaryKind::UnsupportedCall, "dynamic"),
        ] {
            let boundary = &nodes.boundaries[index];
            assert_eq!(boundary.kind, kind);
            assert!(boundary.targets.is_empty());
            assert_eq!(boundary.fallthrough, Some(index + 1));
            assert!(boundary.unresolved.as_deref().unwrap().contains(diagnostic));
        }
        assert_eq!(nodes.boundaries[5].kind, BoundaryKind::UnconditionalJump);
        assert_eq!(nodes.boundaries[5].targets, [7]);
        assert_eq!(nodes.boundaries[5].fallthrough, None);
    }
}
