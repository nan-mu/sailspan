use crate::{
    Relocation,
    artifact::{SLOT_BYTES, read_artifact_files, stage_output},
    ebpf, elf, invalidate_output,
};
use anyhow::{Context, Result, ensure};
use serde::{Deserialize, Serialize};
use std::{fs, path::Path};

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PreparedNode {
    pub node_id: String,
    pub object_sha256: String,
    pub endianness: String,
    pub section_index: usize,
    pub first_slot: u64,
    pub instructions: Vec<PreparedInstruction>,
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PreparedInstruction {
    pub id: usize,
    pub bytes: Vec<u8>,
    pub relocations: Vec<Relocation>,
}

impl PreparedNode {
    pub fn validate(&self) -> Result<()> {
        ensure!(
            self.node_id
                .strip_prefix('n')
                .is_some_and(|id| !id.is_empty() && id.bytes().all(|byte| byte.is_ascii_digit()))
                && self.object_sha256.len() == 64
                && self
                    .object_sha256
                    .bytes()
                    .all(|byte| byte.is_ascii_hexdigit())
                && self.endianness == "little"
                && self.section_index > 0
                && !self.instructions.is_empty(),
            "invalid prepared Node identity or architecture"
        );
        let mut slot = self.first_slot;
        for (index, instruction) in self.instructions.iter().enumerate() {
            let raw = &instruction.bytes;
            let slots = ebpf::encoding_slots(raw)?;
            ensure!(
                raw.len() == usize::from(slots) * SLOT_BYTES as usize
                    && match raw[0] & 7 {
                        0 => raw[0] == 0x18,
                        1..=3 => raw[0] & 0xe0 == 0x60,
                        4 | 7 => true,
                        _ => false,
                    },
                "invalid prepared ordinary instruction at ID {}",
                instruction.id
            );
            ensure!(
                index == 0
                    || self.instructions[index - 1].id.checked_add(1) == Some(instruction.id),
                "noncontiguous prepared Instruction IDs"
            );
            let end_slot = slot
                .checked_add(u64::from(slots))
                .filter(|end| *end <= u64::MAX / SLOT_BYTES)
                .context("prepared slot range overflow")?;
            ensure!(
                instruction.relocations.iter().all(|relocation| {
                    (slot * SLOT_BYTES..end_slot * SLOT_BYTES).contains(&relocation.byte_offset())
                }),
                "relocation outside prepared Instruction ID {}",
                instruction.id
            );
            slot = end_slot;
        }
        Ok(())
    }
}

pub fn prepare_node(
    object: &Path,
    table: &Path,
    nodes: &Path,
    node_id: &str,
    output: &Path,
) -> Result<()> {
    invalidate_output(output, &[object, table, nodes])?;
    let original = fs::read(object).context("read eBPF Object")?;
    let (table, nodes) = read_artifact_files(table, nodes)?;
    let node = nodes
        .nodes
        .iter()
        .find(|n| n.id == node_id)
        .context("unknown Node ID")?;
    let first = &table.instructions[node.instruction_ids[0]];
    let bytes = elf::node_bytes(&original, &table, node)?;
    let instructions = node
        .instruction_ids
        .iter()
        .zip(bytes)
        .map(|(&id, bytes)| PreparedInstruction {
            id,
            bytes: bytes.to_vec(),
            relocations: table.instructions[id].relocations.clone(),
        })
        .collect();
    let prepared = PreparedNode {
        node_id: node.id.clone(),
        object_sha256: table.object_sha256,
        endianness: table.endianness,
        section_index: first.section_index,
        first_slot: first.slot,
        instructions,
    };
    prepared.validate()?;
    let mut data = serde_json::to_vec_pretty(&prepared)?;
    data.push(b'\n');
    stage_output(output, &data)?
        .persist(output)
        .context("publish prepared Node")?;
    Ok(())
}
