use crate::{generate_nodes, sha256};
use anyhow::{Context, Result, ensure};
use serde::{Deserialize, Serialize};
use std::{fs, path::Path};

pub(crate) const VERSION: u32 = 4;
pub(crate) const SLOT_BYTES: u64 = 8;
const TABLE_FILE: &str = "disassembly.json";
const NODE_FILE: &str = "nodes.json";

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum Source {
    Synthetic,
    Object,
    Release {
        tag: String,
        asset: String,
        member: String,
    },
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct InstructionTable {
    pub schema_version: u32,
    pub architecture: String,
    pub endianness: String,
    pub source: Source,
    pub object_sha256: String,
    pub sections: Vec<ProgramSection>,
    pub instructions: Vec<Instruction>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProgramSection {
    pub index: usize,
    pub name: String,
    pub file_offset: u64,
    pub slot_count: u64,
    pub entries: Vec<Entry>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Entry {
    pub slot: u64,
    pub symbol: Symbol,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Symbol {
    pub index: usize,
    pub name: Option<String>,
    pub section_index: Option<usize>,
    pub value: u64,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum Addend {
    Explicit { value: i64 },
    Implicit { value: i64 },
    Unknown,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "format", rename_all = "snake_case", deny_unknown_fields)]
pub enum Relocation {
    Elf {
        byte_offset: u64,
        elf_type: u32,
        symbol: Option<Symbol>,
        addend: Addend,
    },
    Core {
        byte_offset: u64,
        kind: u32,
        type_id: u32,
        access_string_offset: u32,
        access_string: String,
    },
}

impl Relocation {
    pub(crate) fn byte_offset(&self) -> u64 {
        match self {
            Self::Elf { byte_offset, .. } | Self::Core { byte_offset, .. } => *byte_offset,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum Flow {
    Jump { offset: i32, conditional: bool },
    Call { mode: u8, immediate: i32 },
    IndirectCall,
    Exit,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Instruction {
    pub id: usize,
    pub section_index: usize,
    pub slot: u64,
    pub slot_count: u8,
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub assembly: String,
    pub flow: Option<Flow>,
    pub relocations: Vec<Relocation>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NodeArtifact {
    pub schema_version: u32,
    pub instruction_table_sha256: String,
    pub nodes: Vec<Node>,
    pub boundaries: Vec<Boundary>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Node {
    pub id: String,
    pub instruction_ids: Vec<usize>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum BoundaryKind {
    ConditionalJump,
    UnconditionalJump,
    Helper,
    LocalCall,
    KernelCall,
    UnsupportedCall,
    Exit,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Boundary {
    pub id: String,
    pub kind: BoundaryKind,
    pub instruction_ids: Vec<usize>,
    pub targets: Vec<usize>,
    pub fallthrough: Option<usize>,
    pub unresolved: Option<String>,
}

impl InstructionTable {
    pub(crate) fn json(&self) -> Result<Vec<u8>> {
        let mut bytes = serde_json::to_vec_pretty(self)?;
        bytes.push(b'\n');
        Ok(bytes)
    }
}

/// Publish the table before its digest-linked Node Artifact. Readers reject
/// any incomplete or mismatched pair.
pub fn write_artifacts(directory: &Path, table: &InstructionTable) -> Result<NodeArtifact> {
    write_artifact_files(
        &directory.join(TABLE_FILE),
        &directory.join(NODE_FILE),
        table,
    )
}

pub fn write_artifact_files(
    table_path: &Path,
    nodes_path: &Path,
    table: &InstructionTable,
) -> Result<NodeArtifact> {
    ensure!(table_path != nodes_path, "artifact outputs must differ");
    let nodes = generate_nodes(table)?;
    let mut nodes_json = serde_json::to_vec_pretty(&nodes)?;
    nodes_json.push(b'\n');
    let table_file = stage_output(table_path, &table.json()?)?;
    let nodes_file = stage_output(nodes_path, &nodes_json)?;
    table_file
        .persist(table_path)
        .context("publish Instruction Table")?;
    nodes_file
        .persist(nodes_path)
        .context("publish Node Artifact")?;
    Ok(nodes)
}

pub(crate) fn stage_output(path: &Path, bytes: &[u8]) -> Result<tempfile::NamedTempFile> {
    use std::io::Write;
    let parent = path
        .parent()
        .filter(|dir| !dir.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    fs::create_dir_all(parent)?;
    let mut file = tempfile::NamedTempFile::new_in(parent)?;
    file.write_all(bytes)?;
    Ok(file)
}

/// Invalidate a stage's previous output while protecting its input paths.
pub fn invalidate_output(output: &Path, protected: &[&Path]) -> Result<()> {
    let existing = output.canonicalize().ok();
    for input in protected {
        ensure!(
            output != *input && (existing.is_none() || existing != input.canonicalize().ok()),
            "output path aliases an input"
        );
    }
    match fs::remove_file(output) {
        Ok(()) => Ok(()),
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => Ok(()),
        Err(error) => Err(error).context("invalidate previous output"),
    }
}

/// Read and validate the two typed artifacts. The table digest covers its exact file bytes.
pub fn read_artifacts(directory: &Path) -> Result<(InstructionTable, NodeArtifact)> {
    read_artifact_files(&directory.join(TABLE_FILE), &directory.join(NODE_FILE))
}

pub(crate) fn read_artifact_files(
    table_path: &Path,
    nodes_path: &Path,
) -> Result<(InstructionTable, NodeArtifact)> {
    let table_json = fs::read(table_path).context("read instruction table")?;
    let nodes_json = fs::read(nodes_path).context("read node artifact")?;
    let table: InstructionTable =
        serde_json::from_slice(&table_json).context("decode instruction table")?;
    let nodes: NodeArtifact =
        serde_json::from_slice(&nodes_json).context("decode node artifact")?;
    ensure!(
        nodes.schema_version == VERSION,
        "unsupported node artifact version"
    );
    let digest = sha256(&table_json);
    ensure!(
        nodes.instruction_table_sha256 == digest,
        "instruction table digest mismatch"
    );
    crate::nodes::validate_partition(&table, &nodes).context("invalid partition or references")?;
    Ok((table, nodes))
}

#[cfg(test)]
mod tests {
    use super::{read_artifacts, write_artifacts};
    use crate::{Source, disassemble, test_support::jump_example};
    use std::fs;

    #[test]
    fn readback_preserves_typed_artifacts_and_rejects_invalid_ownership() {
        let table = disassemble(&jump_example(2), Source::Synthetic).unwrap();
        let directory = tempfile::tempdir().unwrap();
        let output = directory.path().join("artifacts");
        let mut artifact = write_artifacts(&output, &table).unwrap();
        assert_eq!(read_artifacts(&output).unwrap(), (table, artifact.clone()));

        // Whitespace leaves the table's JSON values intact but changes its file digest.
        let table_file = output.join("disassembly.json");
        let original = fs::read(&table_file).unwrap();
        let mut tampered = original.clone();
        tampered.push(b' ');
        fs::write(&table_file, tampered).unwrap();
        assert!(
            read_artifacts(&output)
                .unwrap_err()
                .to_string()
                .contains("digest mismatch")
        );
        fs::write(&table_file, original).unwrap();

        let node_file = output.join("nodes.json");
        // First use an unknown ID. Then use a valid ID already owned by another Node.
        artifact.nodes[0].instruction_ids[1] = 99;
        fs::write(&node_file, serde_json::to_vec(&artifact).unwrap()).unwrap();
        assert!(read_artifacts(&output).is_err());

        artifact.nodes[0].instruction_ids[1] = 3;
        fs::write(&node_file, serde_json::to_vec(&artifact).unwrap()).unwrap();
        assert!(read_artifacts(&output).is_err());
    }
}
