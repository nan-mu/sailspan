use crate::artifact::{SLOT_BYTES, read_artifact_files};
use crate::elf::verify_object;
use crate::{Instruction, InstructionTable, Node, Relocation, sha256};
use anyhow::{Context, Result, bail, ensure};
use serde::{Deserialize, Serialize};
use std::{
    fs,
    io::{self, Write},
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

const SUMMARY: &str = "summaries.json";

pub struct EvaluationTools<'a> {
    pub footprint: &'a Path,
    pub ir: &'a Path,
    pub config: &'a Path,
    pub composer: &'a Path,
    pub solver: &'a Path,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NodeSummaries {
    pub object_sha256: String,
    pub instruction_table_sha256: String,
    pub evidence_directory: PathBuf,
    pub toolchain: PathBuf,
    pub nodes: Vec<NodeSummary>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NodeSummary {
    pub node_id: String,
    pub instruction_ids: Vec<usize>,
    pub instructions: Vec<InstructionEvidence>,
    pub paths: Vec<PathSummary>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct InstructionEvidence {
    pub id: usize,
    pub raw_trace: PathBuf,
    pub symbolic_trace: Option<PathBuf>,
    pub relocations: Vec<UnresolvedRelocation>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UnresolvedRelocation {
    pub relocation: Relocation,
    pub interpretation: RelocationInterpretation,
}

#[derive(Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RelocationInterpretation {
    EncodedCoreOperand,
    SymbolicEffectiveImmediate,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PathSummary {
    pub outcome: Outcome,
    pub relation: PathBuf,
    pub inputs: Vec<RegisterValue>,
    pub outputs: Vec<RegisterValue>,
    pub conditions: Vec<String>,
    pub bindings: Vec<StateBinding>,
    pub memory_effects: Vec<MemoryEffect>,
    pub operand_symbols: Vec<OperandSymbol>,
    pub memory_input: String,
    pub memory_output: String,
}

#[derive(Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum Outcome {
    Retired,
    Halted {
        at: EventLocation,
        code: String,
        detail: String,
    },
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct EventLocation {
    pub instruction_id: usize,
    pub event: usize,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RegisterValue {
    pub register: String,
    pub value: String,
    pub version: usize,
    pub sort: String,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StateBinding {
    pub at: EventLocation,
    pub kind: BindingKind,
    pub register: String,
    pub accessors: Vec<String>,
    pub prior_write: Option<EventLocation>,
    pub prior_version: usize,
    pub version: usize,
    pub prior_value: String,
    pub value: String,
    pub sort: String,
}

#[derive(Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum BindingKind {
    Assume,
    Read,
    Write,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MemoryEffect {
    pub at: EventLocation,
    pub kind: MemoryOperation,
    pub address: String,
    pub value: String,
    pub width_bytes: usize,
    pub access: String,
    pub before: String,
    pub after: String,
    pub success: Option<String>,
}

#[derive(Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum MemoryOperation {
    Read,
    Write,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OperandSymbol {
    pub at: EventLocation,
    pub name: String,
    pub local_symbol: usize,
    pub symbol: String,
    pub width: usize,
}

#[derive(Serialize)]
struct TraceInput {
    id: usize,
    trace: PathBuf,
}

pub fn evaluate_nodes(
    object: &Path,
    table_file: &Path,
    nodes_file: &Path,
    output: &Path,
    tools: &EvaluationTools<'_>,
) -> Result<NodeSummaries> {
    fs::create_dir_all(output)?;
    match fs::remove_file(output.join(SUMMARY)) {
        Ok(()) => {}
        Err(error) if error.kind() == io::ErrorKind::NotFound => {}
        Err(error) => return Err(error).context("invalidate previous Node Summaries"),
    }
    let bytes = fs::read(object).context("read eBPF Object")?;
    let (table, artifact) = read_artifact_files(table_file, nodes_file)?;
    verify_object(&bytes, &table)?;

    // Only the final manifest publishes a run. A failed run leaves no success
    // manifest and drops its staging evidence directory.
    let staging = tempfile::Builder::new()
        .prefix("trace-run-")
        .tempdir_in(output)?;
    let stage = fs::canonicalize(staging.path())?;
    record_toolchain(&stage, tools)?;
    let nodes = artifact
        .nodes
        .iter()
        .map(|node| {
            evaluate_node(node, &table, &bytes, &stage, tools)
                .with_context(|| format!("evaluate Node {}", node.id))
        })
        .collect::<Result<_>>()?;
    let evidence_directory = stage.file_name().context("staging directory name")?.into();
    let summaries = NodeSummaries {
        object_sha256: table.object_sha256,
        instruction_table_sha256: artifact.instruction_table_sha256,
        evidence_directory,
        toolchain: PathBuf::from("toolchain.txt"),
        nodes,
    };
    let mut manifest = tempfile::NamedTempFile::new_in(output)?;
    manifest.write_all(&serde_json::to_vec_pretty(&summaries)?)?;
    manifest.write_all(b"\n")?;
    manifest.persist(output.join(SUMMARY))?;
    let _ = staging.keep();
    Ok(summaries)
}

fn evaluate_node(
    node: &Node,
    table: &InstructionTable,
    object: &[u8],
    stage: &Path,
    tools: &EvaluationTools<'_>,
) -> Result<NodeSummary> {
    let directory = stage.join(&node.id);
    fs::create_dir(&directory)?;
    let mut evidence = Vec::new();
    let mut inputs = Vec::new();
    for &id in &node.instruction_ids {
        let instruction = &table.instructions[id];
        ensure!(
            instruction.flow.is_none(),
            "Boundary Instruction ID {id} in Node"
        );
        let bytes = instruction_bytes(table, instruction, object)?;
        let raw_trace = PathBuf::from(format!("instruction-{id}.itl"));
        footprint(tools, bytes, &directory.join(&raw_trace), false)?;
        let relocations = instruction
            .relocations
            .iter()
            .map(|relocation| {
                let interpretation = match relocation {
                    Relocation::Core { .. } => RelocationInterpretation::EncodedCoreOperand,
                    Relocation::Elf {
                        elf_type: object::elf::R_BPF_64_64,
                        symbol: Some(_),
                        ..
                    } if bytes.len() == 16 => RelocationInterpretation::SymbolicEffectiveImmediate,
                    _ => bail!("unsupported relocation on Instruction ID {id}"),
                };
                Ok(UnresolvedRelocation {
                    relocation: relocation.clone(),
                    interpretation,
                })
            })
            .collect::<Result<Vec<_>>>()?;
        let symbolic_count = relocations
            .iter()
            .filter(|r| {
                matches!(
                    r.interpretation,
                    RelocationInterpretation::SymbolicEffectiveImmediate
                )
            })
            .count();
        ensure!(
            symbolic_count <= 1,
            "multiple relocations on LDDW Instruction ID {id}"
        );
        let symbolic_trace = if symbolic_count == 1 {
            let filename = PathBuf::from(format!("instruction-{id}-symbolic.itl"));
            footprint(tools, bytes, &directory.join(&filename), true)?;
            Some(filename)
        } else {
            None
        };
        inputs.push(TraceInput {
            id,
            trace: directory.join(symbolic_trace.as_ref().unwrap_or(&raw_trace)),
        });
        evidence.push(InstructionEvidence {
            id,
            raw_trace,
            symbolic_trace,
            relocations,
        });
    }
    let index_path = directory.join("trace-index.json");
    fs::write(&index_path, serde_json::to_vec_pretty(&inputs)?)?;
    let mut compose = Command::new(tools.composer);
    compose.arg(&node.id).arg(&index_path).arg(&directory);
    run(&mut compose, &directory.join("compose.log"))?;
    let paths: Vec<PathSummary> = serde_json::from_slice(&fs::read(directory.join("paths.json"))?)
        .context("decode ITL composition output")?;
    ensure!(
        paths.iter().any(|p| matches!(p.outcome, Outcome::Retired)),
        "no completed local path"
    );
    for path in &paths {
        check_feasible(tools.solver, &directory.join(&path.relation))?;
    }

    Ok(NodeSummary {
        node_id: node.id.clone(),
        instruction_ids: node.instruction_ids.clone(),
        instructions: evidence,
        paths,
    })
}

fn instruction_bytes<'a>(
    table: &InstructionTable,
    instruction: &Instruction,
    object: &'a [u8],
) -> Result<&'a [u8]> {
    let section = table
        .sections
        .iter()
        .find(|s| s.index == instruction.section_index)
        .context("find Instruction Table section")?;
    let start = usize::try_from(section.file_offset + SLOT_BYTES * instruction.slot)?;
    let width = usize::from(instruction.slot_count) * SLOT_BYTES as usize;
    object
        .get(start..start + width)
        .context("truncated instruction in object")
}

fn footprint(
    tools: &EvaluationTools<'_>,
    bytes: &[u8],
    trace: &Path,
    symbolic: bool,
) -> Result<()> {
    let mut command = Command::new(tools.footprint);
    command
        .args(["--threads", "1", "--arch"])
        .arg(tools.ir)
        .arg("--config")
        .arg(tools.config)
        .args([
            "--no-model-reg-init",
            "--pessimistic",
            "--tree",
            "--timeout",
            "20",
        ]);
    match bytes.len() {
        8 => {
            let word = u64::from_le_bytes(bytes.try_into()?);
            command
                .args(["--hex", "--function", "sailspan_footprint", "--instruction"])
                .arg(format!("{word:016x}"));
        }
        16 => {
            let word = u128::from_le_bytes(bytes.try_into()?);
            let encoding = format!("{word:0128b}");
            let input = if symbolic {
                // The effective immediate's halves are unresolved input
                // symbols. The reserved fields and real instruction metadata
                // still come from the object bytes.
                format!(
                    "reloc_hi:32 {} reloc_lo:32 {}",
                    &encoding[32..64],
                    &encoding[96..]
                )
            } else {
                encoding
            };
            command
                .args([
                    "--partial",
                    "--function",
                    "sailspan_wide_footprint",
                    "--instruction",
                ])
                .arg(input);
        }
        _ => bail!("invalid logical instruction byte length"),
    }
    let run = run(&mut command, &trace.with_extension("log"))?;
    ensure!(!run.stdout.is_empty(), "Isla emitted no event tree");
    fs::write(trace, run.stdout)?;
    Ok(())
}

fn run(command: &mut Command, log: &Path) -> Result<std::process::Output> {
    let invocation = format!("{command:?}");
    let output = command
        .output()
        .with_context(|| format!("start {invocation}"))?;
    let diagnostics = String::from_utf8_lossy(&output.stderr);
    fs::write(
        log,
        format!("{invocation}\n{}\n{diagnostics}", output.status),
    )?;
    ensure!(
        output.status.success(),
        "{invocation}: {}\n{diagnostics}",
        output.status
    );
    Ok(output)
}

fn check_feasible(solver: &Path, relation: &Path) -> Result<()> {
    let mut child = Command::new(solver)
        .args(["-smt2", "-in"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .context("start solver")?;
    let mut input = child.stdin.take().context("solver stdin")?;
    input.write_all(b"(set-option :timeout 10000)\n")?;
    input.write_all(&fs::read(relation)?)?;
    input.write_all(b"\n(check-sat)\n")?;
    drop(input);
    let output = child.wait_with_output()?;
    fs::write(
        relation.with_extension("log"),
        [&output.stdout[..], &output.stderr[..]].concat(),
    )?;
    ensure!(
        output.status.success() && output.stdout == b"sat\n" && output.stderr.is_empty(),
        "unverified path {}: {}{}",
        relation.display(),
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    );
    Ok(())
}

fn record_toolchain(stage: &Path, tools: &EvaluationTools<'_>) -> Result<()> {
    let mut log = fs::File::create(stage.join("toolchain.txt"))?;
    for (name, file) in [
        ("Isla executor", tools.footprint),
        ("Sail IR", tools.ir),
        ("ISA config", tools.config),
        ("ITL composer", tools.composer),
        ("SMT solver", tools.solver),
    ] {
        writeln!(
            log,
            "{name}: {}  {}",
            sha256(&fs::read(file)?),
            file.display()
        )?;
    }
    let mut builder_record = tools.ir.as_os_str().to_owned();
    builder_record.push(".manifest");
    let solver_version = Command::new(tools.solver)
        .arg("--version")
        .output()
        .context("read SMT solver version")?;
    ensure!(
        solver_version.status.success(),
        "cannot read SMT solver version"
    );
    log.write_all(&solver_version.stdout)?;
    writeln!(
        log,
        "\n{}",
        fs::read_to_string(builder_record).context("read Sail IR build manifest")?
    )?;
    fs::copy(tools.config, stage.join("ebpf.toml"))?;
    Ok(())
}
