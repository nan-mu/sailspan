use anyhow::{Context, Result, anyhow, bail, ensure};
use sailspan::{
    model::{self, Item, PathResult, Step},
    program::{self, Boundary, BoundaryKind, Instruction, Program},
};
use serde::Serialize;
use std::{
    collections::HashMap,
    env, fs,
    io::BufWriter,
    path::{Path, PathBuf},
};

#[derive(Serialize)]
struct Evaluation {
    id: usize,
    paths: Vec<Outcome>,
    #[serde(skip_serializing_if = "Option::is_none")]
    error: Option<String>,
}

#[derive(Serialize)]
struct Outcome {
    #[serde(flatten)]
    model: PathResult,
    transfer: Option<&'static str>,
    destination: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    call: Option<CallSite>,
}

#[derive(Serialize)]
struct CallSite {
    callee: Option<usize>,
    continuation: Option<usize>,
    operand_resolution: &'static str,
}

#[derive(Serialize)]
struct Report {
    model_sha256: String,
    program: Program,
    /// Instruction IDs whose CO-RE operands use the original object's encoded values.
    core_encoded_operands: Vec<usize>,
    nodes: Vec<Evaluation>,
    boundaries: Vec<Evaluation>,
}

fn step(i: &Instruction, boundary: Option<&Boundary>, program: &Program) -> Result<Step> {
    let mut step = Step {
        id: i.id,
        slot: i.slot,
        bytes: i.bytes.clone(),
        binding: None,
        addend: 0,
        symbolic_call_operand: false,
    };
    if i.relocations.is_empty() {
        return Ok(step);
    }
    let [reloc] = i.relocations.as_slice() else {
        bail!("multiple operand relocations at slot {}", i.slot)
    };
    ensure!(
        reloc.offset == i.slot as u64 * 8,
        "unsupported relocation offset {}",
        reloc.offset
    );
    let binding = || -> Result<model::Binding> {
        Ok(model::Binding {
            symbol_index: reloc.symbol_index.context("relocation has no ELF symbol")?,
            name: reloc.symbol.clone(),
        })
    };
    if i.bytes[0] == 0x18 && reloc.kind == object::elf::R_BPF_64_64 {
        step.binding = Some(binding()?);
        step.addend = if reloc.implicit_addend {
            i64::from(i32::from_le_bytes(i.bytes[4..8].try_into()?))
        } else {
            reloc.addend
        };
    } else if let Some(b) = boundary.filter(|b| b.kind == BoundaryKind::Call) {
        // Only same-section relocations have a known PC-relative immediate before linking.
        if let Some(target) = b
            .target
            .map(|id| &program.instructions[id])
            .filter(|t| t.section == i.section)
        {
            let delta = i32::try_from(target.slot as i64 - i.slot as i64 - 1)?;
            step.bytes[4..8].copy_from_slice(&delta.to_le_bytes());
        } else {
            step.binding = Some(binding()?);
            step.symbolic_call_operand = true;
        }
    } else {
        bail!(
            "unhandled operand relocation {} for instruction {}",
            reloc.kind,
            i.id
        );
    }
    Ok(step)
}

fn classify(
    mut path: PathResult,
    boundary: Option<&Boundary>,
    slots: &HashMap<(usize, usize), usize>,
) -> Outcome {
    let mut call = None;
    let (transfer, destination) = match boundary {
        _ if path.error.is_some() => (None, None),
        Some(b) if path.result == "Retire_Success" => {
            let dst = path
                .pc
                .and_then(|v| usize::try_from(v).ok())
                .and_then(|s| slots.get(&(b.section, s)))
                .copied();
            let label = match b.kind {
                BoundaryKind::Conditional => match path.comparison_taken {
                    Some(true) => "taken",
                    Some(false) => "fallthrough",
                    None => {
                        path.error =
                            Some("model did not trace a conditional branch decision".into());
                        return Outcome {
                            model: path,
                            transfer: None,
                            destination: None,
                            call: None,
                        };
                    }
                },
                BoundaryKind::Indirect if dst.is_some() && dst == b.next => "fallthrough",
                BoundaryKind::Jump | BoundaryKind::Indirect => "jump",
                _ => "other",
            };
            (Some(label), dst)
        }
        Some(b)
            if matches!(
                path.result.as_str(),
                "Call_Request" | "Internal_Call_Request" | "Tail_Call_Request"
            ) =>
        {
            call = Some(CallSite {
                callee: b.target,
                continuation: b.next,
                operand_resolution: if path.symbolic_call_operand {
                    "link_time"
                } else {
                    "available"
                },
            });
            (Some("request"), b.next)
        }
        Some(_) if path.result == "Stack_Free_Request" => (Some("return"), None),
        Some(_) if path.result == "Program_Exit" => (Some("exit"), None),
        _ => (None, None),
    };
    Outcome {
        model: path,
        transfer,
        destination,
        call,
    }
}

fn evaluate(program: Program, ir: &str) -> Result<Report> {
    let mut items = Vec::new();
    let mut errors = HashMap::new();
    let layouts = program
        .nodes
        .iter()
        .map(|n| (n.instructions.as_slice(), None))
        .chain(
            program
                .boundaries
                .iter()
                .map(|b| (std::slice::from_ref(&b.instruction), Some(b))),
        );
    for (index, (ids, boundary)) in layouts.enumerate() {
        let steps = ids
            .iter()
            .map(|id| step(&program.instructions[*id], boundary, &program))
            .collect::<Result<_>>();
        match steps {
            Ok(steps) => items.push(Item {
                steps,
                boundary: boundary.is_some(),
            }),
            Err(error) => {
                errors.insert(index, error.to_string());
            }
        }
    }
    let results = model::analyze(ir, &items).map_err(|e| anyhow!("model initialization: {e}"))?;
    ensure!(results.len() == items.len(), "incomplete model evaluation");
    let mut results = results.into_iter();
    let slots = program
        .instructions
        .iter()
        .map(|i| ((i.section, i.slot), i.id))
        .collect();
    let mut nodes = Vec::new();
    let mut boundaries = Vec::new();
    for index in 0..(program.nodes.len() + program.boundaries.len()) {
        let boundary = index
            .checked_sub(program.nodes.len())
            .map(|id| &program.boundaries[id]);
        let id = boundary.map_or(index, |b| b.id);
        let result = match errors.remove(&index) {
            Some(error) => Err(error),
            None => results.next().context("missing local result")?,
        };
        let item = match result {
            Ok(paths) => Evaluation {
                id,
                paths: paths
                    .into_iter()
                    .map(|p| classify(p, boundary, &slots))
                    .collect(),
                error: None,
            },
            Err(error) => Evaluation {
                id,
                paths: vec![],
                error: Some(error),
            },
        };
        if boundary.is_some() {
            boundaries.push(item);
        } else {
            nodes.push(item);
        }
    }
    let core_encoded_operands = program
        .instructions
        .iter()
        .filter(|i| !i.core_relocations.is_empty())
        .map(|i| i.id)
        .collect();
    use sha2::Digest;
    Ok(Report {
        model_sha256: format!("{:x}", sha2::Sha256::digest(ir.as_bytes())),
        program,
        core_encoded_operands,
        nodes,
        boundaries,
    })
}

fn analyze(args: &[PathBuf]) -> Result<()> {
    let [object, model, output] = args else {
        bail!("usage: sailspan OBJECT.o MODEL.ir REPORT.json")
    };
    if let Ok(path) = output.canonicalize() {
        ensure!(
            path != object.canonicalize()? && path != model.canonicalize()?,
            "output aliases an input"
        );
    }
    let bytes = fs::read(object).with_context(|| object.display().to_string())?;
    let program = program::inspect(&bytes).with_context(|| object.display().to_string())?;
    let ir = fs::read_to_string(model).with_context(|| model.display().to_string())?;
    let report = evaluate(program, &ir)
        .with_context(|| format!("{} with {}", object.display(), model.display()))?;
    let dir = output
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let mut tmp = tempfile::NamedTempFile::new_in(dir)?;
    {
        use std::io::Write;
        let mut writer = BufWriter::new(&mut tmp);
        serde_json::to_writer_pretty(&mut writer, &report)?;
        writer.write_all(b"\n")?;
        writer.flush()?;
    }
    tmp.persist(output)
        .with_context(|| output.display().to_string())?;
    for (kind, items) in [("node", &report.nodes), ("boundary", &report.boundaries)] {
        for e in items {
            if let Some(error) = e.error.as_deref().or_else(|| {
                e.paths
                    .iter()
                    .find(|p| p.model.error.is_some() && p.model.result != "Illegal_Instruction")
                    .and_then(|p| p.model.error.as_deref())
            }) {
                bail!(
                    "{} {kind} {}: {error} (report {})",
                    object.display(),
                    e.id,
                    output.display()
                );
            }
        }
    }
    Ok(())
}

fn dispatch(args: &[PathBuf]) -> Result<()> {
    match args {
        [cmd, manifest, options @ ..] if cmd == Path::new("compare") => {
            use sailspan::whole_model::{CompareOptions, FaultPolicy, compare_pair_with_options};
            let mut config = CompareOptions::default();
            for option in options {
                if option == Path::new("--expressions") && !config.include_paths {
                    config.include_paths = true;
                } else if option == Path::new("--independent-packet-writes")
                    && !config.independent_packet_writes
                {
                    config.independent_packet_writes = true;
                } else if option == Path::new("--fault-access")
                    && matches!(config.faults, FaultPolicy::Kind)
                {
                    config.faults = FaultPolicy::Access;
                } else {
                    bail!(
                        "usage: sailspan compare PAIR.json [--expressions] [--fault-access] [--independent-packet-writes]"
                    );
                }
            }
            let result = compare_pair_with_options(manifest, config)?;
            serde_json::to_writer_pretty(std::io::stdout().lock(), &result)?;
            println!();
            Ok(())
        }
        [cmd, manifest] if cmd == Path::new("coverage") => {
            sailspan::whole_model::packet_length_coverage(manifest)
        }
        [cmd, manifest] if cmd == Path::new("summarize") => {
            sailspan::whole_model::summary::summarize(manifest)
        }
        [cmd, manifest, flag, summary, support, generated]
            if cmd == Path::new("verify") && flag == Path::new("--check-summary") =>
        {
            sailspan::whole_model::summary::check(manifest, summary, support, generated)
        }
        [cmd, manifest] if cmd == Path::new("verify") => {
            sailspan::whole_model::verify_pair(manifest, None, false)
        }
        [cmd, manifest, report] if cmd == Path::new("replay") => {
            sailspan::whole_model::verify_pair(manifest, Some(report), false)
        }
        [cmd, manifest, report] if cmd == Path::new("check-certificate") => {
            sailspan::whole_model::verify_pair(manifest, Some(report), true)
        }
        _ => analyze(args),
    }
}

fn main() -> std::process::ExitCode {
    match dispatch(
        &env::args_os()
            .skip(1)
            .map(PathBuf::from)
            .collect::<Vec<_>>(),
    ) {
        Ok(()) => std::process::ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("{e:#}");
            std::process::ExitCode::FAILURE
        }
    }
}
