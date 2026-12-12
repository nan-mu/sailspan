//! Per-history execution of the upstream RV32IMC Sail model.
//!
//! Each call to xdp_step fetches, decodes, executes and retires in Sail.
//! The host supplies the linked bytes at the current PC and retains the
//! resulting Isla frame and SMT checkpoint together across instructions.
use std::collections::BTreeMap;

use isla_lib::{
    bitvector::b129::B129,
    executor::TaskState,
    smt::{self, Checkpoint, SmtResult, Solver},
    source_loc::SourceLoc,
};
use serde::Serialize;
use sha2::{Digest, Sha256};

pub use super::{Binding, Isa, Limits, MapBinding, MapContract, MapKind};
use super::{
    Frame, InitialMode, State, Value, as_u64, bv, checked_image, helper, image::Image, name,
    observation, reg, with_initial,
};
use crate::{
    equivalence::{HelperCallSite, Observation},
    model::{collect_model, panic_detail},
    relation::{self, Inputs, Relation, value_expr},
};

const IR: &str = include_str!("../../model/rv32-xdp.ir");

#[derive(Debug, Serialize)]
pub struct Trace {
    pub model_sha256: String,
    pub image_sha256: String,
    pub layout_sha256: Option<String>,
    /// Fetched instructions keyed by their runtime PC. An aligned branch can
    /// start a new instruction at the upper halfword of a prior fetch.
    pub instructions: BTreeMap<u64, Instruction>,
    pub paths: Vec<Path>,
}

#[derive(Debug, Serialize)]
pub struct Instruction {
    pub file_offset: u64,
    pub width: u64,
    /// Little-endian instruction after applying any portable image fixups.
    pub word: u64,
}

#[derive(Debug, Serialize)]
pub struct Path {
    pub steps: Vec<Step>,
    pub outcome: Outcome,
    /// All SMT terms in this path share this scope. Scopes are independent
    /// even when sibling histories use the same local variable numbers.
    pub relation: Relation,
}

#[derive(Debug, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Outcome {
    Return { action: String },
    Fault { reason: String },
    Unresolved { pc: u64, reason: String },
}

#[derive(Clone, Debug, Serialize)]
pub struct Step {
    pub pc: u64,
    pub next_pc: String,
    pub access: Option<Access>,
    pub observations: Vec<Observation>,
    pub helper: Option<HelperCallSite>,
}

#[derive(Clone, Debug, Serialize)]
pub struct Access {
    pub write: bool,
    pub address: String,
    pub bytes: u8,
    pub value: String,
}

/// Execute a little-endian raw image or a portable XPost image with its layout.
/// Unpinned inputs are symbolic. Budgets leave explicit unresolved prefixes.
pub fn run(
    machine: &[u8],
    layout: Option<&str>,
    binding: &Binding,
    limits: &Limits,
    pins: &BTreeMap<String, u64>,
) -> Result<Trace, String> {
    if !matches!(binding.isa, Isa::Rv32) {
        return Err("RV32 execution requires an RV32 binding".into());
    }
    if limits.packet_capacity > super::MAX_PACKET_LENGTH {
        return Err("packet capacity exceeds the Sail model".into());
    }
    let image = checked_image(machine, binding, limits, layout)?;
    let mut instructions = BTreeMap::new();
    let (mut paths, (pinned, declarations, conditions)) =
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            with_initial(
                IR,
                &image,
                binding,
                limits,
                Some(pins),
                InitialMode::UpstreamVector,
                |shared, inputs, _, _, state| {
                    let checkpoint = state.checkpoint().clone();
                    walk(
                        shared,
                        inputs,
                        &image,
                        limits,
                        &mut instructions,
                        state.frame,
                        checkpoint,
                    )
                },
            )
        }))
        .map_err(panic_detail)??;
    if !pinned.is_empty() {
        for path in &mut paths {
            let relation = &mut path.relation;
            relation.inputs.extend(pinned.clone());
            relation.smtlib.push_str(&declarations);
            relation.predicate = format!("(and {}{conditions})", relation.predicate);
        }
    }
    let digest = |bytes: &[u8]| format!("{:x}", Sha256::digest(bytes));
    Ok(Trace {
        model_sha256: digest(IR.as_bytes()),
        image_sha256: digest(machine),
        layout_sha256: layout.map(|s| digest(s.as_bytes())),
        instructions,
        paths,
    })
}

fn field<'a>(shared: &State, frame: &'a Frame, id: &str) -> Result<&'a Value, String> {
    reg(frame, name(shared, id)?).ok_or_else(|| format!("missing RV32 register {id}"))
}

fn access(shared: &State, frame: &Frame) -> Result<Option<Access>, String> {
    let get = |id| field(shared, frame, id);
    match get("rv32_data_seen")? {
        Value::Bool(false) => return Ok(None),
        Value::Bool(true) => {}
        _ => return Err("symbolic RV32 request status".into()),
    }
    let Value::Enum(kind) = get("rv32_request_kind_reg")? else {
        return Err("symbolic RV32 request kind".into());
    };
    let member = shared.type_info.enums[&kind.enum_id.to_name()][kind.member];
    let write = if member == name(shared, "RV32_Store")? {
        true
    } else if member == name(shared, "RV32_Load")? {
        false
    } else {
        return Err("incomplete RV32 data request".into());
    };
    let Value::I64(bytes @ 1..=8) = get("rv32_request_width")? else {
        return Err("invalid RV32 request width".into());
    };
    Ok(Some(Access {
        write,
        address: value_expr(get("rv32_request_address")?)?,
        bytes: *bytes as u8,
        value: value_expr(get("rv32_request_data")?)?,
    }))
}

fn project(
    shared: &State,
    frame: &Frame,
    pc: u64,
    offset: u64,
) -> Result<(Step, Option<Outcome>), String> {
    let mut observations = Vec::new();
    let mut helper = None;
    let mut outcome = None;
    for id in ["xdp_event", "xdp_event2"] {
        if let Some((event, terminal)) =
            observation(shared, Some(field(shared, frame, id)?), offset)?
        {
            let event = event.render()?;
            if terminal {
                outcome = Some(if event.kind == "finish" {
                    Outcome::Return {
                        action: event.fields["action"].clone(),
                    }
                } else {
                    Outcome::Fault {
                        reason: event.kind.clone(),
                    }
                });
            }
            if event.kind == "helper_call" {
                helper = Some(helper::snapshot(shared, frame, offset)?);
            }
            observations.push(event);
        }
    }
    let next = field(shared, frame, "xdp_pc")?;
    if as_u64(next).is_none() && outcome.is_none() {
        outcome = Some(Outcome::Unresolved {
            pc,
            reason: "symbolic successor PC".into(),
        });
    }
    Ok((
        Step {
            pc,
            next_pc: value_expr(next)?,
            access: access(shared, frame)?,
            observations,
            helper,
        },
        outcome,
    ))
}

fn finish(
    shared: &State,
    inputs: &Inputs,
    frame: &Frame,
    checkpoint: Checkpoint<B129>,
    steps: Vec<Step>,
    outcome: Outcome,
) -> Result<Path, String> {
    let ctx = smt::Context::new(smt::Config::new());
    let solver = Solver::from_checkpoint(&ctx, checkpoint);
    let mut outputs = BTreeMap::new();
    for register in (1..=31).map(|i| format!("x{i}")).chain(["PC".into()]) {
        outputs.insert(register.clone(), field(shared, frame, &register)?.clone());
    }
    let relation = relation::capture(shared, &solver, inputs, &outputs)?;
    Ok(Path {
        steps,
        outcome,
        relation,
    })
}

fn walk<'a>(
    shared: &State<'a>,
    inputs: &Inputs,
    image: &Image,
    limits: &Limits,
    instructions: &mut BTreeMap<u64, Instruction>,
    frame: Frame<'a>,
    checkpoint: Checkpoint<B129>,
) -> Result<Vec<Path>, String> {
    let mut paths = Vec::new();
    let mut pending = vec![(frame, checkpoint, Vec::new())];
    while let Some((mut frame, checkpoint, steps)) = pending.pop() {
        let pc = as_u64(field(shared, &frame, "xdp_pc")?).ok_or("non-concrete fetch PC")?;
        let unresolved = |reason: String| Outcome::Unresolved { pc, reason };
        let instruction = image.instructions.get(&pc);
        let issue = if steps.len() >= limits.max_steps {
            Some("instruction budget exhausted")
        } else if limits.max_paths == 0 {
            Some("path budget exhausted")
        } else if let Some(insn) = instruction {
            insn.unresolved.as_deref()
        } else {
            Some("PC outside executable code")
        };
        if let Some(reason) = issue {
            paths.push(finish(
                shared,
                inputs,
                &frame,
                checkpoint,
                steps,
                unresolved(reason.into()),
            )?);
            continue;
        }
        let insn = instruction.unwrap();
        instructions.entry(pc).or_insert(Instruction {
            file_offset: insn.file_offset,
            width: insn.extra,
            word: insn.word,
        });
        if !image.zero_helper_calls.is_empty() {
            for (id, at) in [
                ("rv32_zero_helper_site", pc),
                ("rv32_zero_helper_upper", pc + 4),
            ] {
                frame.regs_mut().assign(
                    name(shared, id)?,
                    Value::Bool(image.zero_helper_calls.contains(&at)),
                    shared,
                );
            }
        }
        let results = collect_model(
            shared,
            &frame,
            &TaskState::new(),
            checkpoint.clone(),
            "xdp_step",
            &[bv(1, 8), bv(insn.word, 64), bv(insn.extra, 64)],
            |result, solver| {
                let result = match solver.check_sat(SourceLoc::unknown()) {
                    SmtResult::Unsat => return None,
                    SmtResult::Unknown => Err("Isla solver returned unknown".into()),
                    SmtResult::Sat => result,
                };
                Some((result, smt::checkpoint(solver)))
            },
        )?
        .into_iter()
        .flatten()
        .collect::<Vec<_>>();
        if results.is_empty() || results.len() + paths.len() + pending.len() > limits.max_paths {
            let reason = if results.is_empty() {
                "no feasible Sail successor"
            } else {
                "path budget exhausted"
            };
            paths.push(finish(
                shared,
                inputs,
                &frame,
                checkpoint,
                steps,
                unresolved(reason.into()),
            )?);
            continue;
        }
        let mut prefix = Some(steps);
        let n = results.len();
        for (i, (result, checkpoint)) in results.into_iter().enumerate() {
            let mut steps = if i + 1 == n {
                prefix.take().unwrap()
            } else {
                prefix.as_ref().unwrap().clone()
            };
            let result = result.and_then(|(ret, next)| {
                if let Some((value, loc)) = next.get_exception() {
                    return Err(format!(
                        "Sail exception at {loc}: {}",
                        value.to_string(shared)
                    ));
                }
                if !matches!(ret, Value::Unit) {
                    return Err("xdp_step did not return unit".into());
                }
                let (step, outcome) = project(shared, &next, pc, insn.file_offset)?;
                steps.push(step);
                Ok((next, outcome))
            });
            match result {
                Ok((next, None)) => pending.push((next, checkpoint, steps)),
                Ok((next, Some(outcome))) => {
                    paths.push(finish(shared, inputs, &next, checkpoint, steps, outcome)?)
                }
                Err(reason) => paths.push(finish(
                    shared,
                    inputs,
                    &frame,
                    checkpoint,
                    steps,
                    unresolved(reason),
                )?),
            }
        }
    }
    Ok(paths)
}
