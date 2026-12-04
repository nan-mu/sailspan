//! Load-time abstract execution of the eBPF Sail checker fragment.
use std::collections::{BTreeSet, VecDeque};

use isla_lib::{
    bitvector::{BV, b129::B129},
    executor::{LocalFrame, TaskState},
    init::initialize_architecture,
    ir::{AssertionMode, IRTypeInfo, SharedState, Symtab, Val},
    ir_lexer::new_ir_lexer,
    ir_parser::IrParser,
    smt::Checkpoint,
};
use serde::Serialize;

use crate::{
    model::{call_model, local_config, name, panic_detail},
    whole_model::{Binding, Isa, image::Image},
};

type Value = Val<B129>;

#[derive(Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum CheckerVerdict {
    Accepted,
    Rejected,
    Undecided,
}

#[derive(Debug, Serialize)]
pub struct CheckerDiagnostic {
    pub pc: Option<u64>,
    pub detail: String,
}

#[derive(Debug, Serialize)]
pub struct CheckerEdge {
    pub slot: i128,
    pub packet_range: i128,
}

#[derive(Debug, Serialize)]
pub struct CheckerTransition {
    pub pc: u64,
    pub slot: u64,
    pub word: u64,
    pub packet_range: i128,
    pub successors: Vec<CheckerEdge>,
}

#[derive(Debug, Serialize)]
pub struct CheckerReport {
    pub verdict: CheckerVerdict,
    pub transitions: Vec<CheckerTransition>,
    pub diagnostics: Vec<CheckerDiagnostic>,
    pub reference: &'static str,
}

struct Pending {
    slot: u64,
    state: Value,
    ancestors: BTreeSet<u64>,
    widened: bool,
}

pub fn check(ir: &str, object: &[u8], binding: &Binding, max_steps: usize) -> CheckerReport {
    let mut report = CheckerReport {
        verdict: CheckerVerdict::Undecided,
        transitions: Vec::new(),
        diagnostics: Vec::new(),
        reference: "Linux v6.12 XDP verifier subset",
    };
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        check_inner(ir, object, binding, max_steps, &mut report)
    }))
    .map_err(panic_detail)
    .and_then(|v| v);
    match result {
        Ok(verdict) => report.verdict = verdict,
        Err(detail) => report
            .diagnostics
            .push(CheckerDiagnostic { pc: None, detail }),
    }
    report
}

fn check_inner(
    ir: &str,
    object: &[u8],
    binding: &Binding,
    max_steps: usize,
    report: &mut CheckerReport,
) -> Result<CheckerVerdict, String> {
    if !matches!(binding.isa, Isa::Ebpf) {
        return Err("load-time checker applies to eBPF entry bindings".into());
    }
    let image = Image::load(object, binding)?;
    let mut symtab = Symtab::new();
    let mut defs = IrParser::new()
        .parse(&mut symtab, new_ir_lexer(ir))
        .map_err(|e| e.to_string())?;
    let types = IRTypeInfo::new(&defs);
    let pc = symtab.get("zchecker_pc").ok_or("model lacks checker_pc")?;
    let arch = initialize_architecture(
        &mut defs,
        symtab,
        types,
        &local_config(pc),
        AssertionMode::Pessimistic,
        true,
    );
    let shared = &arch.shared_state;
    let entry = name(shared, "checker_initial")?;
    let (params, ty, body) = shared
        .functions
        .get(&entry)
        .ok_or("missing checker_initial body")?;
    let mut frame = LocalFrame::new(entry, params, ty, None, body);
    frame.add_regs(&arch.regs).add_lets(&arch.lets);
    let tasks = TaskState::new();
    let invoke = |function, args: &[Value]| -> Result<Value, String> {
        let mut results = call_model(shared, &frame, &tasks, Checkpoint::new(), function, args)?;
        if results.len() != 1 {
            return Err(format!(
                "checker model returned {} abstract results",
                results.len()
            ));
        }
        let (result, _) = results.pop().unwrap();
        let (value, frame) = result?;
        if let Some((error, location)) = frame.get_exception() {
            return Err(format!(
                "checker model exception at {location}: {}",
                error.to_string(shared)
            ));
        }
        Ok(value)
    };
    let mut pending = VecDeque::from([Pending {
        slot: image.entry / 8,
        state: invoke("checker_initial", &[Val::Unit])?,
        ancestors: BTreeSet::new(),
        widened: false,
    }]);
    let mut finished = false;
    while let Some(Pending {
        slot,
        state,
        mut ancestors,
        widened,
    }) = pending.pop_front()
    {
        let Some(instruction) = slot
            .checked_mul(8)
            .and_then(|pc| image.instructions.get(&pc))
        else {
            report.diagnostics.push(CheckerDiagnostic {
                pc: None,
                detail: format!("control flow targets absent instruction slot {slot}"),
            });
            continue;
        };
        let pc = Some(instruction.file_offset);
        if report.transitions.len() >= max_steps {
            report.diagnostics.push(CheckerDiagnostic {
                pc,
                detail: "checker exploration budget exhausted".into(),
            });
            break;
        }
        if !ancestors.insert(slot) {
            report.diagnostics.push(CheckerDiagnostic {
                pc,
                detail: "checker loop invariant is unresolved".into(),
            });
            continue;
        }
        if let Some(detail) = &instruction.unresolved {
            report.diagnostics.push(CheckerDiagnostic {
                pc,
                detail: detail.clone(),
            });
            continue;
        }
        let packet_range = integer(field(shared, &state, "packet_range")?)?;
        let result = invoke(
            "checker_step",
            &[
                Val::Bits(B129::from_u64(instruction.word)),
                Val::Bits(B129::from_u64(instruction.extra)),
                Val::I128(i128::from(slot)),
                state,
            ],
        )
        .map_err(|e| {
            format!(
                "checker model at file offset {}: {e}",
                instruction.file_offset
            )
        })?;
        let status = match field(shared, &result, "status")? {
            Val::Bits(bits) if bits.len() == 8 => bits.lower_u64(),
            _ => return Err("checker model returned a non-byte status".into()),
        };
        let mut transition = CheckerTransition {
            pc: instruction.file_offset,
            slot,
            word: instruction.word,
            packet_range,
            successors: Vec::new(),
        };
        match status {
            0 => {
                let mut edges = vec![(
                    edge(shared, &result, "first", "first_range")?,
                    field(shared, &result, "state")?,
                )];
                match field(shared, &result, "has_second")? {
                    Val::Bool(false) => {}
                    Val::Bool(true) => edges.push((
                        edge(shared, &result, "second", "second_range")?,
                        field(shared, &result, "second_state")?,
                    )),
                    _ => return Err("checker model returned a non-Boolean successor flag".into()),
                }
                let widened = widened
                    || match field(shared, &result, "widened")? {
                        Val::Bool(flag) => *flag,
                        _ => {
                            return Err("checker model returned a non-Boolean widening flag".into());
                        }
                    };
                let mut successors = Vec::new();
                for (edge, state) in edges {
                    let Ok(next) = u64::try_from(edge.slot) else {
                        report.diagnostics.push(CheckerDiagnostic {
                            pc,
                            detail: format!("invalid successor slot {}", edge.slot),
                        });
                        continue;
                    };
                    pending.push_back(Pending {
                        slot: next,
                        state: state.clone(),
                        ancestors: ancestors.clone(),
                        widened,
                    });
                    successors.push(edge);
                }
                transition.successors = successors;
            }
            1 => finished = true,
            2 => report.diagnostics.push(CheckerDiagnostic {
                pc,
                detail: "Sail checker transfer is outside the supported fragment".into(),
            }),
            0x10..=0x15 => {
                let reason = match status {
                    0x10 => "invalid register operand or write to frame pointer",
                    0x11 => "exit requires initialized scalar return register",
                    0x12 => "uninitialized register read",
                    0x13 => "packet access exceeds proven range",
                    0x14 => "stack access exceeds frame bounds",
                    _ => "load from uninitialized stack bytes",
                };
                let detail = if widened {
                    format!("{reason} on an abstract path with unresolved scalar feasibility")
                } else {
                    reason.into()
                };
                report.diagnostics.push(CheckerDiagnostic { pc, detail });
                if !widened {
                    report.transitions.push(transition);
                    return Ok(CheckerVerdict::Rejected);
                }
            }
            _ => return Err(format!("checker model returned unknown status {status}")),
        }
        report.transitions.push(transition);
    }
    Ok(if finished && report.diagnostics.is_empty() {
        CheckerVerdict::Accepted
    } else {
        CheckerVerdict::Undecided
    })
}

fn edge(
    shared: &SharedState<'_, B129>,
    result: &Value,
    slot: &str,
    range: &str,
) -> Result<CheckerEdge, String> {
    Ok(CheckerEdge {
        slot: integer(field(shared, result, slot)?)?,
        packet_range: integer(field(shared, result, range)?)?,
    })
}

fn field<'a>(
    shared: &SharedState<'_, B129>,
    value: &'a Value,
    field: &str,
) -> Result<&'a Value, String> {
    let Val::Struct(values) = value else {
        return Err("checker model did not return a struct".into());
    };
    values
        .get(&name(shared, field)?)
        .ok_or_else(|| format!("checker model omitted {field}"))
}

fn integer(value: &Value) -> Result<i128, String> {
    match value {
        Val::I64(n) => Ok(i128::from(*n)),
        Val::I128(n) => Ok(*n),
        _ => Err("checker model did not return a concrete integer".into()),
    }
}
