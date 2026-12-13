//! The Sail call and the rules for committing its result. Both formal
//! application and live execution use the disposition at the completed step.
use super::*;
use inference::SailInstruction;
use std::ops::ControlFlow::{self, Break, Continue};

pub(in crate::whole_model) fn invoke<'ir, T>(
    shared: &State<'ir>,
    frame: &Frame<'ir>,
    task: &TaskState<B129>,
    start: Checkpoint<B129>,
    instruction: SailInstruction,
    isa: u64,
    mut consume: impl FnMut(Result<Frame<'ir>, String>, &mut Solver<B129>) -> T,
) -> Result<Vec<T>, String> {
    collect_model(
        shared,
        frame,
        task,
        start,
        "xdp_step",
        &[
            bv(isa, 8),
            bv(instruction.word, 64),
            bv(instruction.extra, 64),
        ],
        |result, solver| {
            consume(
                result.and_then(|(value, frame)| match value {
                    Value::Unit => Ok(frame),
                    _ => Err("xdp_step did not return unit".into()),
                }),
                solver,
            )
        },
    )
}

fn field<'a>(shared: &State, frame: &'a Frame, id: &str) -> Result<&'a Value, String> {
    reg(frame, name(shared, id)?).ok_or_else(|| format!("missing XDP step field {id}"))
}

pub(in crate::whole_model) fn direction(shared: &State, frame: &Frame) -> Result<bool, String> {
    match field(shared, frame, "xdp_redirected")? {
        Value::Bool(flag) => Ok(*flag),
        _ => Err("symbolic XDP transfer direction".into()),
    }
}

pub(in crate::whole_model) fn status(shared: &State, frame: &Frame) -> Result<u8, String> {
    as_u64(field(shared, frame, "xdp_status")?)
        .and_then(|n| u8::try_from(n).ok())
        .ok_or_else(|| "invalid XDP disposition".into())
}

/// A Sail fault is a terminal outcome. A refusal or an unhandled exception
/// leaves an open prefix. A failed validation may never retire an operation.
pub(super) fn disposition(
    shared: &State,
    frame: &Frame,
    instruction: SailInstruction,
) -> Result<ControlFlow<Option<NativeObservation>>, String> {
    if let Some((value, loc)) = frame.get_exception() {
        return Err(format!(
            "model exception at {loc}: {}",
            value.to_string(shared)
        ));
    }
    match status(shared, frame)? {
        0 => Ok(Continue(())),
        1 => Ok(Break(None)),
        code @ (4 | 10) => Ok(Break(Some(NativeObservation {
            kind: if code == 4 {
                "runtime_packet_bounds"
            } else {
                "runtime_uninitialized_stack"
            },
            file_offset: instruction.file_offset,
            fields: BTreeMap::from([
                (
                    "offset".into(),
                    field(shared, frame, "xdp_object_offset")?.clone(),
                ),
                (
                    "width".into(),
                    field(shared, frame, "xdp_fault_width")?.clone(),
                ),
            ]),
        }))),
        code => {
            let reason = native::refusal_reason(code.into()).unwrap_or("unknown model disposition");
            Err(format!(
                "{reason} for instruction {:#018x} at {:#x}",
                instruction.word, instruction.pc
            ))
        }
    }
}

impl<'ir> Evaluator<'ir, '_> {
    pub(super) fn retire(
        &self,
        disposition: ControlFlow<Option<NativeObservation>>,
        frame: Frame<'ir>,
        checkpoint: Checkpoint<B129>,
        provenance: Option<Registers>,
        unresolved: Option<String>,
    ) -> Transfer<'ir> {
        if let Some(detail) = unresolved {
            return Transfer::Unresolved {
                detail,
                checkpoint,
                prefix: Some(Box::new(RelationState {
                    entities: self.inference_interface.snapshot(&frame),
                    provenance,
                })),
            };
        }
        if let Break(fault) = disposition {
            Transfer::Terminate {
                checkpoint,
                frame: Box::new(frame),
                provenance: provenance.map(Box::new),
                fault,
            }
        } else {
            let target = reg(&frame, self.pc).and_then(as_u64);
            let mut state = MachineState::reachable(frame, checkpoint);
            state.provenance = provenance;
            Transfer::Continue {
                state: Box::new(state),
                target,
            }
        }
    }
}
