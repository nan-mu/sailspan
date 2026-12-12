//! Project only completed native requests from the RV32 Sail trace.
//! The adapter never computes instruction results or reads memory itself.
use super::{BTreeMap, Limits, Loaded};
use crate::{
    equivalence::{CapturedExecution, CompletedPath, Obligation, Observation, Path},
    rv32::{self, Access, Object, Outcome},
};

/// RV32 requests and Sail event slots carry zero-extended 64-bit data.
/// A native eBPF memory event instead has exactly the requested byte width.
/// Only data fields are narrowed. The key, offset, action and logical helper
/// arguments retain their own sorts.
fn normalize(event: &mut Observation) -> Result<(), String> {
    if !matches!(
        event.kind.as_str(),
        "context_read"
            | "context_write"
            | "packet_read"
            | "packet_write"
            | "rodata_read"
            | "map_read"
            | "map_write"
    ) {
        return Ok(());
    }
    let bytes = event
        .fields
        .get("width")
        .and_then(|v| v.strip_prefix("#x"))
        .and_then(|v| u8::from_str_radix(v, 16).ok())
        .filter(|n| matches!(n, 1 | 2 | 4 | 8))
        .ok_or("unresolved RV32 memory event width")?;
    let value = event
        .fields
        .get_mut("value")
        .ok_or("missing RV32 memory value")?;
    if bytes < 8 {
        *value = format!("((_ extract {} 0) {value})", bytes * 8 - 1);
    }
    Ok(())
}

fn expected(access: &Access) -> Result<Option<&'static str>, String> {
    use Object::*;
    if !access.completed {
        return match access.object {
            Packet => Ok(Some("runtime_packet_bounds")),
            Stack => Ok(Some("runtime_uninitialized_stack")),
            _ => Err("unclassified RV32 memory fault".into()),
        };
    }
    Ok(match (access.object, access.write) {
        (Packet, false) => Some("packet_read"),
        (Packet, true) => Some("packet_write"),
        (Context, false) => Some("context_read"),
        (Context, true) => Some("context_write"),
        (ReadOnly, false) => Some("rodata_read"),
        (ReadOnly, true) => return Err("completed RV32 write to read-only data".into()),
        (MapValue, false) => Some("map_read"),
        (MapValue, true) => Some("map_write"),
        (Stack, _) => None,
    })
}

fn check_step(step: &rv32::Step) -> Result<(), String> {
    let mut requests = Vec::new();
    if let Some(access) = &step.access
        && let Some(kind) = expected(access)?
    {
        requests.push(kind);
    }
    if let Some(call) = &step.helper {
        if call.id != 1 {
            return Err("unsupported RV32 helper contract".into());
        }
        requests.push("helper_call");
        let read = step
            .helper_read
            .as_ref()
            .ok_or("missing helper key projection")?;
        if read.write || read.bytes != 4 || !read.completed {
            return Err("incomplete helper key projection".into());
        }
        if let Some(kind) = expected(read)? {
            requests.push(kind);
        }
        requests.push("map_lookup");
    } else if step.helper_read.is_some() {
        return Err("helper dereference without call".into());
    }
    if step
        .observations
        .iter()
        .filter(|event| event.kind != "finish")
        .map(|event| event.kind.as_str())
        .ne(requests)
    {
        return Err(format!(
            "RV32 requests and projected effects disagree at {:#x}",
            step.pc
        ));
    }
    Ok(())
}

pub(super) fn capture(
    side: &Loaded<'_>,
    limits: &Limits,
    pins: &BTreeMap<String, u64>,
) -> Result<CapturedExecution, String> {
    if side.model != include_str!("../../../../model/rv32-xdp.ir") {
        return Err("comparison requires the pinned RV32 XDP model".into());
    }
    let trace = rv32::run(
        &side.code,
        side.layout.as_deref(),
        &side.side.binding,
        limits,
        pins,
    )?;
    let mut result = CapturedExecution::default();
    for path in trace.paths {
        let execution = &mut result.execution;
        execution.composition.machine_steps += path.steps.len();
        if let Outcome::Unresolved { pc, reason } = path.outcome {
            execution.obligations.push(Obligation {
                pc: Some(pc),
                detail: reason,
                relation: Some(path.relation),
            });
            continue;
        }
        let mut observations = Vec::new();
        let mut helper_calls = Vec::new();
        let mut regions = Vec::new();
        for step in path.steps {
            check_step(&step)?;
            regions.push(step.pc);
            for mut event in step.observations {
                normalize(&mut event)?;
                observations.push(event);
            }
            helper_calls.extend(step.helper);
        }
        let last = observations.last().ok_or("missing RV32 outcome")?;
        match path.outcome {
            Outcome::Return { action }
                if last.kind == "finish" && last.fields.get("action") == Some(&action) =>
            {
                ()
            }
            Outcome::Fault { reason } if last.kind == reason => (),
            _ => return Err("RV32 outcome and terminal projection disagree".into()),
        }
        execution.paths.push(Path {
            relation: path.relation,
            observations,
            helper_calls,
        });
        result.completed.push(CompletedPath {
            regions,
            packet_exit: Some(path.state),
        });
    }
    Ok(result)
}
