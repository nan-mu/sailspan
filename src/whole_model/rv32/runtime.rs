//! Translate native Isla requests and the RV32 calling convention at arrival.
use super::*;
use crate::whole_model::{
    inference::Entities,
    local::MachineState,
    xdp::{self, Branches, Call, Capture, Request, Site},
};
#[allow(clippy::too_many_arguments)]
pub(in crate::whole_model) fn resolve<'ir>(
    engine: &Engine<'_, 'ir>,
    pc: u64,
    input: &MachineState<'ir>,
    frame: &mut Frame<'ir>,
    solver: &mut Solver<B129>,
    entities: &Entities,
    capture: &mut Capture,
    pending: &mut Branches,
    events: &[&Event<B129>],
) -> Result<(), String> {
    let shared = engine.shared;
    let call = name(shared, "rv32_call_boundary")?;
    let mut request = None;
    for event in events.iter().rev() {
        request = Some(match event {
            Event::ReadMem {
                address,
                bytes,
                value,
                ..
            } => Request::Read {
                address: address.clone(),
                bytes: *bytes,
                value: value.clone(),
            },
            Event::WriteMem {
                address,
                bytes,
                value,
                data,
                ..
            } => Request::Write {
                address: address.clone(),
                bytes: *bytes,
                data: data.clone(),
                commit: *value,
            },
            Event::WriteReg(id, _, site) if *id == call => {
                let Value::Struct(fields) = site else {
                    return Err("invalid helper boundary".into());
                };
                let get = |k| {
                    fields
                        .get(&name(shared, k)?)
                        .cloned()
                        .ok_or_else(|| format!("missing helper field {k}"))
                };
                let id = get("id")?;
                let handle = get("handle")?;
                let addr = get("key_addr")?;

                let a0 = engine
                    .access
                    .gpr(10)
                    .and_then(|g| g.root)
                    .ok_or("missing RV32 a0")?;
                Request::Lookup(Call {
                    id,
                    handle,
                    address: addr,
                    base: get("frame_base")?,
                    top: get("frame_top")?,
                    result: reg(frame, a0).ok_or("missing helper result")?.clone(),
                    result_bits: 32,
                })
            }
            _ => continue,
        });
        break;
    }
    let site = Site {
        shared,
        file_offset: engine.image.instructions[&pc].file_offset,
        stack_pointer: engine
            .access
            .gpr(2)
            .and_then(|g| g.root)
            .and_then(|id| reg(&input.frame, id))
            .cloned(),
        dirty_top: field(shared, &input.frame, "rv32_dirty_stack_top")?.clone(),
    };
    xdp::resolve(
        site, pc, input, frame, solver, entities, capture, pending, request,
    )
}
