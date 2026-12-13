//! Per-history execution of the upstream RV32IMC Sail model.
//!
//! [local_graph] applies Sail's xdp_step to independent operands for
//! eligible instructions. [infer] instantiates these directions or runs
//! the live step when a machine precondition or observation requires it.
//! The host supplies the linked bytes at the current PC and retains the
//! resulting Isla frame and SMT checkpoint together across instructions.
use std::{collections::BTreeMap, sync::Arc};

use isla_lib::{
    bitvector::b129::B129,
    executor::TaskState,
    smt::{
        self, Checkpoint, Event, SmtResult, Solver,
        smtlib::{Def, Exp},
    },
    source_loc::SourceLoc,
};
use sha2::{Digest, Sha256};

pub use super::{Binding, Isa, Limits, MapBinding, MapContract, MapKind};
use super::{
    Frame, NativeObservation, State, Value, as_u64, bv, checked_image, image::Image, name,
    observation, reg, with_initial,
};
use crate::{
    model::{collect_model, panic_detail},
    relation::{Inputs, value_smt},
};

mod checkpoint;
mod forest;
mod graph;
pub use graph::{SourceGraph, local_graph, source_graph};
mod memory;
mod relations;
pub use forest::*;
pub use memory::{Access, Object};
pub use relations::LocalExit;

pub(super) const IR: &str = include_str!("../../model/rv32-xdp.ir");

#[derive(Debug)]
pub struct Instruction {
    pub file_offset: u64,
    pub width: u64,
    /// Little-endian instruction after applying any portable image fixups.
    pub word: u64,
    /// The original instruction constructor returned by upstream Sail.
    pub decoded: Value,
}

/// The terminal occurrence holds the action or fault fields at emission.
#[derive(Debug)]
pub enum Outcome {
    Return,
    Fault,
    Unresolved { pc: u64, reason: String },
}

struct Engine<'s, 'ir> {
    shared: &'s State<'ir>,
    image: &'s Image,
    limits: &'s Limits,
    inputs: &'s Inputs,
}

fn load(
    machine: &[u8],
    layout: Option<&str>,
    binding: &Binding,
    limits: &Limits,
) -> Result<Image, String> {
    if !matches!(binding.isa, Isa::Rv32) {
        return Err("RV32 execution requires an RV32 binding".into());
    }
    if limits.packet_capacity > super::MAX_PACKET_LENGTH {
        return Err("packet capacity exceeds the Sail model".into());
    }
    checked_image(machine, binding, limits, layout)
}

fn field<'a>(shared: &State, frame: &'a Frame, id: &str) -> Result<&'a Value, String> {
    reg(frame, name(shared, id)?).ok_or_else(|| format!("missing RV32 register {id}"))
}

pub(super) fn dirty_gprs(shared: &State, frame: &Frame) -> Result<u32, String> {
    as_u64(field(shared, frame, "rv32_dirty_gprs")?)
        .and_then(|mask| u32::try_from(mask).ok())
        .ok_or_else(|| "invalid RV32 caller-save mask".into())
}

impl<'ir> Engine<'_, 'ir> {
    fn prepare_site(&self, pc: u64, frame: &mut Frame<'ir>) -> Result<(), String> {
        let shared = self.shared;
        if !self.image.zero_helper_calls.is_empty() {
            for (id, at) in [
                ("rv32_zero_helper_site", pc),
                ("rv32_zero_helper_upper", pc + 4),
            ] {
                frame.regs_mut().assign(
                    name(shared, id)?,
                    Value::Bool(self.image.zero_helper_calls.contains(&at)),
                    shared,
                );
            }
        }
        Ok(())
    }

    fn fetch(&self, pc: u64) -> Result<&super::image::Instruction, &str> {
        let insn = self
            .image
            .instructions
            .get(&pc)
            .ok_or("PC outside executable code")?;
        match &insn.unresolved {
            Some(reason) => Err(reason),
            None => Ok(insn),
        }
    }

    /// Check the marker sequence against Sail's final disposition. No field
    /// or condition is copied back from retirement into an earlier marker.
    fn completed(
        &self,
        next: &Frame,
        solver: &mut Solver<B129>,
        pc: u64,
        events: &[ObservationRef],
        occurrences: &[Occurrence],
    ) -> Result<(Transition, Option<Outcome>), String> {
        let shared = self.shared;
        let get = |id: &str| field(shared, next, id);
        let mut expected = Vec::new();
        let mut outcome = None;
        for id in ["xdp_event", "xdp_event2"] {
            let value = get(id)?;
            if event_code(shared, value)? == 5 {
                return Err("unsupported Sail operation".into());
            }
            if let Some((event, terminal)) = observation(shared, Some(value), pc)? {
                expected.push(event.kind);
                if terminal {
                    outcome = Some(if event.kind == "finish" {
                        Outcome::Return
                    } else {
                        Outcome::Fault
                    });
                }
            }
        }
        let request = memory::request(shared, next, solver, get, expected.first().copied())?;
        if let Some(kind) = request.as_ref().and_then(Access::read_kind) {
            expected.insert(0, kind);
        }
        if expected == ["helper_call", "map_lookup"] {
            // The source map pointer has already been replaced by this
            // lookup's result. Use the earlier, keyed access in the trace.
            let map_read = events
                .get(1)
                .is_some_and(|id| occurrences[id.index].event.kind == "map_read");
            let read = memory::lookup_key(shared, next, solver, get("xdp_helper_site")?, map_read)?;
            if map_read {
                if occurrences[events[1].index].access.as_deref() != Some(&read) {
                    return Err("key source disagrees with current lookup".into());
                }
                expected.insert(1, "map_read");
            } else if let Some(kind) = read.read_kind() {
                expected.insert(1, kind);
            }
        }
        if events
            .iter()
            .map(|&id| occurrences[id.index].event.kind)
            .ne(expected)
        {
            return Err("RV32 observation markers disagree with completed step".into());
        }
        let access = match request {
            None => None,
            Some(access) if access.object == Object::Stack && access.completed => {
                Some(Arc::new(access))
            }
            Some(_) => Some(
                events
                    .iter()
                    .find_map(|&id| occurrences[id.index].access.clone())
                    .ok_or("missing RV32 request marker")?,
            ),
        };
        let Value::Bool(redirected) = *get("rv32_redirected")? else {
            return Err("symbolic RV32 redirect".into());
        };
        let step = Transition {
            local_exit: None,
            redirected,
            access,
            dirty_gprs: dirty_gprs(shared, next)?,
        };
        Ok((step, outcome))
    }
}

fn event_code(shared: &State, value: &Value) -> Result<u64, String> {
    let Value::Struct(fields) = value else {
        return Err("invalid Sail observation".into());
    };
    fields
        .get(&name(shared, "kind")?)
        .and_then(as_u64)
        .ok_or_else(|| "symbolic Sail observation kind".into())
}
