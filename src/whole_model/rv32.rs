//! Physical register bindings and native markers for the upstream RV32 Sail model.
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

use super::{
    Frame, NativeObservation, State, Value, as_u64, bv, image::Image, name, observation, reg,
};
use crate::{model::collect_model, relation::Inputs};

pub(super) mod checkpoint;
mod graph;
pub(super) use graph::decode;
mod memory;
mod relations;
pub(super) use relations::Formals;
mod markers;
use super::inference::SailInterface;
pub(super) use markers::{Capture, Cut, Markers};
use memory::{Access, Object};

pub(super) static INTERFACE: SailInterface = SailInterface {
    step: "xdp_step",
    redirect: Some("rv32_redirected"),
    alignment: 2,
    architectural_pc: Some(("PC", 32)),
    entities: &[
        "xdp_pc",
        "xdp_regs",
        "xdp_len",
        "xdp_packet",
        "xdp_ctx_extra",
        "xdp_stack",
        "xdp_stack_initialized",
        "xdp_packet_base",
        "xdp_packet_extent",
        "xdp_ctx_base",
        "xdp_stack_top",
        "xdp_map_keys",
        "xdp_map_values",
        "xdp_map_present",
        "xdp_map_base",
        "xdp_map_values_base",
        "xdp_map_entries",
        "xdp_map_id",
        "xdp_map_is_array",
        "xdp_map_value_width",
        "xdp_last_map_ptr",
        "xdp_last_map_key",
        "xdp_check_stack_initialization",
        "xdp_lookup_target",
        "xdp_rodata_base",
        "xdp_rodata_len",
        "xdp_rodata",
        "rv32_dirty_gprs",
        "rv32_frame_known",
        "rv32_frame_top",
        "rv32_frame_return",
        "rv32_zero_helper_enabled",
        "rv32_zero_helper_site",
        "rv32_zero_helper_upper",
        "rv32_zero_helper_prepared",
        "xdp_jit_frame",
        "rv32_redirected",
        "PC",
        "nextPC",
        "minstret",
        "pmpaddr_n",
        "pmpcfg_n",
        "x1",
        "x2",
        "x3",
        "x4",
        "x5",
        "x6",
        "x7",
        "x8",
        "x9",
        "x10",
        "x11",
        "x12",
        "x13",
        "x14",
        "x15",
        "x16",
        "x17",
        "x18",
        "x19",
        "x20",
        "x21",
        "x22",
        "x23",
        "x24",
        "x25",
        "x26",
        "x27",
        "x28",
        "x29",
        "x30",
        "x31",
    ],
};

pub(super) const IR: &str = include_str!("../../model/rv32-xdp.ir");

/// Native disposition fields, before the common transfer is chosen.
pub(super) struct Retirement {
    pub(super) redirected: bool,
    pub(super) terminal: bool,
    pub(super) fault: Option<NativeObservation>,
    request: Option<Access>,
}

pub(super) struct Engine<'s, 'ir> {
    pub(super) shared: &'s State<'ir>,
    pub(super) image: &'s Image,

    pub(super) inputs: &'s Inputs,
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
    pub(super) fn prepare_site(&self, pc: u64, frame: &mut Frame<'ir>) -> Result<(), String> {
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

    /// Check the marker sequence against Sail's final disposition. No field
    /// or condition is copied back from retirement into an earlier marker.
    pub(super) fn completed(
        &self,
        next: &Frame,
        pc: u64,
        events: &[&'static str],
        key_source: Option<&Access>,
    ) -> Result<Retirement, String> {
        let shared = self.shared;
        let get = |id: &str| field(shared, next, id);
        let mut expected = Vec::new();
        let mut fault = None;
        let mut terminal = false;
        for id in ["xdp_event", "xdp_event2"] {
            let value = get(id)?;
            if event_code(shared, value)? == 5 {
                return Err("unsupported Sail operation".into());
            }
            if let Some((event, stop)) = observation(shared, Some(value), pc)? {
                expected.push(event.kind);
                terminal |= stop;
                if stop && event.kind != "finish" {
                    fault = Some(event);
                }
            }
        }
        let request = memory::request(shared, get, expected.first().copied())?;
        if let Some(kind) = request.as_ref().and_then(Access::read_kind) {
            expected.insert(0, kind);
        }
        if expected == ["helper_call", "map_lookup"] {
            // The source map pointer has already been replaced by this
            // lookup's result. Use the earlier, keyed access in the trace.
            let map_read = events.get(1) == Some(&"map_read");
            let read = memory::lookup_key(shared, get, map_read)?;
            if key_source != Some(&read) {
                return Err("key source disagrees with current lookup".into());
            }
            if map_read {
                expected.insert(1, "map_read");
            } else if let Some(kind) = read.read_kind() {
                expected.insert(1, kind);
            }
        }
        if events != expected {
            return Err("RV32 observation markers disagree with completed step".into());
        }
        let Value::Bool(redirected) = *get("rv32_redirected")? else {
            return Err("symbolic RV32 redirect".into());
        };
        dirty_gprs(shared, next)?;
        Ok(Retirement {
            redirected,
            terminal,
            fault,
            request,
        })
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
