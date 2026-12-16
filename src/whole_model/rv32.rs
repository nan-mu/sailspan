//! Physical register bindings and native markers for the upstream RV32 Sail model.
use std::{collections::BTreeMap, sync::Arc};

use isla_lib::{
    bitvector::b129::B129,
    smt::{self, Checkpoint, Event, SmtResult, Solver, smtlib::Def},
    source_loc::SourceLoc,
};

use super::{Frame, NativeObservation, State, Value, as_u64, bv, image::Image, name, reg};
use crate::relation::Inputs;

pub(super) mod checkpoint;
pub(super) mod environment;
mod markers;
mod memory;
mod registers;
use super::inference::SailInterface;
pub(super) use markers::{Capture, index};
pub(super) mod runtime;
use memory::{Access, Object};

pub(super) static INTERFACE: SailInterface = SailInterface {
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
        "rv32_helper_result",
        "rv32_dirty_gprs",
        "rv32_dirty_stack_top",
        "rv32_frame_known",
        "rv32_frame_top",
        "rv32_frame_return",
        "rv32_zero_helper_enabled",
        "rv32_zero_helper_site",
        "rv32_zero_helper_upper",
        "rv32_zero_helper_prepared",
        "xdp_jit_frame",
        "xdp_redirected",
        "PC",
        "nextPC",
        "minstret",
        "pmpaddr_n",
        "pmpcfg_n",
    ],
};

pub(super) const IR: &str = include_str!("../../model/rv32-xdp.ir");

pub(super) struct Engine<'s, 'ir> {
    pub(super) shared: &'s State<'ir>,
    pub(super) image: &'s Image,

    pub(super) inputs: &'s Inputs,
    pub(super) access: &'s super::AccessTable,
}

fn field<'a>(shared: &State, frame: &'a Frame, id: &str) -> Result<&'a Value, String> {
    reg(frame, name(shared, id)?).ok_or_else(|| format!("missing RV32 register {id}"))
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
}

pub(super) fn specialize_fragments(
    defs: &mut [isla_lib::ir::Def<isla_lib::ir::Name, B129>],
    symbols: &isla_lib::ir::Symtab,
) -> Result<(), String> {
    use isla_lib::ir::{Def as Ir, Exp, Instr, Ty};
    let split = symbols.get("zsplit_access").ok_or("no Sail split_access")?;
    let power = symbols.get("zpow2").ok_or("no Sail pow2")?;
    for d in defs {
        let Ir::Fn(id, _, body) = d else { continue };
        if *id != split {
            continue;
        }
        if body
            .iter()
            .any(|i| matches!(i, Instr::Goto(..) | Instr::Jump(..)))
        {
            return Err("unexpected control flow in split_access".into());
        }
        for (at, i) in body.iter().enumerate() {
            if let Instr::Call(_, _, f, args, location) = i
                && *f == power
                && let [Exp::Id(exponent)] = args.as_slice()
            {
                body.insert(at, Instr::Monomorphize(*exponent, Ty::I128, *location));
                return Ok(());
            }
        }
    }
    Err("missing Sail fragment width computation".into())
}
