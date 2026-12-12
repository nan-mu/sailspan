//! A structural lockstep lemma for two mapless loaded eBPF programs.
use serde::Serialize;

use super::{Binding, Isa, Limits, checked_image};

/// A match of the transition inputs. Termination and model support are
/// separate obligations for any full-domain verdict.
#[derive(Debug, Serialize)]
pub struct EqualStep {
    pub entry_pc: u64,
    pub instructions: usize,
}

/// Check exact equality of the transition inputs to the shared Sail model.
///
/// On equal initial state, each fetch supplies the same model, PC and operands.
/// Induction therefore couples every step and its ordered observations,
/// including termination if it occurs. Source file offsets and analysis region
/// boundaries are provenance and execution strategy, respectively. This lemma
/// does not establish that the explorer can follow every successor or that every
/// execution terminates.
pub fn equal_ebpf_steps(
    left: (&str, &[u8], &Binding, Option<&str>),
    right: (&str, &[u8], &Binding, Option<&str>),
    limits: &Limits,
) -> Result<EqualStep, String> {
    let (left_ir, left_bytes, left, left_layout) = left;
    let (right_ir, right_bytes, right, right_layout) = right;
    if left_ir != right_ir
        || !matches!((left.isa, right.isa), (Isa::Ebpf, Isa::Ebpf))
        || limits.map.is_some()
        || left.packet_base != right.packet_base
        || left.ctx_base != right.ctx_base
        || left.stack_top != right.stack_top
        || left.parameter_registers != right.parameter_registers
    {
        return Err("shared mapless eBPF transition inputs required".into());
    }
    let left = checked_image(left_bytes, left, limits, left_layout)?;
    let right = checked_image(right_bytes, right, limits, right_layout)?;
    if left.entry != right.entry || left.rodata != right.rodata {
        return Err("entry PC or read-only data differs".into());
    }
    if left.instructions.len() != right.instructions.len() {
        return Err("instruction counts differ".into());
    }
    for ((left_pc, left), (right_pc, right)) in left.instructions.iter().zip(&right.instructions) {
        if left_pc != right_pc
            || left.word != right.word
            || left.extra != right.extra
            || left.unresolved.is_some()
            || right.unresolved.is_some()
        {
            return Err(format!(
                "transition operands differ or are unresolved at {left_pc:#x}/{right_pc:#x}"
            ));
        }
    }
    Ok(EqualStep {
        entry_pc: left.entry,
        instructions: left.instructions.len(),
    })
}
