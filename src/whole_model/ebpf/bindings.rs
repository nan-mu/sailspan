//! Split a retired native instruction by the provenance of its result.
//! Every case shares the actual register value produced by Sail.
use std::cell::OnceCell;

use isla_lib::{
    bitvector::b129::B129,
    smt::{
        self, Checkpoint, SmtResult, Solver, Sym,
        smtlib::{Exp, bits64},
    },
    source_loc::SourceLoc,
};

use super::{
    Advance, BoundAccess, ObjectId, Pointer, PointerOrigin, Register, Registers, StackWrite, Value,
    as_u64,
};
use crate::relation::value_smt;

type Guard = Exp<Sym>;

pub(super) enum Source<'a> {
    Load(&'a BoundAccess),
    Arithmetic {
        pointer: Pointer,
        base: &'a Value,
        displacement: Value,
        subtract: bool,
    },
}

/// An unsigned address moves down for ADD of a negative displacement or
/// SUB of a positive one. Reversing the comparison for SUB also covers
/// i64::MIN without negating it or recomputing the result.
fn no_wrap(
    base: &Value,
    displacement: &Value,
    subtract: bool,
    post: &Value,
) -> Result<Guard, String> {
    let (left, right) = if subtract { (post, base) } else { (base, post) };
    let negative = as_u64(displacement).map(|bits| (bits as i64) < 0);
    if let (Some(a), Some(b), Some(negative)) = (as_u64(left), as_u64(right), negative) {
        return Ok(Exp::Bool(if negative { b <= a } else { a <= b }));
    }
    let le = |a, b| -> Result<Guard, String> {
        Ok(Exp::Bvule(Box::new(value_smt(a)?), Box::new(value_smt(b)?)))
    };
    match negative {
        Some(true) => le(right, left),
        Some(false) => le(left, right),
        None => Ok(Exp::Ite(
            Box::new(Exp::Bvslt(
                Box::new(value_smt(displacement)?),
                Box::new(bits64(0, 64)),
            )),
            Box::new(le(right, left)?),
            Box::new(le(left, right)?),
        )),
    }
}

fn load(
    registers: &Registers,
    access: &BoundAccess,
    mut share: impl FnMut(Guard) -> Guard,
) -> Result<Vec<(Guard, Register)>, String> {
    let mut choices = Vec::new();
    match (access.object, access.rule.width) {
        (ObjectId::Context, 4) => {
            for offset in [0, 4] {
                let guard = match as_u64(&access.offset) {
                    Some(value) => Exp::Bool(value == offset),
                    None => Exp::Eq(
                        Box::new(value_smt(&access.offset)?),
                        Box::new(bits64(offset, 64)),
                    ),
                };
                let mut pointer = Pointer::new(
                    ObjectId::Packet,
                    PointerOrigin::ContextField {
                        instruction: access.instruction,
                        offset: offset as i64,
                    },
                );
                pointer.packet_end = offset == 4;
                choices.push((share(guard), Register::Pointer(pointer)));
            }
        }
        (ObjectId::Stack, 8)
            if registers
                .stack_writes()
                .any(|write| write.spill().is_some()) =>
        {
            // A spill reaches this load iff its start matches and *all* newer
            // writes are disjoint. Even a one-byte overwrite blocks recovery.
            let mut intact = Exp::Bool(true);
            for write in registers.stack_writes() {
                let (same, disjoint) = overlap(&access.offset, write)?;
                if let Some(binding) = write.spill() {
                    let guard = share(Exp::And(Box::new(intact.clone()), Box::new(same)));
                    choices.push((guard, binding.clone()));
                }
                intact = share(Exp::And(Box::new(intact), Box::new(disjoint)));
                if intact == Exp::Bool(false) {
                    break;
                }
            }
        }
        _ => {}
    }
    Ok(choices)
}

pub(super) fn bind(
    mut registers: Registers,
    dst: usize,
    instruction: u64,
    post: &Value,
    source: Source<'_>,
    checkpoint: &Checkpoint<B129>,
) -> Result<Vec<Advance>, String> {
    let loc = SourceLoc::unknown();
    let ctx = OnceCell::new();
    let mut solver = None;
    // Name shared symbolic prefixes once. Concrete fields, direct spills and
    // ordinary scalar loads require no solver replay or additional definitions.
    let mut share = |guard: Guard| match guard.eval() {
        simple @ (Exp::Bool(_) | Exp::Var(_)) => simple,
        guard => {
            let solver = solver.get_or_insert_with(|| {
                let ctx = ctx.get_or_init(|| smt::Context::new(smt::Config::new()));
                Solver::from_checkpoint(ctx, checkpoint.clone())
            });
            Exp::Var(solver.define_const(guard, loc))
        }
    };
    let mut choices = match source {
        Source::Load(access) => load(&registers, access, &mut share)?,
        Source::Arithmetic {
            pointer,
            base,
            displacement,
            subtract,
        } => {
            let guard = no_wrap(base, &displacement, subtract, post)?;
            vec![(share(guard), Register::Pointer(pointer))]
        }
    };
    // The complement includes scalar fields, partial overwrites and wrapped
    // addresses. Preserve the native result for subsequent scalar operations.
    let mut other = Exp::Bool(true);
    for (guard, _) in &choices {
        other = share(Exp::And(
            Box::new(other),
            Box::new(Exp::Not(Box::new(guard.clone()))),
        ));
    }
    choices.push((other, Register::Scalar(as_u64(post).map(|v| v as i64))));
    let mut possible = Vec::new();
    for (guard, binding) in choices {
        let status = match guard {
            Exp::Bool(false) => continue,
            Exp::Bool(true) => SmtResult::Sat,
            _ => solver
                .as_mut()
                .ok_or("symbolic register binding lacks a solver")?
                .check_sat_with(&guard, loc),
        };
        if status != SmtResult::Unsat {
            possible.push((guard, binding, status));
        }
    }
    // If every alternative was excluded, the original checkpoint already
    // implies this binding. Do not introduce the temporary guard definitions.
    if let [(_, binding, SmtResult::Sat)] = possible.as_slice() {
        registers.gpr[dst] = binding.clone();
        return Ok(vec![Advance::resolved(registers, checkpoint)]);
    }
    if possible.is_empty() {
        return Err("no binding covers a reachable native result".into());
    }
    let solver = solver.as_mut().ok_or("missing feasible register binding")?;
    let common = smt::checkpoint(solver);
    let mut branches = Vec::new();
    for (guard, binding, status) in possible {
        let ctx = smt::Context::new(smt::Config::new());
        let mut branch = Solver::from_checkpoint(&ctx, common.clone());
        branch.assert(guard);
        let mut next = registers.clone();
        next.gpr[dst] = binding;
        let unresolved = (status == SmtResult::Unknown).then(|| {
            format!("Isla solver returned unknown for r{dst} binding at {instruction:#x}")
        });
        branches.push(Advance {
            checkpoint: smt::checkpoint(&mut branch),
            registers: next,
            unresolved,
        });
    }
    Ok(branches)
}

impl StackWrite {
    fn spill(&self) -> Option<&Register> {
        self.binding
            .as_ref()
            .filter(|binding| matches!(binding, Register::Pointer(_) | Register::Map(_)))
    }
}

/// Both successful intervals lie in [-512, 0), so signed 64-bit endpoint
/// comparisons are exact, including an end at the frame top.
fn overlap(offset: &Value, write: &StackWrite) -> Result<(Guard, Guard), String> {
    if offset == &write.offset {
        return Ok((Exp::Bool(true), Exp::Bool(false)));
    }
    if let (Some(start), Some(other)) = (as_u64(offset), as_u64(&write.offset)) {
        let start = start as i64;
        let other = other as i64;
        return Ok((
            Exp::Bool(start == other),
            Exp::Bool(start + 8 <= other || other + i64::from(write.width) <= start),
        ));
    }
    let start = value_smt(offset)?;
    let other = value_smt(&write.offset)?;
    let end = Exp::Bvadd(Box::new(start.clone()), Box::new(bits64(8, 64)));
    let other_end = Exp::Bvadd(
        Box::new(other.clone()),
        Box::new(bits64(write.width.into(), 64)),
    );
    Ok((
        Exp::Eq(Box::new(start.clone()), Box::new(other.clone())),
        Exp::Or(
            Box::new(Exp::Bvsle(Box::new(end), Box::new(other))),
            Box::new(Exp::Bvsle(Box::new(other_end), Box::new(start))),
        ),
    ))
}
