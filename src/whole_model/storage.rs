//! Locate a register in the current Sail vector using the instruction's solver.
//! The Jib call supplies the actual vector after the model's access checks.
use isla_lib::{
    bitvector::b129::B129,
    error::ExecError,
    executor::LocalFrame,
    ir::{Name, Symtab, Val},
    primop::vector_update,
    smt::{
        SmtResult, Solver,
        smtlib::{Exp, bits64},
    },
    source_loc::SourceLoc,
};

use super::{Value, vector};
use crate::virtual_memory::{Location, locate};

pub(super) fn consumers(symbols: &Symtab<'_>) -> Vec<Name> {
    [
        "zxdp_access",
        "zxdp_access_object",
        "zxdp_lookup",
        "zxdp_live_map_key",
        "zxdp_stack_can_read",
        "zxdp_commit_stack",
        "zaccess",
        "zlookup",
    ]
    .into_iter()
    .filter_map(|name| symbols.get(name))
    .collect()
}

pub(super) fn register(solver: &mut Solver<B129>, index: &Value, len: usize) -> Option<usize> {
    // Jib uses a full 128-bit vector index. The shared locator checks the
    // original expression against a second model before choosing a register.
    let index = match *index {
        Val::I128(index) => usize::try_from(index).ok()?,
        Val::Symbolic(index) if solver.length(index) == Some(128) => {
            let Location::Fixed(index) = locate(solver, &Exp::Var(index), &Exp::Bool(true)) else {
                return None;
            };
            usize::try_from(index).ok()?
        }
        _ => return None,
    };
    (index < len).then_some(index)
}

/// Avoid expanding every slot of a large vector for a symbolic access whose
/// local path already restricts it to the first few slots.
fn active_prefix(solver: &mut Solver<B129>, index: &Value, len: usize, loc: SourceLoc) -> usize {
    const SMALL_PREFIX: usize = 16;
    if len > SMALL_PREFIX
        && let Val::Symbolic(index) = *index
        && solver.length(index) == Some(128)
        && solver.check_sat_with(
            &Exp::Bvuge(
                Box::new(Exp::Var(index)),
                Box::new(bits64(SMALL_PREFIX as u64, 128)),
            ),
            loc,
        ) == SmtResult::Unsat
    {
        return SMALL_PREFIX;
    }
    len
}

pub(super) fn read(
    mut vec: Value,
    index: Value,
    solver: &mut Solver<B129>,
    loc: SourceLoc,
) -> Result<Value, ExecError> {
    if let Val::Vector(values) = &mut vec {
        if let Some(index) = register(solver, &index, values.len()) {
            return Ok(values[index].clone());
        }
        values.truncate(active_prefix(solver, &index, values.len(), loc));
    }
    vector::lookup(vec, index, solver, loc)
}

pub(super) fn write(
    args: Vec<Value>,
    solver: &mut Solver<B129>,
    frame: &mut LocalFrame<B129>,
    loc: SourceLoc,
) -> Result<Value, ExecError> {
    let Ok([mut state, index, value]) = <[Value; 3]>::try_from(args) else {
        return Err(ExecError::Type(
            "expected three vector_update operands".into(),
            loc,
        ));
    };
    if let Val::Vector(values) = &mut state {
        if let Some(index) = register(solver, &index, values.len()) {
            values[index] = value;
            return Ok(state);
        }
        let prefix = active_prefix(solver, &index, values.len(), loc);
        if prefix < values.len() {
            let tail = values.split_off(prefix);
            let Val::Vector(mut updated) =
                vector_update(vec![state, index, value], solver, frame, loc)?
            else {
                unreachable!("vector_update preserves the vector")
            };
            updated.extend(tail);
            return Ok(Val::Vector(updated));
        }
    }
    // This updates each possibly aliased register under index equality.
    // The resulting vector is the source for both subsequent load routes.
    vector_update(vec![state, index, value], solver, frame, loc)
}
