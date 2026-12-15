//! Locate a register in the current Sail vector using the instruction's solver.
//! The Jib call supplies the actual vector after the model's access checks.
use isla_lib::{
    bitvector::{BV, b129::B129},
    error::ExecError,
    executor::LocalFrame,
    ir::{Name, Symtab, Val},
    primop::vector_update,
    smt::{
        Model, ModelVal, SmtResult, Solver,
        smtlib::{Exp, bits64},
    },
    source_loc::SourceLoc,
};

use super::{Value, vector};

pub(super) fn consumers(symbols: &Symtab<'_>) -> Vec<Name> {
    [
        "zxdp_access",
        "zxdp_lookup",
        "zxdp_lookup_hash",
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
    // Jib uses a full 128-bit vector index. Check the
    // original expression against a second model before choosing a register.
    let index = match *index {
        Val::I128(index) => usize::try_from(index).ok()?,
        Val::Symbolic(index) if solver.length(index) == Some(128) => {
            let loc = SourceLoc::unknown();
            if solver.check_sat(loc) != SmtResult::Sat {
                return None;
            }
            let exp = Exp::Var(index);
            let candidate = {
                let mut model = Model::new(solver);
                model.set_complete_model(true);
                let ModelVal::Exp(value) = model.get_exp(&exp).ok()? else {
                    return None;
                };
                value
            };
            let offset = match &candidate {
                Exp::Bits64(bits) => usize::try_from(bits.lower_u64()).ok()?,
                Exp::Bits(bits) if !bits.iter().skip(usize::BITS as usize).any(|&b| b) => bits
                    .iter()
                    .take(usize::BITS as usize)
                    .enumerate()
                    .fold(0, |n, (i, b)| n | (usize::from(*b) << i)),
                _ => return None,
            };
            let differs = Exp::Not(Box::new(Exp::Eq(Box::new(exp), Box::new(candidate))));
            if solver.check_sat_with(&differs, loc) != SmtResult::Unsat {
                return None;
            }
            offset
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
