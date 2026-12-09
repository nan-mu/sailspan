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
    ["zxdp_access", "zxdp_lookup"]
        .into_iter()
        .filter_map(|name| symbols.get(name))
        .collect()
}

fn register(solver: &mut Solver<B129>, index: &Value, len: usize) -> Option<usize> {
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

#[cfg(test)]
mod tests {
    use super::*;
    use isla_lib::smt::{self, smtlib::Ty};

    #[test]
    fn register_locations_use_only_the_current_full_width_path() {
        let context = smt::Context::new(smt::Config::new());
        let mut entry = Solver::new(&context);
        let loc = SourceLoc::unknown();
        let index = entry.declare_const(Ty::BitVec(128), loc);
        let checkpoint = smt::checkpoint(&mut entry);
        let offset = Val::Symbolic(index);

        let mut small = Solver::from_checkpoint(&context, checkpoint.clone());
        small.assert(Exp::Bvult(
            Box::new(Exp::Var(index)),
            Box::new(bits64(2, 128)),
        ));
        assert_eq!(active_prefix(&mut small, &offset, 64, loc), 16);
        assert_eq!(register(&mut small, &offset, 64), None);
        assert_eq!(
            small.check_sat_with(
                &Exp::Eq(Box::new(Exp::Var(index)), Box::new(bits64(1, 128))),
                loc,
            ),
            SmtResult::Sat
        );

        let mut sibling = Solver::from_checkpoint(&context, checkpoint);
        sibling.assert_eq(Exp::Var(index), bits64(35, 128));
        assert_eq!(active_prefix(&mut sibling, &offset, 64, loc), 64);
        assert_eq!(register(&mut sibling, &offset, 64), Some(35));

        // A different address with the same low 64 bits is not slot 35.
        let above_u64 = Exp::Concat(Box::new(bits64(1, 64)), Box::new(bits64(35, 64)));
        let symbol = entry.define_const(above_u64, loc);
        assert_eq!(register(&mut entry, &Val::Symbolic(symbol), 64), None);
    }
}
