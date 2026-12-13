//! Split one symbolic next PC using the live destination expression and
//! the producer's SMT checkpoint. Enumerate only feasible fetch addresses.
//! Every outcome either carries the original predicate restricted to one
//! address, or keeps all remaining addresses in an unresolved prefix.
use super::Address;
use crate::{relation::value_smt, whole_model::Value};
use isla_lib::{
    bitvector::{BV, b129::B129},
    smt::{
        self, Checkpoint, Model, ModelVal, SmtResult, Solver, Sym,
        smtlib::{Exp, bits64},
    },
    source_loc::SourceLoc,
};
use std::collections::BTreeMap;

type E = Exp<Sym>;

// Balanced disjunction over maximal same-stride runs of linked encodings.
// No code ranges are inferred from a minimum and maximum alone.
fn ranges(target: &E, runs: &[(Address, Address)]) -> E {
    match runs {
        [] => E::Bool(false),
        &[(lo, hi)] if lo == hi => E::Eq(target.clone().into(), bits64(lo, 64).into()),
        &[(lo, hi)] => E::And(
            E::Bvule(bits64(lo, 64).into(), target.clone().into()).into(),
            E::Bvule(target.clone().into(), bits64(hi, 64).into()).into(),
        ),
        more => {
            let (left, right) = more.split_at(more.len() / 2);
            E::Or(ranges(target, left).into(), ranges(target, right).into())
        }
    }
}

fn fetchable<T>(target: &E, code: &BTreeMap<Address, T>, alignment: u64) -> Result<E, String> {
    if !alignment.is_power_of_two() {
        return Err("invalid fetch alignment".into());
    }
    let mut runs = Vec::<(Address, Address)>::new();
    for &pc in code.keys() {
        if pc & (alignment - 1) != 0 {
            return Err("unaligned position in fetch directory".into());
        }
        if let Some((_, last)) = runs.last_mut()
            && last.checked_add(alignment) == Some(pc)
        {
            *last = pc;
        } else {
            runs.push((pc, pc));
        }
    }
    let masked = E::Bvand(target.clone().into(), bits64(alignment - 1, 64).into());
    let aligned = E::Eq(masked.into(), bits64(0, 64).into());
    Ok(E::And(aligned.into(), ranges(target, &runs).into()))
}

fn model_address(solver: &Solver<B129>, pc: &E) -> Option<Address> {
    let mut model = Model::new(solver);
    model.set_complete_model(true);
    match model.get_exp(pc).ok()? {
        ModelVal::Exp(E::Bits64(word)) if word.len() == 64 => Some(word.lower_u64()),
        _ => None,
    }
}

/// A selected address is checked in the original checkpoint. Excluding
/// that address removes all its witnesses, regardless of the inputs or
/// private choices that produced it. Only UNSAT closes the remainder.
pub(crate) fn split<T>(
    output: &Checkpoint<B129>,
    value: &Value,
    code: &BTreeMap<Address, T>,
    alignment: u64,
    mut slots: usize,
    mut emit: impl FnMut(Result<Address, &'static str>, &mut Solver<B129>) -> Result<(), String>,
) -> Result<(), String> {
    let loc = SourceLoc::unknown();
    let ctx = smt::Context::new(smt::Config::new());
    let mut remainder = Solver::from_checkpoint(&ctx, output.clone());
    if slots == 0 {
        return emit(
            Err("path budget exhausted before target dispatch"),
            &mut remainder,
        );
    }
    let expr = value_smt(value)?;
    let valid = fetchable(&expr, code, alignment)?;
    loop {
        let selected = match remainder.check_sat_with(&valid, loc) {
            SmtResult::Sat => model_address(&remainder, &expr),
            SmtResult::Unknown => {
                return emit(Err("unknown feasible successor query"), &mut remainder);
            }
            SmtResult::Unsat => {
                return match remainder.check_sat(loc) {
                    SmtResult::Unsat => Ok(()),
                    SmtResult::Sat => {
                        emit(Err("successor outside executable code"), &mut remainder)
                    }
                    SmtResult::Unknown => emit(Err("unresolved target coverage"), &mut remainder),
                };
            }
        };
        let Some(target) = selected.filter(|x| code.contains_key(x)) else {
            return emit(Err("missing or invalid target model"), &mut remainder);
        };
        let eq = E::Eq(expr.clone().into(), bits64(target, 64).into());
        if remainder.check_sat_with(&eq, loc) != SmtResult::Sat {
            return emit(Err("unconfirmed target model"), &mut remainder);
        }
        let excluded = E::Not(eq.clone().into());
        let rest = remainder.check_sat_with(&excluded, loc);
        // Reserve a slot for the uncovered prefix. When the target is
        // unique a single slot is sufficient, even at the budget limit.
        if slots == 1 && rest != SmtResult::Unsat {
            return emit(
                Err(if rest == SmtResult::Unknown {
                    "unresolved target coverage"
                } else {
                    "path budget exhausted during target dispatch"
                }),
                &mut remainder,
            );
        }
        let selected_ctx = smt::Context::new(smt::Config::new());
        let mut branch = Solver::from_checkpoint(&selected_ctx, output.clone());
        branch.assert(eq);
        emit(Ok(target), &mut branch)?;
        if rest == SmtResult::Unsat {
            return Ok(());
        }
        remainder.assert(excluded);
        if rest == SmtResult::Unknown {
            return emit(Err("unresolved target coverage"), &mut remainder);
        }
        slots -= 1;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use isla_lib::smt::smtlib::Ty;

    #[test]
    fn compressed_fetch_domains_equal_the_exact_address_disjunction() {
        let ctx = smt::Context::new(smt::Config::new());
        let mut s = Solver::<B129>::new(&ctx);
        let loc = SourceLoc::unknown();
        let pc = E::Var(s.declare_const(Ty::BitVec(64), loc));
        for alignment in [1, 2, 4, 8] {
            let positions = [
                0,
                alignment,
                2 * alignment,
                4 * alignment,
                7 * alignment,
                8 * alignment,
                u64::MAX - (alignment - 1),
            ];
            for mask in 0..(1 << positions.len()) {
                let code = positions
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| mask & (1 << i) != 0)
                    .map(|(_, p)| (*p, ()))
                    .collect::<BTreeMap<_, _>>();
                let exact = code.keys().fold(E::Bool(false), |prev, p| {
                    E::Or(
                        prev.into(),
                        E::Eq(pc.clone().into(), bits64(*p, 64).into()).into(),
                    )
                });
                let grouped = fetchable(&pc, &code, alignment).unwrap();
                assert_eq!(
                    s.check_sat_with(&E::Neq(grouped.into(), exact.into()), loc),
                    SmtResult::Unsat
                );
            }
        }
        assert!(fetchable(&pc, &BTreeMap::from([(5, ())]), 2).is_err());
    }
}
