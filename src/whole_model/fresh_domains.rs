//! Preserve the satisfiability of a checked path when the ISA model adds
//! only independent constructor domains for fresh bit-vector tags.
use std::{collections::HashSet, ptr};

use isla_lib::{
    bitvector::{BV, b129::B129},
    smt::{
        Checkpoint, Event, SmtResult, Solver, Sym, Trace,
        smtlib::{Def, Exp, Ty},
    },
    source_loc::SourceLoc,
};

pub(super) fn sat_prefix(checkpoint: &Checkpoint<B129>) -> Vec<&Event<B129>> {
    checkpoint
        .trace()
        .as_ref()
        .map_or_else(Vec::new, Trace::to_vec)
}

/// Recent events in reverse order, only when both cuts share the
/// actual native prefix. This also protects local symbol identities.
pub(super) fn suffix<'a>(
    input: &Checkpoint<B129>,
    output: &'a Checkpoint<B129>,
) -> Result<Vec<&'a Event<B129>>, String> {
    let prefix = sat_prefix(input);
    let mut trace = sat_prefix(output);
    let count = trace
        .len()
        .checked_sub(prefix.len())
        .ok_or("short Isla exit trace")?;
    if !trace[count..]
        .iter()
        .zip(prefix)
        .all(|(&out, input)| std::ptr::eq(out, input))
    {
        return Err("Isla exit trace is not an extension of its bound input".into());
    }
    trace.truncate(count);
    Ok(trace)
}

fn binding(def: &Def) -> Option<Sym> {
    match def {
        Def::DeclareConst(name, _) | Def::DeclareFun(name, _, _) | Def::DefineConst(name, _) => {
            Some(*name)
        }
        _ => None,
    }
}

/// Isla's union tag constraints have a nonempty right-associated OR of
/// equalities. All equalities must constrain the same freshly declared tag.
pub(in crate::whole_model) fn constructor_domain(mut exp: &Exp<Sym>) -> Option<Sym> {
    let mut tag = None;
    while let Exp::Or(equality, rest) = exp {
        let Exp::Eq(lhs, rhs) = equality.as_ref() else {
            return None;
        };
        let (Exp::Var(selector), Exp::Bits64(constructor)) = (lhs.as_ref(), rhs.as_ref()) else {
            return None;
        };
        if constructor.len() != 32 || tag.is_some_and(|tag| tag != *selector) {
            return None;
        }
        tag = Some(*selector);
        exp = rest;
    }
    if matches!(exp, Exp::Bool(false)) {
        tag
    } else {
        None
    }
}

/// Only a checked predecessor can supply the prefix hypothesis. At the
/// first instruction and for all other constraints use the active solver.
pub(super) fn check_extension(
    checked: Option<&[&Event<B129>]>,
    solver: &mut Solver<B129>,
) -> SmtResult {
    if checked.is_some_and(|prefix| extends_sat(prefix, solver.trace())) {
        SmtResult::Sat
    } else {
        solver.check_sat(SourceLoc::unknown())
    }
}

/// Recognize a model extension, retaining every constraint in the trace.
/// Refuse unfamiliar assertions and require the entire checked prefix by
/// event identity before relying on its known satisfying assignment.
fn extends_sat(prefix: &[&Event<B129>], outcome: &Trace<B129>) -> bool {
    let trace = outcome.to_vec();
    let Some(suffix_len) = trace.len().checked_sub(prefix.len()) else {
        return false;
    };
    let (suffix, ancestor) = trace.split_at(suffix_len);
    if !ancestor.iter().zip(prefix).all(|(&a, &b)| ptr::eq(a, b)) {
        return false;
    }

    let mut bound = HashSet::new();
    let mut fresh_tags = HashSet::new();
    let mut selectors = HashSet::new();
    for &event in suffix.iter().rev() {
        let Event::Smt(def, ..) = event else {
            continue;
        };
        if let Some(name) = binding(def)
            && !bound.insert(name)
        {
            return false;
        }
        match def {
            Def::DeclareConst(tag, Ty::BitVec(32)) => {
                fresh_tags.insert(*tag);
            }
            Def::Assert(Exp::Bool(true)) => {}
            Def::Assert(exp) => {
                let Some(tag) = constructor_domain(exp) else {
                    return false;
                };
                // Using a tag once makes each nonempty domain independently
                // satisfiable. Multiple domains over one tag may conflict.
                if !fresh_tags.contains(&tag) || !selectors.insert(tag) {
                    return false;
                }
            }
            _ => {}
        }
    }
    // The checked formula may only use symbols already bound in its
    // chronological trace. Fresh declarations cannot restrict that formula.
    prefix.iter().all(|event| {
        !matches!(event, Event::Smt(def, ..) if binding(def).is_some_and(|tag| bound.contains(&tag)))
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use isla_lib::smt::{self, smtlib::bits64};

    fn singleton(tag: Sym, n: u64) -> Exp<Sym> {
        Exp::Or(
            Exp::Eq(Exp::Var(tag).into(), bits64(n, 32).into()).into(),
            Exp::Bool(false).into(),
        )
    }

    #[test]
    fn a_checked_extension_cannot_use_independent_witnesses_for_intersecting_guards() {
        let ctx = smt::Context::new(smt::Config::new());
        let loc = SourceLoc::unknown();
        let mut input = Solver::<B129>::new(&ctx);
        let original = input.declare_const(Ty::BitVec(32), loc);
        input.assert(singleton(original, 7));
        assert_eq!(input.check_sat(loc), SmtResult::Sat);
        let base = smt::checkpoint(&mut input);
        let prefix = sat_prefix(&base);
        let mut out = Solver::from_checkpoint(&ctx, base.clone());
        let x = out.declare_const(Ty::BitVec(32), loc);
        let y = out.declare_const(Ty::BitVec(32), loc);
        out.assert(singleton(x, 0));
        out.assert(singleton(y, 1));
        assert!(extends_sat(&prefix, out.trace()));
        assert_eq!(check_extension(Some(&prefix), &mut out), out.check_sat(loc));
        out.assert(singleton(x, 1));
        assert!(!extends_sat(&prefix, out.trace()));
        assert_eq!(check_extension(Some(&prefix), &mut out), SmtResult::Unsat);

        let mut on_entry = Solver::from_checkpoint(&ctx, base.clone());
        on_entry.assert(singleton(original, 8));
        assert!(!extends_sat(&prefix, on_entry.trace()));
        assert_eq!(
            check_extension(Some(&prefix), &mut on_entry),
            SmtResult::Unsat
        );
    }

    #[test]
    fn entry_without_a_checked_predecessor_keeps_its_constraints() {
        let ctx = smt::Context::new(smt::Config::new());
        let mut impossible = Solver::<B129>::new(&ctx);
        impossible.assert(Exp::Bool(false));
        let cut = smt::checkpoint(&mut impossible);
        let mut first = Solver::from_checkpoint(&ctx, cut);
        first.assert(Exp::Bool(true));
        assert_eq!(check_extension(None, &mut first), SmtResult::Unsat);

        let mut other = Solver::<B129>::new(&ctx);
        other.assert(Exp::Bool(true));
        let checked = smt::checkpoint(&mut other);
        let prefix = sat_prefix(&checked);
        assert!(!extends_sat(&prefix, first.trace()));
        assert_eq!(check_extension(Some(&prefix), &mut first), SmtResult::Unsat);
    }
}
