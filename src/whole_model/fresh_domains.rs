//! Preserve the satisfiability of a checked path when the ISA model adds
//! only independent constructor domains for fresh bit-vector tags.
use std::{collections::HashSet, ptr};

use isla_lib::{
    bitvector::{BV, b129::B129},
    smt::{
        Checkpoint, Event, Sym, Trace,
        smtlib::{Def, Exp, Ty},
    },
};

pub(in crate::whole_model) fn sat_prefix(checkpoint: &Checkpoint<B129>) -> Vec<&Event<B129>> {
    checkpoint
        .trace()
        .as_ref()
        .map_or_else(Vec::new, Trace::to_vec)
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
fn constructor_domain(mut exp: &Exp<Sym>) -> Option<Sym> {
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

/// Recognize a model extension, retaining every constraint in the trace.
/// Refuse unfamiliar assertions and require the entire checked prefix by
/// event identity before relying on its known satisfying assignment.
pub(in crate::whole_model) fn extends_sat(prefix: &[&Event<B129>], outcome: &Trace<B129>) -> bool {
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
    use isla_lib::{
        smt::{self, Config, Context, SmtResult, Solver, smtlib::bits64},
        source_loc::SourceLoc,
    };

    fn restrict(tag: Sym, value: u64) -> Exp<Sym> {
        Exp::Or(
            Box::new(Exp::Eq(
                Box::new(Exp::Var(tag)),
                Box::new(bits64(value, 32)),
            )),
            Box::new(Exp::Bool(false)),
        )
    }

    #[test]
    fn proves_independent_domains_without_consuming_the_trace() {
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B129>::new(&ctx);
        let loc = SourceLoc::unknown();
        let original = solver.declare_const(Ty::BitVec(32), loc);
        solver.assert(restrict(original, 0));
        assert_eq!(solver.check_sat(loc), SmtResult::Sat);
        let cp = smt::checkpoint(&mut solver);
        let prefix = sat_prefix(&cp);

        let a = solver.declare_const(Ty::BitVec(32), loc);
        let b = solver.declare_const(Ty::BitVec(32), loc);
        solver.assert(restrict(a, 1));
        solver.assert(restrict(b, 2));
        assert!(extends_sat(&prefix, solver.trace()));
        assert_eq!(solver.check_sat(loc), SmtResult::Sat);
        assert_eq!(solver.trace().to_vec().len(), prefix.len() + 4);
    }

    #[test]
    fn requires_a_solver_for_conflicts_and_other_paths() {
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B129>::new(&ctx);
        let loc = SourceLoc::unknown();
        let original = solver.declare_const(Ty::BitVec(32), loc);
        solver.assert(restrict(original, 0));
        assert_eq!(solver.check_sat(loc), SmtResult::Sat);
        let cp = smt::checkpoint(&mut solver);
        let prefix = sat_prefix(&cp);
        let mut other = Solver::<B129>::new(&ctx);
        let _ = other.declare_const(Ty::BitVec(32), loc);
        other.assert(restrict(original, 0));
        assert!(!extends_sat(&prefix, other.trace()));

        for conflict in [
            Exp::Bool(false),
            restrict(original, 1),
            Exp::Or(
                Box::new(Exp::Eq(
                    Box::new(Exp::Var(original)),
                    Box::new(Exp::Var(original)),
                )),
                Box::new(Exp::Bool(false)),
            ),
        ] {
            let mut extended = Solver::from_checkpoint(&ctx, cp.clone());
            extended.assert(conflict);
            assert!(!extends_sat(&prefix, extended.trace()));
        }

        let child = solver.declare_const(Ty::BitVec(32), loc);
        solver.assert(restrict(child, 0));
        solver.assert(restrict(child, 1));
        assert!(!extends_sat(&prefix, solver.trace()));
        assert_eq!(solver.check_sat(loc), SmtResult::Unsat);
    }
}
