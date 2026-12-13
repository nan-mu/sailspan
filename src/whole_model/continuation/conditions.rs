//! Sufficient, syntactic checks over native, ordered Isla definitions.
//! The caller checks the full live state separately. Local names stand for
//! deterministic intermediate results, never independent choices.
use crate::whole_model::fresh_domains::sat_prefix;
use isla_lib::{
    bitvector::b129::B129,
    smt::{
        Checkpoint, Event, Sym,
        smtlib::{Def, Exp},
    },
};
use std::collections::{HashMap, HashSet};

pub(super) fn rename(term: &Exp<Sym>, names: &HashMap<Sym, Sym>) -> Exp<Sym> {
    term.map_var(&mut |id| {
        Ok::<_, std::convert::Infallible>(Exp::Var(*names.get(id).unwrap_or(id)))
    })
    .unwrap()
}

/// All free names must already have the same meaning at both entries.
/// In the second block each new name is bound in order and can only
/// abbreviate the corresponding expression over already known values.
pub(in crate::whole_model) fn same_block<'a>(
    earlier: impl IntoIterator<Item = &'a Def>,
    current: impl IntoIterator<Item = &'a Def>,
) -> bool {
    let mut earlier = earlier.into_iter();
    let mut names = HashMap::new();
    for now in current {
        match (earlier.next(), now) {
            (Some(Def::DefineConst(old, a)), Def::DefineConst(new, b)) => {
                if rename(b, &names) != *a || names.insert(*new, *old).is_some() {
                    return false;
                }
            }
            (Some(Def::DefineEnum(a, n)), Def::DefineEnum(b, m)) if a == b && n == m => (),
            (Some(Def::Assert(a)), Def::Assert(b)) if rename(b, &names) == *a => (),
            _ => return false,
        }
    }
    earlier.next().is_none()
}

/// A common declaration is identified by its persistent trace event.
/// An independently allocated assertion over that namespace is harmless.
/// An enum is a fixed type in this initialized model. Reissuing the same
/// name and cardinality cannot introduce a private value declaration.
/// Equal ordered definitions with the same result name are abbreviations
/// over this common prefix. Fresh declarations still need identity.
/// A longer current path may repeat a deterministic suffix of the older
/// path. Its guards already hold, with the same values of the free names.
pub(in crate::whole_model) fn same_conditions(
    current: &Checkpoint<B129>,
    earlier: &Checkpoint<B129>,
) -> bool {
    if std::ptr::eq(current.trace(), earlier.trace()) {
        return true;
    }
    fn smt(point: &Checkpoint<B129>) -> Vec<&Event<B129>> {
        sat_prefix(point)
            .into_iter()
            .rev()
            .filter(|e| e.is_smt())
            .collect::<Vec<_>>()
    }
    fn def(e: &Event<B129>) -> &Def {
        match e {
            Event::Smt(d, ..) => d,
            _ => unreachable!(),
        }
    }
    fn same_fact(a: &Event<B129>, b: &Event<B129>) -> bool {
        std::ptr::eq(a, b)
            || match (def(a), def(b)) {
                (Def::Assert(x), Def::Assert(y)) => x == y,
                (Def::DefineEnum(x, n), Def::DefineEnum(y, m)) => x == y && n == m,
                (Def::DefineConst(x, u), Def::DefineConst(y, v)) => x == y && u == v,
                _ => false,
            }
    }
    let old = smt(earlier);
    let now = smt(current);
    if now.len() < old.len() || !old.iter().zip(&now).all(|(a, b)| same_fact(a, b)) {
        return false;
    }
    let extra = &now[old.len()..];
    if extra.is_empty() {
        return true;
    }
    let mut names = old
        .iter()
        .filter_map(|e| e.defines())
        .collect::<HashSet<_>>();
    if extra
        .iter()
        .filter_map(|e| e.defines())
        .any(|sym| !names.insert(sym))
    {
        return false;
    }
    (1..=old.len().min(extra.len())).any(|period| {
        extra.len().is_multiple_of(period)
            && extra.chunks_exact(period).all(|next| {
                same_block(
                    old[old.len() - period..].iter().copied().map(def),
                    next.iter().copied().map(def),
                )
            })
    })
}
