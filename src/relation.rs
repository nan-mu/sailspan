//! Terms and input declarations borrowed directly from Isla.
use isla_lib::{
    bitvector::b129::B129,
    ir::Val,
    primop_util::smt_value,
    smt::{Sym, smtlib::Exp},
    source_loc::SourceLoc,
};
use std::collections::BTreeMap;
pub(crate) type Inputs = BTreeMap<String, Sym>;

pub(crate) fn value_smt(value: &Val<B129>) -> Result<Exp<Sym>, String> {
    if let Val::MixedBits(parts) = value {
        return parts
            .iter()
            .map(|p| value_smt(&Val::from(p)))
            .reduce(|a, b| Ok(Exp::Concat(Box::new(a?), Box::new(b?))))
            .ok_or("empty mixed bitvector")?;
    }
    smt_value(value, SourceLoc::unknown()).map_err(|e| e.to_string())
}

// Bound recursion depth when a native checkpoint contains many assertions.
pub(crate) fn combine(mut terms: Vec<Exp<Sym>>, conjunction: bool) -> Exp<Sym> {
    while terms.len() > 1 {
        let mut next = Vec::with_capacity(terms.len().div_ceil(2));
        let mut iter = terms.into_iter();
        while let Some(a) = iter.next() {
            next.push(match iter.next() {
                None => a,
                Some(b) if conjunction => Exp::And(a.into(), b.into()),
                Some(b) => Exp::Or(a.into(), b.into()),
            });
        }
        terms = next;
    }
    terms.pop().unwrap_or(Exp::Bool(conjunction))
}
