//! Trace demanded bits through one original expression. For operations
//! without a bit rule, every referenced input is retained.
use super::*;
use isla_lib::{
    bitvector::BV,
    smt::smtlib::{Exp, Ty},
};

pub(super) fn low(width: u32) -> u128 {
    u128::MAX
        .checked_shr(128u32.saturating_sub(width))
        .unwrap_or(0)
}

fn literal(v: &Exp<Sym>) -> Option<u128> {
    match v {
        // Isla encodes an immediate shift as an extract of an i128.
        Exp::Extract(hi, lo, x) if hi >= lo && *hi < 128 => {
            Some((literal(x)? >> lo) & low(hi - lo + 1))
        }
        Exp::ZeroExtend(_, x) => literal(x),
        Exp::Bits64(x) => Some(u128::from(x.lower_u64())),
        Exp::Bits(bits) if bits.len() <= 128 => Some(
            bits.iter()
                .rev()
                .fold(0u128, |n, &b| (n << 1) | u128::from(b)),
        ),
        _ => None,
    }
}

// A copy keeps the unsigned value of the same native declaration.
// This table is local to one cut. It never unifies two different inputs
// or follows a narrowing conversion.
#[derive(Clone, Copy, Eq, PartialEq)]
enum Unsigned {
    Zero,
    Copy(Sym),
}

#[derive(Default)]
pub(super) struct Widths {
    constants: HashMap<Sym, Ty>,
    equal: HashMap<Sym, Unsigned>,
    functions: HashMap<Sym, (Vec<Ty>, Ty)>,
}

impl Widths {
    pub(super) fn bind(&mut self, id: Sym, ty: Ty) {
        self.constants.insert(id, ty);
    }
    pub(super) fn infer(&mut self, id: Sym, e: &Exp<Sym>) {
        if let Some(t) = e.infer(&self.constants, &self.functions) {
            self.bind(id, t);
        }
        if let Some(v) = self.unsigned(e) {
            self.equal.insert(id, v);
        }
    }

    fn unsigned(&self, e: &Exp<Sym>) -> Option<Unsigned> {
        use Exp::*;
        use Unsigned::*;
        let get = |x| self.unsigned(x);
        match e {
            Var(id) => Some(self.equal.get(id).copied().unwrap_or(Copy(*id))),
            ZeroExtend(_, x) => get(x),
            Extract(_, _, x) if get(x) == Some(Zero) => Some(Zero),
            Extract(h, 0, x) if self.width(x) == h.checked_add(1) => get(x),
            Bvadd(a, b) | Bvor(a, b) | Bvxor(a, b) if get(b) == Some(Zero) => get(a),
            Bvadd(a, b) | Bvor(a, b) | Bvxor(a, b) if get(a) == Some(Zero) => get(b),
            Bvsub(a, b) if get(b) == Some(Zero) => get(a),
            Bvsub(a, b) if get(a).is_some() && get(a) == get(b) => Some(Zero),
            Bvmul(a, b) | Bvand(a, b) if get(a) == Some(Zero) || get(b) == Some(Zero) => Some(Zero),
            _ if literal(e) == Some(0) => Some(Zero),
            _ => None,
        }
    }

    fn amount(&self, e: &Exp<Sym>) -> Option<u128> {
        literal(e).or_else(|| (self.unsigned(e) == Some(Unsigned::Zero)).then_some(0))
    }

    fn width(&self, e: &Exp<Sym>) -> Option<u32> {
        match e.infer(&self.constants, &self.functions)? {
            Ty::BitVec(n) => Some(n),
            Ty::Bool => Some(1),
            _ => None,
        }
    }

    pub(super) fn propagate(&self, e: &Exp<Sym>, mask: u128, needs: &mut HashMap<Sym, u128>) {
        use Exp::*;
        if mask == 0 {
            return;
        }
        let mut visit = |v: &Exp<Sym>, bits| self.propagate(v, bits, needs);
        match e {
            Var(x) => {
                *needs.entry(*x).or_default() |= mask;
            }
            Bits64(_) | Bits(_) | Bool(_) | Enum(_) => (),
            Extract(hi, lo, x) if *hi < 128 => visit(x, (mask & low(hi - lo + 1)) << lo),
            ZeroExtend(_, x) => visit(x, mask & self.width(x).map_or(u128::MAX, low)),
            SignExtend(_, x) if self.width(x).is_some_and(|n| (1..=128).contains(&n)) => {
                let width = self.width(x).unwrap();
                let sign = if mask & !low(width) != 0 {
                    1u128 << (width - 1)
                } else {
                    0
                };
                visit(x, mask & low(width) | sign);
            }
            Concat(a, b) if self.width(b).is_some_and(|n| n <= 128) => {
                let n = self.width(b).unwrap();
                visit(a, mask.checked_shr(n).unwrap_or(0));
                visit(b, mask & low(n));
            }
            Bvand(a, b) | Bvnand(a, b) => {
                visit(a, mask & literal(b).unwrap_or(u128::MAX));
                visit(b, mask & literal(a).unwrap_or(u128::MAX));
            }
            Bvor(a, b) | Bvnor(a, b) => {
                visit(a, mask & !literal(b).unwrap_or(0));
                visit(b, mask & !literal(a).unwrap_or(0));
            }
            Bvnot(x) => visit(x, mask),
            Bvxor(a, b) | Bvxnor(a, b) => {
                visit(a, mask);
                visit(b, mask);
            }
            Bvadd(a, b) | Bvsub(a, b) | Bvmul(a, b) => {
                let used = low(128 - mask.leading_zeros());
                visit(a, used);
                visit(b, used);
            }
            Bvneg(x) => visit(x, low(128 - mask.leading_zeros())),
            Bvshl(x, k) | Bvlshr(x, k) if self.amount(k).is_some_and(|i| i < 128) => {
                let k = self.amount(k).unwrap() as u32;
                let mask = mask & self.width(x).map_or(u128::MAX, low);
                visit(
                    x,
                    if matches!(e, Bvshl(..)) {
                        mask >> k
                    } else {
                        mask << k
                    },
                );
            }
            Ite(test, t, f) => {
                visit(test, 1);
                visit(t, mask);
                visit(f, mask);
            }
            _ => {
                for v in e.variables() {
                    needs.insert(v, u128::MAX);
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use isla_lib::{
        bitvector::b129::B129,
        smt::{self, SmtResult, Solver, smtlib::bits64},
        source_loc::SourceLoc,
    };
    #[test]
    fn fragment_shift_is_an_identity_only_for_the_same_address() {
        // For the same address, zext(x + 0) - zext(x) is identically
        // zero. Different roots and truncation must not be identified.
        let ctx = smt::Context::new(smt::Config::new());
        let mut q = Solver::<B129>::new(&ctx);
        let loc = SourceLoc::unknown();
        let mut w = Widths::default();
        let [x, y] = std::array::from_fn(|_| {
            let id = q.declare_const(Ty::BitVec(34), loc);
            w.bind(id, Ty::BitVec(34));
            id
        });
        let value = q.declare_const(Ty::BitVec(64), loc);
        w.bind(value, Ty::BitVec(64));
        let copy = Exp::Bvadd(
            Exp::Var(x).into(),
            Exp::Extract(33, 0, bits64(0, 128).into()).into(),
        );
        let alias = q.define_const(copy.clone(), loc);
        w.infer(alias, &copy);
        for (address, equal) in [
            (Exp::Var(alias), true),
            (Exp::Var(y), false),
            (
                Exp::ZeroExtend(2, Exp::Extract(31, 0, Exp::Var(x).into()).into()),
                false,
            ),
            (Exp::Bvadd(Exp::Var(x).into(), bits64(1, 34).into()), false),
        ] {
            let delta = Exp::Bvsub(
                Exp::ZeroExtend(30, address.into()).into(),
                Exp::ZeroExtend(30, Exp::Var(x).into()).into(),
            );
            let shift = Exp::Extract(
                63,
                0,
                Exp::Bvmul(
                    bits64(8, 128).into(),
                    Exp::ZeroExtend(64, delta.into()).into(),
                )
                .into(),
            );
            assert_eq!(w.amount(&shift) == Some(0), equal);
            for term in [
                Exp::Bvshl(Exp::Var(value).into(), shift.clone().into()),
                Exp::Bvlshr(Exp::Var(value).into(), shift.clone().into()),
            ] {
                let mut need = HashMap::new();
                w.propagate(&term, 255, &mut need);
                if equal {
                    assert_eq!(need, HashMap::from([(value, 255)]));
                }
                let different = Exp::Neq(term.into(), Exp::Var(value).into());
                assert_eq!(
                    q.check_sat_with(&different, loc),
                    if equal {
                        SmtResult::Unsat
                    } else {
                        SmtResult::Sat
                    }
                );
            }
        }
    }
}
