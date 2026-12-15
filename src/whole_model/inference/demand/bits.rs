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

#[derive(Default)]
pub(super) struct Widths {
    constants: HashMap<Sym, Ty>,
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
            Bvshl(x, k) | Bvlshr(x, k) if literal(k).is_some_and(|i| i < 128) => {
                let k = literal(k).unwrap() as u32;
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
