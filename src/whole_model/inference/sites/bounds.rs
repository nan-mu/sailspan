//! Unsigned enclosures of existing Isla bit-vector terms. A bound can
//! exclude a disjoint object. It never proves that a particular access
//! happens, or replaces the expression supplied to forward inference.
use isla_lib::{
    bitvector::BV,
    smt::{Sym, smtlib::Exp},
};
use std::collections::HashMap;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(super) struct Span {
    pub lo: u128,
    pub hi: u128,
    width: u32,
}

fn mask(width: u32) -> Option<u128> {
    if (1..=128).contains(&width) {
        Some(u128::MAX >> (128 - width))
    } else {
        None
    }
}

impl Span {
    pub fn word(lo: u64, hi: u64, width: u32) -> Self {
        Self {
            lo: lo.into(),
            hi: hi.into(),
            width,
        }
    }
    pub fn number(self) -> Option<u64> {
        if self.lo == self.hi {
            self.lo.try_into().ok()
        } else {
            None
        }
    }
    fn unsigned(width: u32) -> Option<Self> {
        Some(Self {
            lo: 0,
            hi: mask(width)?,
            width,
        })
    }

    pub(super) fn extract(self, high: u32, low: u32) -> Option<Self> {
        if high >= self.width || high < low {
            return None;
        }
        let width = high - low + 1;
        let m = mask(width)?;
        // A changed high prefix may make the low slice wrap.
        if high < 127 && self.lo >> (high + 1) != self.hi >> (high + 1) {
            return Self::unsigned(width);
        }
        Some(Self {
            lo: (self.lo >> low) & m,
            hi: (self.hi >> low) & m,
            width,
        })
    }

    fn add(self, rhs: Self, sub: bool) -> Option<Self> {
        if self.width != rhs.width {
            return None;
        }
        let m = mask(self.width)?;
        let span = (self.hi - self.lo).checked_add(rhs.hi - rhs.lo)?;
        let lo = if sub {
            self.lo.wrapping_sub(rhs.hi)
        } else {
            self.lo.wrapping_add(rhs.lo)
        } & m;
        let hi = lo.checked_add(span)?;
        (hi <= m).then_some(Self {
            lo,
            hi,
            width: self.width,
        })
    }
}

pub(super) fn enclose(e: &Exp<Sym>, facts: &HashMap<Sym, Span>) -> Option<Span> {
    use Exp::*;
    let sub = |e: &Exp<Sym>| enclose(e, facts);
    match e {
        Var(v) => facts.get(v).copied(),
        Bits64(v) => Some(Span::word(v.lower_u64(), v.lower_u64(), v.len())),
        Bits(v) if v.len() <= 128 => {
            let n = v.iter().rev().fold(0u128, |n, &b| (n << 1) | u128::from(b));
            Some(Span {
                lo: n,
                hi: n,
                width: v.len() as u32,
            })
        }
        Extract(h, l, v) => match sub(v) {
            Some(x) => x.extract(*h, *l),
            None => Span::unsigned(h.checked_sub(*l)?.checked_add(1)?),
        },
        ZeroExtend(n, v) | SignExtend(n, v) => {
            let mut x = sub(v)?;
            let width = x.width.checked_add(*n)?;
            let m = mask(width)?;
            if matches!(e, SignExtend(..)) {
                let sign = 1u128 << (x.width - 1);
                if x.lo >= sign {
                    let fill = m ^ mask(x.width)?;
                    x.lo |= fill;
                    x.hi |= fill;
                } else if x.hi >= sign {
                    return None;
                }
            }
            x.width = width;
            Some(x)
        }
        Concat(a, b) => {
            let (l, r) = (sub(a)?, sub(b)?);
            let width = l.width.checked_add(r.width)?;
            mask(width)?;
            Some(Span {
                lo: (l.lo << r.width) | r.lo,
                hi: (l.hi << r.width) | r.hi,
                width,
            })
        }
        Bvand(a, b) => {
            // x & y is unsigned <= each operand, even if the other is free.
            let mut x = match (sub(a), sub(b)) {
                (Some(x), Some(y)) => Span {
                    hi: x.hi.min(y.hi),
                    ..x
                },
                (x, y) => x.or(y)?,
            };
            x.lo = 0;
            Some(x)
        }
        Bvadd(a, b) | Bvsub(a, b) => sub(a)?.add(sub(b)?, matches!(e, Bvsub(..))),
        Bvnot(a) => {
            let x = sub(a)?;
            let m = mask(x.width)?;
            Some(Span {
                lo: m - x.hi,
                hi: m - x.lo,
                ..x
            })
        }
        Bvor(a, b) => {
            let (x, y) = (sub(a)?, sub(b)?);
            Some(Span {
                lo: x.lo.max(y.lo),
                hi: x.hi.saturating_add(y.hi).min(mask(x.width)?),
                ..x
            })
        }
        Bvmul(a, b) => {
            let (x, y) = (sub(a)?, sub(b)?);
            let hi = x.hi.checked_mul(y.hi)?;
            (hi <= mask(x.width)?).then(|| Span {
                lo: x.lo * y.lo,
                hi,
                ..x
            })
        }
        Bvlshr(a, b) | Bvshl(a, b) => {
            let (x, n) = (sub(a)?, sub(b)?.number()?);
            if n >= u64::from(x.width) {
                return Some(Span::word(0, 0, x.width));
            }
            if matches!(e, Bvlshr(..)) {
                Some(Span {
                    lo: x.lo >> n,
                    hi: x.hi >> n,
                    ..x
                })
            } else if x.hi <= mask(x.width)? >> n {
                Some(Span {
                    lo: x.lo << n,
                    hi: x.hi << n,
                    ..x
                })
            } else {
                None
            }
        }
        Ite(_, a, b) => {
            let (x, y) = (sub(a)?, sub(b)?);
            Some(Span {
                lo: x.lo.min(y.lo),
                hi: x.hi.max(y.hi),
                ..x
            })
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn small_unsigned_enclosures_never_exclude_a_result() {
        for x in 0..16 {
            for y in x..16 {
                let a = Span::word(x, y, 4);
                for b in 0..16 {
                    let rhs = Span::word(b, b, 4);
                    for i in x..=y {
                        for sub in [false, true] {
                            let exact = if sub { i.wrapping_sub(b) } else { i + b } & 15;
                            if let Some(v) = a.add(rhs, sub) {
                                assert!((v.lo..=v.hi).contains(&(exact as u128)));
                            }
                        }
                        for hi in 0..4 {
                            for lo in 0..=hi {
                                let v = a.extract(hi, lo).unwrap();
                                let exact = (i >> lo) as u128 & mask(hi - lo + 1).unwrap();
                                assert!((v.lo..=v.hi).contains(&exact));
                            }
                        }
                    }
                }
            }
        }
    }
}
