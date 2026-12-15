//! Equivalent evaluation of Isla's signed I128 truncating remainder.
//! In isla-lib e9b5d94, primop::tmod_int uses i128::wrapping_rem for two
//! concrete operands and a single Bvsrem definition for a symbolic operand.
use isla_lib::{
    bitvector::b129::B129,
    error::ExecError,
    ir::{Def, Instr, Name, Ty, Val},
    primop::tmod_int,
    primop_util::smt_i128,
    smt::{Solver, smtlib::Exp},
    source_loc::SourceLoc,
};
use std::collections::HashSet;

pub(super) fn install(defs: &mut [Def<Name, B129>]) {
    let names: HashSet<_> = defs
        .iter()
        .filter_map(|def| match def {
            Def::Extern(id, false, op, args, Ty::I128)
                if op == "tmod_int" && matches!(args.as_slice(), [Ty::I128, Ty::I128]) =>
            {
                Some(*id)
            }
            _ => None,
        })
        .collect();
    for def in defs {
        let Def::Fn(_, _, body) = def else { continue };
        for instr in body {
            if let Instr::Call(dst, false, callee, args, loc) = instr
                && names.contains(callee)
                && let [x, d] = args.as_slice()
            {
                *instr = Instr::PrimopBinary(dst.clone(), remainder, x.clone(), d.clone(), *loc);
            }
        }
    }
}

fn remainder(
    x: Val<B129>,
    d: Val<B129>,
    solver: &mut Solver<B129>,
    info: SourceLoc,
) -> Result<Val<B129>, ExecError> {
    use Exp::*;
    if let (Val::Symbolic(id), Val::I128(divisor)) = (&x, &d)
        && *divisor > 0
        && (*divisor as u128).is_power_of_two()
        && solver.length(*id) == Some(128)
    {
        // For d=2^k, the low k bits of a nonnegative integer are its
        // remainder. Truncating division of a negative x gives the negative
        // of the remainder of its magnitude. Modular negation represents
        // that magnitude as an unsigned bit pattern even for -2^127.
        // d<=2^126, hence masking and restoring the sign are exact. The
        // expression is one definition, with no extra guard, fork or name.
        let mask = || Box::new(smt_i128(divisor - 1));
        let value = || Box::new(Var(*id));
        let term = Ite(
            Bvslt(value(), Box::new(smt_i128(0))).into(),
            Bvneg(Bvand(Bvneg(value()).into(), mask()).into()).into(),
            Bvand(value(), mask()).into(),
        );
        return Ok(Val::Symbolic(solver.define_const(term, info)));
    }
    tmod_int(x, d, solver, info)
}

#[cfg(test)]
mod tests {
    use super::*;
    use isla_lib::primop_util::smt_value;
    use isla_lib::smt::{self, SmtResult, smtlib::Ty as Sort};

    #[test]
    fn symbolic_remainder_agrees_with_the_original_primop() {
        let loc = SourceLoc::unknown();
        for n in 0..=126 {
            let ctx = smt::Context::new(smt::Config::new());
            let mut solver = Solver::new(&ctx);
            let x = Val::Symbolic(solver.declare_const(Sort::BitVec(128), loc));
            let d = Val::I128(1_i128 << n);
            let original = tmod_int(x.clone(), d.clone(), &mut solver, loc).unwrap();
            let actual = remainder(x, d, &mut solver, loc).unwrap();
            let bad = Exp::Neq(
                smt_value(&original, loc).unwrap().into(),
                smt_value(&actual, loc).unwrap().into(),
            );
            assert_eq!(
                solver.check_sat_with(&bad, loc),
                SmtResult::Unsat,
                "d=2^{n}"
            );
        }
    }

    #[test]
    fn fallback_and_extremes() {
        let loc = SourceLoc::unknown();
        let ctx = smt::Context::new(smt::Config::new());
        let mut s = Solver::new(&ctx);
        for (x, d, r) in [
            (i128::MIN, 1, 0),
            (i128::MIN, 1 << 126, 0),
            (-7, 4, -3),
            (-1, -1, 0),
            (7, -3, 1),
        ] {
            assert_eq!(
                remainder(Val::I128(x), Val::I128(d), &mut s, loc).unwrap(),
                Val::I128(r)
            );
        }
        let x = Val::Symbolic(s.declare_const(Sort::BitVec(128), loc));
        let d = Val::Symbolic(s.declare_const(Sort::BitVec(128), loc));
        for divisor in [Val::I128(0), Val::I128(-2), Val::I128(3), d] {
            let result = remainder(x.clone(), divisor, &mut s, loc).unwrap();
            let trace = s.trace().to_vec();
            assert!(
                matches!(trace[0],smt::Event::Smt(smt::smtlib::Def::DefineConst(id,Exp::Bvsrem(..)),..)
            if Val::<B129>::Symbolic(*id)==result)
            );
        }
        assert!(remainder(Val::Bool(true), Val::I128(4), &mut s, loc).is_err());
    }
}
