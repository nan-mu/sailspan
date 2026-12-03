use isla_lib::{
    bitvector::b129::B129,
    error::ExecError,
    ir::{Def, Instr, Name, Symtab, Ty, Val},
    primop::eq_bits,
    smt::{Solver, smtlib::Exp},
    source_loc::SourceLoc,
    zencode,
};

/// Keep the upstream PMP decoder and fold its bit comparisons if Z3 has
/// already reduced them to Boolean literals independently of path assertions.
pub(super) fn install(defs: &mut [Def<Name, B129>], symbols: &Symtab) {
    let Some(eq_bits) = defs.iter().find_map(|def| match def {
        Def::Extern(id, false, op, _, Ty::Bool) if op == "eq_bits" => Some(*id),
        _ => None,
    }) else {
        return;
    };
    for decoder in [
        "pmpAddrMatchType_encdec_backwards",
        "pmpAddrMatchType_encdec_backwards_infallible",
    ] {
        let Some(decoder) = symbols.get(&zencode::encode(decoder)) else {
            continue;
        };
        for def in defs.iter_mut() {
            let Def::Fn(name, _, body) = def else {
                continue;
            };
            if *name != decoder {
                continue;
            }
            for instruction in body {
                if let Instr::Call(dst, false, callee, args, info) = instruction
                    && *callee == eq_bits
                    && let [left, right] = args.as_slice()
                {
                    *instruction = Instr::PrimopBinary(
                        dst.clone(),
                        compare_bits,
                        left.clone(),
                        right.clone(),
                        *info,
                    );
                }
            }
        }
    }
}

fn compare_bits(
    left: Val<B129>,
    right: Val<B129>,
    solver: &mut Solver<B129>,
    info: SourceLoc,
) -> Result<Val<B129>, ExecError> {
    let comparison = eq_bits(left, right, solver, info)?;
    if let Val::Symbolic(condition) = comparison {
        // Isla exposes the Z3 AST printer. Only a literal AST gets folded.
        // An expression that follows from the solver's assertions stays symbolic.
        match solver.exp_to_str(&Exp::Var(condition)).as_str() {
            "true" => return Ok(Val::Bool(true)),
            "false" => return Ok(Val::Bool(false)),
            _ => {}
        }
    }
    Ok(comparison)
}

#[cfg(test)]
mod tests {
    use isla_lib::{
        bitvector::BV,
        smt::{
            Config, Context, SmtResult,
            smtlib::{Ty, bits64},
        },
    };

    use super::*;

    #[test]
    fn folds_ground_comparisons_without_assuming_symbolic_bits() {
        let context = Context::new(Config::new());
        let mut solver = Solver::new(&context);
        let loc = SourceLoc::unknown();
        let input = solver.declare_const(Ty::BitVec(2), loc);
        let word = Exp::Concat(Box::new(Exp::Var(input)), Box::new(bits64(0, 2)));
        let low_bits = solver.define_const(Exp::Extract(1, 0, Box::new(word)), loc);
        let concrete = |value| Val::Bits(B129::new(value, 2));

        for (value, expected) in [(0, true), (1, false)] {
            let result = compare_bits(Val::Symbolic(low_bits), concrete(value), &mut solver, loc);
            assert!(matches!(result, Ok(Val::Bool(actual)) if actual == expected));
        }

        let Val::Symbolic(condition) =
            compare_bits(Val::Symbolic(input), concrete(0), &mut solver, loc).unwrap()
        else {
            panic!("a symbolic comparison was folded");
        };
        let test = Exp::Var(condition);
        assert_eq!(solver.check_sat_with(&test, loc), SmtResult::Sat);
        assert_eq!(
            solver.check_sat_with(&Exp::Not(Box::new(test.clone())), loc),
            SmtResult::Sat,
        );
        solver.assert(test);
        assert!(matches!(
            compare_bits(Val::Symbolic(input), concrete(0), &mut solver, loc),
            Ok(Val::Symbolic(_)),
        ));
    }
}
