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
