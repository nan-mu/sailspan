//! Isla's default symbolic vector lookup builds one nested ITE per element.
//! A balanced selection tree has the same values with logarithmic call depth.
use isla_lib::{
    bitvector::b129::B129,
    error::ExecError,
    ir::{Def, Instr, Name, Ty, Val},
    primop_util::smt_value,
    smt::{
        Solver, Sym,
        smtlib::{Exp, bits64},
    },
    source_loc::SourceLoc,
};
use std::collections::HashSet;

pub(super) fn install(defs: &mut [Def<Name, B129>]) {
    let access: HashSet<Name> = defs
        .iter()
        .filter_map(|def| match def {
            Def::Extern(id, false, op, args, _)
                if op == "vector_access"
                    && matches!(args.first(), Some(Ty::Vector(_) | Ty::FixedVector(..))) =>
            {
                Some(*id)
            }
            _ => None,
        })
        .collect();
    for def in defs {
        let (Def::Fn(_, _, instrs) | Def::Let(_, instrs) | Def::Register(_, _, instrs)) = def
        else {
            continue;
        };
        for instr in instrs {
            if let Instr::Call(dst, _, id, args, loc) = instr
                && access.contains(id)
                && let [vec, index] = args.as_slice()
            {
                *instr = Instr::PrimopBinary(dst.clone(), lookup, vec.clone(), index.clone(), *loc);
            }
        }
    }
}

fn lookup(
    vec: Val<B129>,
    index: Val<B129>,
    solver: &mut Solver<B129>,
    loc: SourceLoc,
) -> Result<Val<B129>, ExecError> {
    let Val::Vector(values) = vec else {
        return Err(ExecError::Type("expected Sail vector".into(), loc));
    };
    match index {
        Val::I128(i) => usize::try_from(i)
            .ok()
            .and_then(|i| values.get(i))
            .cloned()
            .ok_or(ExecError::OutOfBounds("vector_access")),
        Val::Symbolic(index) if !values.is_empty() => {
            let expr = select(&values, 0, index, loc)?;
            Ok(Val::Symbolic(solver.define_const(expr, loc)))
        }
        _ => Err(ExecError::Type("invalid vector index".into(), loc)),
    }
}

fn select(
    values: &[Val<B129>],
    start: usize,
    index: Sym,
    loc: SourceLoc,
) -> Result<Exp<Sym>, ExecError> {
    if let [value] = values {
        return smt_value(value, loc);
    }
    let mid = values.len() / 2;
    let left = select(&values[..mid], start, index, loc)?;
    let right = select(&values[mid..], start + mid, index, loc)?;
    if left == right {
        return Ok(left);
    }
    // Unsigned comparison sends all out-of-range symbolic indices to the last
    // element, matching Isla's fallback for its symbolic lookup.
    Ok(Exp::Ite(
        Box::new(Exp::Bvult(
            Box::new(Exp::Var(index)),
            Box::new(bits64((start + mid) as u64, 128)),
        )),
        Box::new(left),
        Box::new(right),
    ))
}
