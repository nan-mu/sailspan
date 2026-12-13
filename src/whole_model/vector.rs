//! Project symbolic vector indices against the active Sail storage.
use isla_lib::{
    bitvector::b129::B129,
    error::ExecError,
    executor::LocalFrame,
    ir::{Def, Exp as Expr, Instr, Loc, Name, Ty, Val},
    primop_util::{smt_i128, smt_value},
    smt::{
        Event, Solver, Sym,
        smtlib::{Exp, bits64},
    },
    source_loc::SourceLoc,
};
use std::collections::{HashMap, HashSet};

use super::storage;

pub(super) fn install(
    defs: &mut [Def<Name, B129>],
    formal_storage: bool,
    storage_consumers: &[Name],
    marker: Name,
) {
    let mut storage_update = HashSet::new();
    let access: HashSet<Name> = defs
        .iter()
        .filter_map(|def| match def {
            Def::Extern(id, false, op, args, _)
                if op == "vector_access"
                    && matches!(args.first(), Some(Ty::Vector(_) | Ty::FixedVector(..))) =>
            {
                Some(*id)
            }
            Def::Extern(id, false, op, args, result) if op == "vector_update" => {
                if matches!(args.as_slice(), [Ty::Vector(item), Ty::I128, Ty::Bits(width)]
                    if matches!(item.as_ref(), Ty::Bits(bits) if bits == width))
                    && matches!(result, Ty::Vector(_))
                {
                    storage_update.insert(*id);
                }
                None
            }
            _ => None,
        })
        .collect();
    let roots: HashSet<_> = defs
        .iter()
        .filter_map(|d| match d {
            Def::Register(id, Ty::Vector(_) | Ty::FixedVector(..), _) => Some(*id),
            _ => None,
        })
        .collect();
    for def in defs {
        let storage = matches!(def, Def::Fn(name, ..) if storage_consumers.contains(name));
        let (Def::Fn(_, _, instrs) | Def::Let(_, instrs) | Def::Register(_, _, instrs)) = def
        else {
            continue;
        };
        // Jib often copies a vector to a temporary before evaluating the
        // index expression. Follow only actual copies in a basic block.
        // An ambiguous vector expression has no claimed root register.
        let joins: HashSet<_> = instrs
            .iter()
            .filter_map(|i| match i {
                Instr::Jump(_, to, _) | Instr::Goto(to) => Some(*to),
                _ => None,
            })
            .collect();
        let mut from = HashMap::<Name, Name>::new();
        for (at, instr) in instrs.iter_mut().enumerate() {
            if joins.contains(&at) {
                from.clear();
            }
            let root = |e: &Expr<Name>| match e {
                Expr::Id(v) if roots.contains(v) => Some(*v),
                Expr::Id(v) => from.get(v).copied(),
                _ => None,
            };
            let (dst, alias) = match &*instr {
                Instr::Decl(id, ..) | Instr::Monomorphize(id, ..) => (*id, None),
                Instr::Init(id, _, e, _) => (*id, root(e)),
                Instr::Copy(Loc::Id(id), e, _) => (*id, root(e)),
                Instr::Call(dst, _, id, args, loc) => {
                    let result = dst.id();
                    if (access.contains(id) && args.len() == 2)
                        || (storage_update.contains(id) && args.len() == 3)
                    {
                        let source = root(&args[0]).map(Expr::Ref).unwrap_or(Expr::Unit);
                        let mut measured = args.clone();
                        measured.extend([Expr::Ref(marker), Expr::Ref(*id), source]);
                        let op = match (storage, formal_storage) {
                            (true, true) => indexed::<true, true>,
                            (true, false) => indexed::<true, false>,
                            (false, _) => indexed::<false, false>,
                        };
                        *instr = Instr::PrimopVariadic(dst.clone(), op, measured, *loc);
                    }
                    (result, None)
                }
                Instr::Copy(dst, ..)
                | Instr::PrimopReset(dst, ..)
                | Instr::PrimopUnary(dst, ..)
                | Instr::PrimopBinary(dst, ..)
                | Instr::PrimopVariadic(dst, ..) => (dst.id(), None),
                _ => {
                    from.clear();
                    continue;
                }
            };
            from.remove(&dst);
            if let Some(src) = alias {
                from.insert(dst, src);
            }
        }
    }
}

// Keep the original operation, its evaluated index and the actual item on
// the Isla trace. An update is a computation, not a register commit.
fn indexed<const STORAGE: bool, const FORMAL: bool>(
    mut args: Vec<Val<B129>>,
    solver: &mut Solver<B129>,
    frame: &mut LocalFrame<B129>,
    loc: SourceLoc,
) -> Result<Val<B129>, ExecError> {
    let (Some(source), Some(prim), Some(Val::Ref(marker))) = (args.pop(), args.pop(), args.pop())
    else {
        return Err(ExecError::Type(
            "invalid vector access instrumentation".into(),
            loc,
        ));
    };
    let index = args[1].clone();
    let update = args.get(2).cloned();
    let result = if update.is_some() {
        if FORMAL {
            formal_update(args, solver, frame, loc)
        } else if STORAGE {
            storage::write(args, solver, frame, loc)
        } else {
            isla_lib::primop::vector_update(args, solver, frame, loc)
        }
    } else {
        let mut iter = args.into_iter();
        let read = if FORMAL {
            formal_lookup
        } else if STORAGE {
            storage::read
        } else {
            lookup
        };
        read(iter.next().unwrap(), iter.next().unwrap(), solver, loc)
    }?;
    solver.add_event(Event::Abstract {
        name: marker,
        primitive: true,
        args: vec![prim, source, index, Val::Bool(update.is_some())],
        return_value: update.unwrap_or_else(|| result.clone()),
    });
    Ok(result)
}

fn formal_index(index: &Val<B129>, loc: SourceLoc) -> Result<Box<Exp<Sym>>, ExecError> {
    match *index {
        Val::I128(index) => Ok(Box::new(smt_i128(index))),
        Val::Symbolic(index) => Ok(Box::new(Exp::Var(index))),
        _ => Err(ExecError::Type("expected Sail storage index".into(), loc)),
    }
}

fn formal_lookup(
    vector: Val<B129>,
    index: Val<B129>,
    solver: &mut Solver<B129>,
    loc: SourceLoc,
) -> Result<Val<B129>, ExecError> {
    let Val::Symbolic(array) = vector else {
        return storage::read(vector, index, solver, loc);
    };
    let expression = Exp::Select(Box::new(Exp::Var(array)), formal_index(&index, loc)?);
    Ok(Val::Symbolic(solver.define_const(expression, loc)))
}

fn formal_update(
    args: Vec<Val<B129>>,
    solver: &mut Solver<B129>,
    frame: &mut LocalFrame<B129>,
    loc: SourceLoc,
) -> Result<Val<B129>, ExecError> {
    let [Val::Symbolic(array), index, value] = args.as_slice() else {
        return storage::write(args, solver, frame, loc);
    };
    let expression = Exp::Store(
        Box::new(Exp::Var(*array)),
        formal_index(index, loc)?,
        Box::new(smt_value(value, loc)?),
    );
    Ok(Val::Symbolic(solver.define_const(expression, loc)))
}

pub(super) fn lookup(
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
