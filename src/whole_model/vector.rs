//! Lower ordinary symbolic lookups to balanced selection trees and use an SMT
//! array for the free packet bytes at ranked entry and cutpoints.
use isla_lib::{
    bitvector::BV,
    bitvector::b129::B129,
    error::ExecError,
    executor::LocalFrame,
    ir::{Def, Instr, Name, Symtab, Ty, Val},
    primop::vector_update,
    primop_util::{smt_i128, smt_value},
    smt::{
        SmtResult, Solver, Sym,
        smtlib::{self, Exp, bits64},
    },
    source_loc::SourceLoc,
};
use std::collections::HashSet;

use super::{MAX_PACKET_LENGTH, storage};

pub(super) fn install(
    defs: &mut [Def<Name, B129>],
    array_packet: bool,
    formal_storage: bool,
    storage_consumers: &[Name],
) {
    let byte_vector =
        |ty: &Ty<Name>| matches!(ty, Ty::Vector(item) if matches!(item.as_ref(), Ty::Bits(8)));
    let mut byte_access = HashSet::new();
    let mut byte_update = HashSet::new();
    let mut storage_update = HashSet::new();
    let access: HashSet<Name> = defs
        .iter()
        .filter_map(|def| match def {
            Def::Extern(id, false, op, args, result)
                if op == "vector_access"
                    && matches!(args.first(), Some(Ty::Vector(_) | Ty::FixedVector(..))) =>
            {
                if array_packet
                    && matches!(args.as_slice(), [vector, Ty::I128] if byte_vector(vector))
                    && matches!(result, Ty::Bits(8))
                {
                    byte_access.insert(*id);
                }
                Some(*id)
            }
            Def::Extern(id, false, op, args, result) if op == "vector_update" => {
                if matches!(args.as_slice(), [Ty::Vector(item), Ty::I128, Ty::Bits(width)]
                    if matches!(item.as_ref(), Ty::Bits(bits) if bits == width))
                    && matches!(result, Ty::Vector(_))
                {
                    storage_update.insert(*id);
                }
                if array_packet
                    && matches!(args.as_slice(), [vector, Ty::I128, Ty::Bits(8)]
                        if byte_vector(vector))
                    && byte_vector(result)
                {
                    byte_update.insert(*id);
                }
                None
            }
            _ => None,
        })
        .collect();
    for def in defs {
        let storage = matches!(def, Def::Fn(name, ..) if storage_consumers.contains(name));
        let (Def::Fn(_, _, instrs) | Def::Let(_, instrs) | Def::Register(_, _, instrs)) = def
        else {
            continue;
        };
        for instr in instrs {
            if let Instr::Call(dst, _, id, args, loc) = instr {
                if access.contains(id)
                    && let [vec, index] = args.as_slice()
                {
                    let op = match (byte_access.contains(id), storage) {
                        (true, true) => packet_lookup::<true>,
                        (true, false) => packet_lookup::<false>,
                        (false, true) if formal_storage => formal_lookup,
                        (false, true) => storage::read,
                        (false, false) => lookup,
                    };
                    *instr = Instr::PrimopBinary(dst.clone(), op, vec.clone(), index.clone(), *loc);
                } else if byte_update.contains(id) {
                    let op = if storage {
                        packet_update::<true>
                    } else {
                        packet_update::<false>
                    };
                    *instr = Instr::PrimopVariadic(dst.clone(), op, args.clone(), *loc);
                } else if storage && storage_update.contains(id) {
                    let op = if formal_storage {
                        formal_update
                    } else {
                        storage::write
                    };
                    *instr = Instr::PrimopVariadic(dst.clone(), op, args.clone(), *loc);
                }
            }
        }
    }
}

/// Only the fixed XDP relation uses the entry's business-key index. The
/// unmodified Sail call remains the physical lookup for direct execution.
pub(super) fn install_hash_lookup(
    defs: &mut [Def<Name, B129>],
    symbols: &Symtab<'_>,
) -> Result<(), String> {
    let lookup = symbols
        .get("zxdp_lookup_hash")
        .ok_or("model lacks xdp_lookup_hash")?;
    for def in defs {
        if let Def::Fn(_, _, instructions) = def {
            for instruction in instructions {
                if let Instr::Call(dst, _, id, args, loc) = instruction
                    && *id == lookup
                    && args.len() == 3
                {
                    *instruction =
                        Instr::PrimopVariadic(dst.clone(), hash_lookup, args.clone(), *loc);
                    return Ok(());
                }
            }
        }
    }
    Err("model lacks the XDP hash lookup call".into())
}

fn hash_lookup(
    args: Vec<Val<B129>>,
    solver: &mut Solver<B129>,
    _frame: &mut LocalFrame<B129>,
    loc: SourceLoc,
) -> Result<Val<B129>, ExecError> {
    let [key, Val::Symbolic(base), Val::Symbolic(filled)] = args.as_slice() else {
        return Err(ExecError::Type(
            "expected the XDP hash index and key".into(),
            loc,
        ));
    };
    let key = crate::relation::value_smt(key).map_err(|err| ExecError::Type(err, loc))?;
    let index = Box::new(Exp::Concat(Box::new(bits64(1, 1)), Box::new(key)));
    let original = Exp::Select(Box::new(Exp::Var(*base)), index.clone());
    let updated = Exp::Select(Box::new(Exp::Var(*filled)), index);
    Ok(Val::Symbolic(solver.define_const(
        Exp::Bvxor(Box::new(updated), Box::new(original)),
        loc,
    )))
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

/// Only ranked execution of the reviewed IR installs an array symbol in the
/// packet register. Its finite projection has exactly the free bytes of the
/// original packet vector. All other vectors retain their normal representation.
pub(super) fn arbitrary_packet(solver: &mut Solver<B129>) -> Val<B129> {
    use smtlib::Ty::{Array, BitVec};
    Val::Symbolic(solver.declare_const(
        Array(Box::new(BitVec(128)), Box::new(BitVec(8))),
        SourceLoc::unknown(),
    ))
}

fn packet_index(
    index: &Val<B129>,
    solver: &mut Solver<B129>,
    loc: SourceLoc,
) -> Result<Box<Exp<Sym>>, ExecError> {
    let limit = MAX_PACKET_LENGTH as u64;
    match *index {
        Val::I128(i) if (0..i128::from(limit)).contains(&i) => Ok(Box::new(bits64(i as u64, 128))),
        Val::I128(_) => Err(ExecError::OutOfBounds("packet vector index")),
        Val::Symbolic(i) if solver.length(i) == Some(128) => {
            let index = Box::new(Exp::Var(i));
            // The original Sail guards must imply the finite vector bound.
            // Check the implication without adding a new path assumption.
            let invalid = Exp::Bvuge(index.clone(), Box::new(bits64(limit, 128)));
            match solver.check_sat_with(&invalid, loc) {
                SmtResult::Unsat => Ok(index),
                SmtResult::Sat => Err(ExecError::OutOfBounds("packet vector index")),
                SmtResult::Unknown => Err(ExecError::Z3Unknown),
            }
        }
        _ => Err(ExecError::Type(
            "expected 128-bit Sail packet index".into(),
            loc,
        )),
    }
}

fn packet_lookup<const LOCALIZE: bool>(
    vec: Val<B129>,
    index: Val<B129>,
    solver: &mut Solver<B129>,
    loc: SourceLoc,
) -> Result<Val<B129>, ExecError> {
    let Val::Symbolic(array) = vec else {
        return if LOCALIZE {
            storage::read(vec, index, solver, loc)
        } else {
            lookup(vec, index, solver, loc)
        };
    };
    let index = array_index::<LOCALIZE>(&index, solver, loc)?;
    Ok(Val::Symbolic(solver.define_const(
        Exp::Select(Box::new(Exp::Var(array)), index),
        loc,
    )))
}

fn packet_update<const LOCALIZE: bool>(
    args: Vec<Val<B129>>,
    solver: &mut Solver<B129>,
    frame: &mut LocalFrame<B129>,
    loc: SourceLoc,
) -> Result<Val<B129>, ExecError> {
    let [Val::Symbolic(array), index, byte] = args.as_slice() else {
        return if LOCALIZE {
            storage::write(args, solver, frame, loc)
        } else {
            vector_update(args, solver, frame, loc)
        };
    };
    let index = array_index::<LOCALIZE>(index, solver, loc)?;
    if !match byte {
        Val::Bits(bits) => bits.len() == 8,
        Val::Symbolic(sym) => solver.length(*sym) == Some(8),
        _ => false,
    } {
        return Err(ExecError::Type(
            "expected 8-bit Sail packet value".into(),
            loc,
        ));
    }
    let byte = smt_value(byte, loc)?;
    Ok(Val::Symbolic(solver.define_const(
        Exp::Store(Box::new(Exp::Var(*array)), index, Box::new(byte)),
        loc,
    )))
}

fn array_index<const LOCALIZE: bool>(
    value: &Val<B129>,
    solver: &mut Solver<B129>,
    loc: SourceLoc,
) -> Result<Box<Exp<Sym>>, ExecError> {
    let index = packet_index(value, solver, loc)?;
    if LOCALIZE && let Some(offset) = storage::register(solver, value, MAX_PACKET_LENGTH) {
        return Ok(Box::new(bits64(offset as u64, 128)));
    }
    Ok(index)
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

#[cfg(test)]
mod tests {
    use super::*;
    use isla_lib::{primop_util::smt_i128, smt};

    #[test]
    fn ranked_packet_keeps_the_array_and_localizes_entailed_indices() {
        let loc = SourceLoc::unknown();
        let ctx = smt::Context::new(smt::Config::new());
        let mut solver = Solver::new(&ctx);
        let index = solver.declare_const(smtlib::Ty::BitVec(128), loc);
        solver.assert(Exp::Bvult(
            Box::new(Exp::Var(index)),
            Box::new(bits64(4, 128)),
        ));
        let value = Val::Symbolic(index);
        assert_eq!(
            *array_index::<true>(&value, &mut solver, loc).unwrap(),
            Exp::Var(index)
        );
        solver.assert_eq(Exp::Var(index), bits64(3, 128));
        assert_eq!(
            *array_index::<true>(&value, &mut solver, loc).unwrap(),
            bits64(3, 128)
        );
        assert_eq!(
            *array_index::<false>(&value, &mut solver, loc).unwrap(),
            Exp::Var(index)
        );
    }

    #[test]
    fn packet_array_rejects_indices_outside_the_sail_vector() {
        let loc = SourceLoc::unknown();
        let ctx = smt::Context::new(smt::Config::new());
        let mut solver = Solver::new(&ctx);
        let packet = arbitrary_packet(&mut solver);
        let index = solver.declare_const(smtlib::Ty::BitVec(128), loc);
        for bad in [-1, MAX_PACKET_LENGTH as i128, (1i128 << 64) + 7] {
            let bad = Val::Symbolic(solver.define_const(smt_i128(bad), loc));
            assert!(matches!(
                packet_lookup::<true>(packet.clone(), bad, &mut solver, loc),
                Err(ExecError::OutOfBounds(_))
            ));
        }
        assert!(matches!(
            packet_lookup::<true>(packet, Val::Symbolic(index), &mut solver, loc),
            Err(ExecError::OutOfBounds(_))
        ));
        assert_eq!(solver.check_sat(loc), SmtResult::Sat);
    }
}
