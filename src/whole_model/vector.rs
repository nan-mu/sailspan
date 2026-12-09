//! Lower ordinary symbolic lookups to balanced selection trees and use an SMT
//! array for the free packet bytes at ranked entry and cutpoints.
use isla_lib::{
    bitvector::BV,
    bitvector::b129::B129,
    error::ExecError,
    executor::LocalFrame,
    ir::{Def, Instr, Name, Ty, Val},
    primop::vector_update,
    primop_util::smt_value,
    smt::{
        SmtResult, Solver, Sym,
        smtlib::{self, Exp, bits64},
    },
    source_loc::SourceLoc,
};
use std::collections::HashSet;

use super::MAX_PACKET_LENGTH;

pub(super) fn install<const CHECK_BOUNDS: bool>(defs: &mut [Def<Name, B129>], array_packet: bool) {
    let byte_vector =
        |ty: &Ty<Name>| matches!(ty, Ty::Vector(item) if matches!(item.as_ref(), Ty::Bits(8)));
    let mut byte_access = HashSet::new();
    let mut vector_updates = HashSet::new();
    let mut byte_update = HashSet::new();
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
            Def::Extern(id, false, op, args, result)
                if array_packet
                    && op == "vector_update"
                    && matches!(args.as_slice(), [vector, Ty::I128, Ty::Bits(8)]
                        if byte_vector(vector))
                    && byte_vector(result) =>
            {
                byte_update.insert(*id);
                None
            }
            Def::Extern(id, false, op, args, _)
                if CHECK_BOUNDS
                    && op == "vector_update"
                    && matches!(args.first(), Some(Ty::Vector(_) | Ty::FixedVector(..))) =>
            {
                vector_updates.insert(*id);
                None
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
            if let Instr::Call(dst, _, id, args, loc) = instr {
                if access.contains(id)
                    && let [vec, index] = args.as_slice()
                {
                    let op = if byte_access.contains(id) {
                        packet_lookup::<CHECK_BOUNDS>
                    } else {
                        lookup::<CHECK_BOUNDS>
                    };
                    *instr = Instr::PrimopBinary(dst.clone(), op, vec.clone(), index.clone(), *loc);
                } else if byte_update.contains(id) {
                    *instr = Instr::PrimopVariadic(
                        dst.clone(),
                        packet_update::<CHECK_BOUNDS>,
                        args.clone(),
                        *loc,
                    );
                } else if vector_updates.contains(id) {
                    *instr = Instr::PrimopVariadic(dst.clone(), checked_update, args.clone(), *loc);
                }
            }
        }
    }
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

fn bounded_index(
    extent: usize,
    index: &Val<B129>,
    solver: &mut Solver<B129>,
    loc: SourceLoc,
) -> Result<Box<Exp<Sym>>, ExecError> {
    let limit = extent as u64;
    match *index {
        Val::I128(i) if (0..i128::from(limit)).contains(&i) => Ok(Box::new(bits64(i as u64, 128))),
        Val::I128(_) => Err(ExecError::OutOfBounds("Sail vector index")),
        Val::Symbolic(i) if solver.length(i) == Some(128) => {
            let index = Box::new(Exp::Var(i));
            // The original Sail guards must imply the finite vector bound.
            // Check the implication without adding a new path assumption.
            let invalid = Exp::Bvuge(index.clone(), Box::new(bits64(limit, 128)));
            match solver.check_sat_with(&invalid, loc) {
                SmtResult::Unsat => Ok(index),
                SmtResult::Sat => Err(ExecError::OutOfBounds("Sail vector index")),
                SmtResult::Unknown => Err(ExecError::Z3Unknown),
            }
        }
        _ => Err(ExecError::Type(
            "expected 128-bit Sail vector index".into(),
            loc,
        )),
    }
}

fn packet_lookup<const CHECK_BOUNDS: bool>(
    vec: Val<B129>,
    index: Val<B129>,
    solver: &mut Solver<B129>,
    loc: SourceLoc,
) -> Result<Val<B129>, ExecError> {
    let Val::Symbolic(array) = vec else {
        return lookup::<CHECK_BOUNDS>(vec, index, solver, loc);
    };
    let index = bounded_index(MAX_PACKET_LENGTH, &index, solver, loc)?;
    Ok(Val::Symbolic(solver.define_const(
        Exp::Select(Box::new(Exp::Var(array)), index),
        loc,
    )))
}

fn packet_update<const CHECK_BOUNDS: bool>(
    args: Vec<Val<B129>>,
    solver: &mut Solver<B129>,
    frame: &mut LocalFrame<B129>,
    loc: SourceLoc,
) -> Result<Val<B129>, ExecError> {
    let [Val::Symbolic(array), index, byte] = args.as_slice() else {
        if CHECK_BOUNDS {
            return checked_update(args, solver, frame, loc);
        }
        return vector_update(args, solver, frame, loc);
    };
    let index = bounded_index(MAX_PACKET_LENGTH, index, solver, loc)?;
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

fn checked_update(
    args: Vec<Val<B129>>,
    solver: &mut Solver<B129>,
    frame: &mut LocalFrame<B129>,
    loc: SourceLoc,
) -> Result<Val<B129>, ExecError> {
    let [Val::Vector(values), index, _] = args.as_slice() else {
        return Err(ExecError::Type(
            "expected finite Sail vector update".into(),
            loc,
        ));
    };
    bounded_index(values.len(), index, solver, loc)?;
    vector_update(args, solver, frame, loc)
}

fn lookup<const CHECK_BOUNDS: bool>(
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
            if CHECK_BOUNDS {
                bounded_index(values.len(), &Val::Symbolic(index), solver, loc)?;
            }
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
        // A finite vector lookup has a total SMT fallback. That fallback
        // cannot establish the behavior of an out-of-range Sail index.
        let vector = Val::Vector(vec![Val::Bits(B129::new(42, 8))]);
        assert!(matches!(
            lookup::<true>(vector.clone(), Val::Symbolic(index), &mut solver, loc),
            Err(ExecError::OutOfBounds(_))
        ));
        solver.assert(Exp::Eq(Box::new(Exp::Var(index)), Box::new(bits64(0, 128))));
        assert!(lookup::<true>(vector, Val::Symbolic(index), &mut solver, loc).is_ok());
        assert_eq!(solver.check_sat(loc), SmtResult::Sat);
    }
}
