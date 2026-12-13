//! ABI operands for native blocks. The choice of address space belongs
//! to a particular operation, including two uses of the same register.
//! Isla forks on its formal selector. Forward application will only use
//! the arm admitted by the reaching provenance.
use super::*;
use crate::model::memory;
use crate::whole_model::ebpf::AccessRule;
use isla_lib::{
    error::ExecError,
    ir::{Exp, Instr, Loc, RETURN, Ty},
    smt::smtlib::{Def, Exp as E, Ty as S, bits64},
};

pub(super) fn assign(
    frame: &mut Frame<'_>,
    id: Name,
    value: Value,
    loc: SourceLoc,
) -> Result<(), ExecError> {
    let mut old = frame
        .regs()
        .iter()
        .find_map(|(&n, r)| (n == id).then(|| r.clone()))
        .ok_or_else(|| ExecError::Type("missing operand register".into(), loc))?;
    old.write(value);
    frame.regs_mut().insert_register(id, old);
    Ok(())
}

fn selector(helper: Value, solver: &mut Solver<B129>, loc: SourceLoc) -> Result<Value, ExecError> {
    let id = solver.declare_const(S::BitVec(8), loc);
    let eq = |n| E::Eq(E::Var(id).into(), bits64(n, 8).into());
    let mut domain = eq(if helper == Value::Bool(true) { 0 } else { 2 });
    for tag in [1, 3, 4, 5] {
        domain = E::Or(domain.into(), eq(tag).into());
    }
    solver.add_with_location(Def::Assert(domain), loc);
    Ok(Value::Symbolic(id))
}

fn install(
    args: Vec<Value>,
    solver: &mut Solver<B129>,
    frame: &mut Frame<'_>,
    loc: SourceLoc,
) -> Result<Value, ExecError> {
    let bad = || ExecError::Type("invalid native object selector".into(), loc);
    let [
        Value::Ref(mark),
        choice,
        Value::Ref(object),
        Value::Ref(pointer),
        arrays @ ..,
    ] = args.as_slice()
    else {
        return Err(bad());
    };
    let tag = as_u64(choice).ok_or_else(bad)?;
    assign(frame, *object, choice.clone(), loc)?;
    let mut record = vec![choice.clone()];
    if let Some(((_, width), _)) =
        memory::xdp_storage(tag).map_err(|why| ExecError::Type(why, loc))?
    {
        let Some([Value::Ref(array), Value::Ref(base)]) =
            arrays.as_chunks::<2>().0.get(tag as usize - 1)
        else {
            return Err(bad());
        };
        memory::install_version(frame, tag, *array, *base, width)
            .map_err(|why| ExecError::Type(why, loc))?;
        record.push(Value::Ref(*array));
        if tag == 5 {
            let ptr = Value::Symbolic(solver.declare_const(S::BitVec(64), loc));
            let key = Value::Symbolic(solver.declare_const(S::BitVec(32), loc));
            assign(frame, *pointer, ptr.clone(), loc)?;
            record.extend([ptr, key]);
        }
        record.push(reg(frame, *array).cloned().ok_or_else(bad)?);
    }
    solver.add_event(Event::Abstract {
        name: *mark,
        primitive: true,
        args: record,
        return_value: Value::Unit,
    });
    Ok(Value::Unit)
}

pub(super) fn prepare(
    ev: &Evaluator<'_, '_>,
    pc: u64,
    rule: Option<AccessRule>,
    code: &mut Vec<Instr<Name, B129>>,
) -> Result<(), String> {
    let loc = SourceLoc::unknown();
    match &ev.abi {
        abi::Abi::Typed(_) => {
            let Some(rule) = rule else { return Ok(()) };
            let mark = ev.bodies.selector;
            let mut args = vec![
                Exp::Ref(mark),
                Exp::Id(mark),
                Exp::Ref(name(ev.shared, "xdp_ebpf_object")?),
                Exp::Ref(name(ev.shared, "xdp_ebpf_map_pointer")?),
            ];
            for t in 1..=5 {
                let ((array, _), base) = memory::xdp_storage(t)?.ok_or("missing object")?;
                args.extend([
                    Exp::Ref(name(ev.shared, array)?),
                    Exp::Ref(name(ev.shared, base)?),
                ]);
            }
            code.push(Instr::PrimopUnary(
                Loc::Id(mark),
                selector,
                Exp::Bool(rule.direction == Direction::LookupKey),
                loc,
            ));
            code.push(Instr::Monomorphize(mark, Ty::Bits(8), loc));
            code.push(Instr::PrimopVariadic(Loc::Id(RETURN), install, args, loc));
        }
        abi::Abi::Registers(_) if !ev.image.zero_helper_calls.is_empty() => {
            for (label, at) in [
                ("rv32_zero_helper_site", pc),
                ("rv32_zero_helper_upper", pc + 4),
            ] {
                code.push(Instr::Copy(
                    Loc::Id(name(ev.shared, label)?),
                    Exp::Bool(ev.image.zero_helper_calls.contains(&at)),
                    loc,
                ));
            }
        }
        _ => {}
    }
    Ok(())
}
