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

/// Identity of a typed GPR operand in this one local Isla run. The bank
/// check complements (but can never replace) the reaching write check.
struct Source<'a> {
    marker: Name,
    physical: Name,
    load: Name,
    call: Name,
    value: &'a Value,
}

impl<'a> Source<'a> {
    fn read(args: &[Value], frame: &'a Frame, loc: SourceLoc) -> Result<Option<Self>, ExecError> {
        let bad = || ExecError::Type("invalid source slot".into(), loc);
        let [
            Value::Ref(marker),
            Value::Bool(helper),
            Value::Ref(physical),
            Value::Ref(bank),
            Value::I64(index),
            Value::Ref(load),
            Value::Ref(call),
        ] = args
        else {
            return Err(bad());
        };
        if *helper {
            return Ok(None);
        }
        let Some(Value::Vector(slots)) = reg(frame, *bank) else {
            return Err(bad());
        };
        let value = slots.get(*index as usize).ok_or_else(bad)?;
        Ok(Some(Self {
            marker: *marker,
            physical: *physical,
            load: *load,
            call: *call,
            value,
        }))
    }

    /// Typed eBPF gives one authority to this definition. A successful
    /// access cannot convert the pointer to another object by adding an
    /// offset: Sail checks that offset against this object's bounds. Each
    /// access still performs those checks and reads the current array.
    fn previous<'s>(&self, solver: &'s Solver<B129>) -> Option<&'s [Value]> {
        let mut loading = false;
        for ev in solver.trace().to_vec() {
            match ev {
                Event::Function { name, call } if *name == self.load => loading = !*call,
                // A physical rewrite starts a new definition, even on a
                // same-value copy. Calls may invalidate the authority.
                Event::WriteReg(id, ..)
                    if *id == self.call || (!loading && *id == self.physical) =>
                {
                    return None;
                }
                Event::Abstract { name, args, .. } if *name == self.marker => {
                    let [_, Value::Ref(_), .., Value::Ref(root), v, _] = args.as_slice() else {
                        return None;
                    };
                    if self.physical == *root {
                        return (self.value == v).then_some(args.as_slice());
                    }
                }
                _ => (),
            }
        }
        None
    }
}

fn selector(
    args: Vec<Value>,
    solver: &mut Solver<B129>,
    frame: &mut Frame<'_>,
    loc: SourceLoc,
) -> Result<Value, ExecError> {
    let source = Source::read(&args, frame, loc)?;
    if let Some(prior) = source.as_ref().and_then(|s| s.previous(solver)) {
        return Ok(prior[0].clone());
    }
    let id = solver.declare_const(S::BitVec(8), loc);
    let eq = |n| E::Eq(E::Var(id).into(), bits64(n, 8).into());
    let mut domain = eq(if source.is_none() { 0 } else { 2 });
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
        Value::Ref(offset),
        arrays @ ..,
    ] = args.get(7..).ok_or_else(bad)?
    else {
        return Err(bad());
    };
    let tag = as_u64(choice).ok_or_else(bad)?;
    assign(frame, *object, choice.clone(), loc)?;
    let mut record = vec![choice.clone()];
    if let Some(((_, width), _)) =
        crate::whole_model::ebpf::storage::binding(tag).map_err(|why| ExecError::Type(why, loc))?
    {
        let Some([Value::Ref(array), Value::Ref(base)]) =
            arrays.as_chunks::<2>().0.get(tag as usize - 1)
        else {
            return Err(bad());
        };
        memory::install_version(frame, tag, *array, *base, *offset, width)
            .map_err(|why| ExecError::Type(why, loc))?;
        record.push(Value::Ref(*array));
        if tag == 5 {
            let (ptr, key) = match Source::read(&args[..7], frame, loc)?
                .and_then(|source| source.previous(solver))
            {
                Some([tag, _, ptr, key, ..]) if tag == choice => (ptr.clone(), key.clone()),
                Some(_) => return Err(bad()),
                None => (
                    Value::Symbolic(solver.declare_const(S::BitVec(64), loc)),
                    Value::Symbolic(solver.declare_const(S::BitVec(32), loc)),
                ),
            };
            assign(frame, *pointer, ptr.clone(), loc)?;
            record.extend([ptr, key]);
        }
        if let Some(source) = Source::read(&args[..7], frame, loc)? {
            record.extend([Value::Ref(source.physical), source.value.clone()]);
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
            let access = ev.declarations.checked()?;
            let root = access
                .gpr(rule.base_register)
                .and_then(|r| r.root)
                .ok_or("missing numbered source register")?;
            let origin = vec![
                Exp::Ref(mark),
                Exp::Bool(rule.direction == Direction::LookupKey),
                Exp::Ref(root),
                Exp::Ref(access.bank),
                Exp::I64(rule.base_register as i64),
                Exp::Ref(access.ports.load.ok_or("missing load transfer")?),
                Exp::Ref(name(ev.shared, "xdp_call_id")?),
            ];
            let mut args = origin.clone();
            args.extend([
                Exp::Ref(mark),
                Exp::Id(mark),
                Exp::Ref(name(ev.shared, "xdp_ebpf_object")?),
                Exp::Ref(name(ev.shared, "xdp_ebpf_map_pointer")?),
                Exp::Ref(name(ev.shared, "xdp_object_offset")?),
            ]);
            for t in 1..=5 {
                let ((array, _), base) =
                    crate::whole_model::ebpf::storage::binding(t)?.ok_or("missing object")?;
                args.extend([
                    Exp::Ref(name(ev.shared, array)?),
                    Exp::Ref(name(ev.shared, base)?),
                ]);
            }
            code.push(Instr::PrimopVariadic(Loc::Id(mark), selector, origin, loc));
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
