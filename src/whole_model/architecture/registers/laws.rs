//! Check numbered reads, writes and platform effects against the actual
//! accessor bodies. This code does not select their implementation storage.
use super::*;
use isla_lib::{
    executor::{freeze_frame, unfreeze_frame},
    smt::SmtResult,
};

pub(super) fn check<'ir>(
    state: &State<'ir>,
    before: &Frame<'ir>,
    cp: &Checkpoint<B129>,
    new: &Value,
    table: &AccessTable,
) -> Result<(), String> {
    let (count, width) = params(table.isa);
    if table.digest != table.isa.model_sha256() {
        return Err("stale register access table".into());
    }
    if table.gprs().len() != count {
        return Err("incomplete GPR domain".into());
    }
    for index in 0..count {
        let item = &table.gprs()[index];
        if item.index != index
            || item.width != width
            || item.model != table.model
            || !matches!(
                (table.isa, index, item.write, item.transfer),
                (Isa::Rv32, 0, GprWrite::Ignored, None)
                    | (
                        Isa::Rv32,
                        1..=31,
                        GprWrite::Direct,
                        Some(Transport::InitialAndMirrored)
                    )
                    | (
                        Isa::Ebpf,
                        10,
                        GprWrite::ReadOnlyDuringExecution,
                        Some(Transport::LoadSave)
                    )
                    | (
                        Isa::Ebpf,
                        0..=9,
                        GprWrite::Direct,
                        Some(Transport::LoadSave)
                    )
            )
        {
            return Err(format!("invalid GPR slot {index}"));
        }
        let (read, _, _) = call(state, before, cp, "rX", &[Value::I64(index as i64)])?;
        let expected = match item.root {
            Some(id) => reg(before, id).ok_or("missing register")?.clone(),
            None => bv(0, 32),
        };
        if read != expected {
            return Err(format!(
                "GPR {index} read does not match the proposed location"
            ));
        }
        for active in [false, true] {
            let mut src = unfreeze_frame(&freeze_frame(before));
            let dirty_width = if table.isa == Isa::Ebpf { 16 } else { 32 };
            let mask = (1u64 << dirty_width) - 1;
            src.regs_mut()
                .assign(table.observe, Value::Bool(active), state);
            src.regs_mut()
                .assign(table.dirty, bv(mask, dirty_width), state);
            if active {
                // With a clean source the read has no side effects. A
                // clobbered source is observable through the validity flag,
                // never by changing the bits returned by the accessor.
                for invalid in [false, true] {
                    if invalid && item.root.is_none() {
                        continue;
                    }
                    let mut read_start = unfreeze_frame(&freeze_frame(&src));
                    read_start.regs_mut().assign(
                        table.dirty,
                        bv(if invalid { 1 << index } else { 0 }, dirty_width),
                        state,
                    );
                    let (value, post, _) =
                        call(state, &read_start, cp, "rX", &[Value::I64(index as i64)])?;
                    if value != expected
                        || post.get_exception().is_some()
                        || state.registers.keys().any(|&r| {
                            let flag = Value::Bool(invalid);
                            let want = if r == table.dirty_read {
                                Some(&flag)
                            } else {
                                reg(&read_start, r)
                            };
                            reg(&post, r) != want
                        })
                    {
                        return Err(format!(
                            "incorrect observed GPR read {index}, invalid={invalid}"
                        ));
                    }
                }
            }
            let reject = active && item.write == GprWrite::ReadOnlyDuringExecution;
            let (_, after, path) = call(
                state,
                &src,
                cp,
                "wX",
                &[Value::I64(index as i64), new.clone()],
            )?;
            let exception = after.get_exception();
            if reject {
                let stop = name(state, "Xdp_stop")?;
                if !matches!(exception,Some((Value::Ctor(id,why),_)) if *id==stop && as_u64(why)==Some(0x12))
                {
                    return Err(
                        "instruction write to frame pointer did not raise Xdp_stop(0x12)".into(),
                    );
                }
            } else if exception.is_some() {
                return Err(format!("unexpected exception writing GPR {index}"));
            }
            let written = active && !reject && item.root.is_some();
            for &r in state.registers.keys() {
                let value = reg(&after, r);
                if Some(r) == item.root && !reject {
                    if value != Some(new) {
                        return Err(format!("GPR {index} write missed its target"));
                    }
                } else if written && r == table.dirty {
                    if value != Some(&bv(mask & !(1 << index), dirty_width)) {
                        return Err(format!("incorrect validity update at {index}"));
                    }
                } else if written && Some(r) == table.link && index == 1 {
                    if value != Some(&Value::Bool(true)) {
                        return Err("link callback did not fire".into());
                    }
                } else if written && r == table.bank && table.isa == Isa::Rv32 {
                    check_mirror(reg(&src, r), value, &path, index, new)?;
                } else if value != reg(&src, r) {
                    return Err(format!(
                        "GPR {index} write changed another declaration {r:?} in active={active}"
                    ));
                }
            }
        }
    }
    if table.isa == Isa::Ebpf {
        check_transfer(state, before, cp, table, new)?;
    }
    Ok(())
}

fn check_mirror(
    before: Option<&Value>,
    after: Option<&Value>,
    cp: &Checkpoint<B129>,
    index: usize,
    new: &Value,
) -> Result<(), String> {
    let (Some(Value::Vector(a)), Some(Value::Vector(b))) = (before, after) else {
        return Err("invalid mirror".into());
    };
    if b.len() != a.len() || b.iter().enumerate().any(|(i, v)| i != index && v != &a[i]) {
        return Err(format!("mirror write outside slot {index}"));
    }
    let term = crate::relation::value_smt(&b[index])?;
    let expect = Exp::ZeroExtend(32, crate::relation::value_smt(new)?.into());
    let ctx = smt::Context::new(smt::Config::new());
    let mut solver = Solver::from_checkpoint(&ctx, cp.clone());
    let loc = SourceLoc::unknown();
    if solver.check_sat(loc) != SmtResult::Sat
        || solver.check_sat_with(&Exp::Neq(term.into(), expect.into()), loc) != SmtResult::Unsat
    {
        return Err(format!("unproved mirror extension for GPR {index}"));
    }
    Ok(())
}

fn check_transfer<'a>(
    shared: &State<'a>,
    frame: &Frame<'a>,
    cp: &Checkpoint<B129>,
    table: &AccessTable,
    next: &Value,
) -> Result<(), String> {
    let mut base = unfreeze_frame(&freeze_frame(frame));
    base.regs_mut()
        .assign(name(shared, "xdp_pc")?, bv(0, 64), shared);
    let Some(Value::Vector(inputs)) = reg(&base, table.bank) else {
        return Err("missing bank".into());
    };
    let (_, mut loaded, point) = call(shared, &base, cp, "load_ebpf_state", &[Value::Unit])?;
    for rule in table.gprs() {
        let root = rule.root.ok_or("missing direct GPR")?;
        if reg(&loaded, root) != Some(&inputs[rule.index])
            || reg(&loaded, table.bank) != reg(&base, table.bank)
        {
            return Err(format!("load mismatch at GPR {}", rule.index));
        }
    }
    loaded
        .regs_mut()
        .assign(table.observe, Value::Bool(true), shared);
    loaded.regs_mut().assign(table.dirty, bv(0, 16), shared);
    let (_, mut mid, point) = call(
        shared,
        &loaded,
        &point,
        "wX",
        &[Value::I64(6), next.clone()],
    )?;
    let six = table
        .gpr(6)
        .and_then(|r| r.root)
        .ok_or("missing execution GPR 6")?;
    if reg(&mid, six) != Some(next) || reg(&mid, table.bank) != reg(&base, table.bank) {
        return Err("execution mutated transfer slots".into());
    }
    mid.regs_mut()
        .assign(table.observe, Value::Bool(false), shared);
    let (_, saved, _) = call(shared, &mid, &point, "save_ebpf_state", &[Value::Unit])?;
    let Some(Value::Vector(out)) = reg(&saved, table.bank) else {
        return Err("missing saved bank".into());
    };
    for (i, x) in out.iter().enumerate() {
        let want = if i == 6 { next } else { &inputs[i] };
        if x != want {
            return Err(format!("save mismatch at GPR {i}"));
        }
    }
    // Independently vary every physical input to save. A no-op save of
    // any untouched transport cell would otherwise agree after a load.
    let mut varied = unfreeze_frame(&freeze_frame(&loaded));
    varied
        .regs_mut()
        .assign(table.observe, Value::Bool(false), shared);
    for rule in table.gprs() {
        let id = rule.root.ok_or("absent save operand")?;
        let prior = reg(&base, id).ok_or("absent initial GPR")?;
        varied.regs_mut().assign(id, prior.clone(), shared);
    }
    let (_, saved, _) = call(shared, &varied, &point, "save_ebpf_state", &[Value::Unit])?;
    let Some(Value::Vector(out)) = reg(&saved, table.bank) else {
        return Err("missing saved slots".into());
    };
    for rule in table.gprs() {
        let id = rule.root.ok_or("absent save operand")?;
        if out.get(rule.index) != reg(&base, id) || reg(&saved, id) != reg(&varied, id) {
            return Err(format!(
                "independent bank save mismatch at GPR {}",
                rule.index
            ));
        }
    }
    Ok(())
}

/// Use the actual initialization operation, without a program. A write to
/// the reserved x0 slot of the external vector is not a physical x0 write.
pub(super) fn check_import(model: &Initialized<B129>, table: &AccessTable) -> Result<(), String> {
    use crate::relation::value_smt;
    let state = &model.shared_state;
    let entry = name(state, "xdp_initialize")?;
    let (args, ty, body) = state
        .functions
        .get(&entry)
        .ok_or("no initial state operation")?;
    let mut base = Frame::new(entry, args, ty, None, body);
    base.add_regs(&model.regs).add_lets(&model.lets);
    let ctx = smt::Context::new(smt::Config::new());
    let mut solver = Solver::new(&ctx);
    let loc = SourceLoc::unknown();
    let slots: Vec<_> = (0..32)
        .map(|_| Value::Symbolic(solver.declare_const(Ty::BitVec(64), loc)))
        .collect();
    base.regs_mut()
        .assign(table.bank, Value::Vector(slots.clone()), state);
    base.regs_mut()
        .assign(name(state, "xdp_pc")?, bv(0, 64), state);
    let (ok, after, point) = call(
        state,
        &base,
        &smt::checkpoint(&mut solver),
        "xdp_initialize",
        &[bv(1, 8)],
    )?;
    if ok != Value::Bool(true)
        || after.get_exception().is_some()
        || reg(&base, table.bank) != reg(&after, table.bank)
    {
        return Err("RV32 initialization did not preserve its external bank".into());
    }
    let mut wrong = Exp::Bool(false);
    for r in table.gprs() {
        let Some(id) = r.root else {
            continue;
        };
        let actual = value_smt(reg(&after, id).ok_or("missing RV32 initial value")?)?;
        let want = Exp::Extract(31, 0, value_smt(&slots[r.index])?.into());
        wrong = Exp::Or(wrong.into(), Exp::Neq(actual.into(), want.into()).into());
    }
    let ctx = smt::Context::new(smt::Config::new());
    let mut solver = Solver::from_checkpoint(&ctx, point);
    if solver.check_sat(loc) != SmtResult::Sat
        || solver.check_sat_with(&wrong, loc) != SmtResult::Unsat
    {
        return Err("unproved RV32 bank import".into());
    }
    Ok(())
}
