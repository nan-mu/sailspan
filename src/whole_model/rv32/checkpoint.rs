//! Extend an Isla checkpoint with just the live events of one instruction.
//! Its inherited trace stays shared with the incoming checkpoint.
use super::*;
use crate::whole_model::fresh_domains::constructor_domain;
use isla_lib::smt::{Sym, smtlib::Ty};
use std::collections::HashSet;

/// Compact the initializer once. Register initialization is machine state,
/// not a sequence of instruction accesses.
pub(in crate::whole_model) fn entry<'ir>(
    shared: &State<'ir>,
    inputs: &Inputs,
    frame: &mut Frame<'ir>,
    checkpoint: Checkpoint<B129>,
) -> Result<Checkpoint<B129>, String> {
    let ctx = smt::Context::new(smt::Config::new());
    let mut solver = Solver::from_checkpoint(&ctx, checkpoint);
    // Resolve model-defined lazy hardware state once in the entry scope.
    // A first fetch and a later fault must see the same hardware, even when
    // their templates were compiled independently.
    for register in ["pmpaddr_n", "medeleg", "hedeleg"] {
        frame
            .regs_mut()
            .get(
                name(shared, register)?,
                shared,
                &mut solver,
                SourceLoc::unknown(),
            )
            .map_err(|e| e.to_string())?
            .ok_or_else(|| format!("missing hardware state {register}"))?;
    }
    let next = solver.fresh();
    // Replaying enum declarations requires a fresh Z3 namespace.
    let compact_ctx = smt::Context::new(smt::Config::new());
    let mut reduced = Solver::new(&compact_ctx);
    let mut events = solver.trace().to_vec();
    events.retain(|e| matches!(e, Event::Smt(..)));
    append(&mut reduced, events, Some(frame), inputs, next);
    Ok(smt::checkpoint(&mut reduced))
}

/// Compact the initial solver before the first machine step.
fn append(
    solver: &mut Solver<B129>,
    events: Vec<&Event<B129>>,
    frame: Option<&Frame>,
    inputs: &Inputs,
    next: Sym,
) {
    for event in rooted(events, frame, inputs, |_| true) {
        solver.add_event(event.clone());
    }
    while solver.fresh() != next {}
}

/// Trace only the model's own register and ABI identities. All definitions
/// used at an intermediate write remain live even when later overwritten.
pub(in crate::whole_model) fn live_events<'a>(
    access: &crate::whole_model::AccessTable,
    events: Vec<&'a Event<B129>>,
    frame: Option<&Frame>,
    inputs: &Inputs,
) -> Vec<&'a Event<B129>> {
    let mut active = false;
    rooted(events, frame, inputs, |e| match e {
        Event::WriteReg(id, _, Value::Bool(v)) if *id == access.observe => {
            active = *v;
            false
        }
        Event::WriteReg(id, ..) if access.ports.retained.contains(id) => true,
        Event::ReadReg(id, ..) | Event::WriteReg(id, ..) => {
            active && access.gpr_at(access.model, *id).is_some()
        }
        _ => false,
    })
}

fn rooted<'a>(
    mut events: Vec<&'a Event<B129>>,
    frame: Option<&Frame>,
    inputs: &Inputs,
    mut keep: impl FnMut(&'a Event<B129>) -> bool,
) -> Vec<&'a Event<B129>> {
    let mut live = Default::default();
    if let Some(frame) = frame {
        frame.collect_symbolic_variables(&mut live);
    }
    live.extend(inputs.values().copied());
    let mut tags = HashSet::new();
    let mut domains = HashSet::new();
    events.reverse();
    events.retain(|&event| {
        match event {
            Event::Smt(Def::DeclareConst(id, Ty::BitVec(32)), ..) => {
                tags.insert(*id);
            }
            Event::Smt(Def::Assert(exp), ..) => {
                // Isolated existential union tags with one nonempty
                // domain can disappear. Intersections must remain.
                if let Some(tag) = constructor_domain(exp)
                    && tags.contains(&tag)
                    && domains.insert(tag)
                {
                    return true;
                }
                exp.collect_variables(&mut live);
            }
            Event::Smt(..) => (),
            Event::ReadMem { .. } | Event::WriteMem { .. } => {
                event.collect_memory_symbolic_variables(&mut live);
            }
            Event::Fork(_, sym, ..) => {
                live.insert(*sym);
            }
            Event::ReadReg(_, _, v) | Event::WriteReg(_, _, v) if keep(event) => {
                v.collect_symbolic_variables(&mut live);
            }
            _ => return false,
        }
        true
    });
    for event in events.iter().rev() {
        if let Event::Smt(Def::DefineConst(id, exp), ..) = event
            && live.contains(id)
        {
            exp.collect_variables(&mut live);
        }
    }
    events.retain(|&event| match event {
        Event::Smt(Def::DeclareConst(id, _) | Def::DefineConst(id, _), ..) => live.contains(id),
        Event::Smt(Def::Assert(exp), ..) => {
            constructor_domain(exp).is_none_or(|tag| !domains.contains(&tag) || live.contains(&tag))
        }
        _ => true,
    });
    events
}

#[cfg(test)]
mod tests {
    use isla_lib::smt::SmtResult;
    use super::*;
    use isla_lib::smt::smtlib::Exp;
    use isla_lib::{
        ir::{self, Symtab},
        smt::{Sym, smtlib::bits64},
    };

    fn domain(tag: Sym, member: u64) -> Exp<Sym> {
        Exp::Or(
            Box::new(Exp::Eq(
                Box::new(Exp::Var(tag)),
                Box::new(bits64(member, 32)),
            )),
            Box::new(Exp::Bool(false)),
        )
    }

    #[test]
    fn keep_visible_terms_and_intersecting_domains() {
        let mut symbols = Symtab::new();
        let gpr = symbols.intern("zx10");
        let observe = symbols.intern("zrv32_observe_gprs");
        let frame = Frame::new(gpr, &[], &ir::Ty::Unit, None, &[]);
        let ctx = smt::Context::new(smt::Config::new());
        let mut solver = Solver::new(&ctx);
        let loc = SourceLoc::unknown();
        let [unused, input, source, repeated] =
            [(); 4].map(|_| solver.declare_const(Ty::BitVec(32), loc));
        for tag in [unused, input, source, repeated, repeated] {
            solver.assert(domain(tag, 1));
        }
        let visible = solver.define_const(Exp::Var(source), loc);
        solver.add_event(Event::WriteReg(observe, vec![], Value::Bool(true)));
        solver.add_event(Event::WriteReg(gpr, vec![], Value::Symbolic(visible)));
        let inputs = Inputs::from([("arg".into(), input)]);
        let next = solver.fresh();
        let mut reduced = Solver::new(&ctx);
        append(
            &mut reduced,
            solver.trace().to_vec(),
            Some(&frame),
            &inputs,
            next,
        );
        let checkpoint = smt::checkpoint(&mut reduced);
        let mut reduced = Solver::from_checkpoint(&ctx, checkpoint);
        assert_eq!(reduced.length(unused), None);
        assert_eq!(reduced.check_sat(loc), SmtResult::Sat);
        for tag in [input, visible, repeated] {
            assert_eq!(
                reduced.check_sat_with(&domain(tag, 2), loc),
                SmtResult::Unsat
            );
        }
        assert_eq!(reduced.fresh(), solver.fresh());
    }
}
