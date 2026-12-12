//! Keep the solver prefix closed over both the live machine and its public trace.
use super::*;
use crate::whole_model::local::fresh_domains::constructor_domain;
use isla_lib::smt::{
    Event,
    smtlib::{Def, Ty},
};
use std::collections::HashSet;

fn projected(shared: &State, event: &Event<B129>) -> bool {
    match event {
        Event::ReadReg(id, ..) | Event::WriteReg(id, ..) => {
            let name = shared.symtab.to_str(*id);
            matches!(
                name,
                "zrv32_request_data"
                    | "zrv32_request_address"
                    | "zxdp_event"
                    | "zxdp_event2"
                    | "zxdp_helper_map_read"
                    | "zxdp_pc"
                    | "zxdp_helper_site"
                    | "zrv32_observe_gprs"
            ) || name
                .strip_prefix("zx")
                .is_some_and(|n| n.parse::<u8>().is_ok())
        }
        _ => false,
    }
}

/// Isla allocates fresh union tags even for temporary Jib values that never
/// reach a register. Replaying all their domains on each instruction can
/// dominate execution. Keep every live definition, input and assertion,
/// except isolated existential tags with a single nonempty domain.
pub(super) fn compact(
    shared: &State,
    inputs: &Inputs,
    frame: &Frame,
    solver: &mut Solver<B129>,
) -> Checkpoint<B129> {
    let next = solver.fresh();
    let events = live_events(shared, inputs, frame, solver.trace().to_vec());
    let ctx = smt::Context::new(smt::Config::new());
    let mut reduced = Solver::new(&ctx);
    for event in events.into_iter().rev() {
        reduced.add_event(event.clone());
    }
    // Replaying enum declarations consumes a subset of the old symbol IDs.
    // Preserve the original allocation frontier, including gaps left by DCE.
    while reduced.fresh() != next {}
    smt::checkpoint(&mut reduced)
}

/// Newest first, ending at the original entry. The frame must be the
/// version at the cut, before any later writes or assumptions.
pub(super) fn live_events<'a>(
    shared: &State,
    inputs: &Inputs,
    frame: &Frame,
    mut events: Vec<&'a Event<B129>>,
) -> Vec<&'a Event<B129>> {
    let mut live = Default::default();
    frame.collect_symbolic_variables(&mut live);
    live.extend(inputs.values().copied());
    let mut tags = HashSet::new();
    let mut domains = HashSet::new();
    for &event in events.iter().rev() {
        match event {
            Event::Smt(Def::DeclareConst(id, Ty::BitVec(32)), ..) => {
                tags.insert(*id);
            }
            Event::Smt(Def::Assert(exp), ..) => {
                if let Some(tag) = constructor_domain(exp)
                    && tags.contains(&tag)
                    && domains.insert(tag)
                {
                    continue;
                }
                exp.collect_variables(&mut live);
            }
            Event::ReadReg(_, _, value) | Event::WriteReg(_, _, value)
                if projected(shared, event) =>
            {
                value.collect_symbolic_variables(&mut live)
            }
            _ => {}
        }
    }
    // The stream is newest first. Traverse backwards before deciding which
    // domain assertions to keep, including dependencies through earlier defs.
    for &event in &events {
        if let Event::Smt(Def::DefineConst(id, exp), ..) = event
            && live.contains(id)
        {
            exp.collect_variables(&mut live);
        }
    }
    events.retain(|event| match event {
        Event::Smt(Def::DeclareConst(id, _) | Def::DefineConst(id, _), ..) => live.contains(id),
        Event::Smt(Def::Assert(exp), ..) => {
            constructor_domain(exp).is_none_or(|tag| !domains.contains(&tag) || live.contains(&tag))
        }
        Event::Smt(..) => true,
        _ => projected(shared, event),
    });
    events
}

#[cfg(test)]
mod tests {
    use super::*;
    use isla_lib::{
        ir::{self, IRTypeInfo, Symtab},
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
        let shared = State::new(
            symbols,
            &[],
            IRTypeInfo::new::<B129>(&[]),
            Default::default(),
            Default::default(),
            Default::default(),
            vec![],
            vec![],
            vec![],
        );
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
        solver.add_event(Event::WriteReg(gpr, vec![], Value::Symbolic(visible)));
        let inputs = Inputs::from([("arg".into(), input)]);
        let checkpoint = compact(&shared, &inputs, &frame, &mut solver);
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
