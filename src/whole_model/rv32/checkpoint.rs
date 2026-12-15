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
    append(shared, &mut reduced, events, Some(frame), inputs, next);
    Ok(smt::checkpoint(&mut reduced))
}

/// Newest first. At a marker only the preceding writes and assertions
/// are available. At retirement also retain the successor frame's roots.
pub(in crate::whole_model) fn append(
    shared: &State,
    solver: &mut Solver<B129>,
    events: Vec<&Event<B129>>,
    frame: Option<&Frame>,
    inputs: &Inputs,
    next: Sym,
) {
    append_with_roots(
        shared,
        solver,
        events,
        frame,
        inputs,
        next,
        std::iter::empty(),
    );
}

/// A marker can precede retirement. Keep every definition used by the
/// state *at that marker*, including store results overwritten later.
pub(super) fn append_with_roots<'v>(
    shared: &State,
    solver: &mut Solver<B129>,
    events: Vec<&Event<B129>>,
    frame: Option<&Frame>,
    inputs: &Inputs,
    next: Sym,
    roots: impl Iterator<Item = &'v Value>,
) {
    for event in rooted(shared, events, frame, inputs, roots, false) {
        solver.add_event(event.clone());
    }
    // Replaying enum declarations consumes a subset of the original IDs.
    // Preserve the allocator frontier, including gaps left by compaction.
    while solver.fresh() != next {}
}

/// In chronological order. Local compilation and live instruction
/// recording use the same root set and the same guard retention rule.
pub(in crate::whole_model) fn live_events<'a>(
    shared: &State,
    events: Vec<&'a Event<B129>>,
    frame: Option<&Frame>,
    inputs: &Inputs,
) -> Vec<&'a Event<B129>> {
    rooted(shared, events, frame, inputs, std::iter::empty(), true)
}

fn rooted<'a, 'v>(
    shared: &State,
    mut events: Vec<&'a Event<B129>>,
    frame: Option<&Frame>,
    inputs: &Inputs,
    roots: impl Iterator<Item = &'v Value>,
    compiling: bool,
) -> Vec<&'a Event<B129>> {
    let mut live = Default::default();
    if let Some(frame) = frame {
        frame.collect_symbolic_variables(&mut live);
    }
    live.extend(inputs.values().copied());
    for value in roots {
        value.collect_symbolic_variables(&mut live);
    }
    let mut tags = HashSet::new();
    let mut domains = HashSet::new();
    let mut active = false;
    let mut data = false;
    let mut dirty_read = false;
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
            Event::Fork(_, sym, ..) => {
                live.insert(*sym);
            }
            Event::WriteReg(id, _, v)
                if compiling
                    && matches!(
                        shared.symtab.to_str(*id),
                        "zrv32_dirty_read"
                            | "zrv32_data_seen"
                            | "zrv32_request_kind_reg"
                            | "zrv32_request_data"
                            | "zrv32_request_address"
                            | "zrv32_request_width"
                            | "zrv32_request_mask"
                            | "zxdp_event"
                            | "zxdp_event2"
                            | "zxdp_helper_site"
                            | "zxdp_helper_key"
                            | "zxdp_object"
                            | "zxdp_object_offset"
                            | "zxdp_packet"
                            | "zxdp_ctx_extra"
                            | "zxdp_stack"
                            | "zxdp_stack_initialized"
                            | "zxdp_map_values"
                            | "zxdp_last_map_key"
                            | "zxdp_last_map_ptr"
                            | "zxdp_last_map_hit"
                            | "zxdp_regs"
                            | "zrv32_dirty_gprs"
                            | "zrv32_dirty_stack_top"
                            | "zrv32_frame_top"
                            | "zrv32_frame_return"
                            | "zrv32_frame_known"
                    ) =>
            {
                v.collect_symbolic_variables(&mut live);
            }
            Event::WriteReg(id, _, Value::Bool(enabled))
                if shared.symtab.to_str(*id) == "zrv32_observe_gprs" =>
            {
                active = *enabled;
                return false;
            }
            Event::WriteReg(id, _, Value::Bool(dirty))
                if shared.symtab.to_str(*id) == "zrv32_dirty_read" =>
            {
                dirty_read = *dirty;
                return false;
            }
            Event::WriteReg(id, _, Value::Bool(seen))
                if shared.symtab.to_str(*id) == "zrv32_data_seen" =>
            {
                data = *seen;
                return false;
            }
            Event::ReadReg(id, _, value) | Event::WriteReg(id, _, value) => {
                let name = shared.symtab.to_str(*id);
                let gpr = active
                    && name
                        .strip_prefix("zx")
                        .is_some_and(|n| n.parse::<u8>().is_ok());
                let marker = !dirty_read
                    && matches!(event, Event::WriteReg(..))
                    && match name {
                        "zxdp_event" | "zxdp_event2" => {
                            !matches!(event_code(shared, value), Ok(0 | 5 | 6))
                        }
                        "zxdp_helper_site" | "zxdp_helper_key" => true,
                        "zxdp_pc" => as_u64(value).is_none(),
                        "zxdp_object_offset" => true,
                        "zrv32_request_address" | "zrv32_request_data" => data,
                        _ => false,
                    };
                if !gpr && !marker {
                    return false;
                }
                value.collect_symbolic_variables(&mut live);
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
    use super::*;
    use isla_lib::smt::smtlib::Exp;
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
        let observe = symbols.intern("zrv32_observe_gprs");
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
        solver.add_event(Event::WriteReg(observe, vec![], Value::Bool(true)));
        solver.add_event(Event::WriteReg(gpr, vec![], Value::Symbolic(visible)));
        let inputs = Inputs::from([("arg".into(), input)]);
        let next = solver.fresh();
        let mut reduced = Solver::new(&ctx);
        append(
            &shared,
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
