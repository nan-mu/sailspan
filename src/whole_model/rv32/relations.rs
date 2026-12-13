//! Native step relations for ordinary instructions and direct transfers.
//! Compile without a live arrival. The precondition includes
//! every specialized register read before its first write. Data accesses,
//! external actions and profiles outside that precondition use live Sail.
use super::*;
use crate::whole_model::{fresh_domains, local_relation::Slot};

use isla_lib::{
    executor::{freeze_frame, unfreeze_frame},
    ir::Name,
    smt::{Sym, smtlib::Ty},
};
use std::collections::BTreeSet;

use crate::whole_model::inference::{
    NativeCase, NativeExit, NativeRelation, Profile, SailInstruction,
};

// Shared only by local compilations in the current initialized model.
// No entry assertion, parameter binding or previous instruction is used.
pub(in crate::whole_model) struct Formals<'ir> {
    frame: Frame<'ir>,
    start: Checkpoint<B129>,
    slots: BTreeMap<Slot, Sym>,
    lazy: BTreeSet<Name>,
}

impl<'ir> Formals<'ir> {
    pub fn new(
        engine: &Engine<'_, 'ir>,
        entry: &Frame<'ir>,
        initial: &Checkpoint<B129>,
    ) -> Result<Self, String> {
        let shared = engine.shared;
        let mut frame = unfreeze_frame(&freeze_frame(entry));
        let ctx = smt::Context::new(smt::Config::new());
        let mut solver = Solver::<B129>::new(&ctx);
        // Do not collide with any symbol carried in an unrelated part
        // of the initial frame. Copy the model's enum sorts before use.
        let initial_ctx = smt::Context::new(smt::Config::new());
        let next = Solver::from_checkpoint(&initial_ctx, initial.clone()).fresh();
        while solver.fresh() != next {}
        for ev in fresh_domains::sat_prefix(initial).into_iter().rev() {
            if let Event::Smt(Def::DefineEnum(id, size), ..) = ev {
                solver.get_enum(*id, *size);
            }
        }
        // Fetch consults the PMP configuration produced by init_model.
        // Keep only its native definition closure. Do not inherit any
        // assertions or a concrete SMT model for its unspecified fields.
        let config = name(shared, "pmpcfg_n")?;
        let mut need = Default::default();
        reg(&frame, config)
            .ok_or("missing initialized PMP configuration")?
            .collect_symbolic_variables(&mut need);
        let mut defs = vec![];
        for ev in fresh_domains::sat_prefix(initial) {
            match ev {
                Event::Smt(Def::DeclareConst(x, _), ..) if need.remove(x) => {
                    if engine.inputs.values().any(|input| input == x) {
                        return Err("input-dependent initialization".into());
                    }
                    defs.push(ev);
                }
                Event::Smt(Def::DefineConst(x, term), ..) if need.remove(x) => {
                    term.collect_variables(&mut need);
                    defs.push(ev);
                }
                _ => {}
            }
        }
        if !need.is_empty() {
            return Err("incomplete initialization dependency".into());
        }
        for ev in defs.into_iter().rev() {
            solver.add_event(ev.clone());
        }
        let mut slots = BTreeMap::new();
        let mut lazy = BTreeSet::new();
        // The pinned model lazily creates the PMP address vector on its
        // first fetch. Ask Isla for its declared shape. Each application
        // must read its own vector, initializing it only when required.
        let pmp = name(shared, "pmpaddr_n")?;
        if reg(&frame, pmp).is_none() {
            lazy.insert(pmp);
            let value = frame
                .regs_mut()
                .get(pmp, shared, &mut solver, SourceLoc::unknown())
                .map_err(|e| e.to_string())?
                .ok_or("missing upstream PMP state")?;
            let Value::Vector(elements) = value else {
                return Err("invalid upstream PMP state".into());
            };
            for (i, v) in elements.iter().enumerate() {
                let Value::Symbolic(sym) = v else {
                    return Err("unsupported PMP operand".into());
                };
                let Some(width) = solver.length(*sym) else {
                    return Err("missing PMP operand type".into());
                };
                slots.insert(
                    Slot {
                        register: pmp,
                        index: Some(i),
                        width,
                        array: false,
                    },
                    *sym,
                );
            }
        }
        let mut parameter = |register, index, width| {
            let sym = solver.declare_const(Ty::BitVec(width), SourceLoc::unknown());
            slots.insert(
                Slot {
                    register,
                    index,
                    width,
                    array: false,
                },
                sym,
            );
            Value::Symbolic(sym)
        };
        for i in 1..32 {
            let id = name(shared, &format!("x{i}"))?;
            frame.regs_mut().assign(id, parameter(id, None, 32), shared);
        }
        let counter = name(shared, "minstret")?;
        frame
            .regs_mut()
            .assign(counter, parameter(counter, None, 64), shared);
        let bank = name(shared, "xdp_regs")?;
        let Some(Value::Vector(mirror)) = reg(&frame, bank) else {
            return Err("missing XDP register bank".into());
        };
        let cells = (0..mirror.len())
            .map(|i| parameter(bank, Some(i), 64))
            .collect();
        frame.regs_mut().assign(bank, Value::Vector(cells), shared);
        Ok(Self {
            frame,
            start: smt::checkpoint(&mut solver),
            slots,
            lazy,
        })
    }

    pub fn compile(
        &self,
        engine: &Engine<'_, 'ir>,
        insn: SailInstruction,
        conditional: bool,
    ) -> Result<Arc<NativeRelation>, String> {
        let pc = insn.pc;
        let mut events = Vec::new();
        let shared = engine.shared;
        let mut frame = unfreeze_frame(&freeze_frame(&self.frame));
        for (key, width) in [("xdp_pc", 64), ("PC", 32)] {
            frame
                .regs_mut()
                .assign(name(shared, key)?, bv(pc, width), shared);
        }
        engine.prepare_site(pc, &mut frame)?;
        let exits = collect_model(
            shared,
            &frame,
            &TaskState::new(),
            self.start.clone(),
            "xdp_step",
            &[bv(1, 8), bv(insn.word, 64), bv(insn.extra, 64)],
            |result, solver| -> Result<NativeExit, String> {
                let (Value::Unit, out) = result? else {
                    return Err("unexpected step result".into());
                };
                if out.get_exception().is_some() {
                    return Err("exception in local step".into());
                }
                let step = engine.completed(&out, pc, &[], None)?;
                if step.terminal || step.request.is_some() {
                    return Err("requires live action".into());
                }
                let checkpoint = smt::checkpoint(solver);
                let trace = fresh_domains::suffix(&self.start, &checkpoint)?;
                self.extract(
                    shared,
                    &frame,
                    &out,
                    trace,
                    step.redirected,
                    &mut events,
                    conditional,
                )
            },
        )?
        .into_iter()
        .collect::<Result<Vec<_>, _>>()?;
        for (i, arm) in exits.iter().enumerate() {
            if !exits[..i]
                .iter()
                .all(|other| common_bindings(arm, other, &events))
            {
                return Err("diverging declarations before an Isla fork".into());
            }
        }
        NativeCase::plain(shared, exits, events)
    }

    #[allow(clippy::too_many_arguments)]
    fn extract(
        &self,
        shared: &State,
        frame: &Frame,
        out: &Frame,
        trace: Vec<&Event<B129>>,
        redirected: bool,
        pool: &mut Vec<Event<B129>>,
        conditional: bool,
    ) -> Result<NativeExit, String> {
        if !frame.memory().regions().is_empty()
            || !out.memory().regions().is_empty()
            || !crate::whole_model::continuation::same_lets(frame, out)
        {
            return Err("non-register local state".into());
        }
        let target = as_u64(field(shared, out, "xdp_pc")?).ok_or("dynamic local target")?;
        let mut before = BTreeSet::new();
        let mut writes = BTreeSet::new();
        for event in trace.iter().rev() {
            match event {
                Event::ReadReg(id, ..) if !writes.contains(id) => {
                    before.insert(*id);
                }
                Event::WriteReg(id, path, value) => {
                    // A partial update implicitly reads the unmodified fields.
                    if !path.is_empty() && !writes.contains(id) {
                        before.insert(*id);
                    }
                    match shared.symtab.to_str(*id) {
                        "zxdp_event" | "zxdp_event2" if event_code(shared, value)? != 0 => {
                            return Err("emitting local step".into());
                        }
                        "zxdp_helper_site" | "zxdp_helper_key" => {
                            return Err("live helper step".into());
                        }
                        "zrv32_data_seen" | "zrv32_dirty_read" if *value != Value::Bool(false) => {
                            return Err("live operand check".into());
                        }
                        _ => {}
                    }
                    writes.insert(*id);
                }
                Event::ReadReg(..)
                | Event::Smt(..)
                | Event::Branch { .. }
                | Event::Instr(..)
                | Event::Fork(..)
                | Event::Function { .. } => (),
                _ => return Err("unsupported local event".into()),
            }
        }
        // A register initialized by an implicit read is also a change.
        // Do not silently lose any state update without a replay binding.
        if out.regs().iter().any(|(&key, g)| {
            !writes.contains(&key) && g.read_last_if_initialized() != reg(frame, key)
        }) {
            return Err("implicit register update".into());
        }
        let mut required = BTreeMap::new();
        let mut initialized = BTreeSet::new();
        for id in &before {
            if self.slots.keys().any(|s| s.register == *id) {
                continue;
            }
            let v = reg(frame, *id).ok_or("uninitialized specialized read")?;
            let mut free = Default::default();
            v.collect_symbolic_variables(&mut free);
            if reg(&self.frame, *id) == Some(v)
                && (free.is_empty() || *id == name(shared, "pmpcfg_n")?)
            {
                initialized.insert(*id);
            } else if free.is_empty() {
                required.insert(*id, v.clone());
            } else {
                return Err(format!("unspecialized input {}", shared.symtab.to_str(*id)));
            }
        }
        let mut outputs = BTreeMap::new();
        let mut internal = BTreeMap::new();
        let bank = name(shared, "xdp_regs")?;
        for id in writes {
            let v = reg(out, id).ok_or("missing native output")?;
            if id == bank {
                let (Some(Value::Vector(old)), Value::Vector(new)) = (reg(frame, id), v) else {
                    return Err("invalid register bank update".into());
                };
                if old.len() != new.len() {
                    return Err("register bank shape changed".into());
                }
                for (i, (a, b)) in old.iter().zip(new).enumerate() {
                    if a != b {
                        outputs.insert(
                            Slot {
                                register: id,
                                index: Some(i),
                                width: 64,
                                array: false,
                            },
                            b.clone(),
                        );
                    }
                }
            } else if let Some(slot) = self
                .slots
                .keys()
                .find(|s| s.register == id && s.index.is_none())
            {
                outputs.insert(*slot, v.clone());
            } else {
                internal.insert(id, v.clone());
            }
        }
        let events = checkpoint::live_events(shared, trace, Some(out), &Inputs::new());
        let mut used = Default::default();
        for v in outputs.values().chain(internal.values()) {
            v.collect_symbolic_variables(&mut used);
        }
        // Work backwards from every value and observation in the trace.
        // A definition binds only later uses. Every remaining name must
        // be an operand of this instruction, including names used solely
        // by a guard or a native read.
        for event in events.iter().rev() {
            match event {
                Event::Smt(Def::DefineConst(symbol, term), ..) => {
                    if matches!(term, Exp::Select(..) | Exp::Store(..)) {
                        return Err("requires live storage".into());
                    }
                    used.remove(symbol);
                    term.collect_variables(&mut used);
                }
                Event::Smt(Def::Assert(term), ..) => term.collect_variables(&mut used),
                Event::ReadReg(_, _, v) | Event::WriteReg(_, _, v) => {
                    v.collect_symbolic_variables(&mut used)
                }
                Event::Fork(_, id, ..) => {
                    used.insert(*id);
                }
                Event::Smt(Def::DefineEnum(..), ..) => (),
                _ => return Err("private choice or unsupported step effect".into()),
            }
        }
        let inputs = self
            .slots
            .iter()
            .filter_map(|(&slot, &sym)| used.remove(&sym).then_some((slot, sym)))
            .collect();
        if !used.is_empty() {
            return Err("unbound register or private local dependency".into());
        }
        let init = before.intersection(&self.lazy).copied().collect();
        let definitions = events
            .iter()
            .filter_map(|e| match e {
                Event::Smt(d, ..) => Some(d.clone()),
                _ => None,
            })
            .collect();
        let start = pool.len();
        pool.extend(events.into_iter().cloned());
        Ok(NativeExit {
            profile: Profile {
                required,
                initialized,
                lazy: init,
                redirected: Some(redirected),
            },
            reads: inputs,
            writes: outputs,
            frame_writes: internal,
            target: Some(target),
            taken: conditional.then_some(redirected),
            disposition: Some(0),
            fault: None,
            memory: None,
            markers: Vec::new(),
            candidates: Vec::new(),
            definitions,
            events: (start..pool.len()).collect(),
        })
    }
}

// Compaction may retain a different subset on each exit. Share a
// scope only if the same dynamic names must be allocated up to the
// first distinct fork. No private declaration is admitted here.
fn common_bindings(first: &NativeExit, other: &NativeExit, pool: &[Event<B129>]) -> bool {
    fn allocations(e: &&Event<B129>) -> bool {
        matches!(
            e,
            Event::Fork(..) | Event::Smt(Def::DefineConst(..) | Def::DefineEnum(..), ..)
        )
    }
    if first.profile.lazy != other.profile.lazy {
        return false;
    }
    let mut a = first.events.iter().map(|&id| &pool[id]).filter(allocations);
    let mut b = other.events.iter().map(|&id| &pool[id]).filter(allocations);
    loop {
        match (a.next(), b.next()) {
            (
                Some(Event::Smt(Def::DefineConst(x, e), ..)),
                Some(Event::Smt(Def::DefineConst(y, f), ..)),
            ) if x == y && e == f => {}
            (
                Some(Event::Smt(Def::DefineEnum(x, e), ..)),
                Some(Event::Smt(Def::DefineEnum(y, f), ..)),
            ) if x == y && e == f => {}
            (Some(Event::Fork(i, x, u, _)), Some(Event::Fork(j, y, v, _))) if i == j && x == y => {
                if u != v {
                    return true;
                }
            }
            (None, None) => return true,
            _ => return false,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::whole_model::{
        Binding, Isa, Limits,
        assembly::assemble,
        local_relation::{self, LocalRelation},
    };
    use isla_lib::smt::smtlib::bits64;

    // Add the original declarations and definitions to a fresh solver.
    // Never constrain the operands by the values at the program entry.
    fn prove(exit: &impl LocalRelation, claim: Exp<Sym>) {
        let ctx = smt::Context::new(smt::Config::new());
        let mut q = Solver::<B129>::new(&ctx);
        for (&slot, &sym) in exit.inputs() {
            q.add(Def::DeclareConst(sym, Ty::BitVec(slot.width)));
        }
        for def in exit.definitions() {
            q.add(def.clone());
        }
        let loc = SourceLoc::unknown();
        assert_eq!(q.check_sat(loc), SmtResult::Sat);
        assert_eq!(
            q.check_sat_with(&Exp::Not(claim.into()), loc),
            SmtResult::Unsat
        );
    }

    #[test]
    fn arithmetic_and_complementary_directions_hold_for_all_local_operands() {
        let mut binding = Binding::new(Isa::Rv32, "0".into());
        binding.code_base = 0x8000;
        binding.ctx_base = 0x30000;
        binding.stack_top = 0x40000;
        let limits = Limits {
            packet_capacity: 1,
            ..Limits::default()
        };
        let code = assemble(
            ".option norvc\naddi a0,a2,1\nsub a1,a2,t1\nbeq a1,a2,done\njal t0,done\ndone: ret",
        );
        use crate::whole_model::{checked_image, with_initial};
        let image = checked_image(&code, &binding, &limits, None).unwrap();
        with_initial(
            &image,
            &binding,
            &limits,
            None,
            |shared, inputs, _, _, state| {
                let engine = Engine {
                    shared,
                    image: &image,
                    inputs,
                };
                let cp =
                    checkpoint::entry(shared, inputs, &state.frame, state.checkpoint().clone());
                let base = state.frame;
                let graph = crate::whole_model::inference::SourceNodes::decode(
                    engine.image,
                    &INTERFACE,
                    engine.shared,
                    &base,
                    &cp,
                )?;
                let formals = Formals::new(&engine, &base, &cp)?;
                let mut compiled = BTreeMap::new();
                for i in graph
                    .sources
                    .values()
                    .flat_map(|s| s.ir.iter())
                    .chain(graph.migrations.values().map(|m| &m.instruction))
                {
                    if !(i.pc - graph.entry).is_multiple_of(4) || i.pc >= graph.entry + 16 {
                        continue;
                    }
                    let mut relation = formals.compile(&engine, *i, i.pc == graph.entry + 8)?;
                    let case = Arc::get_mut(&mut relation)
                        .unwrap()
                        .cases
                        .remove(&0)
                        .unwrap();
                    compiled.insert(i.pc, case.exits);
                }
                let slot = |id: &str, width| Slot {
                    register: name(engine.shared, id).unwrap(),
                    index: None,
                    width,
                    array: false,
                };
                let gpr = |i: u8| slot(&format!("x{i}"), 32);
                let eq = |a: Exp<Sym>, b: Exp<Sym>| Exp::Eq(a.into(), b.into());
                let input = |e: &NativeExit, s| Exp::Var(e.inputs()[&s]);
                let check = |e: &NativeExit, dst, expected, operands: &[Slot]| {
                    let result = e.output_expression(dst).unwrap();
                    assert_eq!(
                        e.free_inputs(&result),
                        Some(operands.iter().copied().collect())
                    );
                    prove(e, eq(result, expected));
                };
                let mut covered = BTreeSet::new();
                for (&pc, arms) in &compiled {
                    if !(pc - graph.entry).is_multiple_of(4) || pc >= graph.entry + 16 {
                        continue;
                    }
                    for arm in arms {
                        let counter = slot("minstret", 64);
                        check(
                            arm,
                            counter,
                            Exp::Bvadd(input(arm, counter).into(), bits64(1, 64).into()),
                            &[counter],
                        );
                        match pc - graph.entry {
                            0 => check(
                                arm,
                                gpr(10),
                                Exp::Bvadd(input(arm, gpr(12)).into(), bits64(1, 32).into()),
                                &[gpr(12)],
                            ),
                            4 => check(
                                arm,
                                gpr(11),
                                Exp::Bvsub(input(arm, gpr(12)).into(), input(arm, gpr(6)).into()),
                                &[gpr(12), gpr(6)],
                            ),
                            8 => {
                                let same = eq(input(arm, gpr(11)), input(arm, gpr(12)));
                                prove(
                                    arm,
                                    if arm.profile.redirected.unwrap() {
                                        same
                                    } else {
                                        Exp::Not(same.into())
                                    },
                                );
                                assert_eq!(
                                    arm.target.unwrap(),
                                    if arm.profile.redirected.unwrap() {
                                        0x8010
                                    } else {
                                        0x800c
                                    }
                                );
                            }
                            12 => check(arm, gpr(5), bits64(0x8010, 32), &[]),
                            _ => unreachable!(),
                        }
                        covered.insert((pc, arm.profile.redirected.unwrap()));
                    }
                }
                assert_eq!(
                    covered,
                    BTreeSet::from([
                        (0x8000, false),
                        (0x8004, false),
                        (0x8008, true),
                        (0x8008, false),
                        (0x800c, true)
                    ]),
                );
                let first = &compiled[&graph.entry][0];
                assert!(first.accepts(&base, &base));
                let mut dirty = unfreeze_frame(&freeze_frame(&base));
                dirty.regs_mut().assign(
                    name(engine.shared, "rv32_dirty_gprs")?,
                    bv(1 << 12, 32),
                    engine.shared,
                );
                assert!(
                    !first.accepts(&base, &dirty),
                    "a clobbered source is outside the prepared domain"
                );
                let mut displaced = unfreeze_frame(&freeze_frame(&base));
                displaced.regs_mut().assign(
                    name(engine.shared, "xdp_pc")?,
                    bv(graph.entry + 4, 64),
                    engine.shared,
                );
                assert!(
                    !first.accepts(&base, &displaced),
                    "PC specialization is a precondition"
                );
                let mut arms = compiled.remove(&0x8008).unwrap();
                assert!(local_relation::check_partition(&arms).is_ok());
                assert!(local_relation::check_partition(&arms[..1]).is_err());
                // A raw symbol number cannot stand for two distinct
                // architectural operands. Move just the second arm's source.
                let x = arms[1].reads.remove(&gpr(11)).unwrap();
                arms[1].reads.insert(gpr(7), x);
                assert!(local_relation::check_partition(&arms).is_err());
                arms[1].reads.remove(&gpr(7));
                arms[1].reads.insert(gpr(11), x);
                assert!(local_relation::check_partition(&arms).is_ok());
                let guard = |def: &Def| matches!(def, Def::Assert(_));
                // Without one guard the other arm still exists, and the
                // disjunction covers every input. It is no longer disjoint.
                arms[0].definitions.retain(|ev| !guard(ev));
                assert!(local_relation::check_partition(&arms).is_err());
                Ok(())
            },
        )
        .unwrap();
    }
}
