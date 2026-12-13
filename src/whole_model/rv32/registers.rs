//! Physical operands and preconditions of the pinned register file.
use super::*;
use crate::whole_model::{fresh_domains, inference::Profile, local::Formals, local_relation::Slot};
use isla_lib::{
    executor::{freeze_frame, unfreeze_frame},
    smt::smtlib::Ty,
};
use std::collections::BTreeSet;

impl<'ir> Formals<'ir> {
    pub fn for_registers(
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

    pub(in crate::whole_model) fn register_profile(
        &self,
        shared: &State,
        frame: &Frame,
        out: &Frame,
        trace: &[&Event<B129>],
    ) -> Result<Profile, String> {
        if !frame.memory().regions().is_empty()
            || !out.memory().regions().is_empty()
            || !crate::whole_model::continuation::same_lets(frame, out)
        {
            return Err("non-register local state".into());
        }
        as_u64(field(shared, out, "xdp_pc")?).ok_or("dynamic local target")?;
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
                Event::Abstract { name, .. }
                    if shared.symtab.to_str(*name) == "zsailspan_vector_item" => {}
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
        let lazy = before.intersection(&self.lazy).copied().collect();
        Ok(Profile {
            required,
            initialized,
            lazy,
        })
    }
}
