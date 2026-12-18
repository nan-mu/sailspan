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
        let mut initial_solver = Solver::from_checkpoint(&initial_ctx, initial.clone());
        let next = initial_solver.fresh();
        while solver.fresh() != next {}
        for ev in fresh_domains::sat_prefix(initial).into_iter().rev() {
            if let Event::Smt(Def::DefineEnum(id, size), ..) = ev {
                solver.get_enum(*id, *size);
            }
        }
        // Preserve the declarations needed by the initialized hardware,
        // including trap vectors on a rejected memory operation. A formal
        // array, physical operand or entry assertion has no place here.
        let mut need = Default::default();
        let pmp = name(shared, "pmpaddr_n")?;
        for (&id, register) in frame.regs().iter() {
            if id == pmp
                || engine.access.gpr_at(engine.access.model, id).is_some()
                || (engine.access.ports.retained.contains(&id) && id != name(shared, "pmpcfg_n")?)
            {
                continue;
            }
            if let Some(value) = register.read_last_if_initialized() {
                value.collect_symbolic_variables(&mut need);
            }
        }
        let mut defs = vec![];
        for ev in fresh_domains::sat_prefix(initial) {
            match ev {
                Event::Smt(Def::DeclareConst(x, _), ..) if need.remove(x) => {
                    if engine.inputs.values().any(|input| input == x) {
                        return Err("input-dependent hardware initialization".into());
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
        let Some(Value::Vector(elements)) = reg(&frame, pmp) else {
            return Err("invalid upstream PMP state".into());
        };
        let parameters = elements
            .iter()
            .enumerate()
            .map(|(i, v)| {
                let Value::Symbolic(sym) = v else {
                    return Err("unsupported PMP operand".to_string());
                };
                let width = initial_solver
                    .length(*sym)
                    .ok_or("missing PMP operand type")?;
                Ok(parameter(pmp, Some(i), width))
            })
            .collect::<Result<Vec<_>, String>>()?;
        frame
            .regs_mut()
            .assign(pmp, Value::Vector(parameters), shared);
        for g in engine.access.gprs() {
            if let Some(id) = g.root {
                frame
                    .regs_mut()
                    .assign(id, parameter(id, None, g.width), shared);
            }
        }
        for (field, width) in [
            ("xdp_len", 64),
            ("rv32_helper_result", 32),
            ("rv32_dirty_gprs", 32),
            ("rv32_dirty_stack_top", 64),
            ("rv32_frame_return", 64),
            ("rv32_frame_top", 64),
            ("xdp_last_map_key", 32),
            ("xdp_last_map_ptr", 64),
        ] {
            let register = name(shared, field)?;
            frame
                .regs_mut()
                .assign(register, parameter(register, None, width), shared);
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
        for field in ["rv32_frame_known", "rv32_zero_helper_prepared"] {
            let register = name(shared, field)?;
            let sym = solver.declare_const(Ty::Bool, SourceLoc::unknown());
            slots.insert(
                Slot {
                    register,
                    index: None,
                    width: 1,
                    array: false,
                },
                sym,
            );
            frame
                .regs_mut()
                .assign(register, Value::Symbolic(sym), shared);
        }
        for (field, width) in [
            ("xdp_packet", 8),
            ("xdp_ctx_extra", 8),
            ("xdp_stack", 8),
            ("xdp_stack_initialized", 1),
            ("xdp_map_values", 64),
            ("xdp_map_keys", 32),
            ("xdp_map_present", 1),
            ("xdp_rodata", 8),
        ] {
            let register = name(shared, field)?;
            let sym = solver.declare_const(
                Ty::Array(Ty::BitVec(128).into(), Ty::BitVec(width).into()),
                SourceLoc::unknown(),
            );
            slots.insert(
                Slot {
                    register,
                    index: None,
                    width,
                    array: true,
                },
                sym,
            );
            frame
                .regs_mut()
                .assign(register, Value::Symbolic(sym), shared);
        }
        crate::model::memory::install_flat(
            &mut frame,
            name(shared, "sailspan_flat_version")?,
            &mut solver,
        );
        Ok(Self {
            frame,
            start: smt::checkpoint(&mut solver),
            slots,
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
        let vector = name(shared, "sailspan_vector_item")?;
        let mut before = BTreeSet::new();
        let mut writes = BTreeSet::new();
        for event in trace.iter().rev() {
            match event {
                Event::ReadReg(id, ..) if !writes.contains(id) => {
                    before.insert(*id);
                }
                Event::WriteReg(id, path, _) => {
                    // A partial update implicitly reads the unmodified fields.
                    if !path.is_empty() && !writes.contains(id) {
                        before.insert(*id);
                    }
                    writes.insert(*id);
                }
                Event::ReadReg(..)
                | Event::Smt(..)
                | Event::ReadMem { .. }
                | Event::WriteMem { .. }
                | Event::Branch { .. }
                | Event::Instr(..)
                | Event::Fork(..)
                | Event::Function { .. } => (),
                Event::Abstract { name, .. }
                    if super::reductions::evidence(&shared.symtab, *name)
                        || *name == vector
                        || *name == crate::whole_model::name(shared, "sailspan_flat_version")? => {}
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
            let v = reg(frame, *id).ok_or_else(|| {
                format!(
                    "uninitialized specialized read {}",
                    shared.symtab.to_str(*id)
                )
            })?;
            let mut free = Default::default();
            v.collect_symbolic_variables(&mut free);
            if reg(&self.frame, *id) == Some(v) {
                initialized.insert(*id);
            } else if free.is_empty() {
                required.insert(*id, v.clone());
            } else {
                return Err(format!("unspecialized input {}", shared.symtab.to_str(*id)));
            }
        }
        Ok(Profile {
            required,
            initialized,
        })
    }
}
