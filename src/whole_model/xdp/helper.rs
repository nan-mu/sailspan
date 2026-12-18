use super::*;
impl Arrival<'_, '_, '_, '_> {
    pub(super) fn unique_key(&mut self, key: Value) -> Value {
        // Materialize a literal only if the current prefix proves it
        // unique. Symbolic keys stay linked to their original inputs.
        if let Value::Symbolic(sym) = key {
            use isla_lib::smt::{Model, ModelVal};
            let expr = E::Var(sym);
            let candidate = if self.solver.check_sat(loc()) == SmtResult::Sat {
                let mut model = Model::new(self.solver);
                model.set_complete_model(true);
                match model.get_exp(&expr) {
                    Ok(ModelVal::Exp(E::Bits64(b))) => Some(b),
                    _ => None,
                }
            } else {
                None
            };
            if let Some(bits) = candidate
                && self
                    .solver
                    .check_sat_with(&not(eq(expr, E::Bits64(bits))), loc())
                    == SmtResult::Unsat
            {
                bv(bits.lower_u64(), bits.len())
            } else {
                key
            }
        } else {
            key
        }
    }
    pub(super) fn helper(&mut self, call: Call) -> Result<(), String> {
        if let Some(key) = self.capture.records.iter().find_map(|r| match r {
            LocalRecord::HelperKey(k) => Some(k.clone()),
            _ => None,
        }) {
            return self.membership(key, call.result_bits);
        }
        let Call {
            id,
            handle,
            address: addr,
            base,
            top,
            result_bits,
        } = call;
        let base = term(&base)?;
        let top = term(&top)?;
        let stack_top = self.num(Field::StackTop)?;
        let dirty = term(&self.site.dirty_top)?;
        for condition in [
            lt(base.clone(), dirty),
            lt(base.clone(), c(stack_top - 1024)),
            lt(top.clone(), base.clone()),
            lt(c(stack_top), top.clone()),
        ] {
            if self.decide(condition)? {
                return Err("invalid XDP helper frame".into());
            }
        }
        let call = self.observe(
            0,
            self.event("helper_call", &[("helper_id", id.clone())]),
            None,
            None,
        );
        if !self.decide(eq(term(&id)?, c(1)))?
            || self.num(Field::MapBase)? == 0
            || !self.decide(eq(term(&handle)?, c(self.num(Field::MapBase)?)))?
        {
            return Err("unsupported helper or map".into());
        }
        if self.site.authority.is_some_and(|p| p.object().is_none()) {
            return Err("missing typed helper argument".into());
        }
        let a = term(&addr)?;
        if self.decide(lt(sub(a.clone(), c(stack_top - 1024)), c(1024)))?
            && !self.decide(and(not(lt(a.clone(), base)), not(lt(top, add(a, c(4))))))?
        {
            return Err("invalid XDP stack frame or range".into());
        }
        let Some(key) = self.access(addr, 4, None, true)? else {
            return Ok(());
        };
        let read = self
            .capture
            .accesses
            .last()
            .and_then(|x| x.memory_key())
            .ok_or("missing helper interval")?;
        let map_id = self.get(Field::MapId)?;
        let helper = Arc::new(LocalHelperKey {
            call,
            map_id: map_id.clone(),
            read: HelperRead {
                key: read,
                value: key.clone(),
            },
            snapshot: self.snapshot(),
        });
        self.capture
            .records
            .push(LocalRecord::HelperKey(helper.clone()));
        self.membership(helper, result_bits)
    }
    fn membership(&mut self, helper: Arc<LocalHelperKey>, result_bits: u32) -> Result<(), String> {
        let key = helper.read.value.clone();
        let map_id = helper.map_id.clone();
        let slot = map::lookup(self, &key)?;
        let hit = slot.is_some();
        self.capture.hit = Some(hit);
        if self.site.authority.is_some() {
            let shared = self.site.shared;
            let role = crate::whole_model::name(shared, "xdp_last_map_hit")?;
            self.frame.regs_mut().assign(role, Value::Bool(hit), shared);
            self.solver
                .add_event(Event::WriteReg(role, vec![], Value::Bool(hit)));
        }
        let ptr = match slot {
            Some(i) => add(
                c(self.num(Field::MapValuesBase)?),
                E::Bvshl(i.into(), c(3).into()),
            ),
            None => c(0),
        };
        let value = self.value(ptr.clone());
        self.set(Field::LastMapPtr, value)?;
        self.set(Field::LastMapKey, key.clone())?;
        self.capture.result = Some(self.value(low(ptr, result_bits)));
        self.observe(
            2,
            self.event(
                "map_lookup",
                &[("map_id", map_id), ("key", key), ("hit", bv(hit as u64, 8))],
            ),
            None,
            Some(helper),
        );
        Ok(())
    }
}
