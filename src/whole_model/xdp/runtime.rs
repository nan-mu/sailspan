use super::*;
impl Arrival<'_, '_, '_, '_> {
    pub(super) fn get(&self, k: Field) -> Result<Value, String> {
        Ok(k.read(self.site.shared, self.frame)?.clone())
    }
    pub(super) fn num(&self, k: Field) -> Result<u64, String> {
        as_u64(&self.get(k)?).ok_or_else(|| format!("nonliteral {k:?}"))
    }
    pub(super) fn set(&mut self, k: Field, v: Value) -> Result<(), String> {
        let id = k.id(self.site.shared)?;
        self.solver
            .add_event(Event::WriteReg(id, vec![], v.clone()));
        self.frame.regs_mut().assign(id, v, self.site.shared);
        Ok(())
    }
    pub(super) fn value(&mut self, x: E) -> Value {
        if let Some(v) =
            crate::whole_model::local_relation::constant(&x, &std::collections::HashMap::new())
        {
            return v;
        }
        match x {
            E::Bits64(b) => bv(b.lower_u64(), b.len()),
            E::Var(v) => Value::Symbolic(v),
            e => Value::Symbolic(self.solver.define_const(e, loc())),
        }
    }
    pub(super) fn decide(&mut self, g: E) -> Result<bool, String> {
        let other = not(g.clone());
        match self.solver.check_sat_with(&g, loc()) {
            SmtResult::Unsat => {
                if self.sat || self.solver.check_sat_with(&other, loc()) == SmtResult::Sat {
                    self.sat = true;
                    Ok(false)
                } else {
                    Err("unresolved XDP environment decision".into())
                }
            }
            SmtResult::Sat => {
                self.sat = true;
                match self.solver.check_sat_with(&other, loc()) {
                    SmtResult::Sat => {
                        let mut alternate = self.capture.clone();
                        alternate.decisions.push(false);
                        self.capture.decisions.push(true);
                        self.pending
                            .push((smt::checkpoint(self.solver), other, alternate));
                        self.solver.add(Def::Assert(g));
                        Ok(true)
                    }
                    SmtResult::Unsat => Ok(true),
                    SmtResult::Unknown => Err("unresolved XDP environment decision".into()),
                }
            }
            SmtResult::Unknown => Err("unresolved XDP environment decision".into()),
        }
    }
    pub(super) fn snapshot(&mut self) -> Arc<ObservationState> {
        Arc::new(ObservationState {
            checkpoint: smt::checkpoint(self.solver),
            state: RelationState {
                entities: self.entities.snapshot(self.frame),
                provenance: self.site.provenance.cloned(),
            },
        })
    }
    pub(super) fn observe(
        &mut self,
        ordinal: usize,
        event: NativeObservation,
        key: Option<crate::whole_model::access::MemoryKey>,
        helper_key: Option<Arc<LocalHelperKey>>,
    ) -> Arc<LocalObservation> {
        if let Some(previous) = self.capture.records.iter().find_map(|r| match r {
            LocalRecord::Observation(o) if o.ordinal == ordinal && o.event.kind == event.kind => {
                Some(o.clone())
            }
            _ => None,
        }) {
            return previous;
        }
        let o = Arc::new(LocalObservation {
            pc: self.pc,
            ordinal,
            event,
            key,
            helper_key,
            snapshot: self.snapshot(),
        });
        self.capture
            .records
            .push(LocalRecord::Observation(o.clone()));
        o
    }
    pub(super) fn event(&self, kind: &'static str, fields: &[(&str, Value)]) -> NativeObservation {
        NativeObservation {
            kind,
            file_offset: self.site.file_offset,
            fields: fields
                .iter()
                .map(|(k, v)| (k.to_string(), v.clone()))
                .collect(),
        }
    }
    pub(super) fn fault(&mut self, code: u64, offset: Value, n: u32) -> Result<(), String> {
        self.capture.fault = true;
        *self.frame =
            isla_lib::executor::unfreeze_frame(&isla_lib::executor::freeze_frame(self.before));
        self.set(Field::Status, bv(code, 8))?;
        self.set(Field::ObjectOffset, offset)?;
        self.set(Field::FaultWidth, bv(n as u64, 8))
    }
    pub(super) fn index(&mut self, x: E) -> Value {
        let v = self.value(ext(x, 64));
        match v {
            Value::Bits(b) => Value::I128(b.lower_u64() as i128),
            other => other,
        }
    }
    pub(super) fn read(&mut self, k: Field, x: E) -> Result<Value, String> {
        let data = self.get(k)?;
        let idx = self.index(x);
        storage::read(data, idx, self.solver, loc()).map_err(|e| e.to_string())
    }
    pub(super) fn write(&mut self, k: Field, x: E, v: Value) -> Result<(), String> {
        let data = self.get(k)?;
        let idx = self.index(x);
        let updated = storage::write(vec![data, idx, v], self.solver, self.frame, loc())
            .map_err(|e| e.to_string())?;
        self.set(k, updated)
    }
    pub(super) fn access(
        &mut self,
        addr: Value,
        n: u32,
        data: Option<Value>,

        helper: bool,
    ) -> Result<Option<Value>, String> {
        if !(1..=8).contains(&n) {
            return Err("invalid XDP access width".into());
        }
        let a = term(&addr)?;

        let stack_top = self.num(Field::StackTop)?;
        let stack = stack_top.checked_sub(1024).ok_or("stack underflow")?;
        let dirty = term(&self.site.dirty_top)?;
        if data.is_none() && self.decide(and(not(lt(a.clone(), c(stack))), lt(a.clone(), dirty)))? {
            return Err("dirty XDP stack read".into());
        }
        let packet = self.num(Field::PacketBase)?;
        let p = sub(a.clone(), c(packet));
        let ctx = sub(a.clone(), c(self.num(Field::CtxBase)?));
        let st = sub(a.clone(), c(stack));
        let ro = sub(a.clone(), c(self.num(Field::RodataBase)?));
        let len = term(&self.get(Field::Len)?)?;
        let extent = self.num(Field::PacketExtent)?;
        let writing = data.is_some();
        if let Some(typed) = self.site.authority {
            use crate::whole_model::access::ObjectId;
            let ok = match typed.object().ok_or("missing typed memory authority")? {
                ObjectId::Packet => lt(p.clone(), c(extent)),
                ObjectId::Stack => fits(sub(a.clone(), c(stack_top - 512)), 512, n),
                ObjectId::Context => fits(ctx.clone(), 16, n),
                ObjectId::ReadOnly => fits(ro.clone(), self.num(Field::RodataLen)?, n),
                ObjectId::MapValue(_) => {
                    let (ptr, _) = typed.pointer().ok_or("missing map value authority")?;
                    fits(
                        sub(a.clone(), term(ptr)?),
                        self.num(Field::MapValueWidth)?,
                        n,
                    )
                }
            };
            if !self.decide(ok)? {
                return Err("access outside typed XDP object".into());
            }
        }
        let mut business = None;
        let mut map_slot = None;
        let (obj, k, base, off) = if self.decide(lt(p.clone(), c(extent)))? {
            if !packet::access(self, p.clone(), len.clone(), extent, n, helper)? {
                return Ok(None);
            }
            (Object::Packet, Field::Packet, p.clone(), p)
        } else if self.decide(fits(ctx.clone(), 16, n))? {
            if helper || (writing && self.decide(lt(ctx.clone(), c(8)))?) {
                return Err("forbidden context access".into());
            }
            (Object::Context, Field::CtxExtra, ctx.clone(), ctx)
        } else if self.decide(fits(st.clone(), 1024, n))? {
            (
                Object::Stack,
                Field::Stack,
                st,
                sub(a.clone(), c(stack_top)),
            )
        } else if rodata::access(self, ro.clone(), n, writing)? {
            (Object::ReadOnly, Field::Rodata, ro.clone(), ro)
        } else {
            let (slot, off, key) = map::locate(self, a, n, helper)?;
            business = Some(key);
            map_slot = Some(slot);
            (Object::MapValue, Field::MapValues, off.clone(), off)
        };
        let offset = self.value(off);
        let check_init = matches!(
            self.get(Field::CheckStackInitialization)?,
            Value::Bool(true)
        );
        if obj == Object::Stack && !writing && check_init && !stack::initialized(self, &base, n)? {
            self.fault(10, offset, n)?;
            return Ok(None);
        }
        let result = if let Some(slot) = map_slot {
            let old = term(&self.read(k, slot.clone())?)?;
            let shift = E::Bvshl(base.into(), c(3).into());
            if let Some(v) = &data {
                let mask = E::Bvshl(c(u64::MAX >> (64 - n * 8)).into(), shift.clone().into());
                let ins = E::Bvshl(ext(term(v)?, 64 - n * 8).into(), shift.into());
                let next = self.value(E::Bvor(
                    E::Bvand(old.into(), E::Bvnot(mask.into()).into()).into(),
                    ins.into(),
                ));
                self.write(k, slot, next)?;
                term(v)?
            } else {
                low(E::Bvlshr(old.into(), shift.into()), 8 * n)
            }
        } else {
            let mut result = None;
            for j in 0..n {
                let at = add(base.clone(), c(j.into()));
                if let Some(v) = &data {
                    let b = self.value(E::Extract(8 * j + 7, 8 * j, term(v)?.into()));
                    self.write(k, at.clone(), b)?;
                    if obj == Object::Stack && check_init {
                        self.write(Field::StackInitialized, at, bv(1, 1))?
                    }
                } else {
                    let byte = if obj == Object::Context {
                        ctx::read(self, at, packet, &len)?
                    } else {
                        term(&self.read(k, at)?)?
                    };
                    result = Some(match result {
                        None => byte,
                        Some(lo) => E::Concat(byte.into(), Box::new(lo)),
                    });
                }
            }
            match &data {
                Some(v) => term(v)?,
                None => result.ok_or("empty XDP read")?,
            }
        };
        let raw = self.value(result.clone());
        let raw = if helper { self.unique_key(raw) } else { raw };
        let value = if helper || self.site.authority.is_some() {
            raw.clone()
        } else {
            self.value(ext(result, 64 - n * 8))
        };
        let access = Access {
            object: obj,
            completed: true,
            write: writing,
            address: addr,
            offset: offset.clone(),
            bytes: n as u8,
        };
        let event = if let Some(key) = business {
            Some(self.event(
                if writing { "map_write" } else { "map_read" },
                &[
                    ("map_id", self.get(Field::MapId)?),
                    ("key", key),
                    ("offset", offset.clone()),
                    ("width", bv(n.into(), 8)),
                    ("value", value.clone()),
                ],
            ))
        } else if writing {
            match obj {
                Object::Packet | Object::Context => Some(self.event(
                    if obj == Object::Packet {
                        "packet_write"
                    } else {
                        "context_write"
                    },
                    &[
                        ("offset", offset),
                        ("width", bv(n.into(), 8)),
                        ("value", value.clone()),
                    ],
                )),
                _ => None,
            }
        } else {
            access.read(self.site.file_offset, &value)
        };

        if let Some(event) = self.site.event {
            let mut published = event.clone();
            match &mut published {
                Event::ReadMem { value, .. } => {
                    *value = raw.clone();
                    self.solver.add_event(published);
                }
                Event::WriteMem { value, .. } => {
                    *value = self.solver.define_const(E::Bool(true), loc());
                    self.solver.add_event(published);
                }
                _ => (),
            }
        }
        let bound = access.bind(
            &self.site,
            self.before,
            self.pc,
            event.as_ref(),
            if helper { &raw } else { &value },
            helper,
        )?;
        let bound = if let Some(typed) = self.site.authority {
            let bound_typed = typed.bind_access(self.site.file_offset, &bound.offset, &raw)?;
            if bound.object != bound_typed.object {
                return Err("address disagrees with typed XDP authority".into());
            }
            bound_typed
        } else {
            bound
        };
        if let Some(event) = event {
            self.observe(helper as usize, event, bound.memory_key(), None);
        }
        self.capture.accesses.push(bound);
        Ok(Some(raw))
    }
}

#[allow(clippy::too_many_arguments)]
pub(in crate::whole_model) fn resolve<'ir>(
    site: Site<'_, 'ir>,
    pc: u64,
    input: &MachineState<'ir>,
    frame: &mut Frame<'ir>,
    solver: &mut Solver<B129>,
    entities: &Entities,
    capture: &mut Capture,
    pending: &mut Branches,
    request: Option<Request>,
) -> Result<(), String> {
    let mut r = Arrival {
        site,
        pc,
        before: &input.frame,
        frame,
        solver,
        entities,
        capture,
        pending,
        sat: false,
    };

    match request {
        Some(Request::Read { address, bytes }) => {
            r.capture.result = r.access(address, bytes, None, false)?;
        }
        Some(Request::Write {
            address,
            bytes,
            data,
        }) => {
            if r.access(address, bytes, Some(data), false)?.is_some() {
                r.capture.result = Some(Value::Bool(true));
            }
        }
        Some(Request::Lookup(call)) => r.helper(call)?,
        None => (),
    }
    if r.num(Field::Status)? == 1 {
        r.observe(
            0,
            r.event("finish", &[("action", r.get(Field::Action)?)]),
            None,
            None,
        );
    }
    Ok(())
}
