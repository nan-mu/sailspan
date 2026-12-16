//! Resolve the single architectural request in the current arrival domain.
use super::*;
use crate::relation::value_smt as term;
use crate::whole_model::{
    helper::HelperRead,
    inference::Entities,
    local::{
        LocalHelperKey, LocalObservation, LocalRecord, MachineState, ObservationState,
        RelationState,
    },
    storage,
};
use isla_lib::{
    bitvector::BV,
    smt::{
        Sym,
        smtlib::{Exp, bits64},
    },
};
type E = Exp<Sym>;
type Branches = Vec<(Checkpoint<B129>, E, Vec<LocalRecord>)>;
fn c(n: u64) -> E {
    bits64(n, 64)
}
fn add(a: E, b: E) -> E {
    E::Bvadd(a.into(), b.into())
}
fn sub(a: E, b: E) -> E {
    E::Bvsub(a.into(), b.into())
}
fn lt(a: E, b: E) -> E {
    E::Bvult(a.into(), b.into())
}
fn eq(a: E, b: E) -> E {
    E::Eq(a.into(), b.into())
}
fn not(a: E) -> E {
    E::Not(a.into())
}
fn and(a: E, b: E) -> E {
    E::And(a.into(), b.into())
}
fn ext(a: E, n: u32) -> E {
    if n == 0 {
        a
    } else {
        E::ZeroExtend(n, a.into())
    }
}
fn low(a: E, n: u32) -> E {
    E::Extract(n - 1, 0, a.into())
}
fn loc() -> SourceLoc {
    SourceLoc::unknown()
}

struct Arrival<'a, 's, 'ir, 'ctx> {
    engine: &'a Engine<'s, 'ir>,
    pc: u64,
    before: &'a Frame<'ir>,
    frame: &'a mut Frame<'ir>,
    solver: &'a mut Solver<'ctx, B129>,
    entities: &'a Entities,
    capture: &'a mut Capture,
    pending: &'a mut Branches,
}

impl Arrival<'_, '_, '_, '_> {
    fn get(&self, k: &str) -> Result<Value, String> {
        Ok(field(self.engine.shared, self.frame, k)?.clone())
    }
    fn num(&self, k: &str) -> Result<u64, String> {
        as_u64(&self.get(k)?).ok_or_else(|| format!("nonliteral {k}"))
    }
    fn set(&mut self, k: &str, v: Value) -> Result<(), String> {
        let id = name(self.engine.shared, k)?;
        self.solver
            .add_event(Event::WriteReg(id, vec![], v.clone()));
        self.frame.regs_mut().assign(id, v, self.engine.shared);
        Ok(())
    }
    fn value(&mut self, x: E) -> Value {
        match x {
            E::Bits64(b) => bv(b.lower_u64(), b.len()),
            E::Var(v) => Value::Symbolic(v),
            e => Value::Symbolic(self.solver.define_const(e, loc())),
        }
    }
    fn decide(&mut self, g: E) -> Result<bool, String> {
        let other = not(g.clone());
        match (
            self.solver.check_sat_with(&g, loc()),
            self.solver.check_sat_with(&other, loc()),
        ) {
            (SmtResult::Sat, SmtResult::Sat) => {
                self.pending.push((
                    smt::checkpoint(self.solver),
                    other,
                    self.capture.records.clone(),
                ));
                self.solver.add(Def::Assert(g));
                Ok(true)
            }
            (SmtResult::Sat, SmtResult::Unsat) => Ok(true),
            (SmtResult::Unsat, SmtResult::Sat) => Ok(false),
            _ => Err("unresolved RV32 environment decision".into()),
        }
    }
    fn snapshot(&mut self) -> Arc<ObservationState> {
        Arc::new(ObservationState {
            checkpoint: smt::checkpoint(self.solver),
            state: RelationState {
                entities: self.entities.snapshot(self.frame),
                provenance: None,
            },
        })
    }
    fn observe(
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
    fn event(&self, kind: &'static str, fields: &[(&str, Value)]) -> NativeObservation {
        NativeObservation {
            kind,
            file_offset: self.engine.image.instructions[&self.pc].file_offset,
            fields: fields
                .iter()
                .map(|(k, v)| (k.to_string(), v.clone()))
                .collect(),
        }
    }
    fn fault(&mut self, code: u64, offset: Value, n: u32) -> Result<(), String> {
        *self.frame =
            isla_lib::executor::unfreeze_frame(&isla_lib::executor::freeze_frame(self.before));
        self.set("xdp_status", bv(code, 8))?;
        self.set("xdp_object_offset", offset)?;
        self.set("xdp_fault_width", bv(n as u64, 8))
    }
    fn index(&mut self, x: E) -> Value {
        let v = self.value(ext(x, 64));
        match v {
            Value::Bits(b) => Value::I128(b.lower_u64() as i128),
            other => other,
        }
    }
    fn read(&mut self, k: &str, x: E) -> Result<Value, String> {
        let data = self.get(k)?;
        let idx = self.index(x);
        storage::read(data, idx, self.solver, loc()).map_err(|e| e.to_string())
    }
    fn write(&mut self, k: &str, x: E, v: Value) -> Result<(), String> {
        let data = self.get(k)?;
        let idx = self.index(x);
        let updated = storage::write(vec![data, idx, v], self.solver, self.frame, loc())
            .map_err(|e| e.to_string())?;
        self.set(k, updated)
    }
    fn access(
        &mut self,
        addr: Value,
        n: u32,
        data: Option<Value>,
        read_result: Option<Value>,
        commit: Option<Sym>,
        helper: bool,
    ) -> Result<Option<Value>, String> {
        if !(1..=8).contains(&n) {
            return Err("invalid RV32 access width".into());
        }
        let a = term(&addr)?;
        let width = c(n as u64);
        let stack_top = self.num("xdp_stack_top")?;
        let stack = stack_top.checked_sub(1024).ok_or("stack underflow")?;
        let dirty = term(field(
            self.engine.shared,
            self.before,
            "rv32_dirty_stack_top",
        )?)?;
        if data.is_none() && self.decide(and(not(lt(a.clone(), c(stack))), lt(a.clone(), dirty)))? {
            return Err("dirty RV32 stack read".into());
        }
        let packet = self.num("xdp_packet_base")?;
        let p = sub(a.clone(), c(packet));
        let ctx = sub(a.clone(), c(self.num("xdp_ctx_base")?));
        let st = sub(a.clone(), c(stack));
        let ro = sub(a.clone(), c(self.num("xdp_rodata_base")?));
        let len = term(&self.get("xdp_len")?)?;
        let extent = self.num("xdp_packet_extent")?;
        let fits = |off: E, size: u64| lt(off, c(size.saturating_sub(n as u64 - 1)));
        let writing = data.is_some();
        let mut business = None;
        let mut map_slot = None;
        let (obj, k, base, off) = if self.decide(lt(p.clone(), c(extent)))? {
            if self.decide(lt(len.clone(), add(p.clone(), width.clone())))?
                || !self.decide(fits(p.clone(), extent))?
            {
                if helper {
                    return Err("packet key out of bounds".into());
                }
                let offset = self.value(p);
                self.fault(4, offset, n)?;
                return Ok(None);
            }
            (Object::Packet, "xdp_packet", p.clone(), p)
        } else if self.decide(fits(ctx.clone(), 16))? {
            if helper || (writing && self.decide(lt(ctx.clone(), c(8)))?) {
                return Err("forbidden context access".into());
            }
            (Object::Context, "xdp_ctx_extra", ctx.clone(), ctx)
        } else if self.decide(fits(st.clone(), 1024))? {
            (Object::Stack, "xdp_stack", st, sub(a.clone(), c(stack_top)))
        } else if self.decide(fits(ro.clone(), self.num("xdp_rodata_len")?))? {
            if writing {
                return Err("write to read-only data".into());
            }
            (Object::ReadOnly, "xdp_rodata", ro.clone(), ro)
        } else {
            let m = sub(a.clone(), c(self.num("xdp_map_values_base")?));
            if self.num("xdp_map_base")? == 0 || !self.decide(lt(m.clone(), c(2048)))? {
                return Err("unmapped RV32 address".into());
            }
            let slot = E::Bvlshr(m.clone().into(), c(3).into());
            let off = E::Bvand(m.into(), c(7).into());
            let ptr = term(&self.get("xdp_last_map_ptr")?)?;
            // A helper dereference needs the live slot, even when the
            // addressed slot independently permits an ordinary load.
            if helper {
                let relative = sub(ptr.clone(), c(self.num("xdp_map_values_base")?));
                let aligned = eq(low(ptr.clone(), 3), bits64(0, 3));
                if !self.decide(and(aligned, lt(relative, c(2048))))? {
                    return Err("stale map key".into());
                }
            }
            let recent = self.decide(and(
                not(eq(ptr.clone(), c(0))),
                lt(sub(a.clone(), ptr.clone()), c(8)),
            ))?;
            if !self.decide(fits(off.clone(), self.num("xdp_map_value_width")?))? {
                return Err("map value width".into());
            }
            if !recent || helper {
                if !self.decide(lt(slot.clone(), c(self.num("xdp_map_entries")?)))? {
                    return Err("map slot outside contract".into());
                }
                let present = self.read("xdp_map_present", slot.clone())?;
                if !self.decide(eq(term(&present)?, bits64(1, 1)))? {
                    return Err("map slot absent".into());
                }
                let key = self.read("xdp_map_keys", slot.clone())?;
                if helper
                    && (!recent
                        || !self.decide(eq(term(&key)?, term(&self.get("xdp_last_map_key")?)?))?)
                {
                    return Err("stale map key".into());
                }
                business = Some(key)
            } else {
                business = Some(self.get("xdp_last_map_key")?)
            }
            map_slot = Some(slot);
            (Object::MapValue, "xdp_map_values", off.clone(), off)
        };
        let offset = self.value(off);
        let check_init = matches!(
            self.get("xdp_check_stack_initialization")?,
            Value::Bool(true)
        );
        if obj == Object::Stack && !writing && check_init {
            for j in 0..n {
                let bit = self.read("xdp_stack_initialized", add(base.clone(), c(j.into())))?;
                if !self.decide(eq(term(&bit)?, bits64(1, 1)))? {
                    self.fault(10, offset, n)?;
                    return Ok(None);
                }
            }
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
                        self.write("xdp_stack_initialized", at, bv(1, 1))?
                    }
                } else {
                    let byte = if obj == Object::Context && self.decide(lt(at.clone(), c(8)))? {
                        let (word, index) = if self.decide(lt(at.clone(), c(4)))? {
                            (c(packet), at)
                        } else {
                            (add(c(packet), len.clone()), sub(at, c(4)))
                        };
                        low(
                            E::Bvlshr(word.into(), E::Bvshl(index.into(), c(3).into()).into()),
                            8,
                        )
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
                None => result.ok_or("empty RV32 read")?,
            }
        };
        if let Some(v) = read_result {
            self.solver.assert_eq(term(&v)?, result.clone())
        }
        if let Some(v) = commit {
            self.solver.assert_eq(E::Var(v), E::Bool(true))
        }
        let value = self.value(ext(result.clone(), 64 - n * 8));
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
                    ("map_id", self.get("xdp_map_id")?),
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
            access.read(self.engine.image.instructions[&self.pc].file_offset, &value)
        };
        let raw = self.value(result);
        let bound = access.bind(
            self.engine,
            self.before,
            self.pc,
            event.as_ref(),
            if helper { &raw } else { &value },
            helper,
        )?;
        if let Some(event) = event {
            self.observe(helper as usize, event, bound.memory_key(), None);
        }
        self.capture.accesses.push(bound);
        Ok(Some(raw))
    }
}

impl Arrival<'_, '_, '_, '_> {
    fn helper(&mut self, site: &Value) -> Result<(), String> {
        let Value::Struct(fields) = site else {
            return Err("invalid helper boundary".into());
        };
        let get = |k| {
            fields
                .get(&name(self.engine.shared, k)?)
                .cloned()
                .ok_or_else(|| format!("missing helper field {k}"))
        };
        let id = get("id")?;
        let handle = get("handle")?;
        let addr = get("key_addr")?;
        let base = term(&get("frame_base")?)?;
        let top = term(&get("frame_top")?)?;
        let stack_top = self.num("xdp_stack_top")?;
        let dirty = term(field(
            self.engine.shared,
            self.before,
            "rv32_dirty_stack_top",
        )?)?;
        for condition in [
            lt(base.clone(), dirty),
            lt(base.clone(), c(stack_top - 1024)),
            lt(top.clone(), base.clone()),
            lt(c(stack_top), top.clone()),
        ] {
            if self.decide(condition)? {
                return Err("invalid RV32 helper frame".into());
            }
        }
        let call = self.observe(
            0,
            self.event("helper_call", &[("helper_id", id.clone())]),
            None,
            None,
        );
        if !self.decide(eq(term(&id)?, c(1)))?
            || self.num("xdp_map_base")? == 0
            || !self.decide(eq(term(&handle)?, c(self.num("xdp_map_base")?)))?
        {
            return Err("unsupported helper or map".into());
        }
        let a = term(&addr)?;
        if self.decide(lt(sub(a.clone(), c(stack_top - 1024)), c(1024)))?
            && !self.decide(and(not(lt(a.clone(), base)), not(lt(top, add(a, c(4))))))?
        {
            return Err("helper key outside frame".into());
        }
        let Some(key) = self.access(addr, 4, None, None, None, true)? else {
            return Ok(());
        };
        let read = self
            .capture
            .accesses
            .last()
            .and_then(|x| x.memory_key())
            .ok_or("missing helper interval")?;
        let map_id = self.get("xdp_map_id")?;
        let helper = if let Some(previous) = self.capture.records.iter().find_map(|r| match r {
            LocalRecord::HelperKey(k) => Some(k.clone()),
            _ => None,
        }) {
            previous
        } else {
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
            helper
        };
        let entries = self.num("xdp_map_entries")?;
        let slot = if matches!(self.get("xdp_map_is_array")?, Value::Bool(true)) {
            let key = ext(term(&key)?, 32);
            self.decide(lt(key.clone(), c(entries)))?.then_some(key)
        } else {
            let mut found = None;
            for i in 0..entries {
                let member = term(&self.read("xdp_map_present", c(i))?)?;
                let entry = term(&self.read("xdp_map_keys", c(i))?)?;
                if self.decide(and(eq(member, bits64(1, 1)), eq(entry, term(&key)?)))? {
                    if found.is_some() {
                        return Err("duplicate hash key".into());
                    }
                    found = Some(c(i));
                }
            }
            found
        };
        let hit = slot.is_some();
        let ptr = match slot {
            Some(i) => add(
                c(self.num("xdp_map_values_base")?),
                E::Bvshl(i.into(), c(3).into()),
            ),
            None => c(0),
        };
        let value = self.value(ptr.clone());
        self.set("xdp_last_map_ptr", value)?;
        self.set("xdp_last_map_key", key.clone())?;
        let a0 = self
            .engine
            .access
            .gpr(10)
            .and_then(|g| g.root)
            .ok_or("missing RV32 a0")?;
        self.solver.assert_eq(
            term(reg(self.frame, a0).ok_or("missing helper result")?)?,
            low(ptr, 32),
        );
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

#[allow(clippy::too_many_arguments)]
pub(in crate::whole_model) fn resolve<'ir>(
    engine: &Engine<'_, 'ir>,
    pc: u64,
    input: &MachineState<'ir>,
    frame: &mut Frame<'ir>,
    solver: &mut Solver<B129>,
    entities: &Entities,
    capture: &mut Capture,
    pending: &mut Branches,
    events: &[&Event<B129>],
) -> Result<(), String> {
    let mut r = Arrival {
        engine,
        pc,
        before: &input.frame,
        frame,
        solver,
        entities,
        capture,
        pending,
    };
    let call = name(engine.shared, "rv32_call_boundary")?;
    for e in events.iter().rev() {
        match e {
            Event::ReadMem {
                address,
                bytes,
                value,
                ..
            } => {
                r.access(
                    address.clone(),
                    *bytes,
                    None,
                    Some(value.clone()),
                    None,
                    false,
                )?;
            }
            Event::WriteMem {
                address,
                bytes,
                value,
                data,
                ..
            } => {
                r.access(
                    address.clone(),
                    *bytes,
                    Some(data.clone()),
                    None,
                    Some(*value),
                    false,
                )?;
            }
            Event::WriteReg(id, _, site) if *id == call => r.helper(site)?,
            _ => continue,
        }
        break;
    }
    if r.num("xdp_status")? == 1 {
        r.observe(
            0,
            r.event("finish", &[("action", r.get("xdp_action")?)]),
            None,
            None,
        );
    }
    Ok(())
}
