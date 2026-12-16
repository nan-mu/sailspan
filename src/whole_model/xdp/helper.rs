use super::*;
impl Arrival<'_, '_, '_, '_> {
    pub(super) fn helper(&mut self, call: Call) -> Result<(), String> {
        let Call {
            id,
            handle,
            address: addr,
            base,
            top,
            result,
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
        let map_id = self.get(Field::MapId)?;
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
        let slot = map::lookup(self, &key)?;
        let hit = slot.is_some();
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
        self.solver.assert_eq(term(&result)?, low(ptr, result_bits));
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
