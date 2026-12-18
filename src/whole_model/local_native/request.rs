//! Coordinates of one logical request made through an instrumented
//! platform register interface. Payload and address reference original
//! register events. A data request may have several RAM fragments.
use super::execution::NativeCut;
use super::*;

#[derive(Clone, Copy)]
struct Field {
    at: usize,
    field: Option<Name>,
}

impl Field {
    fn get<'t>(&self, trace: &[&'t Event<B129>]) -> Option<&'t Value> {
        let Event::WriteReg(_, _, v) = trace.get(self.at)? else {
            return None;
        };
        match self.field {
            Some(key) => {
                let Value::Struct(fields) = v else {
                    return None;
                };
                fields.get(&key)
            }
            None => Some(v),
        }
    }
}

/// Indices are chronological positions within this origin's prefix. No
/// cross-run identity is inferred from a register's value.
#[derive(Clone)]
pub(super) struct RegisterRequest {
    address: Field,
    data: Field,
    at: usize,
    bytes: u32,
    write: bool,
    register: Name,
    before: Sym,
    version: Sym,
}

impl NativeCut {
    pub(super) fn index_request(
        &mut self,
        shared: &State,
        frame: &Frame,
        after: &Frame,
        m: &NativeMemory,
    ) -> Result<(), String> {
        let array = match m.key.object {
            LogicalObject::Packet => "xdp_packet",
            LogicalObject::Context => "xdp_ctx_extra",
            LogicalObject::ReadOnly => "xdp_rodata",
            LogicalObject::Stack => "xdp_stack",
            LogicalObject::MapValue { .. } => "xdp_map_values",
        };
        let root = name(shared, array)?;
        let raw = self.operations().collect::<Vec<_>>();
        if !raw
            .iter()
            .any(|event| matches!(event,Event::ReadReg(id,..)|Event::WriteReg(id,..) if *id==root))
        {
            // Context pointer fields come directly from the platform
            // binding, without reading the vector of extra bytes.
            if matches!(m.key.object, LogicalObject::Context) {
                return Ok(());
            }
            return Err(format!("no native vector operation for {array}"));
        }
        let (Some(Value::Symbolic(before)), Some(Value::Symbolic(version))) =
            (reg(frame, root), reg(after, root))
        else {
            return Err("missing native request version".into());
        };
        let last = |id: Name| {
            raw.iter()
                .rposition(
                    |event| matches!(event,Event::WriteReg(r,path,_) if *r==id && path.is_empty()),
                )
                .ok_or("missing native request marker")
        };
        let helper = m.direction == Direction::LookupKey;
        let write = m.direction == Direction::Write;
        let address = if helper {
            Field {
                at: last(name(shared, "xdp_helper_site")?)?,
                field: Some(name(shared, "key_addr")?),
            }
        } else {
            Field {
                at: last(name(shared, "rv32_request_address")?)?,
                field: None,
            }
        };
        let data = if !write && matches!(m.key.object, LogicalObject::MapValue { .. }) {
            // A helper resets the map read marker before publishing its
            // key. Preserve the preceding map payload at its own write.
            let id = name(shared, "xdp_event")?;
            let kind = name(shared, "kind")?;
            let expected = 8;
            let at = raw
                .iter()
                .position(|e| {
                    matches!(e,Event::WriteReg(r,_,Value::Struct(fields))
                if *r==id && fields.get(&kind).and_then(as_u64)==Some(expected))
                })
                .ok_or("missing keyed data marker")?;
            Field {
                at,
                field: Some(name(shared, "value")?),
            }
        } else if helper {
            Field {
                at: last(name(shared, "xdp_helper_key")?)?,
                field: None,
            }
        } else {
            let id = name(shared, "rv32_request_data")?;
            let at = if write {
                last(id)?
            } else {
                raw.iter()
                    .enumerate()
                    .skip(address.at + 1)
                    .filter(|(_, e)| matches!(e,Event::WriteReg(r,..) if *r==id))
                    .nth(1)
                    .map(|(at, _)| at)
                    .ok_or("missing whole-load assignment")?
            };
            Field { at, field: None }
        };
        let at = if write { last(root)? } else { data.at };
        if address.at > at || (write && data.at > at) {
            return Err(format!(
                "native request at {:#x}: inconsistent address/data/commit indices {}/{}/{}",
                self.instruction.pc, address.at, data.at, at
            ));
        }
        self.register_request = Some(RegisterRequest {
            at,
            register: root,
            before: *before,
            version: *version,
            address,
            data,
            bytes: m.key.width.into(),
            write,
        });
        Ok(())
    }

    pub(super) fn register_request(&self) -> Option<NativeRequest<'_>> {
        let r = self.register_request.as_ref()?;
        let raw = self.operations().collect::<Vec<_>>();
        Some(NativeRequest {
            at: self.range.start + r.at,
            event: raw[r.at],
            address: r.address.get(&raw)?,
            data: r.data.get(&raw)?,
            bytes: r.bytes,
            success: None,
            write: r.write,
            register: r.register,
            before: r.before,
            version: r.version,
        })
    }
}
