//! Label Sail requests without selecting a model or re-reading memory.
use super::*;
use isla_lib::smt::smtlib::bits64;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Object {
    Packet,
    Context,
    Stack,
    ReadOnly,
    MapValue,
}

#[derive(Debug, PartialEq)]
pub struct Access {
    pub object: Object,
    pub completed: bool,
    pub write: bool,
    /// Physical address, including the slot for keyed map accesses.
    pub address: Value,
    pub bytes: u8,
}

impl Access {
    pub(super) fn read_kind(&self) -> Option<&'static str> {
        if self.write || !self.completed {
            return None;
        }
        Some(match self.object {
            Object::Packet => "packet_read",
            Object::Context => "context_read",
            Object::ReadOnly => "rodata_read",
            Object::Stack | Object::MapValue => return None,
        })
    }

    /// The marker solver belongs only to this observation. Defining the
    /// relative offset here cannot change the executor's allocation frontier.
    pub(super) fn read(
        &self,
        shared: &State,
        frame: &Frame,
        solver: &mut Solver<B129>,
        file_offset: u64,
        value: &Value,
    ) -> Result<Option<NativeObservation>, String> {
        let Some(kind) = self.read_kind() else {
            return Ok(None);
        };
        let base = field(
            shared,
            frame,
            match self.object {
                Object::Context => "xdp_ctx_base",
                Object::Packet => "xdp_packet_base",
                Object::ReadOnly => "xdp_rodata_base",
                _ => unreachable!(),
            },
        )?;
        let offset = match (as_u64(&self.address), as_u64(base)) {
            (Some(addr), Some(base)) => bv(addr.wrapping_sub(base), 64),
            _ => Value::Symbolic(solver.define_const(
                Exp::Bvsub(
                    Box::new(value_smt(&self.address)?),
                    Box::new(value_smt(base)?),
                ),
                SourceLoc::unknown(),
            )),
        };
        Ok(Some(NativeObservation {
            file_offset,
            kind,
            fields: BTreeMap::from([
                ("value".into(), value.clone()),
                ("width".into(), bv(self.bytes.into(), 8)),
                ("offset".into(), offset),
            ]),
        }))
    }
}

/// The same request fields are available from the writes at a marker
/// and from the completed instruction's register file.
pub(super) fn request<'a>(
    shared: &State,
    frame: &Frame,
    solver: &mut Solver<B129>,
    get: impl Fn(&str) -> Result<&'a Value, String>,
    kind: Option<&str>,
) -> Result<Option<Access>, String> {
    match get("rv32_data_seen")? {
        Value::Bool(false) => return Ok(None),
        Value::Bool(true) => {}
        _ => return Err("symbolic RV32 request status".into()),
    }
    let Value::Enum(request) = get("rv32_request_kind_reg")? else {
        return Err("symbolic RV32 request kind".into());
    };
    let member = shared.type_info.enums[&request.enum_id.to_name()][request.member];
    let write = if member == name(shared, "RV32_Store")? {
        true
    } else if member == name(shared, "RV32_Load")? {
        false
    } else {
        return Err("incomplete RV32 data request".into());
    };
    let Value::I64(bytes @ 1..=8) = get("rv32_request_width")? else {
        return Err("invalid RV32 request width".into());
    };
    let address = get("rv32_request_address")?;
    let object = match kind {
        Some("map_read" | "map_write") => Object::MapValue,
        Some("packet_write" | "runtime_packet_bounds") => Object::Packet,
        Some("context_write") => Object::Context,
        Some("runtime_uninitialized_stack") => Object::Stack,
        _ => locate(shared, frame, solver, address, *bytes as u64)?,
    };
    Ok(Some(Access {
        object,
        completed: !matches!(
            kind,
            Some("runtime_packet_bounds" | "runtime_uninitialized_stack")
        ),
        write,
        address: address.clone(),
        bytes: *bytes as u8,
    }))
}
/// The checked image has disjoint regions. Only classify a symbolic address
/// when every model on this history puts the whole access in that region.
/// This labels a request after Sail handled it and never chooses the data.
fn locate(
    shared: &State,
    frame: &Frame,
    solver: &mut Solver<B129>,
    address: &Value,
    bytes: u64,
) -> Result<Object, String> {
    let get = |id| as_u64(field(shared, frame, id)?).ok_or_else(|| format!("symbolic region {id}"));
    let stack = super::super::STACK_SIZE as u64;
    for (object, base, size) in [
        (Object::Context, get("xdp_ctx_base")?, 16),
        (
            Object::Packet,
            get("xdp_packet_base")?,
            get("xdp_packet_extent")?,
        ),
        (Object::Stack, get("xdp_stack_top")? - stack, stack),
        (
            Object::ReadOnly,
            get("xdp_rodata_base")?,
            get("xdp_rodata_len")?,
        ),
    ] {
        let Some(last) = size.checked_sub(bytes) else {
            continue;
        };
        if let Some(at) = as_u64(address) {
            if let Some(off) = at.checked_sub(base)
                && off <= last
            {
                return Ok(object);
            }
        } else {
            let off = Exp::Bvsub(Box::new(value_smt(address)?), Box::new(bits64(base, 64)));
            let outside = Exp::Bvugt(Box::new(off), Box::new(bits64(last, 64)));
            if solver.check_sat_with(&outside, SourceLoc::unknown()) == SmtResult::Unsat {
                return Ok(object);
            }
        }
    }
    Err("RV32 access does not resolve to a unique XDP object".into())
}

/// Only Sail's successful key assignment establishes this dereference.
pub(super) fn lookup_key(
    shared: &State,
    frame: &Frame,
    solver: &mut Solver<B129>,
    site: &Value,
    map_read: bool,
) -> Result<Access, String> {
    let Value::Struct(site) = site else {
        return Err("missing helper site".into());
    };
    let address = site
        .get(&name(shared, "key_addr")?)
        .ok_or("missing key pointer")?;
    Ok(Access {
        object: if map_read {
            Object::MapValue
        } else {
            locate(shared, frame, solver, address, 4)?
        },
        completed: true,
        write: false,
        bytes: 4,
        address: address.clone(),
    })
}
