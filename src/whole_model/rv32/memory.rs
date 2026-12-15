//! Label Sail requests without selecting a model or re-reading memory.
use super::*;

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
    pub offset: Value,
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

    pub(super) fn read(&self, file_offset: u64, value: &Value) -> Option<NativeObservation> {
        Some(NativeObservation {
            file_offset,
            kind: self.read_kind()?,
            fields: BTreeMap::from([
                ("offset".into(), self.offset.clone()),
                ("value".into(), value.clone()),
                ("width".into(), bv(self.bytes.into(), 8)),
            ]),
        })
    }
}

// The marker must name the object chosen by the successful Sail arm.
// Never classify a symbolic address again with a different solver.
fn selected(tag: &Value) -> Result<Object, String> {
    match as_u64(tag) {
        Some(1) => Ok(Object::Packet),
        Some(2) => Ok(Object::Context),
        Some(3) => Ok(Object::Stack),
        Some(4) => Ok(Object::ReadOnly),
        Some(5) => Ok(Object::MapValue),
        _ => Err("unknown native access object".into()),
    }
}

/// The same request fields are available from the writes at a marker
/// and from the completed instruction's register file.
pub(super) fn request<'a>(
    shared: &State,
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
    let object = selected(get("xdp_object")?)?;
    let offset = get("xdp_object_offset")?.clone();
    let expected = match kind {
        Some("map_read" | "map_write") => Some(Object::MapValue),
        Some("packet_write" | "runtime_packet_bounds") => Some(Object::Packet),
        Some("context_write") => Some(Object::Context),
        Some("runtime_uninitialized_stack") => Some(Object::Stack),
        _ => None,
    };
    if expected.is_some_and(|k| k != object) {
        return Err("mismatched native memory role".into());
    }
    Ok(Some(Access {
        object,
        offset,
        completed: !matches!(
            kind,
            Some("runtime_packet_bounds" | "runtime_uninitialized_stack")
        ),
        write,
        address: address.clone(),
        bytes: *bytes as u8,
    }))
}

/// Only Sail's successful key assignment establishes this dereference.
pub(super) fn lookup_key<'a>(
    shared: &State,
    get: impl Fn(&str) -> Result<&'a Value, String>,
    map_read: bool,
) -> Result<Access, String> {
    let Value::Struct(site) = get("xdp_helper_site")? else {
        return Err("missing helper site".into());
    };
    let address = site
        .get(&name(shared, "key_addr")?)
        .ok_or("missing key pointer")?;
    let object = selected(get("xdp_object")?)?;
    // A formal length has no entry bound yet. Retain the object that
    // Sail actually selected, including a context branch that cannot be
    // authorized under the XDP input contract.
    if (object == Object::MapValue) != map_read {
        return Err("wrong object at helper key cut".into());
    }
    Ok(Access {
        object,
        offset: get("xdp_object_offset")?.clone(),
        completed: true,
        write: false,
        address: address.clone(),
        bytes: 4,
    })
}
