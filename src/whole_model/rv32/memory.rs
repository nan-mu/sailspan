//! Project completed Sail requests, including reads that do not emit a write event.
use super::*;
use isla_lib::smt::smtlib::bits64;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Object {
    Packet,
    Context,
    Stack,
    ReadOnly,
    MapValue,
}

#[derive(Clone, Debug, Serialize)]
pub struct Access {
    pub object: Object,
    /// Object-relative byte offset. Stack offsets start at the backing base.
    pub offset: String,
    /// False for a faulting request. Its data is not a committed result.
    pub completed: bool,
    pub write: bool,
    pub address: String,
    pub bytes: u8,
    pub value: String,
}

impl Access {
    pub(super) fn observation(&self, pc: u64) -> Option<Observation> {
        if self.write || !self.completed {
            return None;
        }
        let kind = match self.object {
            Object::Packet => "packet_read",
            Object::Context => "context_read",
            Object::ReadOnly => "rodata_read",
            // Stack traffic is private. Sail already emits keyed map reads.
            Object::Stack | Object::MapValue => return None,
        };
        Some(Observation {
            pc,
            kind: kind.into(),
            fields: BTreeMap::from([
                ("value".into(), self.value.clone()),
                ("width".into(), format!("#x{:02x}", self.bytes)),
                ("offset".into(), self.offset.clone()),
            ]),
        })
    }
}

pub(super) fn request(
    shared: &State,
    frame: &Frame,
    solver: &mut Solver<B129>,
    observations: &[Observation],
) -> Result<Option<Access>, String> {
    let get = |id| field(shared, frame, id);
    match get("rv32_data_seen")? {
        Value::Bool(false) => return Ok(None),
        Value::Bool(true) => {}
        _ => return Err("symbolic RV32 request status".into()),
    }
    let Value::Enum(kind) = get("rv32_request_kind_reg")? else {
        return Err("symbolic RV32 request kind".into());
    };
    let member = shared.type_info.enums[&kind.enum_id.to_name()][kind.member];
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
    let (object, offset) = match observations.first() {
        Some(event) if matches!(event.kind.as_str(), "map_read" | "map_write") => {
            (Object::MapValue, event.fields["offset"].clone())
        }
        Some(event)
            if matches!(
                event.kind.as_str(),
                "packet_write" | "runtime_packet_bounds"
            ) =>
        {
            (Object::Packet, event.fields["offset"].clone())
        }
        Some(event) if event.kind == "context_write" => {
            (Object::Context, event.fields["offset"].clone())
        }
        _ => locate(shared, frame, solver, address, *bytes as u64)?,
    };
    Ok(Some(Access {
        object,
        offset,
        completed: !observations.iter().any(|event| {
            event.kind == "runtime_packet_bounds" || event.kind == "runtime_uninitialized_stack"
        }),
        write,
        address: value_expr(address)?,
        bytes: *bytes as u8,
        value: value_expr(get("rv32_request_data")?)?,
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
) -> Result<(Object, String), String> {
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
                return Ok((object, value_expr(&bv(off, 64))?));
            }
        } else {
            let off = Exp::Bvsub(
                Box::new(relation::value_smt(address)?),
                Box::new(bits64(base, 64)),
            );
            let outside = Exp::Bvugt(Box::new(off), Box::new(bits64(last, 64)));
            if solver.check_sat_with(&outside, SourceLoc::unknown()) == SmtResult::Unsat {
                return Ok((
                    object,
                    format!("(bvsub {} #x{base:016x})", value_expr(address)?),
                ));
            }
        }
    }
    Err("RV32 access does not resolve to a unique XDP object".into())
}

/// The XDP lookup ABI supplies a four-byte key pointer in argument two.
/// Its actual read result is the key emitted by Sail, including on a miss.
pub(super) fn lookup_key(
    shared: &State,
    frame: &Frame,
    solver: &mut Solver<B129>,
    call: &HelperCallSite,
    map_read: Option<&Observation>,
) -> Result<Access, String> {
    let Value::Struct(site) = field(shared, frame, "xdp_helper_site")? else {
        return Err("missing helper snapshot".into());
    };
    let Some(Value::Vector(args)) = site.get(&name(shared, "args")?) else {
        return Err("missing helper arguments".into());
    };
    let address = args.get(1).ok_or("missing key pointer")?;
    if call.id != 1 || call.arguments[1] != value_expr(address)? {
        return Err("lookup disagrees with the current helper request".into());
    }
    let (object, offset, value) = if let Some(read) = map_read {
        // The returned frame's latest pointer and key describe the *new*
        // lookup, even on a miss. Only the saved read identifies its source.
        (
            Object::MapValue,
            read.fields["offset"].clone(),
            read.fields["value"].clone(),
        )
    } else {
        let (object, offset) = locate(shared, frame, solver, address, 4)?;
        let key = value_expr(field(shared, frame, "xdp_helper_key")?)?;
        (object, offset, format!("((_ zero_extend 32) {key})"))
    };
    Ok(Access {
        object,
        offset,
        completed: true,
        write: false,
        bytes: 4,
        address: call.arguments[1].clone(),
        value,
    })
}
