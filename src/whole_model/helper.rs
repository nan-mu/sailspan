//! Export the typed Sail helper snapshot separately from logical observations.
use super::{
    Frame, NativeObservation, State, Value, as_u64,
    ebpf::{MemoryKey, Register, Registers},
    name, observation, reg,
};
use crate::{
    equivalence::HelperCallSite,
    relation::{value_expr, value_smt},
};
use isla_lib::smt::{Sym, smtlib::Exp};

#[derive(Clone, Debug)]
pub struct HelperSnapshot {
    pub id: u64,
    pub arg_width: u64,
    pub arguments: [Value; 5],
    pub frame_base: u64,
    pub frame_top: u64,
    pub frame_bytes: Vec<Value>,
    pub frame_initialized: Option<Vec<Value>>,
    /// Provenance of R1–R5 and R10 at entry to the eBPF helper.
    pub register_bindings: Option<[Register; 6]>,
}

/// The successful map-key read from the native helper trace.
#[derive(Clone, Debug)]
pub struct HelperRead {
    pub key: MemoryKey,
    pub value: Value,
}

impl HelperRead {
    pub fn byte(&self, index: u8) -> Result<Option<Exp<Sym>>, String> {
        if index >= self.key.width {
            return Ok(None);
        }
        let low = u32::from(index) * 8;
        Ok(Some(Exp::Extract(
            low + 7,
            low,
            Box::new(value_smt(&self.value)?),
        )))
    }
}

/// RV32 preserves the keyed read before replacing the latest lookup result.
/// Older two-slot models have no such event.
pub(super) fn map_read(
    shared: &State,
    frame: &Frame,
    pc: u64,
) -> Result<Option<NativeObservation>, String> {
    let Some(slot) = shared.symtab.get("zxdp_helper_map_read") else {
        return Ok(None);
    };
    match observation(shared, reg(frame, slot), pc)? {
        None => Ok(None),
        Some((event, false))
            if event.kind == "map_read" && as_u64(&event.fields["width"]) == Some(4) =>
        {
            Ok(Some(event))
        }
        _ => Err("invalid Sail helper map read".into()),
    }
}

pub(super) fn snapshot(
    shared: &State,
    before: &Frame,
    frame: &Frame,
    pc: u64,
) -> Result<HelperCallSite, String> {
    let site =
        reg(frame, name(shared, "xdp_helper_site")?).ok_or("missing Sail helper call site")?;
    snapshot_value(shared, before, site, pc)
}

pub(super) fn snapshot_value(
    shared: &State,
    before: &Frame,
    site: &Value,
    pc: u64,
) -> Result<HelperCallSite, String> {
    let mut call = render(&native_snapshot(shared, site, None)?, pc)?;
    // A dispatcher link writes ra only. Read argument validity before
    // the call, since the returned frame clobbers all five slots again.
    if shared.symtab.get("zrv32_dirty_gprs").is_some() {
        let dirty = super::rv32::dirty_gprs(shared, before)?;
        call.invalid_arguments = (0..5).filter(|i| dirty & (1 << (11 + i)) != 0).collect();
    }
    Ok(call)
}

pub(super) fn render(site: &HelperSnapshot, pc: u64) -> Result<HelperCallSite, String> {
    Ok(HelperCallSite {
        pc,
        id: site.id,
        arg_width: site.arg_width,
        invalid_arguments: Vec::new(),
        arguments: site
            .arguments
            .iter()
            .map(value_expr)
            .collect::<Result<_, _>>()?,
        frame_base: site.frame_base,
        frame_top: site.frame_top,
        frame_bytes: site
            .frame_bytes
            .iter()
            .map(value_expr)
            .collect::<Result<_, _>>()?,
    })
}

/// Snapshot the ABI at Call_Request, before the environment reads the key
/// or clobbers the argument registers. Unused slots are evidence only.
pub(super) fn request(
    shared: &State,
    frame: &Frame,
    registers: &Registers,
    id: &Value,
) -> Result<HelperSnapshot, String> {
    let Some(Value::Vector(gprs)) = reg(frame, name(shared, "xdp_regs")?) else {
        return Err("missing XDP register file at helper request".into());
    };
    let Some(Value::Vector(bytes)) = reg(frame, name(shared, "xdp_stack")?) else {
        return Err("missing XDP stack at helper request".into());
    };
    let top = gprs
        .get(10)
        .and_then(as_u64)
        .ok_or("unbound helper frame pointer")?;
    let backing = reg(frame, name(shared, "xdp_stack_top")?)
        .and_then(as_u64)
        .and_then(|end| end.checked_sub(bytes.len() as u64))
        .ok_or("invalid stack backing")?;
    let base = top.checked_sub(512).ok_or("invalid XDP stack top")?;
    let start = base
        .checked_sub(backing)
        .ok_or("frame precedes its backing")? as usize;
    Ok(HelperSnapshot {
        id: as_u64(id).ok_or("symbolic helper ID")?,
        arg_width: 64,
        arguments: std::array::from_fn(|index| gprs[index + 1].clone()),
        frame_base: base,
        frame_top: top,
        frame_bytes: bytes
            .get(start..start + 512)
            .ok_or("incomplete XDP frame")?
            .to_vec(),
        frame_initialized: None,
        register_bindings: Some(
            [1, 2, 3, 4, 5, 10].map(|index| registers.binding(index).unwrap().clone()),
        ),
    })
}

fn native_snapshot(
    shared: &State,
    site: &Value,
    registers: Option<&Registers>,
) -> Result<HelperSnapshot, String> {
    let concrete = |value, key| {
        as_u64(field(shared, value, key)?)
            .ok_or_else(|| format!("non-concrete Sail helper field {key}"))
    };
    let helper_frame = field(shared, site, "frame")?;
    let base = concrete(helper_frame, "base")?;
    let top = concrete(helper_frame, "top")?;
    let backing = concrete(helper_frame, "backing_base")?;
    let Value::Vector(bytes) = field(shared, helper_frame, "bytes")? else {
        return Err("Sail helper frame has no byte vector".into());
    };
    let index = |addr: u64| {
        addr.checked_sub(backing)
            .and_then(|off| usize::try_from(off).ok())
            .ok_or("Sail helper frame is outside its backing object")
    };
    let range = index(base)?..index(top)?;
    let frame_bytes = bytes
        .get(range.clone())
        .ok_or("Sail helper frame is outside its backing object")?
        .to_vec();
    let Value::Vector(arguments) = field(shared, site, "args")? else {
        return Err("Sail helper site has no arguments".into());
    };
    let arguments: &[Value; 5] = arguments
        .as_slice()
        .try_into()
        .map_err(|_| "Sail helper site must carry five ABI argument slots")?;
    let width = concrete(site, "arg_width")?;
    if !matches!(width, 32 | 64) {
        return Err("unrecognized Sail helper argument width".into());
    }
    let initialized = match helper_frame {
        Value::Struct(fields) => name(shared, "initialized")
            .ok()
            .and_then(|id| fields.get(&id)),
        _ => None,
    };
    let frame_initialized = match initialized {
        Some(Value::Vector(initialized)) => Some(
            initialized
                .get(range)
                .ok_or("Sail helper initialization vector does not cover its frame")?
                .to_vec(),
        ),
        Some(_) => return Err("Sail helper initialization state is not a vector".into()),
        None => None,
    };
    Ok(HelperSnapshot {
        id: concrete(site, "id")?,
        arg_width: width,
        arguments: arguments.clone(),
        frame_base: base,
        frame_top: top,
        frame_bytes,
        frame_initialized,
        register_bindings: registers.map(|registers| {
            [1, 2, 3, 4, 5, 10].map(|index| registers.binding(index).unwrap().clone())
        }),
    })
}

pub(super) fn logical_arguments<'a>(
    shared: &State,
    frame: &'a Frame<'_>,
) -> Result<&'a [Value], String> {
    let count = reg(frame, name(shared, "xdp_helper_logical_count")?)
        .and_then(as_u64)
        .ok_or("invalid Sail helper argument count")?;
    let Some(Value::Vector(arguments)) = reg(frame, name(shared, "xdp_helper_logical_args")?)
    else {
        return Err("missing Sail helper logical arguments".into());
    };
    arguments
        .get(..count as usize)
        .ok_or_else(|| "Sail helper argument count exceeds its logical slots".into())
}

fn field<'a>(shared: &State, value: &'a Value, field: &str) -> Result<&'a Value, String> {
    match value {
        Value::Struct(fields) => fields
            .get(&name(shared, field)?)
            .ok_or_else(|| format!("Sail helper site lacks {field}")),
        _ => Err(format!("invalid Sail helper record for {field}")),
    }
}
