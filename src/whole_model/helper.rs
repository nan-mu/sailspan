//! Export the typed Sail helper snapshot separately from logical observations.
use super::{Frame, State, Value, as_u64, name, reg};
use crate::{
    equivalence::{HelperCallSite, Observation},
    relation::value_expr,
};

pub(super) fn snapshot(shared: &State, frame: &Frame, pc: u64) -> Result<HelperCallSite, String> {
    let site =
        reg(frame, name(shared, "xdp_helper_site")?).ok_or("missing Sail helper call site")?;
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
    let frame_bytes = bytes
        .get(index(base)?..index(top)?)
        .ok_or("Sail helper frame is outside its backing object")?
        .iter()
        .map(value_expr)
        .collect::<Result<_, _>>()?;
    let Value::Vector(arguments) = field(shared, site, "args")? else {
        return Err("Sail helper site has no arguments".into());
    };
    if arguments.len() != 5 {
        return Err("Sail helper site must carry five ABI argument slots".into());
    }
    let arguments = arguments.iter().map(value_expr).collect::<Result<_, _>>()?;
    let width = concrete(site, "arg_width")?;
    if !matches!(width, 32 | 64) {
        return Err("unrecognized Sail helper argument width".into());
    }
    Ok(HelperCallSite {
        pc,
        id: concrete(site, "id")?,
        arg_width: width,
        arguments,
        frame_base: base,
        frame_top: top,
        frame_bytes,
    })
}

pub(super) fn logical_arguments(
    shared: &State,
    frame: &Frame,
    observation: &mut Observation,
) -> Result<(), String> {
    let count = reg(frame, name(shared, "xdp_helper_logical_count")?)
        .and_then(as_u64)
        .ok_or("invalid Sail helper argument count")?;
    let Some(Value::Vector(arguments)) = reg(frame, name(shared, "xdp_helper_logical_args")?)
    else {
        return Err("missing Sail helper logical arguments".into());
    };
    let arguments = arguments
        .get(..count as usize)
        .ok_or("Sail helper argument count exceeds its logical slots")?;
    for (index, argument) in arguments.iter().enumerate() {
        observation
            .fields
            .insert(format!("arg{}", index + 1), value_expr(argument)?);
    }
    Ok(())
}

fn field<'a>(shared: &State, value: &'a Value, field: &str) -> Result<&'a Value, String> {
    match value {
        Value::Struct(fields) => fields
            .get(&name(shared, field)?)
            .ok_or_else(|| format!("Sail helper site lacks {field}")),
        _ => Err(format!("invalid Sail helper record for {field}")),
    }
}
