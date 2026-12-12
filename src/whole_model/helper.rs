//! Values read by the helper in the native trace.
use super::{Frame, State, Value, as_u64, ebpf::MemoryKey, name, reg};
use crate::relation::value_smt;
use isla_lib::smt::{Sym, smtlib::Exp};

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
