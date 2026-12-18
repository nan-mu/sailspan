//! Values read by the helper in the native trace.
use super::{Value, ebpf::MemoryKey};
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
