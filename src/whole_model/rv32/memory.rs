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
