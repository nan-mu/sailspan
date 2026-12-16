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

use crate::whole_model::access::{Direction, ObjectId, PointerOrigin};
impl Access {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn bind(
        &self,
        site: &Site,
        before: &Frame,
        pc: u64,
        event: Option<&NativeObservation>,
        data: &Value,
        lookup: bool,
    ) -> Result<BoundAccess, String> {
        let get = |id: Field| id.read(site.shared, before);
        let (object, base) = match self.object {
            Object::Packet => (ObjectId::Packet, get(Field::PacketBase)?),
            Object::Context => (ObjectId::Context, get(Field::CtxBase)?),
            Object::ReadOnly => (ObjectId::ReadOnly, get(Field::RodataBase)?),
            Object::Stack => (ObjectId::Stack, get(Field::StackTop)?),
            Object::MapValue => (
                ObjectId::MapValue(as_u64(get(Field::MapId)?).ok_or("symbolic map id")?),
                get(Field::LastMapPtr)?,
            ),
        };
        let business_key = event.and_then(|e| e.fields.get("key")).cloned();
        if self.object == Object::MapValue && business_key.is_none() {
            return Err("map access lacks business key".into());
        }
        let offset = self.offset.clone();
        let key = if lookup {
            Some(data.clone())
        } else {
            business_key.clone()
        };
        Ok(BoundAccess {
            instruction: pc,
            file_offset: site.file_offset,
            width: self.bytes,
            direction: if lookup {
                Direction::LookupKey
            } else if self.write {
                Direction::Write
            } else {
                Direction::Read
            },
            rule: None,
            object,
            origin: Arc::new(PointerOrigin::Native {
                address: self.address.clone(),
                stack_pointer: if self.object == Object::Stack {
                    site.stack_pointer.clone()
                } else {
                    None
                },
                business_key,
            }),
            constant_offset: None,
            variable_offset: vec![],
            base: base.clone(),
            offset,
            data: Some(data.clone()),
            key,
        })
    }
}
