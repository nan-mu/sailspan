//! Logical byte ranges and the native authority for an actual access.
use super::Value;
use std::sync::Arc;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum ObjectId {
    Packet,
    Context,
    Stack,
    ReadOnly,
    MapValue(u64),
}

impl ObjectId {
    pub(super) fn tag(self) -> u64 {
        match self {
            Self::Packet => 1,
            Self::Context => 2,
            Self::Stack => 3,
            Self::ReadOnly => 4,
            Self::MapValue(_) => 5,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize)]
pub enum Direction {
    Read,
    Write,
    LookupKey,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize)]
pub struct AccessRule {
    pub base_register: usize,
    pub displacement: i16,
    pub width: u8,
    pub direction: Direction,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PointerOrigin {
    /// Address supplied by the native request. A map key denotes its
    /// source object even when the read is used as another lookup's key.
    Native {
        address: Value,
        /// Physical stack pointer at the request, when the ABI supplies it.
        stack_pointer: Option<Value>,
        business_key: Option<Value>,
    },
    EntryRegister(usize),
    ContextField {
        instruction: u64,
        offset: i64,
    },
    ReadOnlyRelocation {
        instruction: u64,
    },
    Lookup {
        instruction: u64,
        key: Value,
        result: Value,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OffsetTerm {
    pub instruction: u64,
    pub register: usize,
    pub subtract: bool,
    pub operand: Value,
}

#[derive(Clone, Debug)]
pub struct BoundAccess {
    pub instruction: u64,
    pub file_offset: u64,
    pub width: u8,
    pub direction: Direction,
    /// Only when a typed address operand is part of the Sail ABI.
    pub rule: Option<AccessRule>,
    pub object: ObjectId,
    pub origin: Arc<PointerOrigin>,
    pub constant_offset: Option<i128>,
    pub variable_offset: Vec<OffsetTerm>,
    pub base: Value,
    pub offset: Value,
    /// Effective data in Sail's trace scope. A failed packet read has no data.
    pub data: Option<Value>,
    /// For lookup this is the submitted key. The identity of a map-backed
    /// key buffer belongs to its earlier lookup in `origin`.
    pub key: Option<Value>,
}

/// The map business key identifies a value object and is captured by lookup.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LogicalObject {
    Packet,
    Context,
    Stack,
    ReadOnly,
    MapValue { id: u64, business_key: Value },
}

/// A byte interval [start, start + width) in a logical object. The start is
/// a native value in the associated checkpoint, signed for the stack frame.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MemoryKey {
    pub object: LogicalObject,
    pub start: Value,
    pub width: u8,
}

impl BoundAccess {
    pub fn memory_key(&self) -> Option<MemoryKey> {
        let object = match self.object {
            ObjectId::Packet => LogicalObject::Packet,
            ObjectId::Context => LogicalObject::Context,
            ObjectId::Stack => LogicalObject::Stack,
            ObjectId::ReadOnly => LogicalObject::ReadOnly,
            ObjectId::MapValue(id) => {
                let key = match self.origin.as_ref() {
                    PointerOrigin::Lookup { key, .. }
                    | PointerOrigin::Native {
                        business_key: Some(key),
                        ..
                    } => key,
                    _ => return None,
                };
                LogicalObject::MapValue {
                    id,
                    business_key: key.clone(),
                }
            }
        };
        Some(MemoryKey {
            object,
            start: self.offset.clone(),
            width: self.width,
        })
    }
}
