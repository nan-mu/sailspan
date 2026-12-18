//! Finite static memory requirements. Intervals describe the possible
//! coordinate of *one* byte in a logical object, never an entire array.
use super::*;
use crate::whole_model::access::{LogicalObject, ObjectId};

#[derive(Debug, Clone, Copy, Ord, PartialOrd, PartialEq, Eq)]
pub struct BytePosition {
    pub object: ObjectId,
    /// Inclusive possible offsets. A stack offset is relative to the
    /// backing top. Unknown offsets may alias every byte of this object.
    pub offsets: Option<(i64, i64)>,
    /// A missing identity is insufficient evidence for killing a byte.
    pub entry_frame: bool,
    pub map_key: Option<u64>,
}

impl BytePosition {
    pub(crate) fn unknown(m: &NativeMemory) -> Self {
        Self {
            object: match m.key.object {
                LogicalObject::Stack => ObjectId::Stack,
                LogicalObject::Context => ObjectId::Context,
                LogicalObject::Packet => ObjectId::Packet,
                LogicalObject::ReadOnly => ObjectId::ReadOnly,
                LogicalObject::MapValue { id, .. } => ObjectId::MapValue(id),
            },
            offsets: None,
            entry_frame: false,
            map_key: None,
        }
    }
    pub(crate) fn include(&mut self, rhs: Self) {
        self.offsets = match (self.offsets, rhs.offsets) {
            (Some((a, b)), Some((c, d))) => Some((a.min(c), b.max(d))),
            _ => None,
        };
        self.entry_frame &= rhs.entry_frame;
        if self.map_key != rhs.map_key {
            self.map_key = None;
        }
    }
    fn plus(self, k: u8) -> Self {
        let k = i64::from(k);
        Self {
            offsets: self
                .offsets
                .and_then(|(a, b)| Some((a.checked_add(k)?, b.checked_add(k)?))),
            ..self
        }
    }
    fn may_alias(self, rhs: Self) -> bool {
        if self.object != rhs.object {
            return false;
        }
        if let (Some(a), Some(b)) = (self.map_key, rhs.map_key)
            && a != b
        {
            return false;
        }
        match (self.offsets, rhs.offsets) {
            (Some((a, b)), Some((c, d))) => a <= d && c <= b,
            _ => true,
        }
    }
    /// All possible offsets of the read must be in the intersection of
    /// all write intervals, in a proven common live allocation.
    fn covered_by(self, store: Self, width: u8) -> bool {
        if self.object != store.object {
            return false;
        }
        match self.object {
            ObjectId::Stack if !(self.entry_frame && store.entry_frame) => return false,
            ObjectId::MapValue(_) if self.map_key.is_none() || self.map_key != store.map_key => {
                return false;
            }
            _ => (),
        }
        match (self.offsets, store.offsets) {
            (Some((a, b)), Some((c, d))) => {
                d <= a && c.checked_add(i64::from(width)).is_some_and(|end| b < end)
            }
            _ => false,
        }
    }
}

impl Requirements {
    pub(super) fn read(&mut self, base: BytePosition, width: u8, mask: u128) {
        for k in 0..width {
            let bits = (mask >> (u32::from(k) * 8)) as u8;
            if bits != 0 {
                *self.bytes.entry(base.plus(k)).or_default() |= bits;
            }
        }
    }
    pub(super) fn before_write(&mut self, base: BytePosition, width: u8) -> u128 {
        let mut bits = 0;
        self.bytes.retain(|at, &mut needed| {
            for k in 0..width {
                if at.may_alias(base.plus(k)) {
                    bits |= u128::from(needed) << (8 * u32::from(k));
                }
            }
            !at.covered_by(base, width)
        });
        bits
    }
}
