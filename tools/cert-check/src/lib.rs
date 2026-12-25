//! Concrete, finite certificates. The caller supplies the observation policy.
//! No execution, solver calls, or plan discovery occur during checking.
#![forbid(unsafe_code)]

#[cfg(feature = "json")]
use serde::{Deserialize, Serialize};

mod joint;
#[cfg(feature = "json")]
mod json;
mod replay;
#[cfg(feature = "json")]
mod wire;

#[cfg(feature = "json")]
pub use json::{check_json, export_json, sha256};
use replay::Trace;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Mode {
    Strict,
    /// Caller attests exclusive storage, one live pointer and stable membership.
    Isolated,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
#[cfg_attr(
    feature = "json",
    derive(Serialize, Deserialize),
    serde(deny_unknown_fields)
)]
pub struct Key {
    pub map_id: u64,
    pub key: u32,
}

#[derive(Clone, Debug, Eq, PartialEq)]
#[cfg_attr(
    feature = "json",
    derive(Serialize, Deserialize),
    serde(deny_unknown_fields)
)]
pub struct Slot {
    pub key: Key,
    pub bytes: Vec<u8>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
#[cfg_attr(
    feature = "json",
    derive(Serialize, Deserialize),
    serde(deny_unknown_fields)
)]
pub struct Memory {
    pub packet: Vec<u8>,
    pub table: Vec<Slot>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
#[cfg_attr(
    feature = "json",
    derive(Serialize, Deserialize),
    serde(deny_unknown_fields)
)]
pub struct Input {
    pub packet_len: usize,
    pub entry: Memory,
    pub left_base: u32,
    pub right_base: u32,
    /// Shared logical context bytes at offsets 8 through 15.
    pub ctx_extra: [u8; 8],
}

/// Bytes are in increasing address order, least significant byte first.
/// The length encodes the full width, including any high zeroes.
#[derive(Clone, Debug, Eq, PartialEq)]
#[cfg_attr(
    feature = "json",
    derive(Serialize, Deserialize),
    serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)
)]
pub enum Event {
    ContextRead {
        offset: usize,
        bytes: Vec<u8>,
    },
    ContextWrite {
        offset: usize,
        bytes: Vec<u8>,
    },
    PacketRead {
        offset: usize,
        bytes: Vec<u8>,
    },
    PacketWrite {
        offset: usize,
        bytes: Vec<u8>,
    },
    MapLookup {
        key: Key,
        hit: bool,
    },
    MapRead {
        key: Key,
        offset: usize,
        bytes: Vec<u8>,
    },
    MapWrite {
        key: Key,
        offset: usize,
        bytes: Vec<u8>,
    },
    HelperCall {
        helper: u64,
        key: Key,
    },
    Finish {
        action: u64,
    },
    OutFault {
        code: u64,
        offset: u64,
        width: u64,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
#[cfg_attr(
    feature = "json",
    derive(Serialize, Deserialize),
    serde(deny_unknown_fields)
)]
pub struct Occurrence {
    pub id: usize,
    pub pc: u64,
    pub ordinal: u32,
    /// Required only on map reads/writes. Identifies the granting lookup.
    pub via: Option<usize>,
    pub event: Event,
}

pub type Word = Vec<Occurrence>;

#[derive(Clone, Debug, Eq, PartialEq)]
#[cfg_attr(
    feature = "json",
    derive(Serialize, Deserialize),
    serde(deny_unknown_fields)
)]
pub struct Label {
    pub ordinal: u32,
    pub event: Event,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
#[cfg_attr(
    feature = "json",
    derive(Serialize, Deserialize),
    serde(rename_all = "snake_case", deny_unknown_fields)
)]
pub enum Region {
    Packet,
    Slot(Key),
}

#[derive(Clone, Debug, Eq, PartialEq)]
#[cfg_attr(
    feature = "json",
    derive(Serialize, Deserialize),
    serde(deny_unknown_fields)
)]
pub struct Group {
    pub left: Vec<usize>,
    pub right: Vec<usize>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
#[cfg_attr(
    feature = "json",
    derive(Serialize, Deserialize),
    serde(deny_unknown_fields)
)]
pub struct Plan {
    pub left_moves: Vec<usize>,
    pub right_moves: Vec<usize>,
    pub groups: Vec<Group>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
#[cfg_attr(
    feature = "json",
    derive(Serialize, Deserialize),
    serde(deny_unknown_fields)
)]
pub struct Edge {
    pub left: usize,
    pub right: usize,
    pub proof: Plan,
}

#[derive(Clone, Debug, Eq, PartialEq)]
#[cfg_attr(
    feature = "json",
    derive(Serialize, Deserialize),
    serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)
)]
pub enum Witness {
    Count {
        left: usize,
        right: usize,
    },
    Barrier {
        index: usize,
        left: Label,
        right: Label,
    },
    Byte {
        index: usize,
        region: Region,
        offset: usize,
        left: u8,
        right: u8,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
#[cfg_attr(
    feature = "json",
    derive(Serialize, Deserialize),
    serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)
)]
pub enum Claim {
    Equivalent {},
    Different {
        from_right: bool,
        row: usize,
        /// One witness per peer in directory order. Values stay left/right.
        evidence: Vec<Witness>,
    },
    JointV6 {
        edges: Vec<Edge>,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
#[cfg_attr(
    feature = "json",
    derive(Serialize, Deserialize),
    serde(deny_unknown_fields)
)]
pub struct Certificate {
    pub assignment: Input,
    pub lhs: Vec<Word>,
    pub rhs: Vec<Word>,
    pub verdict: Claim,
}

struct Transfer<'a> {
    region: Region,
    write: bool,
    offset: usize,
    bytes: &'a [u8],
}

impl Event {
    fn access(&self) -> Option<Transfer<'_>> {
        use Event::*;
        let (region, write, offset, bytes) = match self {
            PacketRead { offset, bytes } => (Region::Packet, false, offset, bytes),
            PacketWrite { offset, bytes } => (Region::Packet, true, offset, bytes),
            MapRead { key, offset, bytes } => (Region::Slot(*key), false, offset, bytes),
            MapWrite { key, offset, bytes } => (Region::Slot(*key), true, offset, bytes),
            _ => return None,
        };
        Some(Transfer {
            region,
            write,
            offset: *offset,
            bytes,
        })
    }
}

impl Witness {
    fn proves(&self, l: &Trace, r: &Trace) -> bool {
        match self {
            Self::Count { left, right } => left != right && l.len() == *left && r.len() == *right,
            Self::Barrier { index, left, right } => {
                left != right
                    && l.get(*index).map(|s| &s.0) == Some(left)
                    && r.get(*index).map(|s| &s.0) == Some(right)
            }
            Self::Byte {
                index,
                region,
                offset,
                left,
                right,
            } => {
                let byte = |t: &Trace| t.get(*index)?.1.contents(*region)?.get(*offset).copied();
                left != right && byte(l) == Some(*left) && byte(r) == Some(*right)
            }
        }
    }
}

/// Mirrors CertCheck.cert_check. Rejection never implies a different program.
pub fn cert_check(mode: Mode, c: &Certificate) -> bool {
    let i = &c.assignment;
    if !i.valid() || c.lhs.is_empty() || c.rhs.is_empty() {
        return false;
    }
    let Some(l) = replay::project(mode, i, i.left_base, &c.lhs) else {
        return false;
    };
    let Some(r) = replay::project(mode, i, i.right_base, &c.rhs) else {
        return false;
    };
    match &c.verdict {
        Claim::Equivalent {} => l.iter().all(|t| r.contains(t)) && r.iter().all(|t| l.contains(t)),
        Claim::Different {
            from_right,
            row,
            evidence,
        } => {
            let (source, peers) = if *from_right { (&r, &l) } else { (&l, &r) };
            source.get(*row).is_some_and(|x| {
                evidence.len() == peers.len()
                    && evidence.iter().zip(peers).all(|(w, y)| {
                        if *from_right {
                            w.proves(y, x)
                        } else {
                            w.proves(x, y)
                        }
                    })
            })
        }
        Claim::JointV6 { edges } => {
            let mut left = vec![false; l.len()];
            let mut right = vec![false; r.len()];
            for e in edges {
                let (Some(x), Some(y)) = (l.get(e.left), r.get(e.right)) else {
                    return false;
                };
                if x != y || !joint::check(mode, &e.proof, &c.lhs[e.left], &c.rhs[e.right]) {
                    return false;
                }
                left[e.left] = true;
                right[e.right] = true;
            }
            left.iter().chain(&right).all(|&covered| covered)
        }
    }
}
