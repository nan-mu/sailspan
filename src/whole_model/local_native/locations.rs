//! Access coordinates in an original Isla prefix. A coordinate below is
//! relative to that execution, never a globally valid variable number.
use super::*;
use crate::whole_model::inference::ModelId;
use isla_lib::{ir::Ty, smt::Accessor};
use std::ops::Range;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Phase {
    Load,
    Execute,
    Save,
}

/// The binding supplies physical register identities and the two optional
/// transfer functions. The operation walk is the same for either model.
pub(in crate::whole_model::local) struct Roles {
    pub vector: Name,
    pub load: Option<Name>,
    pub save: Option<Name>,
    pub gprs: BTreeMap<Name, Slot>,
}

impl Roles {
    pub fn phase(&self, event: &Event<B129>, current: Phase) -> Phase {
        match event {
            Event::Function { name, call } if Some(*name) == self.load => {
                if *call {
                    Phase::Load
                } else {
                    Phase::Execute
                }
            }
            Event::Function { name, call } if Some(*name) == self.save => {
                if *call {
                    Phase::Save
                } else {
                    Phase::Execute
                }
            }
            _ => current,
        }
    }
}

/// One Sail register operation. For a structure the accessor list is in
/// root-to-leaf order; the value borrows the selected field of the event.
pub struct RegisterAccess<'a> {
    pub model: ModelId,
    pub root: Name,
    pub fields: Vec<Name>,
    pub value: &'a Value,
    pub at: usize,
    pub event: &'a Event<B129>,
    pub write: bool,
    pub phase: Phase,
}

pub struct VectorItem<'a> {
    pub model: ModelId,
    pub root: Option<Name>,
    pub index: &'a Value,
    pub value: &'a Value,
    pub at: usize,
    pub event: &'a Event<B129>,
    pub phase: Phase,
    /// A vector_update computes the updated item. Only the corresponding
    /// register assignment commits the vector.
    pub update: bool,
}

/// An instruction use and its reaching version, as operations in this
/// segment. Distinct writes remain distinct even when the values agree.
pub struct RegisterUse<'a> {
    pub access: RegisterAccess<'a>,
    pub slot: Slot,
    pub bits: Range<u32>,
    /// None is the segment input. A write names its own definition.
    pub definition: Option<&'a Event<B129>>,
    /// A failed transfer can leave a provisional computation in the
    /// execution trace, but cannot export it as an architectural write.
    pub committed: bool,
}

impl NativeCut {
    fn ordered(&self) -> impl Iterator<Item = (usize, Phase, &Event<B129>)> {
        let mut phase = Phase::Execute;
        self.operations().enumerate().map(move |(n, event)| {
            phase = self.roles.phase(event, phase);
            (self.range.start + n, phase, event)
        })
    }

    pub fn register_accesses(&self) -> impl Iterator<Item = RegisterAccess<'_>> {
        let model = self.declarations.model();
        self.ordered().filter_map(move |(at, phase, event)| {
            let (root, path, mut value, write) = match event {
                Event::ReadReg(root, path, value) => (*root, path, value, false),
                Event::WriteReg(root, path, value) => (*root, path, value, true),
                _ => return None,
            };
            let mut fields = vec![];
            for Accessor::Field(name) in path.iter().rev() {
                let Value::Struct(record) = value else {
                    return None;
                };
                value = record.get(name)?;
                fields.push(*name);
            }
            Some(RegisterAccess {
                model,
                root,
                fields,
                value,
                at,
                event,
                phase,
                write,
            })
        })
    }

    pub fn vector_items(&self) -> impl Iterator<Item = VectorItem<'_>> {
        self.ordered().filter_map(|(at, phase, event)| {
            let Event::Abstract {
                name,
                args,
                return_value,
                ..
            } = event
            else {
                return None;
            };
            if *name != self.roles.vector {
                return None;
            }
            let [Value::Ref(_), source, index, Value::Bool(update)] = args.as_slice() else {
                return None;
            };
            let root = match source {
                Value::Ref(r) => Some(*r),
                _ => None,
            };
            Some(VectorItem {
                model: self.declarations.model(),
                root,
                index,
                value: return_value,
                at,
                event,
                phase,
                update: *update,
            })
        })
    }
}

impl NativeExit {
    /// Operand registers, excluding load/save traffic. Reads consume the
    /// last instruction write, including stores of the same symbolic value.
    pub fn register_uses(&self) -> impl Iterator<Item = RegisterUse<'_>> {
        let origin = &self.origin;
        let mut defs = BTreeMap::new();
        let mut phase = Phase::Execute;
        for event in origin.prefix().take(origin.range.start) {
            phase = origin.roles.phase(event, phase);
            if let Event::WriteReg(id, _, _) = event
                && phase == Phase::Execute
                && origin.roles.gprs.contains_key(id)
            {
                defs.insert(*id, event);
            }
        }
        origin.register_accesses().filter_map(move |access| {
            if access.phase != Phase::Execute {
                return None;
            }
            let slot = *origin.roles.gprs.get(&access.root)?;
            let Ty::Bits(bits) = origin.declarations.register(access.model, access.root)? else {
                return None;
            };
            if access.write {
                defs.insert(access.root, access.event);
            }
            let definition = defs.get(&access.root).copied();
            let committed = !access.write || self.writes.contains_key(&slot);
            Some(RegisterUse {
                slot,
                bits: 0..*bits,
                definition,
                committed,
                access,
            })
        })
    }
}

/// A completed array request. The optional success symbol on an Isla
/// WriteMem callback is distinct from its data. A register-based store
/// instead names its last vector commit. Computed ABI fields with no
/// backing-array access remain available through NativeExit::memory.
pub struct NativeRequest<'a> {
    pub at: usize,
    pub event: &'a Event<B129>,
    pub address: &'a Value,
    pub data: &'a Value,
    pub bytes: u32,
    pub write: bool,
    pub success: Option<Sym>,
    pub register: Name,
    pub before: Sym,
    pub version: Sym,
}

impl NativeCut {
    pub fn memory_requests(&self) -> impl Iterator<Item = NativeRequest<'_>> {
        let mut array = self.storage;
        let mut previous = None;
        self.ordered()
            .filter_map(move |(at, _, event)| {
                let prior = previous.replace(event);
                if let Some(Event::Abstract {
                    name,
                    args,
                    return_value: Value::Symbolic(version),
                    ..
                }) = prior
                    && let [Value::Symbolic(before)] = args.as_slice()
                    && self.flat_port == Some(*name)
                {
                    let (address, data, bytes, success) = match event {
                        Event::ReadMem {
                            address,
                            value,
                            bytes,
                            ..
                        } => (address, value, *bytes, None),
                        Event::WriteMem {
                            address,
                            data,
                            bytes,
                            value,
                            ..
                        } => (address, data, *bytes, Some(*value)),
                        _ => return None,
                    };
                    return Some(NativeRequest {
                        at,
                        event,
                        address,
                        data,
                        bytes,
                        write: success.is_some(),
                        success,
                        register: *name,
                        before: *before,
                        version: *version,
                    });
                }
                let (register, before) = array?;
                let (address, data, bytes, success, version) = match event {
                    Event::ReadMem {
                        address,
                        value,
                        bytes,
                        ..
                    } => (address, value, *bytes, None, before),
                    Event::WriteMem {
                        address,
                        data,
                        bytes,
                        value,
                        ..
                    } => {
                        let Event::WriteReg(id, path, Value::Symbolic(version)) = prior? else {
                            return None;
                        };
                        if *id != register || !path.is_empty() {
                            return None;
                        }
                        (address, data, *bytes, Some(*value), *version)
                    }
                    _ => return None,
                };
                array = Some((register, version));
                Some(NativeRequest {
                    at,
                    event,
                    address,
                    data,
                    bytes,
                    write: success.is_some(),
                    success,
                    register,
                    before,
                    version,
                })
            })
            .chain(self.register_request())
    }
}
