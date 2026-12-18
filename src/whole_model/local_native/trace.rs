//! Bind Isla's callback results and project the ordered actions of one step.
use std::borrow::Cow;

use super::*;
use isla_lib::smt::smtlib::Exp;

/// Isla declares the read value or success bit before invoking the callback.
/// The callback supplies exactly one defining equality for each result. Move
/// the binding to that equality, after the operands it uses, without touching
/// ordinary branch assertions (including later assertions on that result).
pub(super) struct Callbacks {
    pending: HashSet<Sym>,
}

impl Callbacks {
    pub(super) fn new(trace: &[&Event<B129>]) -> Self {
        let pending = trace
            .iter()
            .filter_map(|event| match event {
                Event::ReadMem {
                    value: Value::Symbolic(symbol),
                    ..
                }
                | Event::WriteMem { value: symbol, .. } => Some(*symbol),
                _ => None,
            })
            .collect();
        Self { pending }
    }

    pub(super) fn normalize<'a>(
        &mut self,
        event: &'a Event<B129>,
    ) -> Result<Option<Cow<'a, Event<B129>>>, String> {
        match event {
            Event::Smt(Def::DeclareConst(symbol, _), ..) if self.pending.contains(symbol) => {
                Ok(None)
            }
            Event::Smt(Def::Assert(Exp::Eq(lhs, rhs)), attrs, loc) => {
                if let Exp::Var(symbol) = lhs.as_ref()
                    && self.pending.remove(symbol)
                {
                    Ok(Some(Cow::Owned(Event::Smt(
                        Def::DefineConst(*symbol, rhs.as_ref().clone()),
                        *attrs,
                        *loc,
                    ))))
                } else {
                    Ok(Some(Cow::Borrowed(event)))
                }
            }
            Event::ReadMem {
                value: Value::Symbolic(symbol),
                ..
            }
            | Event::WriteMem { value: symbol, .. }
                if self.pending.contains(symbol) =>
            {
                Err("native XDP request reached Isla without its memory binding".into())
            }
            _ => Ok(Some(Cow::Borrowed(event))),
        }
    }
}

#[derive(Default)]
pub(super) struct Actions {
    tag: u64,
    selector: Option<ebpf::AccessRule>,
    pub(super) candidates: Vec<NativeCandidate>,
    pub(super) markers: Vec<NativeMarker>,
    pub(super) memory: Option<NativeMemory>,
    pub(super) finish: Option<Value>,
    call: bool,
    offset: Option<Value>,
    lookup_hit: Option<bool>,
    business_key: Option<Value>,
}

impl Actions {
    pub(super) fn new(
        business_key: Option<Value>,
        tag: u64,
        selector: Option<ebpf::AccessRule>,
    ) -> Self {
        Self {
            business_key,
            tag,
            selector,
            ..Self::default()
        }
    }

    pub(super) fn record(
        &mut self,
        id: usize,
        event: &Event<B129>,
        prefix_definitions: usize,
        shared: &State<'_>,
        frame: &Frame<'_>,
        ports: &crate::whole_model::architecture::Ports,
    ) -> Result<(), String> {
        use crate::whole_model::architecture::Port;
        let mut helper_key = false;
        let mut key = None;
        let mut hit = None;
        let (kind, marker, payload) = match event {
            Event::WriteReg(register, path, value) if path.is_empty() => {
                let (kind, payload) = match ports.role(*register) {
                    Some(Port::Offset) => {
                        self.offset = Some(value.clone());
                        return Ok(());
                    }
                    Some(Port::Call) => {
                        self.call = true;
                        ("helper_call", value.clone())
                    }
                    Some(Port::Hit) => {
                        let Value::Bool(result) = value else {
                            return Err("lookup branch did not establish membership".into());
                        };
                        self.lookup_hit = Some(*result);
                        return Ok(());
                    }
                    Some(Port::Pointer) => {
                        hit = Some(self.lookup_hit.ok_or("lookup result precedes membership")?);
                        ("map_lookup", value.clone())
                    }
                    Some(Port::Action) => {
                        self.finish = Some(value.clone());
                        return Ok(());
                    }
                    Some(Port::Status) if as_u64(value) == Some(1) => {
                        ("finish", self.finish.take().ok_or("missing EXIT action")?)
                    }
                    _ => return Ok(()),
                };
                (Some(kind), Some(*register), payload)
            }
            Event::ReadMem {
                value,
                address,
                bytes,
                ..
            }
            | Event::WriteMem {
                data: value,
                address,
                bytes,
                ..
            } => {
                let write = event.is_memory_write();
                let rule = self
                    .selector
                    .ok_or("native request lacks an XDP operand binding")?;
                helper_key = self.call && !write;
                let direction = if write {
                    Direction::Write
                } else if helper_key {
                    Direction::LookupKey
                } else {
                    Direction::Read
                };
                let width = u8::try_from(*bytes).map_err(|_| "native access width overflow")?;
                if direction != rule.direction || width != rule.width {
                    return Err("native request disagrees with its XDP operand binding".into());
                }
                let map_id = || {
                    reg(frame, name(shared, "xdp_map_id")?)
                        .and_then(as_u64)
                        .ok_or_else(|| "missing linked map identity".to_owned())
                };
                let (object, kind) = match self.tag {
                    1 => (
                        LogicalObject::Packet,
                        Some(if write { "packet_write" } else { "packet_read" }),
                    ),
                    2 => (
                        LogicalObject::Context,
                        Some(if write {
                            "context_write"
                        } else {
                            "context_read"
                        }),
                    ),
                    3 => (LogicalObject::Stack, None),
                    4 => (LogicalObject::ReadOnly, (!write).then_some("rodata_read")),
                    5 => (
                        LogicalObject::MapValue {
                            id: map_id()?,
                            business_key: self
                                .business_key
                                .clone()
                                .ok_or("missing captured map key")?,
                        },
                        Some(if write { "map_write" } else { "map_read" }),
                    ),
                    _ => return Err("native access without an authorized XDP object".into()),
                };
                let interval = MemoryKey {
                    object,
                    start: self.offset.take().ok_or("missing XDP request offset")?,
                    width,
                };
                // Plain loads, stores and the supported lookup each have a
                // single native request. Never silently replace an earlier one.
                if self.memory.is_some() {
                    return Err(
                        "multiple native requests in a single-access XDP instruction".into(),
                    );
                }
                self.memory = Some(NativeMemory {
                    rule: Some(rule),
                    direction,
                    key: interval.clone(),
                    address: address.clone(),
                    value: value.clone(),
                    lookup_map: helper_key.then(map_id).transpose()?,
                });
                key = Some(interval);
                (kind, None, value.clone())
            }
            _ => return Ok(()),
        };
        // A private key read has an action ordinal but no observation. Lookup
        // retains the same ordinal for stack and non-stack key arguments.
        let observation = kind.map(|kind| {
            let index = self.candidates.len();
            self.candidates.push(NativeCandidate {
                event: id,
                kind,
                ordinal: self.markers.len(),
                prefix_definitions,
                payload: payload.clone(),
                marker,
                key: key.clone(),
                hit,
            });
            index
        });
        self.markers.push(NativeMarker {
            event: id,
            observation,
            key,
            helper_key,
            hit,
            payload,
        });
        Ok(())
    }
}
