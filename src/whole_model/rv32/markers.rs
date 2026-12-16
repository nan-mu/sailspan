//! Interpret the XDP request registers at their native write markers.
//! No scheduler, history, graph or query state is available in this module.
use super::*;
use crate::whole_model::{
    access::{BoundAccess, Direction, ObjectId, PointerOrigin},
    local::LocalRecord,
};
#[derive(Default)]
pub(in crate::whole_model) struct Capture {
    pub(in crate::whole_model) records: Vec<LocalRecord>,
    pub(in crate::whole_model) accesses: Vec<BoundAccess>,
}
impl Access {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn bind(
        &self,
        engine: &Engine,
        before: &Frame,
        pc: u64,
        event: Option<&NativeObservation>,
        data: &Value,
        lookup: bool,
    ) -> Result<BoundAccess, String> {
        let get = |id: &str| field(engine.shared, before, id);
        let (object, base) = match self.object {
            Object::Packet => (ObjectId::Packet, get("xdp_packet_base")?),
            Object::Context => (ObjectId::Context, get("xdp_ctx_base")?),
            Object::ReadOnly => (ObjectId::ReadOnly, get("xdp_rodata_base")?),
            Object::Stack => (ObjectId::Stack, get("xdp_stack_top")?),
            Object::MapValue => (
                ObjectId::MapValue(as_u64(get("xdp_map_id")?).ok_or("symbolic map id")?),
                get("xdp_last_map_ptr")?,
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
            file_offset: engine.image.instructions[&pc].file_offset,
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
                    engine
                        .access
                        .gpr(2)
                        .and_then(|g| g.root)
                        .and_then(|id| reg(before, id))
                        .cloned()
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

/// Index the same markers in an unbound native template. This uses the
/// original register references and the expressions at the marker, never
/// the final result as evidence for an earlier observation.
pub(in crate::whole_model) fn index(
    engine: &Engine,
    _pc: u64,
    _before: &Frame,
    _after: &Frame,
    ids: &[usize],
    events: &[Event<B129>],
    first_marker: &mut Option<usize>,
) -> Result<
    (
        Vec<crate::whole_model::inference::NativeCandidate>,
        Option<crate::whole_model::inference::NativeMemory>,
    ),
    String,
> {
    use crate::whole_model::inference::NativeCandidate;
    let shared = engine.shared;
    let call = name(shared, "rv32_call_boundary")?;
    let finish = name(shared, "xdp_action")?;
    let mut candidates = vec![];
    let mut defs = 0;
    for &event in ids {
        let raw = &events[event];
        if matches!(raw, Event::Smt(..)) {
            defs += 1;
        }
        let (kinds, marker, payload): (&[&'static str], _, _) = match raw {
            Event::ReadMem { value, .. } => (
                &[
                    "packet_read",
                    "context_read",
                    "rodata_read",
                    "map_read",
                    "runtime_packet_bounds",
                    "runtime_uninitialized_stack",
                ],
                None,
                value,
            ),
            Event::WriteMem { data, .. } => (
                &[
                    "packet_write",
                    "context_write",
                    "map_write",
                    "runtime_packet_bounds",
                ],
                None,
                data,
            ),
            Event::WriteReg(r, _, value) if *r == call => (
                &[
                    "helper_call",
                    "packet_read",
                    "rodata_read",
                    "map_read",
                    "map_lookup",
                    "runtime_packet_bounds",
                    "runtime_uninitialized_stack",
                ],
                Some(*r),
                value,
            ),
            Event::WriteReg(r, _, value) if *r == finish => (&["finish"], Some(*r), value),
            _ => continue,
        };
        first_marker.get_or_insert(event);
        for &kind in kinds {
            let ordinal = if marker == Some(call) {
                match kind {
                    "helper_call" => 0,
                    "map_lookup" => 2,
                    _ => 1,
                }
            } else {
                0
            };
            candidates.push(NativeCandidate {
                event,
                kind,
                ordinal,
                prefix_definitions: defs,
                payload: payload.clone(),
                marker,
                key: None,
                hit: None,
            });
        }
    }
    Ok((candidates, None))
}
