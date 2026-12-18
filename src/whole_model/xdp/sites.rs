//! Conservative, unbound candidates. A source event is not proof of a
//! successful access. Its object and interval are resolved at arrival.
use super::*;
use crate::whole_model::inference::{NativeCandidate, NativeMemory};
use isla_lib::ir::Name;

pub(in crate::whole_model) fn index(
    call: Name,
    finish: Name,
    ids: &[usize],
    events: &[Event<B129>],
    first_marker: &mut Option<usize>,
) -> Result<(Vec<NativeCandidate>, Option<NativeMemory>), String> {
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
