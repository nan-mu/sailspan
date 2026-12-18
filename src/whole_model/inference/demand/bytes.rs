//! Read positions in the *incoming* Sail state. Keep the original
//! vector and bindings. No event or copied version of the vector is made.
use super::*;
use crate::{
    relation::value_smt,
    whole_model::{STACK_SIZE, access::ObjectId, as_u64},
};
use isla_lib::smt::smtlib::Exp;

pub struct ByteBinding {
    pub storage: Slot,
    pub mask: u8,
    label: &'static str,
}

/// A possible cell, not an assertion that this key is present or that the
/// helper selected this slot. Those conditions belong to the actual cut.
pub struct MapCell<'a> {
    pub index: usize,
    pub key: &'a Value,
    pub present: &'a Value,
}

pub struct ByteTerm<'a> {
    pub offset: i64,
    pub expression: Expression,
    pub cell: Option<MapCell<'a>>,
}

fn vector<'a>(global: &'a GlobalRelation, label: &str) -> Option<&'a [Value]> {
    let Value::Vector(v) = global.state.get(label)?.as_ref() else {
        return None;
    };
    Some(v)
}

fn interval(at: BytePosition, lo: i64, n: usize) -> std::ops::Range<i64> {
    let hi = lo + n as i64;
    match at.offsets {
        Some((from, until)) => lo.max(from)..hi.min(until.saturating_add(1)),
        None => lo..hi,
    }
}

impl AppliedDemand {
    pub(super) fn bind_byte(
        &mut self,
        input: &InputRelation,
        entities: &Entities,
        at: BytePosition,
        mask: u8,
    ) {
        if let Some(prior) = self.bytes.get_mut(&at) {
            prior.mask |= mask;
            return;
        }
        let slot = entities.storage(at.object);
        let label = entities
            .coordinate(slot.register)
            .expect("checked storage port");
        self.inputs.insert(slot, label);
        let global = &input.global;
        let mut include = |v: &Value| {
            if let Value::Symbolic(x) = v
                && let Some(&id) = input.mapping.get(x)
            {
                self.symbols.insert(id);
            }
        };
        let values = vector(global, label).expect("bound XDP array");
        match at.object {
            ObjectId::MapValue(_) => {
                let count = as_u64(&global.state["xdp_map_entries"]).unwrap_or(values.len() as u64)
                    as usize;
                for member in [label, "xdp_map_keys", "xdp_map_present"] {
                    for v in vector(global, member).into_iter().flatten().take(count) {
                        include(v);
                    }
                }
            }
            _ => {
                let lo = first(at.object);
                for off in interval(at, lo, values.len()) {
                    if at.object == ObjectId::Context && off < 8 {
                        include(&global.state["xdp_packet_base"]);
                        if off >= 4 {
                            include(&global.state["xdp_len"]);
                        }
                    } else {
                        include(&values[(off - lo) as usize]);
                    }
                }
            }
        }
        self.bytes.insert(
            at,
            ByteBinding {
                storage: slot,
                mask,
                label,
            },
        );
    }
}

fn first(object: ObjectId) -> i64 {
    if object == ObjectId::Stack {
        -(STACK_SIZE as i64)
    } else {
        0
    }
}

impl InputRelation {
    /// Each term uses this arrival's symbol map. A symbolic position
    /// enumerates possible locations only, never packet values. The
    /// occurrence identifies the effective address and source version.
    pub fn demanded_bytes(
        &self,
        site: ObservationKey,
        at: BytePosition,
    ) -> Result<impl Iterator<Item = ByteTerm<'_>>, String> {
        let binding = self
            .demands
            .get(&site)
            .and_then(|x| x.bytes.get(&at))
            .ok_or("no byte demand here")?;
        let global = &self.global;
        let v = vector(global, binding.label).ok_or("missing backing vector")?;
        let lo = first(at.object);
        let map = matches!(at.object, ObjectId::MapValue(_));
        let (keys, present, count, width) = if map {
            let keys = vector(global, "xdp_map_keys").ok_or("missing map keys")?;
            let present = vector(global, "xdp_map_present").ok_or("missing map membership")?;
            let n =
                as_u64(&global.state["xdp_map_entries"]).ok_or("missing map capacity")? as usize;
            let width =
                as_u64(&global.state["xdp_map_value_width"]).ok_or("missing map width")? as usize;
            if n > v.len().min(keys.len()).min(present.len()) || width > 8 {
                return Err("invalid map byte coordinates".into());
            }
            (keys, present, n, width)
        } else {
            (&[][..], &[][..], 1, v.len())
        };
        let offsets = interval(at, lo, width);
        // The pointer fields are derived by the shared XDP contract.
        // One adapter initializes these bytes at entry and the other
        // computes them directly on a load.
        let base = value_smt(&global.state["xdp_packet_base"])?;
        let length = value_smt(&global.state["xdp_len"])?;
        Ok((0..count).flat_map(move |index| {
            let base = base.clone();
            let length = length.clone();
            offsets.clone().map(move |offset| {
                let cell = map.then(|| MapCell {
                    index,
                    key: &keys[index],
                    present: &present[index],
                });
                let from_word = |word: Expression, byte: i64| {
                    let low = 8 * (byte as u32);
                    Exp::Extract(low + 7, low, word.into())
                };
                let expression = if map {
                    from_word(value_smt(&v[index]).expect("map value word"), offset)
                } else if at.object == ObjectId::Context && offset < 8 {
                    let word = if offset < 4 {
                        base.clone()
                    } else {
                        Exp::Bvadd(base.clone().into(), length.clone().into())
                    };
                    from_word(word, offset % 4)
                } else {
                    value_smt(&v[(offset - lo) as usize]).expect("native byte")
                };
                ByteTerm {
                    offset,
                    expression,
                    cell,
                }
            })
        }))
    }
}
