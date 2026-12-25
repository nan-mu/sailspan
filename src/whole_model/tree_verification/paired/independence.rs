//! Independence is a predicate on two original occurrences at one input.
//! Both the relation search and plan checker use these same predicates.
use super::super::compare::{in_packet, overlap};
use super::*;

pub(super) fn packet(s: Site) -> bool {
    s.ordinal == 0 && matches!(s.kind, "packet_read" | "packet_write")
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Space {
    Packet,
    Map,
}

#[derive(Clone, Copy)]
pub(super) struct Permissions {
    pub packet: bool,
    /// Set only after validating the live slot on every active history.
    pub map: bool,
}

impl Permissions {
    pub fn space(self, site: Site) -> Option<Space> {
        if self.packet && packet(site) {
            Some(Space::Packet)
        } else if self.map && site.ordinal == 0 && matches!(site.kind, "map_read" | "map_write") {
            Some(Space::Map)
        } else {
            None
        }
    }
}

pub(super) fn read(s: Site) -> bool {
    matches!(s.kind, "packet_read" | "map_read")
}

pub(super) fn writer(kind: &str) -> Option<&'static str> {
    match kind {
        "packet_read" => Some("packet_write"),
        "map_read" => Some("map_write"),
        _ => None,
    }
}

// None is a structural barrier. A formula is still conditional on this
// particular input, even if one concrete execution made the swap possible.
pub(super) fn exchange(
    engine: &Engine<'_>,
    side: &Side,
    i: usize,
    j: usize,
    permissions: Permissions,
) -> Option<E> {
    if i == j {
        return None;
    }
    let ((s, x), (t, y)) = (&side.events[i], &side.events[j]);
    if s.kind == "context_read" && t.kind == "context_read" {
        // histories() proves successful slices of the immutable entry fields.
        return Some(E::Bool(true));
    }
    // Never move between storage classes or through a helper cut. Map
    // bounds and pointer authority were proved on the original words.
    let valid = match (permissions.space(*s)?, permissions.space(*t)?) {
        (Space::Packet, Space::Packet) if x.fields.len() == 3 && y.fields.len() == 3 => {
            and(in_packet(engine, x), in_packet(engine, y))
        }
        (Space::Map, Space::Map) if x.fields.len() == 5 && y.fields.len() == 5 => and(
            eq(x.fields["map_id"].clone(), y.fields["map_id"].clone()),
            eq(x.fields["key"].clone(), y.fields["key"].clone()),
        ),
        _ => return None,
    };
    if read(*s) && read(*t) {
        Some(valid)
    } else {
        Some(and(valid, not(overlap(x, y)?)))
    }
}

// A previously unmatched write cannot supply bytes for certified partial
// correspondences. Matched writes are checked by the full inversion test.
pub(super) fn past_conflict(read: &CaseProof, write: &CaseProof) -> E {
    overlap(read, write).unwrap_or(E::Bool(true))
}

// Compute entry vs write separately per byte. Using a 65-bit coordinate
// also handles the last address in a 64-bit space without wraparound.
pub(super) fn entry_byte(read: &CaseProof, k: u64, writes: &[&CaseProof]) -> E {
    let addr = E::Bvadd(
        E::ZeroExtend(1, read.fields["offset"].clone().into()).into(),
        E::ZeroExtend(1, bits64(k, 64).into()).into(),
    );
    let writes = writes
        .iter()
        .map(|write| {
            let start = E::ZeroExtend(1, write.fields["offset"].clone().into());
            let end = E::Bvadd(
                start.clone().into(),
                E::ZeroExtend(57, write.fields["width"].clone().into()).into(),
            );
            let mut covers = and(
                E::Bvule(start.into(), addr.clone().into()),
                E::Bvult(addr.clone().into(), end.into()),
            );
            for key in ["map_id", "key"] {
                if let (Some(v), Some(w)) = (read.fields.get(key), write.fields.get(key)) {
                    covers = and(covers, eq(v.clone(), w.clone()));
                }
            }
            covers
        })
        .collect();
    not(and(
        E::Bvult(bits64(k, 8).into(), read.fields["width"].clone().into()),
        combine(writes, false),
    ))
}
