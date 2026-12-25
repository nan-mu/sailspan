//! Each successful lookup appends its *logical* slot to the observation
//! domain. Equal keys may recur. The last pointer alone authorizes access,
//! but an update must also change every earlier view of that same slot.
use super::super::solver::{Values, or};
use super::*;
use crate::whole_model::MapContract;

/// A grant from the caller, never inferred from a receipt or from equal
/// sampled outputs. This is stronger than the ordinary packet assumption.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct MapIsolation {
    pub exclusive_storage: bool,
    pub single_live_pointer: bool,
    pub no_concurrent_modification: bool,
}

impl MapIsolation {
    pub const EXCLUSIVE: Self = Self {
        exclusive_storage: true,
        single_live_pointer: true,
        no_concurrent_modification: true,
    };
}

#[derive(Debug, Serialize)]
pub struct MapRefinement {
    pub grant: MapIsolation,
    pub contract: Option<MapContract>,
    pub requires: [&'static str; 3],
    /// Only histories containing lookups. Case IDs refer to the original
    /// producer chains, including every miss and every nonmovable barrier.
    pub histories: [Vec<MapHistory>; 2],
}

#[derive(Debug, Serialize)]
pub struct MapHistory {
    pub cases: Vec<usize>,
    pub barriers: Vec<usize>,
    pub lookups: Vec<Lookup>,
}

#[derive(Debug, Serialize)]
pub struct Lookup {
    pub request: usize,
    pub lookup: usize,
    pub hit: bool,
    pub accesses: Vec<Access>,
}

#[derive(Debug, Serialize)]
pub struct Access {
    pub write: bool,
    pub location: Location,
}

impl MapRefinement {
    pub(super) fn new(grant: MapIsolation, contract: &InputContract) -> Self {
        Self {
            grant,
            contract: contract.map.clone(),
            histories: Default::default(),
            requires: [
                "exclusive non-aliased map values for one invocation, no concurrent mutation or intermediate observers",
                "only the most recent successful lookup authorizes one live pointer, revoked at the next helper call",
                "pure successful reads, stable keys and membership, no unmodeled map changes by helpers",
            ],
        }
    }
}

#[derive(Debug, PartialEq, Eq, Clone, Serialize)]
pub struct SlotValue {
    pub map_id: u64,
    pub key: u64,
    pub bytes: Vec<u64>,
}

#[derive(Clone)]
pub(super) struct Slot {
    map_id: u64,
    key: E,
    bytes: Vec<E>,
}

impl Slot {
    pub(super) fn concrete(&self, model: &mut Values<'_>) -> Result<SlotValue, String> {
        Ok(SlotValue {
            map_id: self.map_id,
            key: model.scalar(&self.key)?,
            bytes: self
                .bytes
                .iter()
                .map(|v| model.scalar(v))
                .collect::<Result<_, _>>()?,
        })
    }

    pub(super) fn same(&self, other: &Self) -> E {
        if self.map_id != other.map_id || self.bytes.len() != other.bytes.len() {
            return E::Bool(false);
        }
        let mut tests = vec![eq(self.key.clone(), other.key.clone())];
        tests.extend(
            self.bytes
                .iter()
                .cloned()
                .zip(other.bytes.iter().cloned())
                .map(|(a, b)| eq(a, b)),
        );
        combine(tests, true)
    }
}

#[derive(Default)]
pub(super) struct State {
    pub slots: Vec<Slot>,
    pub lookups: Vec<Lookup>,
    live: bool,
    request: Option<(usize, bool)>,
}

// One-hot under the common input contract (array index or hash ownership).
// The selected value is used only on a proved hit. Share internal nodes to
// avoid deep terms even for a symbolic business key and 256 input slots.
fn select(engine: &mut Engine<'_>, key: &E, slots: std::ops::Range<usize>) -> (E, E) {
    if slots.len() == 1 {
        return engine.map_slot(slots.start, key.clone());
    }
    let mid = slots.start + slots.len() / 2;
    let (left, a) = select(engine, key, slots.start..mid);
    let (right, b) = select(engine, key, mid..slots.end);
    // Use the producer's last-match convention even on the enlarged
    // query domain where hash ownership is temporarily omitted.
    (
        engine.bind(or(left, right.clone())),
        engine.bind(E::Ite(right.into(), b.into(), a.into())),
    )
}

impl State {
    fn lookup(
        &mut self,
        engine: &mut Engine<'_>,
        map: &MapContract,
        guard: &E,
        call: &CaseProof,
        lookup: &CaseProof,
        budget: &mut Budget,
    ) -> Result<(), String> {
        budget.charge(map.entries + self.slots.len() * map.value_bytes as usize)?;
        let key = &lookup.fields["key"];
        let hit = &lookup.fields["hit"];
        let (present, entry) = select(engine, key, 0..map.entries);
        let success = eq(hit.clone(), bits64(1, 8));
        let valid = combine(
            vec![
                eq(call.fields["helper_id"].clone(), bits64(1, 64)),
                eq(call.fields["map_id"].clone(), bits64(map.id, 64)),
                eq(lookup.fields["map_id"].clone(), bits64(map.id, 64)),
                eq(call.fields["key"].clone(), key.clone()),
                eq(
                    hit.clone(),
                    E::Ite(present.into(), bits64(1, 8).into(), bits64(0, 8).into()),
                ),
            ],
            true,
        );
        engine.exclude(
            and(guard.clone(), not(valid)),
            "invalid lookup request, map identity or membership",
        )?;
        // Miss-only paths retain the full lookup and have no access grant.
        if !engine.sat(&and(guard.clone(), success.clone()))? {
            return Ok(());
        }
        engine.exclude(
            and(guard.clone(), not(success)),
            "ambiguous map lookup result",
        )?;
        let mut bytes: Vec<_> = (0..map.value_bytes).map(|i| byte(&entry, i)).collect();
        for prior in &self.slots {
            let same = eq(prior.key.clone(), key.clone());
            for (v, old) in bytes.iter_mut().zip(&prior.bytes) {
                *v = engine.bind(E::Ite(
                    same.clone().into(),
                    old.clone().into(),
                    v.clone().into(),
                ));
            }
        }
        self.slots.push(Slot {
            map_id: map.id,
            key: key.clone(),
            bytes,
        });
        self.live = true;
        Ok(())
    }

    fn access(
        &mut self,
        engine: &mut Engine<'_>,
        guard: &E,
        c: &CaseProof,
        write: bool,
        budget: &mut Budget,
    ) -> Result<(), String> {
        let slot = self
            .slots
            .last()
            .filter(|_| self.live)
            .ok_or("map access without a live successful lookup")?;
        if c.fields.len() != 5 {
            return Err("extra map access fields".into());
        }
        let key = slot.key.clone();
        let same = and(
            eq(c.fields["map_id"].clone(), bits64(slot.map_id, 64)),
            eq(c.fields["key"].clone(), key.clone()),
        );
        engine.exclude(
            and(guard.clone(), not(same)),
            "map access outside the current lookup slot",
        )?;
        let (offset, width) =
            fixed_location(engine, guard, c, "symbolic map access offset or width")?;
        if offset
            .checked_add(u64::from(width))
            .is_none_or(|end| end > slot.bytes.len() as u64)
        {
            return Err("map access exceeds value bounds".into());
        }
        let offset = offset as usize;
        let bytes = (0..width).map(|i| byte(&c.fields["value"], i));
        if !write {
            let tests = bytes
                .zip(&slot.bytes[offset..])
                .map(|(a, b)| eq(a, b.clone()))
                .collect();
            let bad = and(guard.clone(), not(combine(tests, true)));
            if engine.residual(&bad)? {
                return Err("unproved map read byte source".into());
            }
        } else {
            budget.charge(self.slots.len() * width as usize)?;
            let (latest, prior) = self.slots.split_last_mut().unwrap();
            for (i, value) in bytes.enumerate() {
                latest.bytes[offset + i] = value;
            }
            for slot in prior {
                let same = eq(slot.key.clone(), key.clone());
                for i in offset..offset + width as usize {
                    slot.bytes[i] = engine.bind(E::Ite(
                        same.clone().into(),
                        latest.bytes[i].clone().into(),
                        slot.bytes[i].clone().into(),
                    ));
                }
            }
        }
        self.lookups
            .last_mut()
            .ok_or("missing map lookup")?
            .accesses
            .push(Access {
                write,
                location: Location {
                    case: c.id,
                    offset: offset as u64,
                    width,
                },
            });
        Ok(())
    }

    /// Returns true only for an authorized ordinary map effect. Every
    /// request, public key read, lookup, ordered packet access and finish
    /// retains its full role, payload and pre-barrier memory.
    pub(super) fn step(
        &mut self,
        engine: &mut Engine<'_>,
        grant: &MapRefinement,
        side: &Side,
        id: usize,
        guard: &E,
        budget: &mut Budget,
    ) -> Result<bool, String> {
        let (site, c) = &side.events[id];
        if let Some((call_id, read)) = self.request.take() {
            let (request, call) = &side.events[call_id];
            if request.pc != site.pc {
                return Err("lookup at a different helper site".into());
            }
            match (site.kind, site.ordinal) {
                ("packet_read", 1) if !read => {
                    let matches_key = and(
                        eq(c.fields["width"].clone(), bits64(4, 8)),
                        eq(
                            c.fields["value"].clone(),
                            E::ZeroExtend(32, call.fields["key"].clone().into()),
                        ),
                    );
                    engine.exclude(
                        and(guard.clone(), not(matches_key)),
                        "invalid public lookup key read",
                    )?;
                    self.request = Some((call_id, true));
                }
                ("map_lookup", 2) => {
                    let contract = grant
                        .contract
                        .as_ref()
                        .ok_or("lookup without map contract")?;
                    self.lookup(engine, contract, guard, call, c, budget)?;
                    self.lookups.push(Lookup {
                        request: call_id,
                        lookup: id,
                        hit: self.live,
                        accesses: vec![],
                    });
                }
                _ => return Err("missing lookup or unsupported helper key source".into()),
            }
            return Ok(false);
        }
        match (site.kind, site.ordinal) {
            ("helper_call", 0) => {
                self.live = false;
                self.request = Some((id, false));
            }
            ("map_read" | "map_write", 0) => {
                self.access(engine, guard, c, site.kind == "map_write", budget)?;
                return Ok(true);
            }
            ("helper_call" | "map_lookup" | "map_read" | "map_write", _) => {
                return Err("unbound lookup or unsupported ordered map access".into());
            }
            _ => {}
        }
        Ok(false)
    }
}
