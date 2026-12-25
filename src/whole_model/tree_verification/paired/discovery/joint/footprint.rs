use super::*;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub struct Slot {
    pub map_id: u64,
    pub key: u64,
}

#[derive(Debug, Serialize)]
pub struct ByteDifference {
    pub peer: usize,
    /// Absent for packet bytes. Map ranks are per logical slot.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub map: Option<Slot>,
    /// Number of intervening barrier runs before the selected interval.
    /// Absent for a whole-history discrepancy. Keep earlier writes in
    /// the projection, so prior_writes always refers to the full path.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub segment: Option<usize>,
    pub write: bool,
    pub address: u64,
    pub value: u8,
    /// Zero denotes entry for reads. Equal values written at different
    /// ranks must not turn a read from a later writer into an entry read.
    pub prior_writes: usize,
    /// All visits to this byte, including those within wider events.
    pub counts: [usize; 2],
    /// When byte totals agree, the original transfers can still
    /// be too few to supply the required direct or split matches.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub shortage: Option<Shortage>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub crossing: Option<Crossing>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub struct Byte {
    pub address: u64,
    pub prior_writes: usize,
    pub value: u8,
}

#[derive(Debug, Serialize)]
pub struct WideAccess {
    pub bytes: Vec<Byte>,
    /// Actual case IDs on the left and right respectively.
    pub cases: [Vec<usize>; 2],
}

#[derive(Debug, Serialize)]
pub struct Shortage {
    /// Direction of the counting argument, independent of the source row.
    pub demand_from_left: bool,
    pub wide: Vec<WideAccess>,
    pub single_cases: Vec<usize>,
    pub needed: usize,
    pub available: usize,
}

#[derive(Debug, Serialize)]
pub struct Crossing {
    pub cases: [usize; 2],
    /// Present for a mixed read/write crossing, in left and right order.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub writes: Option<[bool; 2]>,
    /// In v3–v5 these were always address and address + 1.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub addresses: Option<[u64; 2]>,
    /// Low and high byte ranks, in left and right order.
    pub ranks: [[usize; 2]; 2],
}

#[derive(Default)]
pub(super) struct Ranks(BTreeMap<u64, usize>);

impl Ranks {
    pub(super) fn visit(&mut self, write: bool, fields: &Input) -> Option<Vec<Byte>> {
        let mut bytes = Vec::with_capacity(fields["width"] as usize);
        for i in 0..fields["width"] {
            let address = fields["offset"].checked_add(i)?;
            let rank = self.0.entry(address).or_default();
            bytes.push(Byte {
                address,
                prior_writes: *rank,
                value: (fields["value"] >> (8 * i)) as u8,
            });
            if write {
                *rank += 1;
            }
        }
        Some(bytes)
    }
}

#[derive(Default)]
struct Supply {
    singles: BTreeMap<Byte, [Vec<usize>; 2]>,
    wide: BTreeMap<Vec<Byte>, [Vec<usize>; 2]>,
}

impl Projection {
    // A read after n writes precedes the (n+1)st write. At equal ranks
    // order the read first. Two whole events sharing two addresses must
    // have a consistent order at both, even for mixed directions.
    fn crossing(&self) -> Option<(bool, Byte, Crossing)> {
        let mut rows = vec![];
        for (write, supply) in [false, true].into_iter().zip(&self.supply) {
            for (key, cases) in &supply.wide {
                // Only compare ranks on the same two addresses. Wider
                // operations may start at different offsets and overlap.
                for (i, &lo) in key.iter().enumerate() {
                    for &hi in &key[i + 1..] {
                        for (side, ids) in cases.iter().enumerate() {
                            if let Some(&id) = ids.first() {
                                rows.push((
                                    [lo.address, hi.address],
                                    [(lo.prior_writes, write), (hi.prior_writes, write)],
                                    side,
                                    id,
                                    lo,
                                ));
                            }
                        }
                    }
                }
            }
        }
        rows.sort_unstable();
        for pair in rows.windows(2) {
            let (x, a, s, i, k) = pair[0];
            let (y, b, t, j, l) = pair[1];
            if x == y && s != t && a[0] < b[0] && a[1] > b[1] {
                let mut cases = [i, j];
                let mut ranks = [a, b].map(|pair| pair.map(|(rank, _)| rank));
                let mut flags = [a[0].1, b[0].1];
                cases.swap(0, s);
                ranks.swap(0, s);
                flags.swap(0, s);
                let writes = (flags[0] != flags[1]).then_some(flags);
                let addresses = (x[1] != x[0] + 1).then_some(x);
                return Some((
                    flags[0],
                    [k, l][s],
                    Crossing {
                        cases,
                        writes,
                        addresses,
                        ranks,
                    },
                ));
            }
        }
        None
    }
}

impl Supply {
    // Hall's necessary bound for one byte. Each selected wide transfer
    // needs either an equal whole peer or its own physical single
    // here. Sum the positive deficits BEFORE comparing with the shared
    // supply. No other wide event can donate a byte to this group.
    fn shortage(&self) -> Option<(Byte, Shortage)> {
        // Prefer the existing two-byte certificate when sufficient. The
        // second pass pools competing deficits across *all* widths.
        let small = self.deficit(2);
        if small.is_some() || self.wide.keys().all(|k| k.len() == 2) {
            small
        } else {
            self.deficit(8)
        }
    }

    fn deficit(&self, max_width: usize) -> Option<(Byte, Shortage)> {
        for s in 0..2 {
            let t = 1 - s;
            let mut demands = BTreeMap::<Byte, Vec<&[Byte]>>::new();
            for (key, cases) in &self.wide {
                if key.len() <= max_width && cases[s].len() > cases[t].len() {
                    for &byte in key {
                        demands.entry(byte).or_default().push(key);
                    }
                }
            }
            for (byte, keys) in demands {
                let singles = self.singles.get(&byte).map_or(&[][..], |v| v[t].as_slice());
                let needed = keys.iter().map(|&k| self.wide[k][s].len()).sum::<usize>();
                let available =
                    singles.len() + keys.iter().map(|&k| self.wide[k][t].len()).sum::<usize>();
                if needed > available {
                    let wide = keys
                        .into_iter()
                        .map(|bytes| WideAccess {
                            bytes: bytes.to_vec(),
                            cases: self.wide[bytes].clone(),
                        })
                        .collect();
                    return Some((
                        byte,
                        Shortage {
                            demand_from_left: s == 0,
                            wide,
                            single_cases: singles.to_vec(),
                            needed,
                            available,
                        },
                    ));
                }
            }
        }
        None
    }
}

#[derive(Default)]
pub(super) struct Projection {
    counts: BTreeMap<(bool, Byte), [usize; 2]>,
    supply: [Supply; 2],
}

impl Projection {
    pub(super) fn record(
        &mut self,
        s: usize,
        id: usize,
        write: bool,
        bytes: &[Byte],
        version: Version,
    ) {
        if version >= V6 || (!write && version >= V3 && bytes.len() <= 2) {
            // Relax ordinal and permission restrictions here. Extra
            // potential suppliers cannot justify a false exclusion.
            let supply = &mut self.supply[usize::from(write)];
            match bytes {
                [b] => supply.singles.entry(*b).or_default()[s].push(id),
                _ => supply.wide.entry(bytes.to_vec()).or_default()[s].push(id),
            }
        }
        for &key in bytes {
            self.counts.entry((write, key)).or_default()[s] += 1;
        }
    }

    pub(super) fn difference(&self, peer: usize) -> Option<ByteDifference> {
        let (write, key, shortage, crossing) =
            if let Some((&(write, key), _)) = self.counts.iter().find(|(_, n)| n[0] != n[1]) {
                (write, key, None, None)
            } else if let Some((key, shortage)) = self.supply[0].shortage() {
                (false, key, Some(shortage), None)
            } else if let Some((key, shortage)) = self.supply[1].shortage() {
                (true, key, Some(shortage), None)
            } else {
                let (write, key, crossing) = self.crossing()?;
                (write, key, None, Some(crossing))
            };
        Some(ByteDifference {
            peer,
            map: None,
            segment: None,
            write,
            address: key.address,
            value: key.value,
            prior_writes: key.prior_writes,
            counts: self.counts[&(write, key)],
            shortage,
            crossing,
        })
    }
}

// Every permitted block expands into nonempty words of the same class.
// A 2:8 counter update thus separates packet runs once on *both* sides.
// Compare one interval at a time without copying its earlier stores into
// every projection. Earlier reads are invisible and write ranks are global.
#[derive(Default)]
struct Segments(BTreeMap<usize, Projection>);

impl Segments {
    fn difference(&self, peer: usize) -> Option<ByteDifference> {
        for (&index, segment) in &self.0 {
            let Some(mut d) = segment.difference(peer) else {
                continue;
            };
            d.segment = Some(index);
            if d.write {
                let key = (
                    true,
                    Byte {
                        address: d.address,
                        prior_writes: d.prior_writes,
                        value: d.value,
                    },
                );
                // All earlier segments have equal counts. Include their
                // contributions to this tuple in the reported prefix.
                for (_, earlier) in self.0.range(..index) {
                    if let Some([a, b]) = earlier.counts.get(&key) {
                        d.counts[0] += a;
                        d.counts[1] += b;
                    }
                }
            }
            return Some(d);
        }
        None
    }
}

#[derive(Default)]
struct History {
    ranks: [Ranks; 2],
    whole: Projection,
    intervals: Segments,
}

fn storage(kind: &str) -> Option<Space> {
    match kind {
        "packet_read" | "packet_write" => Some(Space::Packet),
        "map_read" | "map_write" => Some(Space::Map),
        _ => None,
    }
}

// Every permitted block preserves the storage class and the expanded
// bytes. Only adjacent exchanges *within* a class are licensed. Keep
// earlier stores in each slot's rank even across intervening lookups.
pub(super) fn mismatch(
    engine: &mut Engine<'_>,
    sides: &[Side; 2],
    paths: [&[usize]; 2],
    sample: &evidence::Sample,
    peer: usize,
    room: &mut usize,
    policy: &Rules<'_>,
) -> Result<Option<ByteDifference>, String> {
    let version = policy.version;
    let starts = [0, 1].map(|s| sides[s].prefix_len(paths[s]));
    let segmented = version >= V4
        && (0..2).any(|s| {
            paths[s][starts[s]..].iter().any(|&id| {
                !matches!(
                    sides[s].events[id].0.kind,
                    "packet_read" | "packet_write" | "finish"
                )
            })
        });
    let mut histories = BTreeMap::<Option<Slot>, History>::new();
    for space in [Space::Packet, Space::Map] {
        if space == Space::Map && !policy.permissions.map {
            continue;
        }
        for s in 0..2 {
            spend(room, paths[s].len())?;
            let mut segment = 0;
            let mut in_barrier = false;
            for &id in &paths[s][starts[s]..] {
                let site = sides[s].events[id].0;
                if storage(site.kind) != Some(space) {
                    segment += usize::from(!in_barrier);
                    in_barrier = true;
                    continue;
                }
                in_barrier = false;
                let f = &sample.events[s][&id].fields;
                if !(1..=8).contains(&f["width"]) {
                    return Err("invalid transfer width".into());
                }
                let slot = (space == Space::Map).then(|| Slot {
                    map_id: f["map_id"],
                    key: f["key"],
                });
                let history = histories.entry(slot).or_default();
                let write = site.kind.ends_with("_write");
                let Some(bytes) = history.ranks[s].visit(write, f) else {
                    return Ok(None);
                };
                if version >= V6 {
                    spend(room, bytes.len() * bytes.len())?;
                }
                history.whole.record(s, id, write, &bytes, version);
                if segmented {
                    history
                        .intervals
                        .0
                        .entry(segment)
                        .or_default()
                        .record(s, id, write, &bytes, version);
                }
            }
        }
    }
    let Some(difference) = histories.into_iter().find_map(|(map, history)| {
        let mut difference = history
            .whole
            .difference(peer)
            .or_else(|| history.intervals.difference(peer))?;
        difference.map = map;
        Some(difference)
    }) else {
        return Ok(None);
    };
    // Check that this input fixes the footprint; a particular completion
    // of the model is insufficient to exclude a possible alternative.
    let mut coordinates = vec![];
    let space = if difference.map.is_some() {
        Space::Map
    } else {
        Space::Packet
    };
    for s in 0..2 {
        for &id in paths[s] {
            let (site, case) = &sides[s].events[id];
            if storage(site.kind) == Some(space) {
                let f = &sample.events[s][&id].fields;
                for (k, width) in [("offset", 64), ("width", 8), ("value", 64)] {
                    coordinates.push(eq(case.fields[k].clone(), bits64(f[k], width)));
                }
                if space == Space::Map {
                    for (k, width) in [("map_id", 64), ("key", 32)] {
                        coordinates.push(eq(case.fields[k].clone(), bits64(f[k], width)));
                    }
                }
            }
        }
    }
    engine.exclude(
        not(combine(coordinates, true)),
        if space == Space::Map {
            "non-unique map footprint"
        } else {
            "non-unique packet footprint"
        },
    )?;
    Ok(Some(difference))
}
