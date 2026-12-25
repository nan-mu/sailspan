use super::*;

#[derive(Debug, Serialize)]
pub struct PacketDifference {
    pub peer: usize,
    /// Number of non-packet runs before the selected packet interval.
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
    /// When byte totals agree, the original read operations can still
    /// be too few to supply the required direct or split matches.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub shortage: Option<ReadShortage>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub crossing: Option<ReadCrossing>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub struct Byte {
    pub address: u64,
    pub prior_writes: usize,
    pub value: u8,
}

#[derive(Debug, Serialize)]
pub struct WideReads {
    pub bytes: [Byte; 2],
    /// Actual case IDs on the left and right respectively.
    pub cases: [Vec<usize>; 2],
}

#[derive(Debug, Serialize)]
pub struct ReadShortage {
    /// Direction of the counting argument, independent of the source row.
    pub demand_from_left: bool,
    pub wide: Vec<WideReads>,
    pub single_cases: Vec<usize>,
    pub needed: usize,
    pub available: usize,
}

#[derive(Debug, Serialize)]
pub struct ReadCrossing {
    pub cases: [usize; 2],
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
struct Reads {
    singles: BTreeMap<Byte, [Vec<usize>; 2]>,
    wide: BTreeMap<[Byte; 2], [Vec<usize>; 2]>,
}

impl Reads {
    // Both words have the same writer counts at a common block boundary.
    // Ordered by the low-byte count, the high-byte count cannot decrease.
    fn crossing(&self) -> Option<(Byte, ReadCrossing)> {
        let mut rows = vec![];
        for (&key, cases) in &self.wide {
            for (side, ids) in cases.iter().enumerate() {
                if let Some(&id) = ids.first() {
                    rows.push((
                        key[0].address,
                        key.map(|b| b.prior_writes),
                        side,
                        id,
                        key[0],
                    ));
                }
            }
        }
        rows.sort_unstable();
        for pair in rows.windows(2) {
            let (x, a, s, i, k) = pair[0];
            let (y, b, t, j, l) = pair[1];
            if x == y && s != t && a[0] < b[0] && a[1] > b[1] {
                let mut cases = [i, j];
                let mut ranks = [a, b];
                cases.swap(0, s);
                ranks.swap(0, s);
                return Some(([k, l][s], ReadCrossing { cases, ranks }));
            }
        }
        None
    }
    // Hall's necessary bound for one byte. Each selected two-byte read
    // needs either an equal whole peer or its own physical one-byte read
    // here. Sum the positive deficits BEFORE comparing with the shared
    // supply. No other wide read can donate one of its bytes to this group.
    fn shortage(&self) -> Option<(Byte, ReadShortage)> {
        for s in 0..2 {
            let t = 1 - s;
            let mut demands = BTreeMap::<Byte, Vec<[Byte; 2]>>::new();
            for (&key, cases) in &self.wide {
                if cases[s].len() > cases[t].len() {
                    for byte in key {
                        demands.entry(byte).or_default().push(key);
                    }
                }
            }
            for (byte, keys) in demands {
                let singles = self.singles.get(&byte).map_or(&[][..], |v| v[t].as_slice());
                let needed = keys.iter().map(|k| self.wide[k][s].len()).sum::<usize>();
                let available =
                    singles.len() + keys.iter().map(|k| self.wide[k][t].len()).sum::<usize>();
                if needed > available {
                    let wide = keys
                        .into_iter()
                        .map(|bytes| WideReads {
                            bytes,
                            cases: self.wide[&bytes].clone(),
                        })
                        .collect();
                    return Some((
                        byte,
                        ReadShortage {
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
    reads: Reads,
}

impl Projection {
    pub(super) fn record(
        &mut self,
        s: usize,
        id: usize,
        write: bool,
        bytes: &[Byte],
        check_supply: bool,
    ) {
        if !write && check_supply {
            // Relax ordinal and permission restrictions here. Extra
            // potential suppliers cannot justify a false exclusion.
            match bytes {
                [b] => self.reads.singles.entry(*b).or_default()[s].push(id),
                [lo, hi] => self.reads.wide.entry([*lo, *hi]).or_default()[s].push(id),
                _ => (),
            }
        }
        for &key in bytes {
            self.counts.entry((write, key)).or_default()[s] += 1;
        }
    }

    pub(super) fn difference(&self, peer: usize) -> Option<PacketDifference> {
        let (write, key, shortage, crossing) =
            if let Some((&(write, key), _)) = self.counts.iter().find(|(_, n)| n[0] != n[1]) {
                (write, key, None, None)
            } else if let Some((key, shortage)) = self.reads.shortage() {
                (false, key, Some(shortage), None)
            } else {
                let (key, crossing) = self.reads.crossing()?;
                (false, key, None, Some(crossing))
            };
        Some(PacketDifference {
            peer,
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
    fn difference(&self, peer: usize) -> Option<PacketDifference> {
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

// All necessary tests are invariant under the licensed adjacent
// exchanges and account for Keep, Packet16 and Counter32.
// Width-two reads contribute once at EACH address. Context is not packet.
pub(super) fn mismatch(
    engine: &mut Engine<'_>,
    sides: &[Side; 2],
    paths: [&[usize]; 2],
    sample: &evidence::Sample,
    peer: usize,
    room: &mut usize,
    version: Version,
) -> Result<Option<PacketDifference>, String> {
    let mut projection = Projection::default();
    let mut segments = Segments::default();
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
    for s in 0..2 {
        let mut ranks = Ranks::default();
        spend(room, paths[s].len())?;
        let mut segment = 0;
        let mut in_barrier = false;
        for &id in &paths[s][starts[s]..] {
            let site = sides[s].events[id].0;
            let write = match site.kind {
                "packet_read" => false,
                "packet_write" => true,
                _ => {
                    segment += usize::from(!in_barrier);
                    in_barrier = true;
                    continue;
                }
            };
            in_barrier = false;
            let f = &sample.events[s][&id].fields;
            if !(1..=8).contains(&f["width"]) {
                return Err("invalid packet width".into());
            }
            let Some(bytes) = ranks.visit(write, f) else {
                return Ok(None);
            };
            projection.record(s, id, write, &bytes, version >= V3);
            if segmented {
                segments
                    .0
                    .entry(segment)
                    .or_default()
                    .record(s, id, write, &bytes, true);
            }
        }
    }
    let Some(difference) = projection
        .difference(peer)
        .or_else(|| segments.difference(peer))
    else {
        return Ok(None);
    };
    // Check that this input fixes the footprint; a particular completion
    // of the model is insufficient to exclude a possible alternative.
    let mut coordinates = vec![];
    for s in 0..2 {
        for &id in paths[s] {
            let (site, case) = &sides[s].events[id];
            if matches!(site.kind, "packet_read" | "packet_write") {
                let f = &sample.events[s][&id].fields;
                for (k, width) in [("offset", 64), ("width", 8), ("value", 64)] {
                    coordinates.push(eq(case.fields[k].clone(), bits64(f[k], width)));
                }
            }
        }
    }
    engine.exclude(
        not(combine(coordinates, true)),
        "non-unique packet footprint",
    )?;
    Ok(Some(difference))
}
