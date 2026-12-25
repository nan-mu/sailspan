//! External effects of a single isolated invocation. Terminal histories
//! may overlap. Coverage is checked separately for each source history.
mod maps;
mod partitions;
use super::{
    InputContract, ObservationIndex, ObservationKey,
    compare::in_packet,
    paired::Side,
    proof::CaseProof,
    smt,
    solver::{Engine, and, combine, eq, not},
};
use crate::whole_model::inference::Expression as E;
use isla_lib::smt::smtlib::bits64;
pub use maps::{Access as MapAccess, Lookup, MapHistory, MapIsolation, MapRefinement, SlotValue};
pub use partitions::{Location, Partition};
use serde::Serialize;
use std::collections::BTreeMap;

const WORK_LIMIT: usize = 1_000_000;

type Input = BTreeMap<String, u64>;

/// Options must come from the caller on both analysis and replay. The
/// original entry points always select the strict, single-location policy.
#[derive(Clone, Copy, Debug, Default, Serialize, PartialEq, Eq)]
pub struct Options {
    pub maps: Option<MapIsolation>,
    pub partition_packet_writes: bool,
}

#[derive(Debug, PartialEq, Eq, Serialize)]
pub enum Verdict {
    Equivalent,
    Different,
    Review,
}

#[derive(Debug, Serialize, Default)]
pub struct ErasedCounts {
    pub packet_reads: usize,
    pub context_reads: usize,
    pub folded_packet_writes: usize,
    #[serde(skip_serializing_if = "is_zero")]
    pub map_reads: usize,
    #[serde(skip_serializing_if = "is_zero")]
    pub folded_map_writes: usize,
}

fn is_zero(n: &usize) -> bool {
    *n == 0
}

#[derive(Debug, Serialize)]
pub struct Report {
    pub verdict: Verdict,
    pub reason: Option<String>,
    pub requires: [&'static str; 3],
    pub erased: [ErasedCounts; 2],
    #[serde(skip_serializing_if = "Option::is_none")]
    pub map_refinement: Option<MapRefinement>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub packet_partitions: Option<[Vec<Partition>; 2]>,
    pub inputs: Vec<Input>,
    pub witness: Option<Witness>,
}

#[derive(Debug, PartialEq, Eq, Serialize)]
pub struct Witness {
    pub from_left: bool,
    pub source_terminal: usize,
    pub input_index: usize,
    pub mismatch_kind: Mismatch,
    pub left: Vec<Barrier>,
    pub right: Vec<Barrier>,
}

#[derive(Debug, PartialEq, Eq, Serialize)]
pub enum Mismatch {
    FinishAction,
    BarrierSequence,
    BarrierPayload {
        barrier: usize,
    },
    MapByte {
        barrier: usize,
        map_id: u64,
        key: u64,
        offset: usize,
        left: u64,
        right: u64,
    },
    PacketByte {
        barrier: usize,
        offset: u64,
        left: u64,
        right: u64,
    },
}

#[derive(Debug, PartialEq, Eq, Clone, Serialize)]
pub struct Barrier {
    pub case: usize,
    pub site: ObservationKey,
    pub fields: BTreeMap<String, u64>,
    pub widths: BTreeMap<String, u32>,
    /// Cumulative last writes. All other bytes are still entry bytes.
    pub packet: BTreeMap<u64, u64>,
    /// In successful lookup order. All other slots still have their entry bytes.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub maps: Vec<SlotValue>,
}

struct Snapshot {
    case: usize,
    packet: BTreeMap<u64, E>,
    maps: Vec<maps::Slot>,
}

struct Path {
    terminal: usize,
    guard: E,
    barriers: Vec<Snapshot>,
}

struct Budget(usize);
impl Budget {
    fn charge(&mut self, n: usize) -> Result<(), String> {
        self.0 = self
            .0
            .checked_sub(n)
            .ok_or("effects comparison budget exceeded")?;
        Ok(())
    }
}

// A model is only a candidate location. Prove uniqueness under the whole
// terminal guard before using it to index the shared entry packet.
fn fixed_location(
    engine: &mut Engine<'_>,
    guard: &E,
    c: &CaseProof,
    reason: &str,
) -> Result<(u64, u32), String> {
    if !engine.sat(guard)? {
        return Err("inactive write".into());
    }
    let mut model = engine.model();
    let offset = model.scalar(&c.fields["offset"])?;
    let width = model.scalar(&c.fields["width"])?;
    drop(model);
    let same = and(
        eq(c.fields["offset"].clone(), bits64(offset, 64)),
        eq(c.fields["width"].clone(), bits64(width, 8)),
    );
    engine.exclude(and(guard.clone(), not(same)), reason)?;
    Ok((offset, width as u32))
}

fn byte(v: &E, i: u32) -> E {
    E::Extract(8 * i + 7, 8 * i, v.clone().into())
}

fn project(
    engine: &mut Engine<'_>,
    side: &Side,
    report: &mut Report,
    which: usize,
    budget: &mut Budget,
) -> Result<Vec<Path>, String> {
    let counts = &mut report.erased[which];
    let mut partitions = report.packet_partitions.as_mut().map(|p| &mut p[which]);
    let mut paths = vec![];
    for ids in &side.paths {
        budget.charge(ids.len())?;
        let guard = side.guard(ids);
        if !engine.sat(&guard)? {
            continue;
        }
        let mut pieces = partitions::split(
            engine,
            side,
            ids,
            guard.clone(),
            partitions.as_deref_mut(),
            budget,
        )?;
        let mut table = maps::State::default();
        for &id in ids {
            let (site, c) = &side.events[id];
            if let Some(grant) = &report.map_refinement
                && table.step(engine, grant, side, id, &guard, budget)?
            {
                if site.kind == "map_read" {
                    counts.map_reads += 1;
                } else {
                    counts.folded_map_writes += 1;
                }
                continue;
            }
            // Side::terminal checked each context slice independently
            // against the entry layout, then removed its value field.
            if site.kind == "context_read" {
                if c.fields.len() != 2 {
                    return Err("extra context access fields".into());
                }
                counts.context_reads += 1;
                continue;
            }
            let ordinary = site.ordinal == 0;
            if matches!(site.kind, "packet_read" | "packet_write") {
                engine.exclude(
                    and(c.guard.clone(), not(in_packet(engine, c))),
                    "unproved packet bounds",
                )?;
                if ordinary && c.fields.len() != 3 {
                    return Err("extra packet access fields".into());
                }
                if ordinary && site.kind == "packet_read" {
                    counts.packet_reads += 1;
                    continue;
                }
            }
            match site.kind {
                "packet_write" if ordinary => counts.folded_packet_writes += 1,
                "helper_call" | "map_lookup" | "map_read" | "map_write" | "finish"
                | "packet_read" | "packet_write" => {
                    for piece in &mut pieces {
                        budget.charge(
                            piece.packet.len()
                                + 9 * table.slots.len()
                                + usize::from(partitions.is_some()),
                        )?;
                        piece.path.barriers.push(Snapshot {
                            case: id,
                            packet: piece.packet.clone(),
                            maps: table.slots.clone(),
                        });
                    }
                }
                _ => return Err(format!("unsupported effect at {site:?}")),
            }
            // An ordered write remains a barrier with its full payload.
            // Its bytes also supply the starting state for later barriers.
            if site.kind == "packet_write" {
                for piece in &mut pieces {
                    let (offset, width) = match &mut piece.writes {
                        Some(writes) => {
                            let loc = writes
                                .next()
                                .filter(|loc| loc.case == id)
                                .ok_or("missing write location")?;
                            (loc.offset, loc.width)
                        }
                        None => fixed_location(
                            engine,
                            &guard,
                            c,
                            "symbolic packet write offset or width",
                        )?,
                    };
                    for i in 0..width {
                        piece
                            .packet
                            .insert(offset + u64::from(i), byte(&c.fields["value"], i));
                    }
                }
            }
        }
        if let Some(proof) = &mut report.map_refinement
            && !table.lookups.is_empty()
        {
            proof.histories[which].push(MapHistory {
                cases: ids.clone(),
                barriers: pieces[0].path.barriers.iter().map(|s| s.case).collect(),
                lookups: table.lookups,
            });
        }
        paths.extend(pieces.into_iter().map(|piece| piece.path));
    }
    if paths.is_empty() {
        return Err("no active terminal histories".into());
    }
    Ok(paths)
}

fn same_role(a: ObservationKey, b: ObservationKey) -> bool {
    (a.kind, a.ordinal) == (b.kind, b.ordinal)
}

fn equivalent(
    engine: &mut Engine<'_>,
    sides: &[Side; 2],
    left: &Path,
    right: &Path,
    budget: &mut Budget,
) -> Result<E, String> {
    budget.charge(1)?;
    if left.barriers.len() != right.barriers.len() {
        return Ok(E::Bool(false));
    }
    let mut tests = vec![];
    for (x, y) in left.barriers.iter().zip(&right.barriers) {
        let (a, c) = &sides[0].events[x.case];
        let (b, d) = &sides[1].events[y.case];
        if !same_role(*a, *b) {
            return Ok(E::Bool(false));
        }
        if x.maps.len() != y.maps.len() {
            return Ok(E::Bool(false));
        }
        budget.charge(1 + x.packet.len() + y.packet.len() + 9 * x.maps.len())?;
        for (a, b) in x.maps.iter().zip(&y.maps) {
            tests.push(a.same(b));
        }
        tests.push(c.same_payload(engine, d, false)?);
        for &offset in x
            .packet
            .keys()
            .chain(y.packet.keys().filter(|k| !x.packet.contains_key(k)))
        {
            let byte = |s: &Snapshot| {
                s.packet
                    .get(&offset)
                    .cloned()
                    .unwrap_or_else(|| engine.packet_byte(offset))
            };
            tests.push(eq(byte(x), byte(y)));
        }
    }
    Ok(combine(tests, true))
}

fn concrete(engine: &mut Engine<'_>, side: &Side, path: &Path) -> Result<Vec<Barrier>, String> {
    path.barriers
        .iter()
        .map(|s| {
            let (site, c) = &side.events[s.case];
            let widths = c
                .fields
                .iter()
                .map(|(k, v)| Ok((k.clone(), engine.width(v)?)))
                .collect::<Result<_, String>>()?;
            let mut model = engine.model();
            let fields = c
                .fields
                .iter()
                .map(|(k, v)| Ok((k.clone(), model.scalar(v)?)))
                .collect::<Result<_, String>>()?;
            let packet = s
                .packet
                .iter()
                .map(|(&k, v)| Ok((k, model.scalar(v)?)))
                .collect::<Result<_, String>>()?;
            Ok(Barrier {
                case: s.case,
                site: *site,
                fields,
                widths,
                packet,
                maps: s
                    .maps
                    .iter()
                    .map(|slot| slot.concrete(&mut model))
                    .collect::<Result<_, _>>()?,
            })
        })
        .collect()
}

fn mismatch(left: &[Barrier], right: &[Barrier], input: &Input) -> Option<Mismatch> {
    if left.len() != right.len() {
        return Some(Mismatch::BarrierSequence);
    }
    for (barrier, (x, y)) in left.iter().zip(right).enumerate() {
        if !same_role(x.site, y.site) {
            return Some(Mismatch::BarrierSequence);
        }
        if x.fields != y.fields || x.widths != y.widths {
            return Some(
                if x.site.kind == "finish" && x.fields["action"] != y.fields["action"] {
                    Mismatch::FinishAction
                } else {
                    Mismatch::BarrierPayload { barrier }
                },
            );
        }
        if x.maps.len() != y.maps.len() {
            return Some(Mismatch::BarrierSequence);
        }
        for (a, b) in x.maps.iter().zip(&y.maps) {
            if (a.map_id, a.key, a.bytes.len()) != (b.map_id, b.key, b.bytes.len()) {
                return Some(Mismatch::BarrierPayload { barrier });
            }
            for (offset, (&left, &right)) in a.bytes.iter().zip(&b.bytes).enumerate() {
                if left != right {
                    return Some(Mismatch::MapByte {
                        barrier,
                        map_id: a.map_id,
                        key: a.key,
                        offset,
                        left,
                        right,
                    });
                }
            }
        }
        for &offset in x.packet.keys().chain(y.packet.keys()) {
            let byte = |b: &Barrier| {
                b.packet
                    .get(&offset)
                    .copied()
                    .unwrap_or_else(|| input[&format!("packet_{offset}")])
            };
            let (left, right) = (byte(x), byte(y));
            if left != right {
                return Some(Mismatch::PacketByte {
                    barrier,
                    offset,
                    left,
                    right,
                });
            }
        }
    }
    None
}

// Independently enumerate all active peers at a total assignment. Compare
// concrete values here, without using the symbolic pair formulas. Retain
// the first peer for diagnostics only.
fn refute(
    engine: &mut Engine<'_>,
    sides: &[Side; 2],
    paths: &[Vec<Path>; 2],
    src: usize,
    terminal: usize,
    input: &Input,
) -> Result<Witness, String> {
    engine.select(input)?;
    // The terminal may have several disjoint write-location partitions.
    // Resolve it on the pinned input, never by report or model order.
    let mut active = None;
    for path in paths[src].iter().filter(|p| p.terminal == terminal) {
        if engine.sat(&path.guard)? {
            if active.is_some() {
                return Err("overlapping source partitions".into());
            }
            active = Some(concrete(engine, &sides[src], path)?);
        }
    }
    let source = active.ok_or("inactive source terminal")?;
    let mut witness = None;
    for peer in &paths[1 - src] {
        if !engine.sat(&peer.guard)? {
            continue;
        }
        let other = concrete(engine, &sides[1 - src], peer)?;
        let (left, right) = if src == 0 {
            (&source, &other)
        } else {
            (&other, &source)
        };
        let mismatch_kind = mismatch(left, right, input).ok_or("active peer matches witness")?;
        if witness.is_none() {
            witness = Some(Witness {
                from_left: src == 0,
                source_terminal: terminal,
                input_index: 0,
                mismatch_kind,
                left: left.clone(),
                right: right.clone(),
            });
        }
    }
    witness.ok_or_else(|| "no active peer".into())
}

fn check_isolation(grant: MapIsolation) -> Result<(), String> {
    if grant != MapIsolation::EXCLUSIVE {
        return Err(
            "exclusive map storage, a single live pointer and no concurrent mutation required"
                .into(),
        );
    }
    Ok(())
}

// The ordered byte product keeps every original transfer. It uses the
// same live-slot and read-source checks without projecting any of them out.
pub(super) fn validate_ordered_maps(
    engine: &mut Engine<'_>,
    sides: [&Side; 2],
    contract: &InputContract,
    grant: MapIsolation,
) -> Result<(), String> {
    check_isolation(grant)?;
    let proof = MapRefinement::new(grant, contract);
    let mut budget = Budget(WORK_LIMIT);
    for side in sides {
        for ids in &side.paths {
            budget.charge(ids.len())?;
            let guard = side.guard(ids);
            if !engine.sat(&guard)? {
                continue;
            }
            let mut table = maps::State::default();
            for &id in ids {
                table.step(engine, &proof, side, id, &guard, &mut budget)?;
            }
        }
    }
    Ok(())
}

fn prepare(
    engine: &mut Engine<'_>,
    left: &impl ObservationIndex,
    right: &impl ObservationIndex,
    report: &mut Report,
    budget: &mut Budget,
) -> Result<([Side; 2], [Vec<Path>; 2]), String> {
    if !left.exclusive_packet() || !right.exclusive_packet() {
        return Err("exclusive packet required".into());
    }
    if let Some(proof) = &report.map_refinement {
        check_isolation(proof.grant)?;
    }
    let sides = [
        Side::terminal(engine, left, false)?,
        Side::terminal(engine, right, false)?,
    ];
    let paths = [
        project(engine, &sides[0], report, 0, budget)?,
        project(engine, &sides[1], report, 1, budget)?,
    ];
    Ok((sides, paths))
}

fn context() -> smt::Context {
    let mut config = smt::Config::new();
    config.set_param_value("timeout", "10000");
    config.set_param_value("model", "true");
    smt::Context::new(config)
}

fn check(
    left: &impl ObservationIndex,
    right: &impl ObservationIndex,
    contract: &InputContract,
    report: &mut Report,
) -> Result<Verdict, String> {
    let ctx = context();
    let mut engine = Engine::new(&ctx, contract)?;
    let mut budget = Budget(WORK_LIMIT);
    let (sides, paths) = prepare(&mut engine, left, right, report, &mut budget)?;
    let mut coverage = paths.each_ref().map(|ps| vec![Vec::new(); ps.len()]);
    for (i, p) in paths[0].iter().enumerate() {
        for (j, q) in paths[1].iter().enumerate() {
            let same = equivalent(&mut engine, &sides, p, q, &mut budget)?;
            let same = engine.bind(same);
            coverage[0][i].push(and(q.guard.clone(), same.clone()));
            coverage[1][j].push(and(p.guard.clone(), same));
        }
    }
    for (src, rows) in coverage.into_iter().enumerate() {
        for (p, peers) in paths[src].iter().zip(rows) {
            let gap = and(p.guard.clone(), not(combine(peers, false)));
            // As in paired::cover, UNSAT on a superset discharges the
            // obligation. A positive witness still needs full ownership.
            let uncovered = if report.map_refinement.is_some() {
                engine
                    .residual(&gap)
                    .map_err(|e| format!("coverage of side {src} terminal {}: {e}", p.terminal))?
            } else {
                engine.sat(&gap)?
            };
            if uncovered {
                let values = engine.model().free_input()?;
                let input = engine.assignment(values)?;
                report.witness = Some(refute(
                    &mut engine,
                    &sides,
                    &paths,
                    src,
                    p.terminal,
                    &input,
                )?);
                report.inputs.push(input);
                return Ok(Verdict::Different);
            }
        }
    }
    Ok(Verdict::Equivalent)
}

pub fn analyze(
    left: &impl ObservationIndex,
    right: &impl ObservationIndex,
    contract: &InputContract,
) -> Report {
    analyze_with(left, right, contract, Options::default())
}

fn empty_report(contract: &InputContract, options: Options) -> Report {
    Report {
        verdict: Verdict::Review,
        map_refinement: options
            .maps
            .map(|grant| MapRefinement::new(grant, contract)),
        packet_partitions: options.partition_packet_writes.then(Default::default),
        reason: None,
        erased: Default::default(),
        inputs: vec![],
        witness: None,
        requires: [
            "isolated single invocation with exclusive ordinary packet buffer",
            "pure in-bounds packet reads and validated immutable XDP data/data_end reads are unobservable",
            "complete modeled histories with no concurrent modification or hidden side effects",
        ],
    }
}

pub fn analyze_with(
    left: &impl ObservationIndex,
    right: &impl ObservationIndex,
    contract: &InputContract,
    options: Options,
) -> Report {
    let mut report = empty_report(contract, options);
    match check(left, right, contract, &mut report) {
        Ok(v) => report.verdict = v,
        Err(reason) => report.reason = Some(reason),
    }
    report
}

pub fn replay(
    left: &impl ObservationIndex,
    right: &impl ObservationIndex,
    contract: &InputContract,
    saved: &serde_json::Value,
) -> Result<Report, String> {
    replay_with(left, right, contract, Options::default(), saved)
}

pub fn replay_with(
    left: &impl ObservationIndex,
    right: &impl ObservationIndex,
    contract: &InputContract,
    options: Options,
    saved: &serde_json::Value,
) -> Result<Report, String> {
    if !matches!(saved["verdict"].as_str(), Some("Equivalent" | "Different")) {
        return Err("effects replay requires a conclusive verdict".into());
    }
    let fresh = analyze_with(left, right, contract, options);
    if serde_json::to_value(&fresh).map_err(|e| e.to_string())? != *saved {
        return Err("effects report mismatch".into());
    }
    if let Some(w) = &fresh.witness {
        let ctx = context();
        let mut engine = Engine::new(&ctx, contract)?;
        let (sides, paths) = prepare(
            &mut engine,
            left,
            right,
            &mut empty_report(contract, options),
            &mut Budget(WORK_LIMIT),
        )?;
        let checked = refute(
            &mut engine,
            &sides,
            &paths,
            usize::from(!w.from_left),
            w.source_terminal,
            &fresh.inputs[w.input_index],
        )?;
        if checked != *w {
            return Err("effects witness mismatch".into());
        }
    }
    Ok(fresh)
}
