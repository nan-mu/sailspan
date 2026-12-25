//! Conditional coverage of complete, ordered terminal histories. Discovery
//! synthesizes fixed relations under that same order, without reordering.
mod blocks;
pub mod discovery;
mod fixed;
mod history;
mod independence;
pub use discovery::joint;
pub use fixed::Role;

use super::{
    InputContract, ObservationIndex, ObservationKey as Site,
    effects::{self, MapIsolation},
    proof::{CaseProof, ProofIndex},
    smt,
    solver::{Engine, and, combine, eq, not},
};
use crate::whole_model::inference::Expression as E;
pub(super) use history::Side;
use isla_lib::smt::smtlib::bits64;
use serde::Serialize;
use std::collections::BTreeMap;

#[derive(Debug, Serialize, PartialEq, Eq)]
pub enum Verdict {
    Conditional,
    Review,
}

#[derive(Debug, Serialize)]
pub struct Report {
    pub verdict: Verdict,
    pub reason: Option<String>,
    projection: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub byte_groups: Option<GroupOptions>,
    fixed: Option<Vec<[Role; 2]>>,
    requires: [&'static str; 3],
    cases: [Vec<Site>; 2],
    terminals: [Vec<Vec<usize>>; 2],
    initial: [BTreeMap<usize, history::Prefix>; 2],
    pairs: Vec<Pair>,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize)]
pub struct GroupOptions {
    pub packet_bytes: bool,
    pub maps: Option<MapIsolation>,
}

#[derive(Debug, Serialize)]
struct Pair {
    terminals: [usize; 2],
    edges: Vec<Edge>,
}

#[derive(Debug, Serialize)]
struct Edge {
    at: [usize; 2],
    block: OrderedBlock,
}

// Keep the v5 match alphabet sealed. Only the ordered product can emit
// additional byte groups. An original block serializes exactly as in v1.
#[derive(Clone, Copy, Debug, Serialize)]
enum OrderedBlock {
    PacketBytes {
        wide_left: bool,
        width: u8,
        write: bool,
    },
    MapBytes {
        wide_left: bool,
        width: u8,
        write: bool,
    },
    #[serde(untagged)]
    Original(Block),
}

impl OrderedBlock {
    fn lengths(self) -> [usize; 2] {
        match self {
            Self::PacketBytes {
                wide_left, width, ..
            }
            | Self::MapBytes {
                wide_left, width, ..
            } => {
                if wide_left {
                    [1, width.into()]
                } else {
                    [width.into(), 1]
                }
            }
            Self::Original(block) => block.lengths(),
        }
    }
}

// Keep just those transitions that can occur in some complete accepting
// run. Structural reachability is insufficient when two guards conflict.
fn accepting_edges(
    engine: &mut Engine<'_>,
    end: [usize; 2],
    candidates: Vec<(Edge, E, E)>,
) -> Result<Vec<Edge>, String> {
    let mut tails = BTreeMap::from([(end, E::Bool(true))]);
    let mut result = vec![];
    for (edge, prefix, test) in candidates.into_iter().rev() {
        let [i, j] = edge.at;
        let [a, b] = edge.block.lengths();
        let Some(rest) = tails.get(&[i + a, j + b]) else {
            continue;
        };
        let through = and(test, rest.clone());
        if !engine.sat(&and(prefix, through.clone()))? {
            continue;
        }
        let suffix = match tails.remove(&edge.at) {
            Some(other) => super::solver::or(other, through),
            None => through,
        };
        tails.insert(edge.at, engine.bind(suffix));
        result.push(edge);
    }
    result.reverse();
    Ok(result)
}

#[derive(Clone, Copy, Debug, Serialize)]
enum Block {
    Keep,
    Packet16 { wide_left: bool },
    Counter32 { wide_left: bool },
}

impl Block {
    fn lengths(self) -> [usize; 2] {
        match self {
            Self::Keep => [1, 1],
            Self::Packet16 { wide_left: true } => [1, 2],
            Self::Packet16 { wide_left: false } => [2, 1],
            Self::Counter32 { wide_left: true } => [2, 8],
            Self::Counter32 { wide_left: false } => [8, 2],
        }
    }
}

struct Path<'a> {
    side: &'a Side,
    ids: &'a [usize],
}

impl Path<'_> {
    fn event(&self, at: usize) -> &(Site, CaseProof) {
        &self.side.events[self.ids[at]]
    }
}

struct Policy<'a> {
    contract: &'a InputContract,
    fixed: Option<fixed::Fixed>,
    exclusive_packet: bool,
}

// Specialize the preimage product (Chen et al., POPL 2019, Prop. 4.6)
// to two finite words. Every edge advances both heads. The predicate at
// (i,j) is the union of all complete prefix derivations, not a single plan.
// A counter checks the adjacent lookup in the original prefixes, so there
// is no plan-dependent binding to discard when joining two paths.
fn product(
    engine: &mut Engine<'_>,
    policy: &Policy<'_>,
    options: GroupOptions,
    left: Path<'_>,
    right: Path<'_>,
    budget: &mut usize,
) -> Result<Option<(Pair, E)>, String> {
    let (x, y) = (left.ids, right.ids);
    let start = if policy.fixed.is_some() {
        [0, 0]
    } else {
        [left.side.prefix_len(x), right.side.prefix_len(y)]
    };
    if (start[0] == 0) != (start[1] == 0) {
        return Ok(None);
    }
    let mut active = and(left.side.guard(x), right.side.guard(y));
    if let Some(m) = &policy.fixed {
        active = and(active, m.guard(engine, &left, &right, budget)?);
    }
    if !engine.sat(&active)? {
        return Ok(None);
    }
    let mut frontier = BTreeMap::from([(start, vec![active])]);
    let mut edges = Vec::new();
    while let Some((at @ [i, j], incoming)) = frontier.pop_first() {
        *budget = budget
            .checked_sub(1)
            .ok_or("product state budget exceeded")?;
        let here = engine.bind(combine(incoming, false));
        if at == [x.len(), y.len()] {
            if !engine.sat(&here)? {
                return Ok(None);
            }
            return Ok(Some((
                Pair {
                    terminals: [x[x.len() - 1], y[y.len() - 1]],
                    edges: accepting_edges(engine, at, edges)?,
                },
                here,
            )));
        }
        if i == x.len() || j == y.len() {
            continue;
        }
        let mut extend =
            |block: OrderedBlock, test: E, engine: &mut Engine<'_>| -> Result<(), String> {
                let [a, b] = block.lengths();
                let test = engine.bind(test);
                let guard = engine.bind(and(here.clone(), test.clone()));
                // Avoid exploring impossible shape combinations on runs of reads.
                if !matches!(block, OrderedBlock::Original(Block::Keep)) && !engine.sat(&guard)? {
                    return Ok(());
                }
                frontier.entry([i + a, j + b]).or_default().push(guard);
                edges.push((Edge { at, block }, here.clone(), test));
                Ok(())
            };
        let ((s, c), (t, d)) = (left.event(i), right.event(j));
        if s.kind != t.kind || s.ordinal != t.ordinal {
            continue;
        }
        extend(
            OrderedBlock::Original(Block::Keep),
            c.same_payload(engine, d, false)?,
            engine,
        )?;
        if policy.fixed.is_some() {
            continue;
        }
        for wide_left in [true, false] {
            let (wide, narrow, w, n) = if wide_left {
                (&left, &right, i, j)
            } else {
                (&right, &left, j, i)
            };
            if s.kind == "packet_read"
                && policy.exclusive_packet
                && let Some(test) = blocks::packet(engine, wide, w, narrow, n)
            {
                extend(
                    OrderedBlock::Original(Block::Packet16 { wide_left }),
                    test,
                    engine,
                )?;
            }
            let packet = matches!(s.kind, "packet_read" | "packet_write");
            let map = matches!(s.kind, "map_read" | "map_write");
            if (packet && options.packet_bytes && policy.exclusive_packet)
                || (map && options.maps.is_some())
            {
                let write = s.kind.ends_with("_write");
                for width in [2, 4, 8] {
                    if s.kind == "packet_read" && width == 2 {
                        continue; // already offered as Packet16
                    }
                    if let Some(test) = blocks::transfer(
                        engine,
                        wide,
                        w,
                        narrow,
                        n,
                        width,
                        policy.contract.map.as_ref(),
                    ) {
                        let block = if map {
                            OrderedBlock::MapBytes {
                                wide_left,
                                width,
                                write,
                            }
                        } else {
                            OrderedBlock::PacketBytes {
                                wide_left,
                                width,
                                write,
                            }
                        };
                        extend(block, test, engine)?;
                    }
                }
            }
            if s.kind == "map_read"
                && options.maps.is_none()
                && let Some(map) = policy.contract.map.as_ref()
                && let Some(test) = blocks::counter(engine, map, wide, w, narrow, n)
            {
                extend(
                    OrderedBlock::Original(Block::Counter32 { wide_left }),
                    test,
                    engine,
                )?;
            }
        }
    }
    Ok(None)
}

fn cover(
    engine: &mut Engine<'_>,
    side: &Side,
    terms: Vec<Vec<E>>,
    direction: &str,
) -> Result<(), String> {
    for (path, alternatives) in side.paths.iter().zip(terms) {
        let gap = and(side.guard(path), not(combine(alternatives, false)));
        if engine.residual(&gap)? {
            return Err(format!(
                "uncovered {direction} terminal {} under the selected relation",
                path.last().unwrap()
            ));
        }
    }
    Ok(())
}

fn histories(
    engine: &mut Engine<'_>,
    left: &impl ObservationIndex,
    right: &impl ObservationIndex,
    expand: bool,
) -> Result<[Side; 2], String> {
    let mut l = Side::extract(engine, left, expand).map_err(|e| format!("left: {e}"))?;
    let mut r = Side::extract(engine, right, expand).map_err(|e| format!("right: {e}"))?;
    for side in [&mut l, &mut r] {
        history::certify(engine, side)?;
        let enabled = side.paths.iter().map(|p| side.guard(p)).collect();
        engine.exclude(not(combine(enabled, false)), "missing terminal history")?;
    }
    Ok([l, r])
}

fn check(
    left: &impl ObservationIndex,
    right: &impl ObservationIndex,
    contract: &InputContract,
    report: &mut Report,
) -> Result<(), String> {
    let options = report.byte_groups.unwrap_or_default();
    let mut config = smt::Config::new();
    config.set_param_value("timeout", "10000");
    if options.maps.is_some() {
        config.set_param_value("model", "true");
    }
    let ctx = smt::Context::new(config);
    let mut engine = Engine::new(&ctx, contract)?;
    let [l, r] = histories(&mut engine, left, right, false)?;
    if let Some(grant) = options.maps {
        effects::validate_ordered_maps(&mut engine, [&l, &r], contract, grant)?;
    }
    let policy = Policy {
        contract,
        fixed: report
            .fixed
            .as_ref()
            .map(|m| fixed::Fixed::resolve(m, &l, &r))
            .transpose()?,
        exclusive_packet: left.exclusive_packet() && right.exclusive_packet(),
    };
    let mut rows = vec![vec![]; l.paths.len()];
    let mut columns = vec![vec![]; r.paths.len()];
    let mut pairs = vec![];
    let mut budget = 250_000usize;
    for (x, row) in l.paths.iter().zip(&mut rows) {
        for (y, column) in r.paths.iter().zip(&mut columns) {
            budget = budget
                .checked_sub(1)
                .ok_or("terminal pair budget exceeded")?;
            if let Some((pair, predicate)) = product(
                &mut engine,
                &policy,
                options,
                Path { side: &l, ids: x },
                Path { side: &r, ids: y },
                &mut budget,
            )? {
                row.push(predicate.clone());
                column.push(predicate);
                pairs.push(pair);
            }
        }
    }
    cover(&mut engine, &l, rows, "left")?;
    cover(&mut engine, &r, columns, "right")?;
    report.cases = [&l, &r].map(|s| s.events.iter().map(|e| e.0).collect());
    report.terminals = [l.paths, r.paths];
    report.initial = [l.prefixes, r.prefixes];
    report.pairs = pairs;
    Ok(())
}

/// Both arguments must enumerate all native alternatives on the common
/// domain. In particular, guard coverage alone cannot prove enumeration.
pub fn analyze(
    left: &impl ObservationIndex,
    right: &impl ObservationIndex,
    contract: &InputContract,
) -> Report {
    run(left, right, contract, None, GroupOptions::default())
}

/// The v2 ordered product adds contiguous packet and isolated map byte
/// groups. It never changes the v5 match protocol.
pub fn analyze_with(
    left: &impl ObservationIndex,
    right: &impl ObservationIndex,
    contract: &InputContract,
    options: GroupOptions,
) -> Report {
    run(left, right, contract, None, options)
}

/// Check every required edge over the same two complete histories.
/// The ordered projection is conservative. Review does not refute a
/// correspondence under other policies such as independent reordering.
pub fn analyze_fixed(
    left: &impl ObservationIndex,
    right: &impl ObservationIndex,
    contract: &InputContract,
    relation: &[[Role; 2]],
) -> Report {
    run(
        left,
        right,
        contract,
        Some(relation.to_vec()),
        GroupOptions::default(),
    )
}

fn run(
    left: &impl ObservationIndex,
    right: &impl ObservationIndex,
    contract: &InputContract,
    fixed: Option<Vec<[Role; 2]>>,
    options: GroupOptions,
) -> Report {
    let byte_groups = (options != GroupOptions::default()).then_some(options);
    let mut report = Report {
        projection: if fixed.is_some() {
            "ordered-fixed-relation-v1"
        } else if byte_groups.is_some() {
            "ordered-contiguous-groups-v2"
        } else {
            "ordered-contiguous-groups-v1"
        },
        fixed,
        byte_groups,
        requires: [
            "complete native histories and visible writes, successful ordinary accesses, immutable initial XDP context",
            if options.packet_bytes {
                "exclusive packet storage for split loads and stores, no aliases, external mutation or observable intermediate stores"
            } else {
                "exclusive packet storage for split or shared reads, no external mutation or aliases"
            },
            if options.maps.is_some() {
                "exclusive map storage, one live lookup pointer, stable membership, no concurrent mutation or observable intermediate stores"
            } else {
                "exclusive non-aliased map storage for split increments or shared reads, no observable intermediate state"
            },
        ],
        verdict: Verdict::Review,
        reason: None,
        cases: Default::default(),
        terminals: Default::default(),
        initial: Default::default(),
        pairs: vec![],
    };
    match check(left, right, contract, &mut report) {
        Ok(()) => report.verdict = Verdict::Conditional,
        Err(reason) => report.reason = Some(reason),
    }
    report
}
