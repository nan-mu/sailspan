//! Static many-to-many correspondence under independent transfers. Whole
//! event conservation and action refinement have a separate certificate.
use super::super::independence::{Permissions, Space};
use super::*;
mod trace;
pub use crate::whole_model::tree_verification::proof::{PrivateChunk, PrivateCoverage, Residual};
use crate::whole_model::tree_verification::{Counts, Verdict as Vote};
mod evidence;
mod footprint;
mod frontier;
mod local;
mod order;
mod shared;
pub mod suffix;
pub use evidence::Sample;
use evidence::Samples;
use footprint::{ByteDifference, mismatch};
pub use frontier::{Blocked, PrefixEvent};
pub use local::Local;
pub use shared::{Shared, SharedVerdict};

/// Packet transfers require both producers' exclusive-packet grants.
/// Isolated map storage must be attested separately by the caller.
#[derive(Clone, Copy, Debug, Default)]
pub struct Options {
    pub maps: Option<MapIsolation>,
}

#[derive(Clone, Copy)]
struct Rules<'a> {
    contract: &'a InputContract,
    permissions: Permissions,
    version: Version,
}

fn spend(room: &mut usize, n: usize) -> Result<(), String> {
    *room = room
        .checked_sub(n)
        .ok_or("joint comparison budget exceeded")?;
    Ok(())
}

#[derive(Debug, Serialize)]
pub struct Directory {
    pub roles: Vec<Ticket>,
    pub counts: Counts,
    pub rates: Option<Rates>,
}

#[derive(Debug, Serialize)]
pub struct Ticket {
    pub role: Site,
    pub reachable: bool,
    pub vote: Vote,
    pub peers: Vec<Site>,
}

#[derive(Debug, Serialize)]
pub struct Rates {
    pub agreement: f64,
    pub difference: f64,
}

#[derive(Debug, Serialize)]
pub struct Relation {
    pub directories: [Directory; 2],
    pub rejected: Vec<evidence::Difference>,
    pub order_tests: Vec<order::Veto>,
    pub unsupported: Vec<Edge>,
    pub alignments: Vec<order::Alignment>,
    /// Inconsistent even if all unproved exchanges are admitted.
    pub conflict: Option<Vec<Refutation>>,
    pub samples: Vec<evidence::Sample>,
    /// Select at least one index per row and obey all projected obligations.
    pub candidates: Vec<Edge>,
    pub cover: Vec<Vec<usize>>,
    pub rounds: Vec<Round>,
    pub supported: Vec<usize>,
    pub example: Option<Vec<usize>>,
}

impl Relation {
    pub fn accepts(&self, selected: &BTreeSet<usize>) -> bool {
        !selected.is_empty()
            && super::accepts(self.candidates.len(), &self.cover, &self.rounds, selected)
    }
}

#[derive(Debug, Serialize, PartialEq, Eq)]
pub enum Decision {
    Conditional,
    Partial,
    JointConflict,
    Review,
}

#[derive(Debug, Serialize)]
pub struct Refutation {
    pub sample: evidence::Sample,
    pub obligations: Vec<Obligation>,
}

#[derive(Debug, Serialize)]
pub struct ResultSet {
    pub projection: &'static str,
    pub requires: [&'static str; 3],
    #[serde(skip_serializing_if = "Option::is_none")]
    pub map_isolation: Option<MapIsolation>,
    #[serde(rename = "tree_decision")]
    pub decision: Decision,
    pub reason: Option<String>,
    pub cases: [Vec<Site>; 2],
    /// Case i maps to native i % native_cases in batch i / native_cases.
    /// Its private mask is the batch number unless private_coverage maps it.
    pub native_cases: [usize; 2],
    pub private_widths: [Vec<u32>; 2],
    #[serde(skip_serializing_if = "no_chunks")]
    pub private_coverage: [Option<PrivateCoverage>; 2],
    pub terminals: [Vec<Vec<usize>>; 2],
    pub relation: Option<Relation>,
    pub refinement: Option<trace::Certificate>,
    /// Absent for v1 and when the two independent covers are not available.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub shared: Option<Shared>,
    /// Separate diagnostic for a strict subset of the original targets.
    /// The global verdict, selectors and rates never depend on it.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub local: Option<Local>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub local_failure: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub blocked: Option<[Vec<Blocked>; 2]>,
}

fn no_chunks(coverage: &[Option<PrivateCoverage>; 2]) -> bool {
    coverage.iter().all(Option::is_none)
}

fn directory(
    engine: &mut Engine<'_>,
    side: &Side,
    s: usize,
    r: &Relation,
    eligible: &[Edge],
) -> Result<Directory, String> {
    let mut guards = BTreeMap::<Site, Vec<E>>::new();
    for (site, c) in &side.events {
        guards.entry(*site).or_default().push(c.guard.clone());
    }
    let mut counts = Counts {
        complete: false,
        total: guards.len(),
        equivalent: 0,
        different: 0,
        unknown: 0,
    };
    let mut roles = vec![];
    for (role, terms) in guards {
        let reachable = engine.sat(&combine(terms, false))?;
        let peers: Vec<_> = r
            .supported
            .iter()
            .map(|&i| r.candidates[i])
            .filter(|p| p[s] == role)
            .map(|p| p[1 - s])
            .collect();
        let vote = if !peers.is_empty() {
            counts.equivalent += 1;
            Vote::Equivalent
        } else if !eligible.iter().chain(&r.unsupported).any(|p| p[s] == role) {
            counts.different += 1;
            Vote::Different
        } else {
            counts.unknown += 1;
            Vote::Unknown
        };
        roles.push(Ticket {
            role,
            reachable,
            vote,
            peers,
        });
    }
    Ok(Directory {
        roles,
        counts,
        rates: None,
    })
}

fn inputs(saved: &serde_json::Value, name: &str) -> Result<Vec<Input>, String> {
    let list = saved[name].as_array().ok_or("missing replay samples")?;
    if list.len() > 1024 {
        return Err("excess replay samples".into());
    }
    list.iter()
        .map(|r| serde_json::from_value(r["input"].clone()).map_err(|e| e.to_string()))
        .collect()
}

// Keep the original selectors and pair predicates alive. Replacing them
// with the supported edge union would conjoin incompatible alternatives.
struct Search {
    bits: Vec<E>,
    answer: E,
    problem: Problem,
}

fn choose(
    engine: &mut Engine<'_>,
    bits: &[E],
    answer: &E,
) -> Result<(Vec<usize>, Vec<usize>), String> {
    let mut supported = vec![];
    let mut prefix = answer.clone();
    let mut selected = vec![];
    for (i, b) in bits.iter().enumerate() {
        if engine.sat(&and(answer.clone(), b.clone()))? {
            supported.push(i);
            let add = and(prefix.clone(), b.clone());
            if engine.sat(&add)? {
                selected.push(i);
                prefix = engine.bind(add);
            }
        }
    }
    Ok((supported, selected))
}

struct Candidates {
    before: Vec<Edge>,
    edges: Vec<Edge>,
    rejected: Vec<evidence::Difference>,
    order_tests: Vec<order::Veto>,
    unsupported: Vec<Edge>,
    samples: Vec<Sample>,
}

fn solve(
    engine: &mut Engine<'_>,
    sides: &[Side; 2],
    permissions: Permissions,
    saved: Option<&serde_json::Value>,
) -> Result<(Relation, Search), String> {
    let fixed = saved.map(|v| inputs(v, "samples")).transpose()?;
    let projections = saved.map(|v| inputs(v, "rounds")).transpose()?;
    let mut samples = Samples {
        list: vec![],
        saved: fixed.as_deref(),
    };
    let mut room = 5_000_000;
    let (mut edges, rejected) = evidence::screen(engine, sides, &mut samples, &mut room)?;
    let before = edges.clone();
    let order_tests = order::veto(engine, sides, &mut edges, &mut samples, &mut room)?;
    let unsupported = order::unsupported(engine, sides, &edges, &mut room)?;
    edges.retain(|p| unsupported.binary_search(p).is_err());
    if fixed
        .as_ref()
        .is_some_and(|v| v.len() != samples.list.len())
    {
        return Err("unused witness samples".into());
    }
    let candidates = Candidates {
        before,
        edges,
        rejected,
        order_tests,
        unsupported,
        samples: samples.list,
    };
    family(
        engine,
        sides,
        permissions,
        candidates,
        projections.as_deref(),
        room,
    )
}

// Rebuild the target sets, selectors, frame and every joint obligation.
// Removing a read can expose an intervening, now unpaired observation.
fn family(
    engine: &mut Engine<'_>,
    sides: &[Side; 2],
    permissions: Permissions,
    candidates: Candidates,
    projections: Option<&[Input]>,
    mut room: usize,
) -> Result<(Relation, Search), String> {
    let Candidates {
        before,
        edges,
        rejected,
        order_tests,
        unsupported,
        samples,
    } = candidates;
    let targets = [0, 1].map(|s| edges.iter().map(|pair| pair[s]).collect::<BTreeSet<_>>());
    let mut cover = vec![];
    for (s, roles) in targets.iter().enumerate() {
        for role in roles {
            cover.push(
                edges
                    .iter()
                    .enumerate()
                    .filter_map(|(i, p)| (p[s] == *role).then_some(i))
                    .collect::<Vec<_>>(),
            );
        }
    }
    let bits: Vec<_> = edges.iter().map(|_| engine.selector()).collect();
    let domain = engine.bind(combine(
        cover
            .iter()
            .map(|row| combine(row.iter().map(|&i| bits[i].clone()).collect(), false))
            .collect(),
        true,
    ));
    let order = order::Order {
        edges: &edges,
        targets: &targets,
        permissions,
    };
    // Every history has exactly one finish. If either endpoint must be
    // covered, every admissible selection pairs the two enabled actions.
    let possible = |i: usize, j: usize| {
        !evidence::unequal_actions(sides, i, j)
            || (!targets[0].contains(&sides[0].events[i].0)
                && !targets[1].contains(&sides[1].events[j].0))
    };
    let problem = if edges.is_empty() {
        // With no selected roles every peer suffices. histories() already
        // proved both terminal sets nonempty at every legal input.
        Problem {
            rows: vec![],
            pairs: vec![],
            bad: E::Bool(false),
        }
    } else {
        Problem::build(engine, sides, &bits, possible, |e, x, y, b| {
            order.build(e, x, y, b, false)
        })?
    };
    let (rounds, answer) = eliminate(engine, &problem, &bits, domain.clone(), projections)?;
    let mut supported = vec![];
    let mut example = None;
    let mut alignments = vec![];
    let mut conflict = None;
    if engine.sat(&answer)? {
        let (possible, selected) = choose(engine, &bits, &answer)?;
        supported = possible;
        // Recheck the chosen relation at every legal input. An empty
        // active directory can justify only negative individual tickets.
        let pin = combine(
            bits.iter()
                .enumerate()
                .map(|(i, b)| {
                    if selected.binary_search(&i).is_ok() {
                        b.clone()
                    } else {
                        not(b.clone())
                    }
                })
                .collect(),
            true,
        );
        engine.exclude(and(pin, problem.bad.clone()), "uncovered selected relation")?;
        if order_tests
            .iter()
            .any(|v| !selected.iter().any(|&i| edges[i] == v.anchor))
        {
            return Err("unconfirmed order anchor".into());
        }
        if !selected.is_empty() {
            alignments = order::alignments(engine, sides, &edges, &selected, &problem, &mut room)?;
            example = Some(selected);
        }
    } else if order_tests.is_empty() && unsupported.is_empty() {
        // Do not turn failure of a sufficient proof into a difference.
        // The same inputs must also rule out the relaxation with just
        // visit equality and reversed, overlapping reads/writes.
        let necessary = Problem::build(engine, sides, &bits, possible, |e, x, y, b| {
            order.build(e, x, y, b, true)
        })?;
        let mut possible = domain;
        let mut failures = vec![];
        for round in &rounds {
            engine.select(&round.input)?;
            // select can reuse a cached binding. Never read a model of
            // the preceding (possibly UNSAT) query.
            if !engine.sat(&E::Bool(true))? {
                return Err("infeasible conflict sample".into());
            }
            let sample = evidence::Sample::capture(engine, sides, round.input.clone())?;
            let obligations = necessary.project(&mut engine.model())?;
            let condition = engine.bind(predicate(&obligations, &bits));
            engine.exclude(
                eq(condition.clone(), necessary.bad.clone()),
                "invalid conflict projection",
            )?;
            engine.clear_selection();
            possible = engine.bind(and(possible, condition));
            failures.push(Refutation {
                sample,
                obligations,
            });
            if !engine.sat(&possible)? {
                conflict = Some(failures);
                break;
            }
        }
    }
    let mut relation = Relation {
        directories: [0, 1].map(|_| Directory {
            roles: vec![],
            counts: Counts {
                complete: false,
                total: 0,
                equivalent: 0,
                different: 0,
                unknown: 0,
            },
            rates: None,
        }),
        rejected,
        order_tests,
        unsupported,
        alignments,
        conflict,
        samples,
        candidates: edges,
        cover,
        rounds,
        supported,
        example,
    };
    if let Some(m) = &relation.example
        && !relation.accepts(&m.iter().copied().collect())
    {
        return Err("invalid joint example".into());
    }
    // Until every proposed anchor is retained, an order test is diagnostic.
    let eligible = if relation.example.is_some() {
        &relation.candidates
    } else {
        &before
    };
    relation.directories = [
        directory(engine, &sides[0], 0, &relation, eligible)?,
        directory(engine, &sides[1], 1, &relation, eligible)?,
    ];
    if (relation.example.is_some() || before.is_empty())
        && relation
            .directories
            .iter()
            .all(|d| d.counts.unknown == 0 && d.counts.total > 0)
    {
        for d in &mut relation.directories {
            d.counts.complete = true;
            d.rates = Some(Rates {
                agreement: d.counts.equivalent as f64 / d.counts.total as f64,
                difference: d.counts.different as f64 / d.counts.total as f64,
            });
        }
    }
    Ok((
        relation,
        Search {
            bits,
            answer,
            problem,
        },
    ))
}

fn context() -> smt::Context {
    let mut config = smt::Config::new();
    config.set_param_value("timeout", "10000");
    config.set_param_value("model", "true");
    smt::Context::new(config)
}

// A saved report fixes both the search order and the admissible exclusions.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Version {
    V1,
    V2,
    V3,
    V4,
    V5,
    V6,
}
use Version::*;

impl Version {
    fn name(self) -> &'static str {
        match self {
            V1 => "joint-observations-v1",
            V2 => "joint-observations-v2",
            V3 => "joint-observations-v3",
            V4 => "joint-observations-v4",
            V5 => "joint-observations-v5",
            V6 => "joint-observations-v6",
        }
    }
}

#[derive(Clone, Copy)]
struct Protocol<'a> {
    version: Version,
    saved: Option<&'a serde_json::Value>,
}

impl<'a> Protocol<'a> {
    fn new(saved: Option<&'a serde_json::Value>) -> Result<Self, String> {
        let version = match saved {
            None => V6,
            Some(s) => [V1, V2, V3, V4, V5, V6]
                .into_iter()
                .find(|v| s["projection"] == v.name())
                .ok_or("unknown joint projection")?,
        };
        Ok(Self { version, saved })
    }
}

fn run(
    left: &impl ObservationIndex,
    right: &impl ObservationIndex,
    contract: &InputContract,
    options: Options,
    saved: Option<&serde_json::Value>,
    examples: &[Input],
) -> Result<(ResultSet, Vec<Sample>), String> {
    let protocol = Protocol::new(saved)?;
    if options.maps.is_some() && protocol.version < V6 {
        return Err("legacy joint protocols do not accept a map grant".into());
    }
    if protocol.version != V1
        && let Some(mut blocked) = frontier::diagnose(left, right, contract, saved)?
    {
        if !examples.is_empty() {
            return Err("cannot inspect incomplete histories".into());
        }
        blocked.projection = protocol.version.name();
        return Ok((blocked.with_options(options), vec![]));
    }
    let ctx = context();
    let mut engine = Engine::new(&ctx, contract)?;
    let mut sides = histories(&mut engine, left, right, true)?;
    evidence::index_actions(&mut engine, &mut sides)?;
    if let Some(grant) = options.maps {
        effects::validate_ordered_maps(&mut engine, [&sides[0], &sides[1]], contract, grant)?;
    }
    let policy = Rules {
        contract,
        permissions: Permissions {
            packet: left.exclusive_packet() && right.exclusive_packet(),
            map: options.maps.is_some(),
        },
        version: protocol.version,
    };
    let mut result = ResultSet::empty().with_options(options);
    result.native_cases = sides.each_ref().map(|s| s.native_cases);
    result.private_widths = sides.each_ref().map(|s| s.private_widths.clone());
    result.private_coverage = sides.each_ref().map(|s| s.private_coverage.clone());
    result.cases = sides
        .each_ref()
        .map(|s| s.events.iter().map(|e| e.0).collect());
    result.terminals = sides.each_ref().map(|s| s.paths.clone());
    let relation = solve(
        &mut engine,
        &sides,
        policy.permissions,
        saved.map(|s| &s["relation"]).filter(|r| !r.is_null()),
    );
    let mut search = None;
    match relation {
        Ok((r, original)) => {
            if r.conflict.is_some() {
                result.decision = Decision::JointConflict;
                result.reason =
                    Some("no joint coverage even with unproved exchanges relaxed".into());
            } else if r.directories.iter().any(|d| !d.counts.complete) {
                result.reason = Some(
                    "no simultaneous cover of surviving roles under the exchange policy".into(),
                );
            } else if r
                .directories
                .iter()
                .all(|d| d.counts.total == d.counts.equivalent)
            {
                result.decision = Decision::Conditional;
            } else {
                result.decision = Decision::Partial;
            }
            search = Some(original);
            result.relation = Some(r);
        }
        Err(e) if saved.is_some_and(|s| !s["relation"].is_null()) => return Err(e),
        Err(e) => {
            engine.clear_selection();
            result.reason = Some(e);
        }
    }
    result.projection = protocol.version.name();
    let (refinement, guards) = trace::check(&mut engine, &sides, &policy, protocol)?;
    if protocol.version != V1
        && let (Some(search), Some(relation)) = (search, &result.relation)
        && matches!(result.decision, Decision::Conditional | Decision::Partial)
        && relation.example.is_some()
        && refinement.verdict == Verdict::Conditional
    {
        result.shared = Some(shared::check(
            &mut engine,
            &sides,
            &policy,
            relation,
            search,
            refinement.plans.iter().zip(guards),
            protocol,
        )?);
    } else if protocol.version >= V5
        && result.decision == Decision::Review
        && let Some(base) = &result.relation
        && base.example.is_none()
        && base.conflict.is_none()
        && base.order_tests.is_empty()
    {
        let recovered = local::check(
            &mut engine,
            &sides,
            &policy,
            base,
            &refinement,
            guards,
            protocol,
        );
        engine.clear_selection();
        local::record(&mut result, saved, recovered)?;
    }
    result.refinement = Some(refinement);
    // Inspect user-chosen assignments only after the unpinned checks.
    // replay_at publishes them only after comparing the entire report.
    let mut samples = Vec::new();
    for input in examples {
        engine.select(input)?;
        if !engine.sat(&E::Bool(true))? {
            return Err("inactive observation input".into());
        }
        samples.push(Sample::capture(&engine, &sides, input.clone())?);
        engine.clear_selection();
    }
    Ok((result, samples))
}

impl ResultSet {
    fn with_options(mut self, options: Options) -> Self {
        self.map_isolation = options.maps;
        if options.maps.is_some() {
            self.requires[2] = "exclusive non-aliased map storage for one invocation, one live lookup pointer, stable membership, no concurrent mutation or visible intermediate stores";
        }
        self
    }

    fn empty() -> Self {
        Self {
            projection: V6.name(),
            map_isolation: None,
            requires: [
                "complete native alternatives and visible footprints, successful accesses and immutable initial XDP context",
                "exclusive ordinary packet, no external observation, aliasing or hidden dependencies of exchanged events",
                "isolated map storage, successful lookup and no visible intermediate stores for split increments",
            ],
            decision: Decision::Review,
            reason: None,
            cases: Default::default(),
            native_cases: [0, 0],
            private_widths: Default::default(),
            private_coverage: Default::default(),
            terminals: Default::default(),
            relation: None,
            refinement: None,
            shared: None,
            local: None,
            local_failure: None,
            blocked: None,
        }
    }
}

pub fn analyze(
    left: &impl ObservationIndex,
    right: &impl ObservationIndex,
    contract: &InputContract,
) -> ResultSet {
    analyze_with(left, right, contract, Options::default())
}

pub fn analyze_with(
    left: &impl ObservationIndex,
    right: &impl ObservationIndex,
    contract: &InputContract,
    options: Options,
) -> ResultSet {
    run(left, right, contract, options, None, &[])
        .map(|(r, _)| r)
        .unwrap_or_else(|e| ResultSet {
            reason: Some(e),
            ..ResultSet::empty().with_options(options)
        })
}

pub fn replay(
    left: &impl ObservationIndex,
    right: &impl ObservationIndex,
    contract: &InputContract,
    saved: &serde_json::Value,
) -> Result<ResultSet, String> {
    replay_with(left, right, contract, Options::default(), saved)
}

pub fn replay_with(
    left: &impl ObservationIndex,
    right: &impl ObservationIndex,
    contract: &InputContract,
    options: Options,
    saved: &serde_json::Value,
) -> Result<ResultSet, String> {
    replay_at_with(left, right, contract, options, saved, &[]).map(|(r, _)| r)
}

/// Replay a saved report, then materialize both original histories at
/// each supplied complete assignment. The samples never restrict coverage.
pub fn replay_at(
    left: &impl ObservationIndex,
    right: &impl ObservationIndex,
    contract: &InputContract,
    saved: &serde_json::Value,
    inputs: &[BTreeMap<String, u64>],
) -> Result<(ResultSet, Vec<Sample>), String> {
    replay_at_with(left, right, contract, Options::default(), saved, inputs)
}

/// Saved evidence never supplies its own isolation grant.
pub fn replay_at_with(
    left: &impl ObservationIndex,
    right: &impl ObservationIndex,
    contract: &InputContract,
    options: Options,
    saved: &serde_json::Value,
    inputs: &[BTreeMap<String, u64>],
) -> Result<(ResultSet, Vec<Sample>), String> {
    if inputs.len() > ROUND_LIMIT {
        return Err("observation sample limit".into());
    }
    let (result, samples) = run(left, right, contract, options, Some(saved), inputs)?;
    if samples.len() != inputs.len()
        || serde_json::to_value(&result).map_err(|e| e.to_string())? != *saved
    {
        return Err("joint evidence mismatch".into());
    }
    Ok((result, samples))
}
