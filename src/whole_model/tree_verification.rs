//! Symbolic correspondence of static observation trees. The two inputs are
//! completed inference results. Only their indices and saved prefixes are read.
//!
//! Implementation proposal for bounded, complete histories. Each producer
//! supplies canonical occurrences with exact predecessor links and all stops.
//! From entry to finish, we prove that the next guards partition each prefix
//! and the chosen cases and payloads depend only on the shared legal input.
//! Thus each static site projects to a finite ordered word (possibly empty).
//! A fixed candidate must agree at every prefix, including where the word
//! ends. Only mutually unique matches participate in the joint order check.
//! An unproved premise leaves the affected comparison unknown.

mod compare;
pub mod effects;
pub mod extraction;
mod families;
mod locations;
mod native;
pub mod paired;
mod proof;
mod solver;
mod synchronization;

use std::collections::BTreeMap;

use isla_lib::smt;
use serde::Serialize;

use super::{Limits, MapContract, observation::ObservationKey};
pub use native::{NativeScope, ObservationIndex, StopPoint, StopTrace};

/// Logical XDP inputs. Unpinned bytes, context fields, parameters and map
/// entries are symbolic. Present hash entries must have distinct business keys.
#[derive(Clone, Debug)]
pub struct InputContract {
    pub packet_capacity: usize,
    pub min_packet_length: usize,
    pub parameters: BTreeMap<String, u32>,
    pub map: Option<MapContract>,
    pub fixed_inputs: BTreeMap<String, u64>,
}

impl InputContract {
    pub fn new(packet_capacity: usize) -> Self {
        Self {
            packet_capacity,
            min_packet_length: 0,
            parameters: BTreeMap::new(),
            map: None,
            fixed_inputs: BTreeMap::new(),
        }
    }

    pub fn fixed_length(length: usize) -> Self {
        Self {
            min_packet_length: length,
            ..Self::new(length)
        }
    }

    pub fn from_limits(limits: &Limits) -> Self {
        Self {
            parameters: limits.parameters.clone(),
            map: limits.map.clone(),
            ..Self::new(limits.packet_capacity)
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum Verdict {
    Equivalent,
    Different,
    Unknown,
}

/// One candidate in the opposite directory. A refutation is specific to
/// this edge. Different candidates can require different input witnesses.
#[derive(Debug, Serialize)]
pub struct Candidate {
    pub site: ObservationKey,
    pub verdict: Verdict,
    pub reason: String,
    pub witness: Option<usize>,
}

/// Constant logical coordinates of the first visit on its whole occurrence domain.
pub type FirstLocation = BTreeMap<&'static str, u64>;

#[derive(Debug, Serialize)]
pub struct TreeResult {
    pub site: ObservationKey,
    pub resource: &'static str,
    /// Local to the joint report. Unavailable before both directories and
    /// symbolic prefixes have been checked.
    pub family: Option<usize>,
    pub leaves: usize,
    pub cases: usize,
    /// Forest-local prefixes still relevant to this row. Zero leaves and
    /// nonempty pending denote a possible observation only.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub pending: Vec<usize>,
    /// None retains all peers of the same kind, including unreachable sites.
    pub first_location: Option<FirstLocation>,
    /// Same-kind peers omitted from candidates by incompatible proved coordinates.
    /// Omitted pairs are materialized with concrete witnesses on failed rows.
    pub excluded_by_location: usize,
    pub candidates: Vec<Candidate>,
    pub counterpart: Option<ObservationKey>,
    pub verdict: Verdict,
    pub reason: String,
    /// Indices into Report::witnesses, including joint order violations.
    pub witnesses: Vec<usize>,
}

#[derive(Debug, Serialize)]
pub struct Counts {
    /// If false, total is a lower-level diagnostic count of supplied rows.
    /// Neither the number nor a fraction is a certified denominator.
    pub complete: bool,
    pub total: usize,
    pub equivalent: usize,
    pub different: usize,
    pub unknown: usize,
}

impl Counts {
    pub fn percentage(&self, verdict: Verdict) -> Option<f64> {
        let count = match verdict {
            Verdict::Equivalent => self.equivalent,
            Verdict::Different => self.different,
            Verdict::Unknown => self.unknown,
        };
        (self.complete && self.total > 0 && self.unknown == 0)
            .then(|| 100.0 * count as f64 / self.total as f64)
    }
}

#[derive(Debug, Serialize)]
pub struct Percentages {
    pub equivalent: f64,
    pub different: f64,
    pub unknown: f64,
}

#[derive(Debug, Serialize)]
pub struct Directory {
    /// Pending references whose remaining static roles are not bounded.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub unclassified: Vec<usize>,
    pub counts: Counts,
    pub percentages: Option<Percentages>,
    /// Index of the first failed static site in this directory's order.
    /// There need not be any mismatch in a concrete ordered trace.
    pub first_difference: Option<usize>,
    pub trees: Vec<TreeResult>,
}

#[derive(Debug, Serialize, PartialEq, Eq)]
pub struct Observation {
    pub site: ObservationKey,
    /// Index in this side's canonical reference iterator.
    pub case: usize,
    pub fields: BTreeMap<String, u64>,
}

#[derive(Debug, Serialize, PartialEq, Eq)]
pub enum Refutation {
    OccurrenceCondition,
    Payload,
    MissingKind,
    ConflictingOrder,
}

/// Corresponding positions of a reversed, conflicting pair. The first
/// position on the left precedes the second, and follows it on the right.
#[derive(Debug, Serialize, PartialEq, Eq)]
pub struct Conflict {
    pub left: [usize; 2],
    pub right: [usize; 2],
}

/// A counterexample to the specified tree correspondence only. In
/// particular, two sites with different occurrence guards can contribute
/// the same event to every concrete execution at different locations.
#[derive(Debug, Serialize)]
pub struct Witness {
    pub refutation: Refutation,
    /// Earliest differing position in this candidate's selected word.
    /// This is local to the refuted correspondence, never a path number.
    pub first_divergence: usize,
    /// For order refutations, first_divergence is the first left position
    /// involved in an actual conflict, excluding harmless earlier swaps.
    pub conflict: Option<Conflict>,
    pub left_sites: Vec<ObservationKey>,
    pub right_sites: Vec<ObservationKey>,
    /// Index into this report's table of complete logical assignments.
    pub input_index: usize,
    /// Selected events in execution order. An empty list means absence.
    pub left: Vec<Observation>,
    pub right: Vec<Observation>,
}

/// A connected component of both observation directories. The boundary
/// positions describe sets of completed visits, independently of whether
/// the actual changes of order can be justified.
#[derive(Debug, Serialize)]
pub struct Family {
    pub left_trees: usize,
    pub right_trees: usize,
    /// Depths in the projected word, clamped at its actual length.
    /// Empty unless the entire component has mutually unique partners.
    pub cuts: Vec<usize>,
    /// Pairs of different trees separated by a proved cut on every visit.
    pub separated_pairs: usize,
}

#[derive(Debug, Serialize)]
pub struct Report {
    pub families: Vec<Family>,
    /// Reversed pairs whose order is immaterial under the checked contract.
    pub exchanges: Vec<Exchange>,
    pub criterion: &'static str,
    pub verdict: Verdict,
    pub left: Directory,
    pub right: Directory,
    /// Distinct inputs in first-use order. Different edges may need the
    /// same assignment, but each has its own independently checked witness.
    pub inputs: Vec<BTreeMap<String, u64>>,
    pub witnesses: Vec<Witness>,
    pub obligations: Vec<String>,
}

#[derive(Debug, Serialize)]
pub struct Exchange {
    /// Corresponding sites in the same order, regardless of execution order.
    pub left: [ObservationKey; 2],
    pub right: [ObservationKey; 2],
    pub rule: &'static str,
}

/// Verify directly on two indexed inferences. Each side keeps its own
/// native event and scope types and resolves its own references.
pub fn verify(
    left: &impl ObservationIndex,
    right: &impl ObservationIndex,
    contract: &InputContract,
) -> Report {
    run(left, right, contract, None)
}

/// Reestablish the full symbolic decision and check each retained
/// refutation with a supplied total assignment. The assignments may
/// select different satisfying models but cannot narrow the decision.
pub fn replay(
    left: &impl ObservationIndex,
    right: &impl ObservationIndex,
    contract: &InputContract,
    witnesses: &[&BTreeMap<String, u64>],
) -> Result<Report, String> {
    let r = run(left, right, contract, Some(witnesses));
    if r.verdict == Verdict::Unknown {
        return Err(format!("inconclusive replay: {}", r.obligations.join(", ")));
    }
    Ok(r)
}

fn run(
    left: &impl ObservationIndex,
    right: &impl ObservationIndex,
    contract: &InputContract,
    witnesses: Option<&[&BTreeMap<String, u64>]>,
) -> Report {
    let mut report = Report::new(Directory::new(left), Directory::new(right));
    let mut config = smt::Config::new();
    config.set_param_value("timeout", "10000");
    config.set_param_value("model", "true");
    let context = smt::Context::new(config);
    let result = (|| {
        let mut solver = solver::Engine::new(&context, contract)?;
        let l = proof::ProofIndex::prove(&mut solver, left).map_err(|e| format!("left: {e}"))?;
        let r = proof::ProofIndex::prove(&mut solver, right).map_err(|e| format!("right: {e}"))?;
        compare::compare(&mut solver, &l, &r, &mut report)?;
        if let Some(inputs) = witnesses {
            compare::replay(&mut solver, &l, &r, &mut report, inputs)?;
        }
        Ok::<_, String>(())
    })();
    if let Err(reason) = result {
        // A failed proof can leave temporary witness indices without a
        // published input table. Keep only the original directory and
        // failure on this path. Recoverable per-candidate failures are
        // already attached to their own rows by the comparison.
        report = Report::new(Directory::new(left), Directory::new(right));
        report.unresolved(reason);
    }
    report
}

/// Sample complete execution histories ending at real finish leaves.
pub fn sample_paths(
    index: &super::inference::Inference,
    contract: &InputContract,
    seed: u64,
) -> Result<Vec<serde_json::Value>, String> {
    finish_paths(index, contract, seed, None, false)
}

/// Re-evaluate finish histories under an exact, complete logical assignment.
pub fn replay_paths(
    index: &super::inference::Inference,
    contract: &InputContract,
    inputs: &BTreeMap<String, u64>,
) -> Result<Vec<serde_json::Value>, String> {
    finish_paths(index, contract, 0, Some(inputs), false)
}

fn finish_paths(
    index: &super::inference::Inference,
    contract: &InputContract,
    seed: u64,
    assignment: Option<&BTreeMap<String, u64>>,
    exhaustive: bool,
) -> Result<Vec<serde_json::Value>, String> {
    use super::inference::Inference;
    use serde_json::json;
    index.validate()?;
    let mut cfg = smt::Config::new();
    cfg.set_param_value("model", "true");
    let context = smt::Context::new(cfg);
    let mut engine = solver::Engine::new(&context, contract)?;
    if let Some(inputs) = assignment {
        engine.select(inputs)?;
    }
    let mut scope = solver::Scope::new(index.entry().ok_or("missing entry")?);
    let mut paths = vec![];
    for (site, tree) in &index.trees {
        if site.kind != "finish" {
            continue;
        }
        for (leaf_id, leaf) in tree.leaves.iter().enumerate() {
            for (case_id, &reference) in leaf.cases.iter().enumerate() {
                let mut terms = vec![];
                let mut guard = super::inference::Expression::Bool(true);
                for r in index.forest.history(reference).ok_or("missing history")? {
                    let event = index.forest.occurrence(r).ok_or("missing event")?;
                    let prefix = scope.import(&mut engine, Inference::prefix(event))?;
                    guard = solver::and(guard, prefix.guard.clone());
                    let mut fields = BTreeMap::new();
                    for (k, v) in Inference::fields(event) {
                        fields.insert(k, prefix.value(&mut engine, v)?);
                    }
                    terms.push((event.observation_key(), fields));
                }
                let segments = factor_segments(index, reference.instance);
                let effective_seed = if exhaustive {
                    use sha2::{Digest, Sha256};
                    let edges = index
                        .forest
                        .migration_history(reference)
                        .ok_or("missing control history")?
                        .iter()
                        .map(|m| m.edge)
                        .collect::<Vec<_>>();
                    let key = serde_json::to_vec(&(seed, site, edges, &segments))
                        .map_err(|e| e.to_string())?;
                    u64::from_le_bytes(Sha256::digest(key)[..8].try_into().unwrap())
                } else {
                    seed
                };
                let feasible = if assignment.is_some() {
                    engine.sat(&guard)?
                } else {
                    engine.diversify(guard, effective_seed)?
                };
                if !feasible {
                    continue;
                }
                let mut model = engine.model();
                let inputs = engine.assignment(model.free_input()?)?;
                let mut events = vec![];
                for (key, fields) in terms {
                    let mut values = BTreeMap::new();
                    for (k, v) in fields {
                        values.insert(k, model.scalar(&v)?);
                    }
                    events.push(json!({"site":key,"fields":values}));
                }
                let mut path = json!({"site":site,"leaf":leaf_id,"case":case_id,"history":leaf.history,
                    "instance":reference.instance,"inputs":inputs,"events":events,"segments":segments});
                if exhaustive {
                    let refs = index
                        .forest
                        .history(reference)
                        .ok_or("missing history")?
                        .iter()
                        .map(|r| (r.instance, r.event))
                        .collect::<Vec<_>>();
                    path["refs"] = json!(refs);
                    path["effective_seed"] = json!(effective_seed);
                }
                paths.push(path);
                if !exhaustive {
                    break;
                }
            }
        }
    }
    if paths.is_empty() {
        return Err("no feasible finish".into());
    }
    Ok(paths)
}

fn factor_segments(
    index: &super::inference::Inference,
    instance: usize,
) -> Vec<Vec<(u64, u64, usize)>> {
    let mut segments = vec![];
    let mut id = Some(instance);
    while let Some(i) = id {
        let ins = &index.forest.instances[i];
        segments.push(
            ins.factors
                .iter()
                .map(|f| (f.pc, f.case, f.exit))
                .collect::<Vec<_>>(),
        );
        id = ins.predecessor.as_ref().map(|edge| edge.predecessor);
        // Control instructions live on migration edges between segments.
        let boundary = id.and_then(|j| index.forest.instances[j].migrations.as_deref());
        let mut cursor = ins.migrations.as_deref();
        while let Some(step) = cursor {
            if boundary.is_some_and(|prev| std::ptr::eq(prev, step)) {
                break;
            }
            if let Some(f) = step.factor {
                segments.push(vec![(f.pc, f.case, f.exit)]);
            }
            cursor = step.previous.as_deref();
        }
    }
    segments.reverse();
    segments
}

/// Enumerate the native denominator before solving any finish case.
/// References are local to this forest. Control edges and factor prefixes
/// describe the corresponding path independently of leaf traversal order.
pub fn all_leaf_paths(
    index: &super::inference::Inference,
    contract: &InputContract,
    seed: u64,
) -> Result<(Vec<serde_json::Value>, Vec<serde_json::Value>), String> {
    use serde_json::json;
    index.validate()?;
    if !index.pending.is_empty() || !index.faults.is_empty() {
        return Err("incomplete forest".into());
    }
    let mut inventory = Vec::new();
    for (site, tree) in &index.trees {
        for (leaf_index, leaf) in tree.leaves.iter().enumerate() {
            for (case_index, &r) in leaf.cases.iter().enumerate() {
                let case = index
                    .forest
                    .observation_case(r)
                    .ok_or("missing observation case")?;
                let edges = case.migrations.iter().map(|m| m.edge).collect::<Vec<_>>();
                let prefix = case
                    .history
                    .iter()
                    .map(|x| (x.instance, x.event))
                    .collect::<Vec<_>>();
                let factors = factor_segments(index, r.instance);
                inventory.push(json!({"leaf":leaf_index,"case":case_index,"site":site,"arrival":leaf.history,"canonical":[r.instance,r.event],"edges":edges,"prefix":prefix,"factors":factors}));
            }
        }
    }
    let paths = finish_paths(index, contract, seed, None, true)?;
    let expected = index
        .trees
        .values()
        .flat_map(|tree| tree.references())
        .map(|r| (r.instance, r.event))
        .collect::<std::collections::BTreeSet<_>>();
    let mut visited = std::collections::BTreeSet::new();
    for path in &paths {
        let refs: Vec<(usize, usize)> =
            serde_json::from_value(path["refs"].clone()).map_err(|e| e.to_string())?;
        visited.extend(refs);
    }
    if expected != visited {
        return Err(format!(
            "uncovered canonical references: {:?}",
            expected.difference(&visited).collect::<Vec<_>>()
        ));
    }
    Ok((inventory, paths))
}
