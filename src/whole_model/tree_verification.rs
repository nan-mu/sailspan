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
mod families;
mod locations;
mod native;
mod proof;
mod solver;
mod synchronization;

use std::collections::BTreeMap;

use isla_lib::smt;
use serde::{Deserialize, Serialize};

use super::{Limits, MapContract, observation::ObservationKey};
pub use native::{NativeScope, ObservationIndex};

/// A choice of correspondence predicate. Neither option changes which
/// inputs are legal, which observations exist, or which orders may commute.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Deserialize, Serialize)]
pub enum Criterion {
    #[default]
    #[serde(
        rename = "mutually unique static observation tree refinement",
        alias = "static-trees"
    )]
    StaticTrees,
    #[cfg(feature = "write-order-study")]
    #[serde(
        rename = "research: static tree refinement with preceding writes to the same packet interval",
        alias = "write-order-study"
    )]
    WriteOrderStudy,
}

/// Logical XDP inputs. Unpinned bytes, context fields, parameters and map
/// entries are symbolic. Present hash entries must have distinct business keys.
#[derive(Clone, Debug)]
pub struct InputContract {
    pub criterion: Criterion,
    pub packet_capacity: usize,
    pub min_packet_length: usize,
    pub parameters: BTreeMap<String, u32>,
    pub map: Option<MapContract>,
    pub fixed_inputs: BTreeMap<String, u64>,
}

impl InputContract {
    pub fn new(packet_capacity: usize) -> Self {
        Self {
            criterion: Criterion::default(),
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
        (self.complete && self.total > 0).then(|| 100.0 * count as f64 / self.total as f64)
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
    #[cfg(feature = "write-order-study")]
    PrecedingWrites,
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
    /// Counts of preceding writes to the selected interval, left then right.
    #[cfg(feature = "write-order-study")]
    #[serde(skip_serializing_if = "Option::is_none")]
    pub preceding_writes: Option<[usize; 2]>,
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
    pub criterion: Criterion,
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
    let mut report = Report::new(
        contract.criterion,
        Directory::new(left),
        Directory::new(right),
    );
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
        report = Report::new(
            contract.criterion,
            Directory::new(left),
            Directory::new(right),
        );
        report.unresolved(reason);
    }
    report
}
