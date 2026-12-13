use crate::whole_model::inference::{Expression as E, ObservationKey as Site};
use std::collections::BTreeMap;

use super::{
    Candidate, Conflict, Counts, Criterion, Directory, Exchange, Observation, ObservationIndex,
    Percentages, Refutation, Report, TreeResult, Verdict, Witness, families,
    locations::{Index, resource},
    proof::{CaseProof, ProofIndex, initial_context_pair},
    solver::{Engine, and, combine, eq, not},
    synchronization,
};
use Verdict::{Different, Equivalent, Unknown};

#[cfg(feature = "write-order-study")]
mod write_order;

impl Counts {
    fn percentages(&self) -> Option<Percentages> {
        Some(Percentages {
            equivalent: self.percentage(Equivalent)?,
            different: self.percentage(Different)?,
            unknown: self.percentage(Unknown)?,
        })
    }
}

impl Directory {
    pub(super) fn new(index: &impl ObservationIndex) -> Self {
        let mut trees: Vec<_> = index
            .trees()
            .map(|(site, tree)| {
                let (leaves, cases) = index
                    .leaves(tree)
                    .fold((0, 0), |(n, m), leaf| (n + 1, m + leaf.len()));
                TreeResult {
                    site,
                    pending: index.pending(tree).to_vec(),
                    resource: resource(site.kind),
                    family: None,
                    leaves,
                    cases,
                    first_location: None,
                    excluded_by_location: 0,
                    candidates: vec![],
                    counterpart: None,
                    verdict: Unknown,
                    reason: String::new(),
                    witnesses: vec![],
                }
            })
            .collect();
        // Match rows back to the local proof by site, independently of the
        // producer's iteration order. Cross-program indices never align.
        trees.sort_unstable_by_key(|t| t.site);
        let total = trees.len();
        let counts = Counts {
            complete: false,
            total,
            equivalent: 0,
            different: 0,
            unknown: total,
        };
        Self {
            unclassified: index.unclassified().to_vec(),
            trees,
            percentages: counts.percentages(),
            first_difference: None,
            counts,
        }
    }

    // Called only after the proof has excluded every pending guard in
    // the common domain. Never pair rows justified solely by such guards.
    fn discharge_frontier(&mut self) {
        self.trees.retain(|row| row.leaves != 0);
        for row in &mut self.trees {
            row.pending.clear();
        }
        self.unclassified.clear();
        self.counts.total = self.trees.len();
        self.counts.unknown = self.trees.len();
    }

    fn recount(&mut self) {
        self.counts.complete = true;
        let count = |v| self.trees.iter().filter(|row| row.verdict == v).count();
        self.counts.equivalent = count(Equivalent);
        self.counts.different = count(Different);
        self.counts.unknown = count(Unknown);
        self.percentages = self.counts.percentages();
        self.first_difference = self.trees.iter().position(|row| row.verdict == Different);
    }
}

impl Report {
    pub(super) fn new(criterion: Criterion, left: Directory, right: Directory) -> Self {
        Self {
            families: vec![],
            exchanges: vec![],
            criterion,
            verdict: Unknown,
            left,
            right,
            inputs: vec![],
            witnesses: vec![],
            obligations: vec![],
        }
    }

    // Only retained edges contribute evidence. Solver choices for discarded
    // candidates must not affect either the input table or its numbering.
    fn assign_inputs(
        &mut self,
        engine: &Engine<'_>,
        pool: BTreeMap<Vec<u64>, usize>,
    ) -> Result<(), String> {
        let mut rows = vec![None; pool.len()];
        for (values, id) in pool {
            rows[id] = Some(values);
        }
        let mut ids = vec![None; rows.len()];
        self.inputs.clear();
        for w in &mut self.witnesses {
            let old = w.input_index;
            if let Some(values) = rows[old].take() {
                ids[old] = Some(self.inputs.len());
                self.inputs.push(engine.assignment(values)?);
            }
            w.input_index = ids[old].ok_or("missing witness assignment")?;
        }
        Ok(())
    }

    fn retain_refutations(&mut self) {
        let mut used = vec![None; self.witnesses.len()];
        for row in self.left.trees.iter().chain(&self.right.trees) {
            for &id in &row.witnesses {
                used[id] = Some(0);
            }
            if row.verdict == Unknown {
                self.obligations
                    .push(format!("{:?}: {}", row.site, row.reason));
            }
        }
        let mut kept = Vec::new();
        for (w, id) in self.witnesses.drain(..).zip(&mut used) {
            if id.is_some() {
                *id = Some(kept.len());
                kept.push(w);
            }
        }
        self.witnesses = kept;
        for row in self.left.trees.iter_mut().chain(&mut self.right.trees) {
            for edge in &mut row.candidates {
                edge.witness = edge.witness.and_then(|id| used[id]);
            }
            for id in &mut row.witnesses {
                *id = used[*id].unwrap();
            }
        }
    }

    pub(super) fn unresolved(&mut self, reason: String) {
        for row in self.left.trees.iter_mut().chain(&mut self.right.trees) {
            if !row.reason.is_empty() {
                row.reason.push_str(". ");
            }
            row.reason.push_str(&reason);
        }
        self.obligations.push(reason);
    }
}

struct Check<'a, 'ctx> {
    engine: &'a mut Engine<'ctx>,
    left: &'a ProofIndex,
    right: &'a ProofIndex,
    inputs: BTreeMap<Vec<u64>, usize>,
    witnesses: &'a mut Vec<Witness>,
    exchanges: &'a mut Vec<Exchange>,
}

fn present(cases: &[CaseProof]) -> E {
    combine(cases.iter().map(|case| case.guard.clone()).collect(), false)
}

// Independently locate a *conflicting* inversion in the concrete model.
// The first syntactic difference may be a permitted exchange. Identify
// visits on each side by their local rank within the already paired site.
fn first_conflict(
    lhs: &[Observation],
    rhs: &[Observation],
    a: Site,
    other: Site,
) -> Option<Conflict> {
    fn intersects(x: &Observation, y: &Observation) -> Option<bool> {
        let span = |o: &Observation| {
            let start = u128::from(*o.fields.get("offset")?);
            let size = u128::from(*o.fields.get("width")?);
            Some((start, start + size))
        };
        let (l, r) = span(x)?;
        let (m, n) = span(y)?;
        Some(
            l < n
                && m < r
                && ["map_id", "key"]
                    .iter()
                    .all(|&k| x.fields.get(k) == y.fields.get(k)),
        )
    }
    let mut right = [Vec::new(), Vec::new()];
    for (idx, event) in rhs.iter().enumerate() {
        right[usize::from(event.site == other)].push(idx);
    }
    let mut it = right.each_ref().map(|sites| sites.iter());
    let image = lhs
        .iter()
        .map(|x| it[usize::from(x.site == a)].next().copied())
        .collect::<Option<Vec<_>>>()?;
    if lhs.len() != rhs.len() {
        return None;
    }
    for (i, x) in lhs.iter().enumerate() {
        for (j, y) in lhs.iter().enumerate().skip(i + 1) {
            if image[i] > image[j]
                && intersects(x, y)?
                && intersects(&rhs[image[i]], &rhs[image[j]])?
            {
                return Some(Conflict {
                    left: [i, j],
                    right: [image[i], image[j]],
                });
            }
        }
    }
    None
}

impl Check<'_, '_> {
    fn witness(&mut self, left: &[usize], right: &[usize], rank: usize) -> Result<usize, String> {
        let mut model = self.engine.model();
        let lhs = self.left.observe(&mut model, left)?;
        let rhs = self.right.observe(&mut model, right)?;
        let mut conflict = None;
        let (refutation, first_divergence) = if left.is_empty() || right.is_empty() {
            if lhs.is_empty() && rhs.is_empty() {
                return Err("absent observation in missing-kind witness".into());
            }
            (Refutation::MissingKind, 0)
        } else if left.len() > 1 {
            let pair = first_conflict(
                &lhs,
                &rhs,
                self.left.trees[left[0]].site,
                self.right.trees[right[0]].site,
            )
            .ok_or("model lacks the claimed conflicting inversion")?;
            let first = pair.left[0];
            conflict = Some(pair);
            (Refutation::ConflictingOrder, first)
        } else {
            match (lhs.get(rank), rhs.get(rank)) {
                (None, Some(_)) | (Some(_), None) => (Refutation::OccurrenceCondition, rank),
                (Some(x), Some(y)) if x.fields != y.fields => (Refutation::Payload, rank),
                _ => return Err("model lacks the claimed tree divergence".into()),
            }
        };
        let next = self.inputs.len();
        let input_index = *self.inputs.entry(model.free_input()?).or_insert(next);
        let witness = Witness {
            refutation,
            first_divergence,
            conflict,
            #[cfg(feature = "write-order-study")]
            preceding_writes: None,
            left_sites: left.iter().map(|&i| self.left.trees[i].site).collect(),
            right_sites: right.iter().map(|&i| self.right.trees[i].site).collect(),
            input_index,
            left: lhs,
            right: rhs,
        };
        let id = self.witnesses.len();
        self.witnesses.push(witness);
        Ok(id)
    }

    // Fix a static candidate for the whole word. Advance only after
    // proving equal presence and payload at this position for every
    // input. A shorter index has an implicitly absent suffix.
    fn refine(&mut self, i: usize, j: usize) -> Result<Option<usize>, String> {
        let a = &self.left.trees[i].word;
        let b = &self.right.trees[j].word;
        for rank in 0..a.len().max(b.len()) {
            let left = a.get(rank).map(Vec::as_slice).unwrap_or_default();
            let right = b.get(rank).map(Vec::as_slice).unwrap_or_default();
            let mut differences = vec![not(eq(present(left), present(right)))];
            let mut unresolved = Vec::new();
            for x in left {
                for y in right {
                    let both = and(x.guard.clone(), y.guard.clone());
                    match x.same_payload(self.engine, y, true) {
                        Ok(same) => differences.push(and(both, not(same))),
                        Err(reason) if self.left.trees[i].site.kind == "context_read" => {
                            // A split read has a different logical interval even
                            // when individual pointer fragments cannot be decoded.
                            // Refuse to compare equal intervals by raw address.
                            let shape = and(
                                eq(x.fields["offset"].clone(), y.fields["offset"].clone()),
                                eq(x.fields["width"].clone(), y.fields["width"].clone()),
                            );
                            differences.push(and(both.clone(), not(shape.clone())));
                            unresolved.push((and(both, shape), reason));
                        }
                        Err(reason) => return Err(reason),
                    }
                }
            }
            if self.engine.residual(&combine(differences, false))? {
                return Ok(Some(self.witness(&[i], &[j], rank)?));
            }
            for (guard, reason) in unresolved {
                self.engine.exclude(guard, &reason)?;
            }
        }
        Ok(None)
    }

    fn missing(&mut self, left: bool, index: usize) -> Result<usize, String> {
        let program = if left { self.left } else { self.right };
        if !self.engine.sat(&present(&program.trees[index].word[0]))? {
            return Err("no reachable case and no opposite tree".into());
        }
        if left {
            self.witness(&[index], &[], 0)
        } else {
            self.witness(&[], &[index], 0)
        }
    }

    // Failed rows require concrete evidence for every opposite tree of
    // this kind. One enabled first visit suffices for the whole excluded
    // group. Each peer must be absent or differ in a proved coordinate.
    fn explain_exclusions(
        &mut self,
        left: bool,
        from: &mut Directory,
        to: &mut Directory,
        index: &Index,
    ) -> Result<(), String> {
        for (i, row) in from.trees.iter_mut().enumerate() {
            if row.candidates.len() == index.count(row)
                || !row.candidates.iter().all(|c| c.verdict == Different)
            {
                continue;
            }
            let excluded: Vec<_> = index.excluded(row).collect();
            let mut selected = false;
            for j in excluded {
                let peer = &mut to.trees[j];
                // When both directions failed, the left pass has already
                // materialized this edge and its witness for both endpoints.
                if !left && peer.candidates.iter().all(|c| c.verdict == Different) {
                    continue;
                }
                if !selected {
                    let program = if left { self.left } else { self.right };
                    if !self.engine.sat(&present(&program.trees[i].word[0]))? {
                        return Err("proved location has no reachable first visit".into());
                    }
                    selected = true;
                }
                let (l, r) = if left { (i, j) } else { (j, i) };
                let id = self.witness(&[l], &[r], 0)?;
                let result = Ok(Some(id));
                row.candidate(peer.site, &result, self.witnesses);
                peer.candidate(row.site, &result, self.witnesses);
            }
        }
        Ok(())
    }

    // Check the order of each pair under the *same* input and selected
    // cases. A changed conflicting order is a refutation. Otherwise leave
    // reordering open until an independence rule is proved.
    fn order(
        &mut self,
        (i, j): (usize, usize),
        (k, l): (usize, usize),
    ) -> Result<Option<usize>, String> {
        let a = &self.left.trees[i];
        let b = &self.left.trees[k];
        let right_a = &self.right.trees[j];
        let right_b = &self.right.trees[l];
        // Both complete words already agree. At each visit to A the
        // number of earlier visits to B determines its exact position
        // in the two-tree projection. Unmatched suffixes are unreachable.
        let may_conflict = resource(a.site.kind) == resource(b.site.kind)
            && (a.site.kind.ends_with("_write") || b.site.kind.ends_with("_write"));
        let mut changes = Vec::new();
        let mut conflicts = Vec::new();
        let packet = self.left.exclusive_packet
            && self.right.exclusive_packet
            && resource(a.site.kind) == "packet"
            && resource(b.site.kind) == "packet";
        let mut unproved = Vec::new();
        for (left, right) in a.word.iter().zip(&right_a.word) {
            for x in left {
                for other in right {
                    let p = x.before(b.site);
                    let q = other.before(right_b.site);
                    if p == q {
                        continue;
                    }
                    let changed = and(x.guard.clone(), other.guard.clone());
                    if packet || may_conflict {
                        // B visits in [min(p,q), max(p,q)) are precisely those
                        // whose order relative to this visit to A changed.
                        // Refinement already proved their labels and presence
                        // at the same ranks on the right, for this same input.
                        for rank in p.min(q)..p.max(q) {
                            let crossed = b.word.get(rank).map(Vec::as_slice).unwrap_or_default();
                            if packet {
                                let valid = combine(
                                    crossed
                                        .iter()
                                        .map(|y| and(y.guard.clone(), in_packet(self.engine, y)))
                                        .collect(),
                                    false,
                                );
                                unproved.push(and(
                                    changed.clone(),
                                    not(and(in_packet(self.engine, x), valid)),
                                ));
                            }
                            if may_conflict {
                                for y in crossed {
                                    if let Some(alias) = overlap(x, y) {
                                        conflicts.push(and(
                                            changed.clone(),
                                            and(y.guard.clone(), alias),
                                        ));
                                    } else if packet {
                                        return Err("missing packet interval".into());
                                    }
                                }
                            }
                        }
                    }
                    changes.push(changed);
                }
            }
        }
        if changes.is_empty() || !self.engine.sat(&combine(changes, false))? {
            return Ok(None);
        }
        if !conflicts.is_empty() && self.engine.sat(&combine(conflicts, false))? {
            return Ok(Some(self.witness(&[i, k], &[j, l], 0)?));
        }
        let rule = if packet {
            self.engine.exclude(
                combine(unproved, false),
                "crossed packet access not proved in bounds",
            )?;
            if may_conflict {
                "disjoint transfers on an exclusive packet"
            } else {
                "pure reads on an exclusive packet"
            }
        } else if initial_context_pair(self.engine, a, b)?
            && initial_context_pair(self.engine, right_a, right_b)?
        {
            "total initial XDP data and data_end projections"
        } else {
            return Err("changed observation order without a proof of independence".into());
        };
        self.exchanges.push(Exchange {
            left: [a.site, b.site],
            right: [right_a.site, right_b.site],
            rule,
        });
        Ok(None)
    }
}

// One extra bit keeps a 64-bit offset plus a byte width from wrapping.
fn start(x: &CaseProof) -> Option<E> {
    Some(E::ZeroExtend(1, x.fields.get("offset")?.clone().into()))
}

fn end(x: &CaseProof) -> Option<E> {
    Some(E::Bvadd(
        start(x)?.into(),
        E::ZeroExtend(57, x.fields.get("width")?.clone().into()).into(),
    ))
}

fn in_packet(engine: &Engine<'_>, x: &CaseProof) -> E {
    let Some(limit) = end(x) else {
        return E::Bool(false);
    };
    E::Bvule(
        limit.into(),
        E::ZeroExtend(1, engine.packet_length().into()).into(),
    )
}

fn overlap(a: &CaseProof, b: &CaseProof) -> Option<E> {
    let mut result = and(
        E::Bvult(start(a)?.into(), end(b)?.into()),
        E::Bvult(start(b)?.into(), end(a)?.into()),
    );
    for field in ["map_id", "key"] {
        if let Some(v) = a.fields.get(field) {
            result = and(result, eq(v.clone(), b.fields.get(field)?.clone()));
        }
    }
    Some(result)
}

impl TreeResult {
    fn candidate(
        &mut self,
        site: Site,
        result: &Result<Option<usize>, String>,
        witnesses: &[Witness],
    ) {
        let (verdict, reason, witness) = match result {
            Ok(None) => (Equivalent, "both guarded refinements proved".into(), None),
            Ok(Some(id)) => {
                let witness = &witnesses[*id];
                let reason = if witness.refutation == Refutation::OccurrenceCondition {
                    "different occurrence conditions"
                } else {
                    "different observed fields"
                };
                (Different, reason.into(), Some(*id))
            }
            Err(reason) => (Unknown, reason.clone(), None),
        };
        self.candidates.push(Candidate {
            site,
            verdict,
            reason,
            witness,
        });
    }

    fn unique(&self) -> Option<Site> {
        let mut possible = self.candidates.iter().filter(|c| c.verdict != Different);
        let first = possible.next()?;
        (first.verdict == Equivalent && possible.next().is_none()).then_some(first.site)
    }

    fn resolve(
        &mut self,
        check: &mut Check<'_, '_>,
        left: bool,
        index: usize,
        opposite: &Directory,
    ) {
        if self.candidates.is_empty() {
            match check.missing(left, index) {
                Ok(id) => {
                    self.verdict = Different;
                    self.reason =
                        "reachable observation without an opposite observation of this kind".into();
                    self.witnesses.push(id);
                }
                Err(reason) => self.reason = reason,
            }
        } else if self.candidates.iter().all(|c| c.verdict == Different) {
            self.verdict = Different;
            self.reason = if self
                .candidates
                .iter()
                .all(|c| c.reason == self.candidates[0].reason)
            {
                format!("all candidates refuted by {}", self.candidates[0].reason)
            } else {
                let mixed = "all candidates refuted by occurrence conditions or fields";
                #[cfg(feature = "write-order-study")]
                let mixed = if self
                    .candidates
                    .iter()
                    .filter_map(|c| c.witness)
                    .any(|id| check.witnesses[id].refutation == Refutation::PrecedingWrites)
                {
                    "all candidates refuted by occurrence conditions, fields or preceding writes"
                } else {
                    mixed
                };
                mixed.into()
            };
            self.witnesses
                .extend(self.candidates.iter().filter_map(|c| c.witness));
        } else if let Some(peer) = self.unique()
            && opposite
                .trees
                .binary_search_by_key(&peer, |t| t.site)
                .is_ok_and(|j| opposite.trees[j].unique() == Some(self.site))
        {
            self.verdict = Equivalent;
            self.reason = "mutually unique guarded refinement".into();
            self.counterpart = Some(peer);
        } else {
            self.reason = self
                .candidates
                .iter()
                .find(|c| c.verdict == Unknown)
                .map(|c| format!("unresolved candidate {:?}: {}", c.site, c.reason))
                .unwrap_or_else(|| "no mutually unique correspondence".into());
        }
    }

    fn dependency(&mut self, result: &Result<Option<usize>, String>, peer: Site) {
        match result {
            Ok(Some(id)) => {
                self.verdict = Different;
                self.reason = format!("conflicting order with {peer:?}");
                self.witnesses.push(*id);
            }
            Err(reason) if self.verdict != Different => {
                self.verdict = Unknown;
                self.reason = format!("{reason} with {peer:?}");
            }
            _ => {}
        }
    }
}

pub(super) fn compare(
    engine: &mut Engine<'_>,
    left: &ProofIndex,
    right: &ProofIndex,
    report: &mut Report,
) -> Result<(), String> {
    report.left.discharge_frontier();
    report.right.discharge_frontier();
    let left_index = Index::build(engine, left, &mut report.left)?;
    let right_index = Index::build(engine, right, &mut report.right)?;
    families::partition(engine, left, right, report)?;
    let mut check = Check {
        inputs: BTreeMap::new(),
        engine,
        left,
        right,
        witnesses: &mut report.witnesses,
        exchanges: &mut report.exchanges,
    };
    for (i, a) in report.left.trees.iter_mut().enumerate() {
        for j in right_index.candidates(a) {
            let b = &mut report.right.trees[j];
            if a.family.is_none() || a.family != b.family {
                return Err("family partition lost a possible counterpart".into());
            }
            let result = check.refine(i, j);
            a.candidate(b.site, &result, check.witnesses);
            b.candidate(a.site, &result, check.witnesses);
        }
    }
    #[cfg(feature = "write-order-study")]
    if report.criterion == Criterion::WriteOrderStudy {
        check.refine_write_ties(&mut report.left, &mut report.right)?;
    }
    check.explain_exclusions(true, &mut report.left, &mut report.right, &right_index)?;
    check.explain_exclusions(false, &mut report.right, &mut report.left, &left_index)?;
    for (i, row) in report.left.trees.iter_mut().enumerate() {
        row.excluded_by_location = right_index.count(row) - row.candidates.len();
        row.resolve(&mut check, true, i, &report.right);
    }
    for (j, row) in report.right.trees.iter_mut().enumerate() {
        row.excluded_by_location = left_index.count(row) - row.candidates.len();
        row.resolve(&mut check, false, j, &report.left);
    }
    let mut pairs = vec![];
    for (i, row) in report.left.trees.iter().enumerate() {
        let Some(peer) = row.counterpart else {
            continue;
        };
        let j = right
            .trees
            .binary_search_by_key(&peer, |t| t.site)
            .map_err(|_| "unindexed order counterpart")?;
        let other = &report.right.trees[j];
        if other.counterpart != Some(row.site) || row.family.is_none() || row.family != other.family
        {
            return Err("inconsistent order correspondence".into());
        }
        pairs.push((i, j));
    }
    let mut order_checks = synchronization::certify(
        left,
        right,
        &pairs,
        &report.left,
        &report.right,
        &mut report.families,
    );
    for (i, j) in pairs {
        let family = report.left.trees[i]
            .family
            .ok_or("unassigned order check")?;
        for (k, l) in order_checks.advance(family, (i, j), &mut report.families[family]) {
            let order = check.order((i, j), (k, l));
            report.left.trees[i].dependency(&order, left.trees[k].site);
            report.left.trees[k].dependency(&order, left.trees[i].site);
            report.right.trees[j].dependency(&order, right.trees[l].site);
            report.right.trees[l].dependency(&order, right.trees[j].site);
        }
    }
    let inputs = check.inputs;
    report.retain_refutations();
    report.assign_inputs(engine, inputs)?;
    report.left.recount();
    report.right.recount();
    report.verdict = if report.left.counts.different + report.right.counts.different > 0 {
        Different
    } else if report.left.counts.unknown + report.right.counts.unknown > 0 {
        Unknown
    } else {
        Equivalent
    };
    Ok(())
}

/// Each query uses exactly the original candidate sites. A differing
/// example for another pair, even at the same input, cannot replace it.
pub(super) fn replay(
    engine: &mut Engine<'_>,
    left: &ProofIndex,
    right: &ProofIndex,
    report: &mut Report,
    inputs: &[&BTreeMap<String, u64>],
) -> Result<(), String> {
    if report.witnesses.len() != inputs.len() {
        return Err("wrong number of replay witnesses".into());
    }
    let ids = |p: &ProofIndex, sites: &[Site]| -> Result<Vec<usize>, String> {
        sites
            .iter()
            .map(|s| {
                p.trees
                    .iter()
                    .position(|t| t.site == *s)
                    .ok_or_else(|| "missing witness tree".to_owned())
            })
            .collect()
    };
    let mut check = Check {
        inputs: BTreeMap::new(),
        engine,
        left,
        right,
        witnesses: &mut Vec::new(),
        exchanges: &mut Vec::new(),
    };
    #[cfg(feature = "write-order-study")]
    let mut ranks = write_order::Ranks::default();
    for (w, input) in report.witnesses.iter_mut().zip(inputs) {
        check.engine.select(input)?;
        let l = ids(left, &w.left_sites)?;
        let r = ids(right, &w.right_sites)?;
        let id = match (l.as_slice(), r.as_slice()) {
            #[cfg(feature = "write-order-study")]
            ([i], [j]) if w.refutation == Refutation::PrecedingWrites => check
                .write_order(*i, *j, &mut ranks)?
                .ok_or("write counts agree at supplied input")?,
            ([i], [j]) => check
                .refine(*i, *j)?
                .ok_or("candidate matches at supplied input")?,
            ([i, k], [j, m]) => check
                .order((*i, *j), (*k, *m))?
                .ok_or("no order refutation at supplied input")?,
            ([i], []) => check.missing(true, *i)?,
            ([], [j]) => check.missing(false, *j)?,
            _ => return Err("invalid witness arity".into()),
        };
        *w = check.witnesses.remove(id);
    }
    report.assign_inputs(check.engine, check.inputs)?;
    for (w, &supplied) in report.witnesses.iter().zip(inputs) {
        if &report.inputs[w.input_index] != supplied {
            return Err("solver returned a different input".into());
        }
    }
    Ok(())
}
