//! Opt-in research predicate. A bijection preserving the order on one
//! exact interval takes each strict prefix on that interval to a prefix
//! of equal size. Writes to disjoint or partly overlapping intervals do
//! not contribute. Every other order obligation remains in the joint check.
use super::super::solver::Values;
use super::*;
use isla_lib::smt::smtlib::bits64;

const MISMATCH: &str = "different counts of preceding writes to the same interval";
const WRITE: &str = "packet_write";

#[derive(Default)]
pub(super) struct Ranks {
    left: BTreeMap<usize, Vec<E>>,
    right: BTreeMap<usize, Vec<E>>,
}

// Only evaluated under x.guard. The checked parent chain supplies the
// number of earlier visits to each site. Each such visit contributes one
// iff the selected alternative writes to this exact logical interval.
fn preceding(engine: &mut Engine<'_>, index: &ProofIndex, x: &CaseProof) -> Result<E, String> {
    let mut bound = 0u64;
    let mut sum = bits64(0, 64);
    for (site, n) in x.predecessors().filter(|(s, _)| s.kind == WRITE) {
        bound = bound
            .checked_add(u64::try_from(n).map_err(|_| "visit count overflow")?)
            .ok_or("write count overflow")?;
        let i = index
            .trees
            .binary_search_by_key(&site, |t| t.site)
            .map_err(|_| "unindexed earlier packet write")?;
        for visit in index.trees[i]
            .word
            .get(..n)
            .ok_or("missing earlier packet write")?
        {
            let matches = visit
                .iter()
                .map(|y| {
                    let same = |name: &str| eq(x.fields[name].clone(), y.fields[name].clone());
                    and(y.guard.clone(), and(same("offset"), same("width")))
                })
                .collect();
            let term = E::Ite(
                combine(matches, false).into(),
                bits64(1, 64).into(),
                bits64(0, 64).into(),
            );
            sum = engine.bind(E::Bvadd(sum.into(), term.into()));
        }
    }
    Ok(sum)
}

// A guard partition selects at most one alternative at each rank.
// Zero outside the occurrence domain is harmless only after presence
// and payload for the whole word have independently been proved equal.
fn ranks<'a>(
    engine: &mut Engine<'_>,
    index: &ProofIndex,
    i: usize,
    cache: &'a mut BTreeMap<usize, Vec<E>>,
) -> Result<&'a [E], String> {
    let slot = cache.entry(i);
    if let std::collections::btree_map::Entry::Occupied(row) = slot {
        return Ok(row.into_mut());
    }
    let tree = &index.trees[i];
    if tree.site.kind != WRITE {
        return Err("expected packet write".into());
    }
    let mut word = Vec::with_capacity(tree.word.len());
    for visit in &tree.word {
        let mut count = bits64(0, 64);
        for x in visit {
            let n = preceding(engine, index, x)?;
            count = engine.bind(E::Ite(x.guard.clone().into(), n.into(), count.into()));
        }
        word.push(count);
    }
    Ok(slot.or_insert(word))
}

// Independently read the concrete prefix from the ordered active word.
// Filter down to the selected site only after checking its earlier writes.
fn evidence(
    index: &ProofIndex,
    model: &mut Values<'_>,
    site: Site,
    rank: usize,
) -> Result<(Vec<Observation>, usize), String> {
    let all: Vec<_> = index
        .trees
        .iter()
        .enumerate()
        .filter_map(|(i, t)| (t.site.kind == WRITE).then_some(i))
        .collect();
    let writes = index.observe(model, &all)?;
    let (position, target) = writes
        .iter()
        .enumerate()
        .filter(|(_, x)| x.site == site)
        .nth(rank)
        .ok_or("count witness lacks a selected visit")?;
    let matches = |x: &&Observation| {
        x.fields["offset"] == target.fields["offset"] && x.fields["width"] == target.fields["width"]
    };
    let count = writes[..position].iter().filter(matches).count();
    Ok((
        writes.into_iter().filter(|x| x.site == site).collect(),
        count,
    ))
}

impl Check<'_, '_> {
    pub(super) fn write_order(
        &mut self,
        i: usize,
        j: usize,
        cache: &mut Ranks,
    ) -> Result<Option<usize>, String> {
        let a = ranks(self.engine, self.left, i, &mut cache.left)?;
        let b = ranks(self.engine, self.right, j, &mut cache.right)?;
        // Extra suffixes were proved absent in refine.
        for (rank, (x, y)) in a.iter().zip(b).enumerate() {
            if !self.engine.residual(&not(eq(x.clone(), y.clone())))? {
                continue;
            }
            let mut model = self.engine.model();
            let l = self.left.trees[i].site;
            let r = self.right.trees[j].site;
            let (left, m) = evidence(self.left, &mut model, l, rank)?;
            let (right, n) = evidence(self.right, &mut model, r, rank)?;
            if m == n || left[rank].fields != right[rank].fields {
                return Err("model lacks the claimed preceding-write difference".into());
            }
            let next = self.inputs.len();
            let input_index = *self.inputs.entry(model.free_input()?).or_insert(next);
            let id = self.witnesses.len();
            self.witnesses.push(Witness {
                refutation: Refutation::PrecedingWrites,
                first_divergence: rank,
                conflict: None,
                preceding_writes: Some([m, n]),
                left_sites: vec![l],
                right_sites: vec![r],
                input_index,
                left,
                right,
            });
            return Ok(Some(id));
        }
        Ok(None)
    }

    pub(super) fn refine_write_ties(
        &mut self,
        left: &mut Directory,
        right: &mut Directory,
    ) -> Result<(), String> {
        fn ties(row: &TreeResult) -> bool {
            row.site.kind == WRITE
                && row
                    .candidates
                    .iter()
                    .filter(|c| c.verdict == Equivalent)
                    .nth(1)
                    .is_some()
        }
        // Freeze the set before modifying either endpoint. An earlier
        // refutation must not let the last remaining edge escape its test.
        let left_ties: Vec<_> = left.trees.iter().map(ties).collect();
        let right_ties: Vec<_> = right.trees.iter().map(ties).collect();
        let mut cache = Ranks::default();
        for (i, row) in left
            .trees
            .iter_mut()
            .enumerate()
            .filter(|(_, r)| r.site.kind == WRITE)
        {
            for edge in row
                .candidates
                .iter_mut()
                .filter(|c| c.verdict == Equivalent)
            {
                let j = right
                    .trees
                    .binary_search_by_key(&edge.site, |t| t.site)
                    .map_err(|_| "unindexed write candidate")?;
                if !left_ties[i] && !right_ties[j] {
                    continue;
                }
                let reverse = right.trees[j]
                    .candidates
                    .iter_mut()
                    .find(|c| c.site == row.site && c.verdict == Equivalent)
                    .ok_or("missing reverse write candidate")?;
                let (verdict, reason, witness) = match self.write_order(i, j, &mut cache) {
                    Ok(None) => (
                        Equivalent,
                        "guarded refinements and preceding write counts agree".to_owned(),
                        None,
                    ),
                    Ok(Some(id)) => (Different, MISMATCH.to_owned(), Some(id)),
                    Err(e) => (Unknown, e, None),
                };
                for side in [edge, reverse] {
                    side.verdict = verdict;
                    side.reason.clone_from(&reason);
                    side.witness = witness;
                }
            }
        }
        Ok(())
    }
}
