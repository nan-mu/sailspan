//! A boundary at depth n is common if every paired visit is either before
//! n on both sides or after the first n visits on both sides. Compute a
//! sufficient certificate over all prefix alternatives without evaluating
//! guards or choosing a fresh execution for each segment.
use super::{
    Directory, Family, ObservationKey,
    proof::{CaseProof, ProofIndex},
};
use std::collections::{BTreeMap, BTreeSet};

fn family_ids(directory: &Directory) -> BTreeMap<ObservationKey, usize> {
    directory
        .trees
        .iter()
        .filter_map(|t| Some((t.site, t.family?)))
        .collect()
}

fn depth(case: &CaseProof, ids: &BTreeMap<ObservationKey, usize>, family: usize) -> usize {
    case.predecessors()
        .filter(|(s, _)| ids[s] == family)
        .map(|(_, n)| n)
        .sum()
}

// Every cut after 'lo' through 'hi' could split a single visit between
// the two words. A bucket is one tree pair and one rank, across all cases.
fn boundaries(buckets: &[(usize, usize, usize)]) -> Vec<usize> {
    let mut end = vec![];
    for &(_, lo, hi) in buckets {
        if hi >= end.len() {
            end.resize(hi + 1, 0);
        }
        end[lo] = end[lo].max(hi);
    }
    let mut cuts = vec![0];
    let mut last = 0;
    for (n, until) in end.into_iter().enumerate() {
        last = last.max(until);
        if last <= n {
            cuts.push(n + 1);
        }
    }
    cuts
}

/// Index prior tree pairs by family and interval. A pair crossing two
/// families is always retained. Each checked pair is emitted once, even
/// when the trees meet in several intervals.
#[derive(Default)]
pub(super) struct Schedule {
    intervals: Vec<Vec<usize>>,
    prior: BTreeMap<usize, Vec<(usize, usize)>>,
    local: BTreeMap<(usize, usize), Vec<(usize, usize)>>,
}

impl Schedule {
    pub fn advance(
        &mut self,
        id: usize,
        pair: (usize, usize),
        group: &mut Family,
    ) -> BTreeSet<(usize, usize)> {
        let mut check = BTreeSet::new();
        for &interval in &self.intervals[pair.0] {
            let prior = self.local.entry((id, interval)).or_default();
            check.extend(prior.iter().copied());
            prior.push(pair);
        }
        let all = self.prior.entry(id).or_default();
        group.separated_pairs += all.len() - check.len();
        all.push(pair);
        for (&family, prior) in &self.prior {
            if family != id {
                check.extend(prior.iter().copied());
            }
        }
        check
    }
}

pub(super) fn certify(
    left: &ProofIndex,
    right: &ProofIndex,
    pairs: &[(usize, usize)],
    lhs: &Directory,
    rhs: &Directory,
    families: &mut [Family],
) -> Schedule {
    let l = family_ids(lhs);
    let r = family_ids(rhs);
    let mut matched = vec![vec![]; families.len()];
    for &(i, j) in pairs {
        let id = l[&left.trees[i].site];
        matched[id].push((i, j));
    }
    let mut intervals = vec![vec![]; left.trees.len()];
    for (id, (family, matches)) in families.iter_mut().zip(matched).enumerate() {
        // Never mix certified and fallback assignments in one component.
        // A matched pair must account for every tree in both projections.
        if matches.len() != family.left_trees
            || matches.len() != family.right_trees
            || matches.iter().any(|&(i, j)| {
                let a = &left.trees[i].word;
                let b = &right.trees[j].word;
                a.is_empty() || b.is_empty() || a.iter().chain(b).any(Vec::is_empty)
            })
        {
            continue;
        }
        let mut buckets = vec![];
        for (i, j) in matches {
            let a = &left.trees[i].word;
            let b = &right.trees[j].word;
            for rank in 0..a.len().max(b.len()) {
                let mut positions = a
                    .get(rank)
                    .into_iter()
                    .flatten()
                    .map(|x| depth(x, &l, id))
                    .chain(b.get(rank).into_iter().flatten().map(|x| depth(x, &r, id)));
                if let Some(p) = positions.next() {
                    let (lo, hi) = positions.fold((p, p), |(lo, hi), n| (lo.min(n), hi.max(n)));
                    buckets.push((i, lo, hi));
                }
            }
        }
        family.cuts = boundaries(&buckets);
        // All positions in a bucket belong to one interval by construction.
        // Keep every rank until *after* we assign its interval.
        for (i, lo, _) in buckets {
            let segment = family.cuts.partition_point(|&cut| cut <= lo);
            intervals[i].push(segment);
        }
    }
    for indices in &mut intervals {
        // Interval zero covers the whole family when the correspondence is
        // incomplete. Real intervals are numbered from one.
        if indices.is_empty() {
            indices.push(0);
        }
        indices.sort_unstable();
        indices.dedup();
    }
    Schedule {
        intervals,
        ..Schedule::default()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn schedule_keeps_all_crossings_and_distinct_families() {
        // Include an uncertified component, partially overlapping visit
        // intervals, multiple common intervals, and each insertion order.
        let intervals = vec![
            vec![1, 4],
            vec![2],
            vec![2, 4],
            vec![1, 2, 4],
            vec![0],
            vec![0],
        ];
        let family = [0, 0, 0, 0, 1, 1];
        for mut order in 0..720 {
            let mut schedule = Schedule {
                intervals: intervals.clone(),
                ..Schedule::default()
            };
            let mut groups = [0; 2].map(|_| Family {
                left_trees: 0,
                right_trees: 0,
                cuts: vec![],
                separated_pairs: 0,
            });
            let mut seen: Vec<usize> = vec![];
            let mut remaining: Vec<_> = (0..family.len()).collect();
            while !remaining.is_empty() {
                let n = remaining.len();
                let i = remaining.remove(order % n);
                order /= n;
                let pair = |k| (k, 19 - k);
                let expected: BTreeSet<_> = seen
                    .iter()
                    .copied()
                    .filter(|&k| {
                        family[k] != family[i]
                            || intervals[k].iter().any(|cut| intervals[i].contains(cut))
                    })
                    .map(pair)
                    .collect();
                let id = family[i];
                assert_eq!(schedule.advance(id, pair(i), &mut groups[id]), expected);
                seen.push(i);
            }
            assert_eq!(groups.map(|g| g.separated_pairs), [1, 0]);
        }
    }

    // Compute prefix multisets independently from the two words, without
    // consulting the span sweep. Ranks are repeated occurrences, never PCs.
    #[test]
    fn exact_positions_give_all_common_prefix_sets() {
        fn prefixes(mut n: usize, len: usize) -> (Vec<[usize; 3]>, [Vec<usize>; 3]) {
            let mut counts = [0; 3];
            let mut prefixes = vec![counts];
            let mut visits: [Vec<usize>; 3] = Default::default();
            for i in 0..len {
                let tree = n % 3;
                visits[tree].push(i);
                counts[tree] += 1;
                prefixes.push(counts);
                n /= 3;
            }
            (prefixes, visits)
        }
        for len in 0..=5 {
            let words: Vec<_> = (0..3_usize.pow(len))
                .map(|n| prefixes(n, len as usize))
                .collect();
            for (a, left) in &words {
                for (b, right) in &words {
                    if a.last() != b.last() {
                        continue;
                    }
                    let expected: Vec<_> = (0..a.len()).filter(|&n| a[n] == b[n]).collect();
                    let mut spans = vec![];
                    for tree in 0..3 {
                        for (&i, &j) in left[tree].iter().zip(&right[tree]) {
                            spans.push((tree, i.min(j), i.max(j)));
                        }
                    }
                    assert_eq!(boundaries(&spans), expected);
                }
            }
        }
    }
}
