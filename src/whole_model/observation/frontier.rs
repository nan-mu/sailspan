//! Structural suffixes rooted at unresolved *instruction* positions. This
//! never creates events or asserts feasibility of a static alternative.
use super::{ObservationKey, ObservationTree, Reference};
#[cfg(test)]
use crate::whole_model::control::Arm;
use crate::whole_model::control::{Address, Edge};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default, Debug)]
pub(crate) struct Targets {
    pub(super) sites: BTreeMap<ObservationKey, BTreeSet<usize>>,
    /// A missing decode, unknown destination or gap can introduce more sites.
    pub(crate) unclassified: Vec<usize>,
}

enum Next<'a> {
    Within(Address),
    Boundary(&'a [Edge]),
}

impl Targets {
    /// Program points and observation coordinates may use different address
    /// spaces. Only the producing adapter knows their association.
    pub(crate) fn collect<'a>(
        starts: impl Iterator<Item = (usize, Option<Address>)>,
        segments: impl Iterator<Item = (impl Iterator<Item = Address>, &'a [Edge])>,
        migrations: impl Iterator<Item = (Address, &'a [Edge])>,
        roles: impl Iterator<Item = (Address, ObservationKey)>,
        incomplete: impl Iterator<Item = Address>,
    ) -> Self {
        let mut groups = BTreeMap::<_, Vec<_>>::new();
        for (id, start) in starts {
            groups.entry(start).or_default().push(id);
        }
        let mut targets = Self::default();
        if groups.is_empty() {
            return targets;
        }
        let mut sites = BTreeMap::<_, BTreeSet<_>>::new();
        for (pc, site) in roles {
            sites.entry(pc).or_default().insert(site);
        }
        let mut steps = BTreeMap::new();
        for (body, exits) in segments {
            let mut body = body.peekable();
            while let Some(pc) = body.next() {
                steps.insert(
                    pc,
                    body.peek()
                        .copied()
                        .map_or(Next::Boundary(exits), Next::Within),
                );
            }
        }
        steps.extend(migrations.map(|(pc, edges)| (pc, Next::Boundary(edges))));
        // A missing entry opens the graph, including when its instruction
        // was present but lacked a supported local rule.
        for pc in incomplete {
            steps.remove(&pc);
        }
        for (start, group) in groups {
            let mut visited = BTreeSet::new();
            let mut work = vec![start];
            let closed = loop {
                let Some(position) = work.pop() else {
                    break true;
                };
                let Some(pc) = position else { break false };
                if !visited.insert(pc) {
                    continue;
                }
                match steps.get(&pc) {
                    Some(Next::Within(next)) => work.push(Some(*next)),
                    Some(Next::Boundary(exits)) => work.extend(exits.iter().map(|e| e.target)),
                    None => break false,
                }
            };
            if !closed {
                targets.unclassified.extend(group);
                continue;
            }
            for site in visited.iter().filter_map(|pc| sites.get(pc)).flatten() {
                targets.sites.entry(*site).or_default().extend(&group);
            }
        }
        if !targets.unclassified.is_empty() {
            targets.unclassified.sort_unstable();
            for site in sites.values().flatten() {
                targets
                    .sites
                    .entry(*site)
                    .or_default()
                    .extend(&targets.unclassified);
            }
        }
        targets
    }

    /// Registration does not require a witness, or even a pending suffix.
    /// Neither reachability nor the expansion budget can revoke a site.
    pub(crate) fn register(&mut self, site: ObservationKey) {
        self.sites.entry(site).or_default();
    }

    pub(crate) fn empty_at<R: Reference>(
        &self,
        scope: Option<R::Forest>,
        site: ObservationKey,
        fallback: &[usize],
    ) -> ObservationTree<R> {
        if let Some(ids) = self.sites.get(&site) {
            let mut tree = ObservationTree::empty(scope, &[]);
            tree.pending.extend(ids);
            tree
        } else {
            ObservationTree::empty(scope, fallback)
        }
    }

    /// Actual trees keep their original leaves and conservative frontier.
    /// Multiple continuations to the same unobserved role create one row.
    pub(crate) fn include<R: Reference>(
        &self,
        scope: Option<R::Forest>,
        mut trees: BTreeMap<ObservationKey, ObservationTree<R>>,
    ) -> BTreeMap<ObservationKey, ObservationTree<R>> {
        for &site in self.sites.keys() {
            trees
                .entry(site)
                .or_insert_with(|| self.empty_at(scope, site, &[]));
        }
        trees
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // For each of three vertices an arbitrary subset of three destinations
    // and an open arm. Compute reachability independently by Boolean closure.
    #[test]
    fn all_small_graphs_preserve_frontiers_and_open_remainders() {
        let role = |pc| ObservationKey {
            pc: 100 + pc * 8,
            ordinal: 0,
            kind: "finish",
        };
        for graph in 0u32..4096 {
            let mut relation = [0u32; 3];
            let mut outgoing = Vec::new();
            for (start, row) in relation.iter_mut().enumerate() {
                let arms = (graph >> (4 * start)) & 15;
                *row = arms | (1 << start);
                let edges: Vec<_> = (0..4)
                    .filter(|i| arms & (1 << i) != 0)
                    .map(|dest| Edge {
                        source: start as u64,
                        arm: Arm::Jump,
                        target: (dest != 3).then_some(dest),
                    })
                    .collect();
                outgoing.push(edges);
            }
            for k in 0..3 {
                for i in 0..3 {
                    if relation[i] & (1 << k) != 0 {
                        relation[i] |= relation[k];
                    }
                }
            }
            let targets = Targets::collect(
                (0..6).map(|id| (id, Some((id % 3) as u64))),
                std::iter::empty::<(std::iter::Empty<Address>, &[Edge])>(),
                outgoing
                    .iter()
                    .enumerate()
                    .map(|(i, row)| (i as u64, row.as_slice())),
                (0..3).map(|pc| (pc, role(pc))),
                std::iter::empty(),
            );
            for i in 0..6 {
                let row = relation[i % 3];
                assert_eq!(targets.unclassified.contains(&i), row & 8 != 0);
                for j in 0..3 {
                    let at = targets
                        .sites
                        .get(&role(j))
                        .is_some_and(|ids| ids.contains(&i));
                    assert_eq!(at, row & (8 | (1 << j)) != 0, "graph={graph} {i} -> {j}");
                }
            }
        }
    }
}
