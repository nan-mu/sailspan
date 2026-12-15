//! Observation trees are indices into the producing forest. The order of
//! leaves and alternatives is immaterial. Execution order lives on the
//! original predecessor edges, never on a position in this index.
mod frontier;
pub(crate) use frontier::Targets;
use serde::Serialize;
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Debug,
};

/// An instruction position and a static observation role within that
/// instruction. Coordinates are local to a program, even for the same ISA.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub struct ObservationKey {
    pub pc: u64,
    pub ordinal: usize,
    pub kind: &'static str,
}

/// A reference keeps the native producer's identity and addressing scheme.
pub trait Reference: Copy + Ord {
    type Forest: Copy + Eq + Debug;
    fn forest(self) -> Self::Forest;
}

/// Alternatives at a single static site on one control history. Each
/// reference retains its own guard, payload and complete native prefix.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Leaf<R> {
    pub history: usize,
    pub cases: Vec<R>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ObservationTree<R: Reference> {
    scope: R::Forest,
    /// Logical histories including every ancestor of a selected occurrence.
    pub arrivals: BTreeSet<usize>,
    /// Actual predecessor instances, including alternatives on the same history.
    pub instances: BTreeSet<usize>,
    pub leaves: Vec<Leaf<R>>,
    /// References to the unresolved frontier. These are never leaves.
    pub pending: Vec<usize>,
}

impl<R: Reference> ObservationTree<R> {
    /// Any alternative identifies its whole leaf. Never borrow a case from
    /// another forest, even when its numeric coordinates coincide.
    pub fn matching_cases(&self, reference: R) -> Option<&[R]> {
        let owner = self.scope;
        if owner != reference.forest() {
            return None;
        }
        let mut matches = self.leaves.iter().filter(|l| l.cases.contains(&reference));
        let leaf = matches.next()?;
        (matches.next().is_none() && leaf.cases.iter().all(|r| r.forest() == owner))
            .then_some(&leaf.cases)
    }

    pub fn references(&self) -> impl Iterator<Item = R> + '_ {
        self.leaves
            .iter()
            .flat_map(|leaf| leaf.cases.iter().copied())
    }
}

/// The owner enumerates canonical occurrences only. Even a query pooling
/// multiple sites must keep the site in the leaf identity. No native value,
/// definition or checkpoint is copied here.
pub(crate) fn index<K: Ord + Copy, R: Reference>(
    pending: &[usize],
    occurrences: impl IntoIterator<Item = (K, ObservationKey, usize, R)>,
    predecessor: impl Fn(usize) -> (usize, Option<usize>),
) -> BTreeMap<K, ObservationTree<R>> {
    use std::collections::btree_map::Entry;
    let mut trees = BTreeMap::new();
    let mut positions = BTreeMap::new();
    for (key, site, instance, reference) in occurrences {
        let history = predecessor(instance).0;
        let position = (key, site, history);
        let first = || Leaf {
            history,
            cases: vec![reference],
        };
        let tree = match trees.entry(key) {
            Entry::Vacant(entry) => {
                positions.insert(position, 0usize);
                entry.insert(ObservationTree {
                    scope: reference.forest(),
                    arrivals: BTreeSet::new(),
                    instances: BTreeSet::new(),
                    leaves: vec![first()],
                    pending: pending.to_vec(),
                })
            }
            Entry::Occupied(entry) => {
                let tree = entry.into_mut();
                match positions.entry(position) {
                    Entry::Occupied(index) => tree.leaves[*index.get()].cases.push(reference),
                    Entry::Vacant(index) => {
                        index.insert(tree.leaves.len());
                        tree.leaves.push(first());
                    }
                }
                tree
            }
        };
        let mut current = Some(instance);
        while let Some(id) = current {
            if !tree.instances.insert(id) {
                break;
            }
            let (history, parent) = predecessor(id);
            tree.arrivals.insert(history);
            current = parent;
        }
    }
    trees
}

/// Verify a supplied directory against its own forest after the producer
/// has checked its predecessor edges. The verifier independently accounts
/// for every canonical occurrence, including omissions of an entire tree.
pub(crate) fn validate<R: Reference>(
    trees: &BTreeMap<ObservationKey, ObservationTree<R>>,
    owner: Option<R::Forest>,
    pending: &BTreeSet<usize>,
    targets: &Targets,
    locate: impl Fn(R) -> Option<(ObservationKey, usize)>,
    predecessor: impl Fn(usize) -> (usize, Option<usize>),
) -> Result<(), String> {
    if targets.sites.values().any(|ids| !ids.is_subset(pending))
        || targets.unclassified.iter().any(|id| !pending.contains(id))
    {
        return Err("unknown pending reference in the observation frontier".into());
    }
    let mut seen = BTreeSet::new();
    for (&site, tree) in trees {
        if Some(tree.scope) != owner {
            return Err(format!("tree belongs to another forest at {site:?}"));
        }
        if tree.leaves.is_empty() || !covers(&tree.pending, pending) {
            return Err(format!(
                "missing occurrence or inconsistent frontier for {site:?}"
            ));
        }
        let mut histories = BTreeSet::new();
        let mut instances = BTreeSet::new();
        let mut ancestors = BTreeSet::new();
        for leaf in &tree.leaves {
            if leaf.cases.is_empty() || !histories.insert(leaf.history) {
                return Err(format!("empty or duplicate leaf for {site:?}"));
            }
            for &r in &leaf.cases {
                let (actual, instance) = locate(r).ok_or("unresolved tree reference")?;
                if r.forest() != tree.scope
                    || actual != site
                    || !seen.insert(r)
                    || predecessor(instance).0 != leaf.history
                {
                    return Err(format!("inconsistent tree member for {site:?}"));
                }
                let mut at = Some(instance);
                while let Some(id) = at {
                    if !instances.insert(id) {
                        break;
                    }
                    let (history, parent) = predecessor(id);
                    ancestors.insert(history);
                    at = parent;
                }
            }
        }
        if instances != tree.instances || ancestors != tree.arrivals {
            return Err(format!("inconsistent prefix index for {site:?}"));
        }
    }
    Ok(())
}

pub(crate) fn covers<T: Ord + Copy>(ids: &[T], expected: &BTreeSet<T>) -> bool {
    ids.len() == expected.len() && ids.iter().copied().collect::<BTreeSet<_>>() == *expected
}
