//! Finite comparison of two already inferred XDP forests.
//!
//! Each row is one complete history at one *original* input. The SMT adapter
//! closes both forests separately. The matcher only sees concrete observations
//! and their local references, never machine state, code or solver names.
use std::collections::{BTreeMap, BTreeSet};

use super::{Forest, ObservationRef};

#[path = "finite/xdp.rs"]
mod xdp;

/// All packet bytes are live. `context` holds ctx[8..16]. The two pointer
/// fields are determined by the XDP ABI and the packet length.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Input {
    pub packet: Vec<u8>,
    pub context: [u8; 8],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Projection {
    Exit,
    Ordered,
}

/// Exactly these assignments, all of one packet length. A subset makes a
/// claim only about that subset.
pub struct Contract {
    pub inputs: BTreeSet<Input>,
    pub projection: Projection,
}

impl Contract {
    pub fn one_byte(context: [u8; 8], projection: Projection) -> Self {
        Self {
            inputs: (0..=u8::MAX)
                .map(|byte| Input {
                    packet: vec![byte],
                    context,
                })
                .collect(),
            projection,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Object {
    Packet,
    Context,
    ReadOnly,
}

/// The common observation family and its role, independent of addresses in
/// the program. A read and a write of the same bytes are distinct roles.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Kind {
    Exit,
    Read(Object),
    Write(Object),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Event {
    Exit(u64),
    Access {
        object: Object,
        write: bool,
        offset: u64,
        width: u8,
        value: u64,
    },
}

impl Event {
    pub fn kind(self) -> Kind {
        match self {
            Self::Exit(_) => Kind::Exit,
            Self::Access {
                object,
                write: false,
                ..
            } => Kind::Read(object),
            Self::Access {
                object,
                write: true,
                ..
            } => Kind::Write(object),
        }
    }
}

/// Look up the original prefix condition with `forest.occurrence(at)` on
/// the corresponding side. The last reference identifies the exit case.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Observed {
    pub at: ObservationRef,
    pub event: Event,
}

/// Complete, deterministic histories, indexed by their exact feasibility sets.
pub struct Evidence {
    projection: Projection,
    histories: BTreeMap<Input, Vec<Observed>>,
}

/// A local name only. `index` counts dynamic observations of this kind
/// within a run. It never restricts candidates on the other side.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Tree {
    pub kind: Kind,
    pub index: usize,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Verdict {
    Equivalent {
        pairs: BTreeMap<Tree, Tree>,
    },
    Different {
        input: Input,
        left: Vec<Observed>,
        right: Vec<Observed>,
    },
    Unknown {
        reason: String,
    },
}

/// Query existing evidence only. No machine or inference budget is needed.
pub fn verify(left: &Forest, right: &Forest, contract: &Contract) -> Verdict {
    let project =
        |forest, side| Evidence::from_forest(forest, contract).map_err(|e| format!("{side}: {e}"));
    project(left, "left")
        .and_then(|a| project(right, "right").map(|b| a.compare(&b)))
        .unwrap_or_else(|reason| Verdict::Unknown { reason })
}

// The domain of a tree is exactly the assignments on which it occurs.
// Distinct positions with identical values remain distinct candidates.
type Values<'a> = BTreeMap<&'a Input, Event>;
type Index<'a> = BTreeMap<Kind, Vec<Values<'a>>>;

impl Evidence {
    pub fn histories(&self) -> &BTreeMap<Input, Vec<Observed>> {
        &self.histories
    }

    /// The exact finite guard and observations for a local tree in a match.
    /// A missing assignment means the event does not occur in that history.
    pub fn observations(&self, tree: Tree) -> impl Iterator<Item = (&Input, &Observed)> {
        self.histories.iter().filter_map(move |(input, row)| {
            let observed = row
                .iter()
                .filter(|o| o.event.kind() == tree.kind)
                .nth(tree.index)?;
            Some((input, observed))
        })
    }

    fn index(&self) -> Index<'_> {
        let mut groups = Index::new();
        for (input, history) in &self.histories {
            let mut next = BTreeMap::<_, usize>::new();
            for observation in history {
                let kind = observation.event.kind();
                let positions = groups.entry(kind).or_default();
                let index = next.entry(kind).or_default();
                if *index == positions.len() {
                    positions.push(Values::new());
                }
                positions[*index].insert(input, observation.event);
                *index += 1;
            }
        }
        groups
    }

    /// Compare independently materialized forests under the same contract.
    pub fn compare(&self, other: &Self) -> Verdict {
        if self.projection != other.projection
            || self.histories.is_empty()
            || !self.histories.keys().eq(other.histories.keys())
        {
            return Verdict::Unknown {
                reason: "empty or incompatible finite contracts".into(),
            };
        }

        let left = self.index();
        let right = other.index();
        let forward = refine(&left, &right);
        let backward = refine(&right, &left);

        // A failed match alone is not a witness. Check the entire ordered
        // tuple from the same execution, including multiplicity and absence.
        for (input, a) in &self.histories {
            let b = &other.histories[input];
            if !a.iter().map(|o| o.event).eq(b.iter().map(|o| o.event)) {
                return Verdict::Different {
                    input: input.clone(),
                    left: a.clone(),
                    right: b.clone(),
                };
            }
        }
        match (forward, backward) {
            (Ok(pairs), Ok(inverse))
                if !pairs.is_empty()
                    && pairs.len() == inverse.len()
                    && pairs.iter().all(|(a, b)| inverse.get(b) == Some(a)) =>
            {
                Verdict::Equivalent { pairs }
            }
            (Err(reason), _) | (_, Err(reason)) => Verdict::Unknown { reason },
            _ => Verdict::Unknown {
                reason: "no mutual tree correspondence".into(),
            },
        }
    }
}

fn refine(from: &Index<'_>, to: &Index<'_>) -> Result<BTreeMap<Tree, Tree>, String> {
    let mut pairs = BTreeMap::new();
    for (&kind, sources) in from {
        let candidates = to
            .get(&kind)
            .ok_or_else(|| format!("missing {kind:?} family"))?;
        for (index, values) in sources.iter().enumerate() {
            let source = Tree { kind, index };
            let mut matches = candidates.iter().enumerate().filter(|(_, target)| {
                values
                    .iter()
                    .all(|(input, event)| target.get(input) == Some(event))
            });
            let Some((index, _)) = matches.next() else {
                return Err(format!("no refinement for {source:?}"));
            };
            if matches.next().is_some() {
                return Err(format!("ambiguous refinement for {source:?}"));
            }
            pairs.insert(source, Tree { kind, index });
        }
    }
    Ok(pairs)
}

#[cfg(test)]
#[path = "finite/tests.rs"]
mod tests;
