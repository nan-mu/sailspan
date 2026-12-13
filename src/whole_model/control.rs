//! Static control positions shared by the ISA adapters. A jump carries its
//! own direction and is a boundary even if it goes to the following PC.
//! Control reachability is independent of satisfiability in one history.
pub(crate) mod history;
pub(crate) mod targets;
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet};

pub type Address = u64;

#[derive(Clone, Copy, Debug, Hash, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Arm {
    Sequential,
    Jump,
    Taken,
    Fallthrough,
    Unresolved,
}

#[derive(Clone, Copy, Debug, Hash, PartialEq, Eq, Serialize)]
pub struct Edge {
    pub source: Address,
    pub arm: Arm,
    pub target: Option<Address>,
}

#[derive(Debug, Serialize)]
pub struct BaseTask {
    pub source: Address,
    pub candidates: Vec<Address>,
    pub ancestors: BTreeSet<Address>,
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum Flow {
    Sequential,
    Jump(Option<Address>),
    Compare(Option<Address>),
    /// A dynamic jump can also call an external routine and resume at a
    /// known link. Its remaining destinations still need the native step.
    Indirect {
        resume: Option<Address>,
    },
    Unsupported,
    Exit,
}

impl Flow {
    fn boundary(self) -> bool {
        !matches!(self, Self::Sequential | Self::Exit | Self::Indirect { .. })
    }
}

#[derive(Debug)]
pub struct Segment {
    pub instructions: Vec<Address>,
    pub exits: Vec<Edge>,
}

pub(crate) struct Partition {
    pub sources: BTreeMap<Address, Segment>,
    pub migrations: BTreeMap<Address, Vec<Edge>>,
}

/// Form maximal straight-line chains, excluding control steps. The second
/// component at each position is the end of that *particular* encoding.
/// Different decodings can overlap. Joining either of two sequential
/// predecessors to their common successor would give the latter two owners.
pub(crate) fn partition(
    entry: Address,
    positions: &BTreeMap<Address, (Flow, Option<Address>)>,
) -> Partition {
    let mut migrations = BTreeMap::new();
    let mut leaders = BTreeSet::from([entry]);
    let mut sequential = BTreeSet::new();
    for (&source, &(flow, next)) in positions {
        let edge = |arm, target| Edge {
            source,
            arm,
            target,
        };
        let edges = match flow {
            Flow::Sequential => {
                if let Some(to) = next
                    && (!sequential.insert(to) || to <= source)
                {
                    leaders.insert(to);
                }
                continue;
            }
            Flow::Exit => continue,
            Flow::Unsupported => vec![edge(Arm::Unresolved, None)],
            Flow::Jump(target) => vec![edge(Arm::Jump, target)],
            Flow::Compare(target) => vec![edge(Arm::Taken, target), edge(Arm::Fallthrough, next)],
            Flow::Indirect { resume } => {
                // A transfer that may also retire an external action must
                // have a normal result slot (including termination/fault).
                // It ends the current segment, never a pure migration.
                leaders.extend(resume);
                leaders.insert(source);
                continue;
            }
        };
        leaders.extend(edges.iter().filter_map(|edge| edge.target));
        migrations.insert(source, edges);
    }

    let mut sources = BTreeMap::new();
    for (&source, &(flow, _)) in positions {
        if flow.boundary() || (sequential.contains(&source) && !leaders.contains(&source)) {
            continue;
        }
        let mut instructions = Vec::new();
        let mut pc = source;
        let exits = loop {
            instructions.push(pc);
            let (flow, target) = positions[&pc];
            if matches!(flow, Flow::Exit) {
                break Vec::new();
            }
            if let Flow::Indirect { resume } = flow {
                let mut edges = vec![Edge {
                    source,
                    arm: Arm::Unresolved,
                    target: None,
                }];
                if let Some(link) = resume {
                    edges.push(Edge {
                        source,
                        arm: Arm::Jump,
                        target: Some(link),
                    });
                }
                break edges;
            }
            if let Some(to) = target
                && !leaders.contains(&to)
                && positions.get(&to).is_some_and(|(flow, _)| !flow.boundary())
            {
                pc = to;
                continue;
            }
            break vec![Edge {
                source,
                arm: Arm::Sequential,
                target,
            }];
        };
        sources.insert(
            source,
            Segment {
                instructions,
                exits,
            },
        );
    }
    Partition {
        sources,
        migrations,
    }
}

/// Build the reverse index over explicit links. Retain parallel edges,
/// revisits and chains of jumps. An open target never authorizes pruning.
pub(crate) fn predecessors<'a>(
    edges: impl Iterator<Item = &'a Edge>,
) -> BTreeMap<Address, Vec<Edge>> {
    let mut reverse = BTreeMap::<_, Vec<_>>::new();
    for &edge in edges {
        if let Some(target) = edge.target {
            reverse.entry(target).or_default().push(edge);
        }
    }
    reverse
}

/// The predecessor closure includes the control boundaries between sources.
/// Candidate addresses refer into the producer's original instruction data.
pub(crate) fn base_tasks(
    reverse: &BTreeMap<Address, Vec<Edge>>,
    candidates: impl Iterator<Item = (Address, Vec<Address>)>,
) -> BTreeMap<Address, BaseTask> {
    candidates
        .map(|(source, candidates)| {
            let mut ancestors = BTreeSet::new();
            let mut frontier = vec![source];
            while let Some(pc) = frontier.pop() {
                if ancestors.insert(pc) {
                    frontier.extend(reverse.get(&pc).into_iter().flatten().map(|e| e.source));
                }
            }
            (
                source,
                BaseTask {
                    source,
                    candidates,
                    ancestors,
                },
            )
        })
        .collect()
}
