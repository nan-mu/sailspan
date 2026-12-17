use std::{collections::BTreeMap, sync::Arc};

use serde::Serialize;

use super::{Declarations, Image, ObservationKey, Value};
use crate::whole_model::access::AccessRule;

use crate::whole_model::control::{self, Flow};
pub use crate::whole_model::control::{Address, Arm, BaseTask, Edge};

/// One executable fragment of the linked Sail instruction stream.
#[derive(Clone, Copy, Debug, Serialize)]
pub struct SailInstruction {
    pub pc: Address,
    pub file_offset: u64,
    pub word: u64,
    pub extra: u64,
}

#[derive(Debug, Serialize)]
pub struct Source {
    pub entry: Address,
    pub ir: Vec<SailInstruction>,
    pub interface: &'static SailInterface,
    pub exits: Vec<Edge>,
    pub candidates: Vec<Candidate>,
}

/// Persistent entities read or written by the typed Sail step ABI.
#[derive(Debug, Serialize)]
pub struct SailInterface {
    pub alignment: u64,
    pub architectural_pc: Option<(&'static str, u32)>,
    pub entities: &'static [&'static str],
}

#[derive(Debug, Serialize)]
pub struct Migration {
    pub instruction: SailInstruction,
    pub edges: Vec<Edge>,
}

#[derive(Clone, Debug, Serialize)]
pub struct Candidate {
    pub pc: Address,
    pub access: Option<AccessRule>,
    pub helper: bool,
    pub finish: bool,
}

/// Decoded straight-line segments and independent control steps. No reachability
/// or reverse edges are needed to compile their native relations.
#[derive(Debug, Serialize)]
pub struct SourceNodes {
    pub interface: &'static SailInterface,
    pub decode: Decode,
    pub entry: Address,
    /// Complete directed connections, available before the first
    /// native template is inspected for observations.
    pub predecessors: BTreeMap<Address, Vec<Edge>>,
    pub sources: BTreeMap<Address, Source>,
    pub migrations: BTreeMap<Address, Migration>,
}

/// Decoder facts, keyed by the linked PC. An absent role list says the
/// roles are supplied by the local compiler, not that the step is silent.
#[derive(Debug, Serialize)]
pub struct Decode {
    #[serde(skip)]
    pub declarations: Arc<Declarations>,
    #[serde(skip)]
    pub constructors: BTreeMap<Address, Value>,
    pub roles: BTreeMap<Address, Vec<ObservationKey>>,
    /// Trusted external premises, keyed by offset relative to the code base.
    pub outer_exits: BTreeMap<Address, String>,
    /// Producer premises for additional linked instruction starts.
    pub additional_entries: BTreeMap<Address, String>,
    /// Verified producer pairs, keyed by the linked PC of their lower instruction.
    pub linked_pairs: BTreeMap<Address, crate::whole_model::LinkedPair>,
}

impl Decode {
    pub(in crate::whole_model) fn new(declarations: Arc<Declarations>) -> Self {
        Self {
            declarations,
            constructors: BTreeMap::new(),
            roles: BTreeMap::new(),
            outer_exits: BTreeMap::new(),
            additional_entries: BTreeMap::new(),
            linked_pairs: BTreeMap::new(),
        }
    }
}

#[derive(Debug, Serialize)]
pub struct SourceGraph {
    pub decode: Decode,
    // Each instruction in a straight-line program has one static owner.
    pub(super) owners: BTreeMap<Address, (Address, usize)>,
    pub entry: Address,
    pub interface: &'static SailInterface,
    pub sources: BTreeMap<Address, Source>,
    pub migrations: BTreeMap<Address, Migration>,
    pub predecessors: BTreeMap<Address, Vec<Edge>>,
    pub tasks: BTreeMap<Address, BaseTask>,
    /// The raw decoding graph has no operand semantics yet.
    #[serde(skip)]
    pub demands: Arc<super::Demands>,
}

fn predecessor_index(
    sources: &BTreeMap<Address, Source>,
    migrations: &BTreeMap<Address, Migration>,
) -> BTreeMap<Address, Vec<Edge>> {
    control::predecessors(
        sources
            .values()
            .flat_map(|s| &s.exits)
            .chain(migrations.values().flat_map(|m| &m.edges)),
    )
}

impl SourceNodes {
    pub(in crate::whole_model) fn partition(
        image: &Image,
        interface: &'static SailInterface,
        positions: BTreeMap<Address, (Flow, Option<Address>)>,
        decode: Decode,
        mut candidates: BTreeMap<Address, Candidate>,
    ) -> Self {
        let mut entries: Vec<Address> = std::iter::once(image.entry)
            .chain(image.additional_entries.keys().copied())
            .collect();
        let mut partition = control::partition(entries.iter().copied(), &positions);
        // Keep RV32 Isla compilation traces bounded so non-incremental Z3
        // tactic queries stay linear in program size rather than cubic in
        // single straight-line block length. Never split a linked pair.
        const MAX_RV32_SEGMENT: usize = 16;
        if interface.architectural_pc.is_some() {
            let mut extra = Vec::new();
            for segment in partition.sources.values() {
                if segment.instructions.len() > MAX_RV32_SEGMENT {
                    let mut since_cut = 0usize;
                    for &pc in &segment.instructions {
                        if since_cut >= MAX_RV32_SEGMENT
                            && !image.pairs.contains_key(&pc)
                            && !image.zero_helper_calls.contains(&pc)
                        {
                            extra.push(pc);
                            since_cut = 0;
                        }
                        since_cut += 1;
                    }
                }
            }
            if !extra.is_empty() {
                entries.extend(extra);
                partition = control::partition(entries, &positions);
            }
        }
        let linked = |pc| {
            let instruction = &image.instructions[&pc];
            SailInstruction {
                pc,
                word: instruction.word,
                extra: instruction.extra,
                file_offset: instruction.file_offset,
            }
        };
        let migrations = partition
            .migrations
            .into_iter()
            .map(|(pc, edges)| {
                (
                    pc,
                    Migration {
                        instruction: linked(pc),
                        edges,
                    },
                )
            })
            .collect();
        let sources = partition
            .sources
            .into_iter()
            .map(|(entry, segment)| {
                let body: Vec<_> = segment.instructions.into_iter().map(linked).collect();
                let candidates = body
                    .iter()
                    .filter_map(|i| candidates.remove(&i.pc))
                    .collect();
                (
                    entry,
                    Source {
                        entry,
                        ir: body,
                        interface,
                        exits: segment.exits,
                        candidates,
                    },
                )
            })
            .collect();
        Self {
            interface,
            decode,
            entry: image.entry,
            predecessors: predecessor_index(&sources, &migrations),
            sources,
            migrations,
        }
    }

    /// Reuse the structural edges when deriving the base tasks.
    pub fn into_graph(self) -> SourceGraph {
        SourceGraph::connect(
            self.entry,
            self.interface,
            self.decode,
            self.predecessors,
            self.sources,
            self.migrations,
        )
    }
}

impl SourceGraph {
    /// The unique static owner and the index of the actual entry.
    pub fn source_at(&self, pc: Address) -> Option<(&Source, usize)> {
        let &(owner, index) = self.owners.get(&pc)?;
        let source = self.sources.get(&owner)?;
        (source.ir.get(index)?.pc == pc).then_some((source, index))
    }

    #[cfg(test)]
    pub(super) fn from_parts(
        entry: Address,
        sources: BTreeMap<Address, Source>,
        migrations: BTreeMap<Address, Migration>,
    ) -> Self {
        Self::connect(
            entry,
            &crate::whole_model::ebpf::INTERFACE,
            Decode::new(Declarations::no_model()),
            predecessor_index(&sources, &migrations),
            sources,
            migrations,
        )
    }

    fn connect(
        entry: Address,
        interface: &'static SailInterface,
        decode: Decode,
        predecessors: BTreeMap<Address, Vec<Edge>>,
        sources: BTreeMap<Address, Source>,
        migrations: BTreeMap<Address, Migration>,
    ) -> Self {
        let owners = sources
            .iter()
            .flat_map(|(&owner, s)| {
                s.ir.iter()
                    .enumerate()
                    .map(move |(index, i)| (i.pc, (owner, index)))
            })
            .collect();
        let tasks = control::base_tasks(
            &predecessors,
            sources
                .values()
                .map(|s| (s.entry, s.candidates.iter().map(|c| c.pc).collect())),
        );
        Self {
            entry,
            interface,
            decode,
            owners,
            sources,
            migrations,
            predecessors,
            tasks,
            demands: Arc::default(),
        }
    }
}
