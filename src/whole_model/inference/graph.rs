use std::collections::{BTreeMap, BTreeSet};

use serde::Serialize;

use super::Image;
use crate::whole_model::ebpf::AccessRule;

pub type Address = u64;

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
    pub step: &'static str,
    pub entities: &'static [&'static str],
}

pub(super) static XDP_INTERFACE: SailInterface = SailInterface {
    step: "xdp_step",
    entities: &[
        "xdp_pc",
        "xdp_regs",
        "xdp_len",
        "xdp_packet",
        "xdp_ctx_extra",
        "xdp_stack",
        "xdp_stack_initialized",
        "xdp_packet_base",
        "xdp_packet_extent",
        "xdp_ctx_base",
        "xdp_stack_top",
        "xdp_map_keys",
        "xdp_map_values",
        "xdp_map_present",
        "xdp_hash_base",
        "xdp_hash_filled",
        "xdp_map_base",
        "xdp_map_values_base",
        "xdp_map_entries",
        "xdp_map_id",
        "xdp_map_is_array",
        "xdp_map_value_width",
        "xdp_last_map_ptr",
        "xdp_last_map_key",
        "xdp_last_map_hit",
        "xdp_lookup_target",
        "xdp_rodata_base",
        "xdp_rodata_len",
        "xdp_rodata",
        "host_endian",
        "rax",
        "runtime_control",
        "tail_call_map_max_entries",
        "probe_load_active",
        "ebpf_dirty_gprs",
    ],
};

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
    pub entry: Address,
    pub sources: BTreeMap<Address, Source>,
    pub migrations: BTreeMap<Address, Migration>,
}

#[derive(Debug, Serialize)]
pub struct SourceGraph {
    pub entry: Address,
    pub interface: &'static SailInterface,
    pub sources: BTreeMap<Address, Source>,
    pub migrations: BTreeMap<Address, Migration>,
    pub predecessors: BTreeMap<Address, Vec<Edge>>,
    pub tasks: BTreeMap<Address, BaseTask>,
}

/// The source address resolves to its complete ordered native candidates
/// and exits through BaseTask::available. Site addresses are only an index.
#[derive(Debug, Serialize)]
pub struct BaseTask {
    pub source: Address,
    pub candidates: Vec<Address>,
    pub ancestors: BTreeSet<Address>,
}

#[derive(Clone, Copy)]
enum Flow {
    Sequential,
    Jump(Option<Address>),
    Compare(Option<Address>),
    Unresolved,
    Exit,
}

fn next(pc: Address, word: u64) -> Option<Address> {
    pc.checked_add(if word as u8 == 0x18 { 16 } else { 8 })
}

fn flow(pc: Address, word: u64) -> Flow {
    let opcode = word as u8;
    if !matches!(opcode & 7, 5 | 6) {
        return Flow::Sequential;
    }
    let off = i64::from((word >> 16) as i16);
    let relative = |slots| pc.checked_add_signed(8 + slots * 8);
    match opcode {
        0x05 => Flow::Jump(relative(off)),
        0x06 => Flow::Jump(relative(i64::from((word >> 32) as i32))),
        0x85 if matches!((word >> 12) & 0xf, 0 | 2) => Flow::Sequential,
        0x95 => Flow::Exit,
        _ if matches!(opcode >> 4, 1..=7 | 10..=13) => Flow::Compare(relative(off)),
        _ => Flow::Unresolved,
    }
}

impl SourceNodes {
    pub(super) fn decode(image: &Image) -> Self {
        let mut leaders = BTreeSet::from([image.entry]);
        let mut flows = BTreeMap::new();
        let mut previous_next = None;
        for (&pc, instruction) in &image.instructions {
            let following = next(pc, instruction.word);
            let flow = flow(pc, instruction.word);
            if previous_next != Some(pc) || flow.is_migration() {
                leaders.insert(pc);
            }
            if !matches!(flow, Flow::Sequential) {
                leaders.extend(following);
            }
            if let Flow::Jump(target) | Flow::Compare(target) = flow {
                leaders.extend(target);
            }
            flows.insert(pc, flow);
            previous_next = following;
        }

        let mut sources = BTreeMap::new();
        let mut migrations = BTreeMap::new();
        let mut body = Vec::new();
        let mut entry = image.entry;
        let linked = |pc| {
            let instruction = &image.instructions[&pc];
            SailInstruction {
                pc,
                word: instruction.word,
                extra: instruction.extra,
                file_offset: instruction.file_offset,
            }
        };
        for (&pc, &flow) in &flows {
            let following = next(pc, image.instructions[&pc].word);
            let ir = linked(pc);
            if flow.is_migration() {
                debug_assert!(body.is_empty());
                let edge = |arm, target| Edge {
                    source: pc,
                    arm,
                    target,
                };
                let edges = match flow {
                    Flow::Jump(target) => vec![edge(Arm::Jump, target)],
                    Flow::Compare(target) => {
                        vec![edge(Arm::Taken, target), edge(Arm::Fallthrough, following)]
                    }
                    Flow::Unresolved => vec![edge(Arm::Unresolved, None)],
                    _ => unreachable!(),
                };
                migrations.insert(
                    pc,
                    Migration {
                        instruction: ir,
                        edges,
                    },
                );
                continue;
            }
            if body.is_empty() {
                entry = pc;
            }
            let edge = |arm, target| Edge {
                source: entry,
                arm,
                target,
            };
            body.push(ir);
            let edges = match flow {
                Flow::Sequential => {
                    if following.is_some_and(|pc| flows.contains_key(&pc) && !leaders.contains(&pc))
                    {
                        continue;
                    }
                    vec![edge(Arm::Sequential, following)]
                }
                Flow::Exit => Vec::new(),
                _ => unreachable!(),
            };
            let candidates = body
                .iter()
                .filter_map(|instruction| {
                    let SailInstruction { pc, word, .. } = *instruction;
                    let access = AccessRule::decode(word);
                    let helper = word as u8 == 0x85;
                    let finish = matches!(flows[&pc], Flow::Exit);
                    (access.is_some() || helper || finish).then_some(Candidate {
                        pc,
                        access,
                        helper,
                        finish,
                    })
                })
                .collect();
            sources.insert(
                entry,
                Source {
                    entry,
                    ir: std::mem::take(&mut body),
                    interface: &XDP_INTERFACE,
                    exits: edges,
                    candidates,
                },
            );
        }
        Self {
            entry: image.entry,
            sources,
            migrations,
        }
    }

    /// Build reverse edges and base tasks without executing instructions.
    pub fn into_graph(self) -> SourceGraph {
        SourceGraph::from_parts(self.entry, self.sources, self.migrations)
    }
}

impl SourceGraph {
    pub(super) fn build(image: &Image) -> Self {
        SourceNodes::decode(image).into_graph()
    }

    pub(super) fn from_parts(
        entry: Address,
        sources: BTreeMap<Address, Source>,
        migrations: BTreeMap<Address, Migration>,
    ) -> Self {
        let mut predecessors = BTreeMap::<_, Vec<_>>::new();
        for &edge in sources
            .values()
            .flat_map(|source| &source.exits)
            .chain(migrations.values().flat_map(|migration| &migration.edges))
        {
            if let Some(target) = edge.target {
                predecessors.entry(target).or_default().push(edge);
            }
        }
        let tasks = sources
            .values()
            .map(|source| {
                let mut ancestors = BTreeSet::new();
                let mut frontier = vec![source.entry];
                while let Some(pc) = frontier.pop() {
                    if ancestors.insert(pc) {
                        frontier.extend(
                            predecessors
                                .get(&pc)
                                .into_iter()
                                .flatten()
                                .map(|e| e.source),
                        );
                    }
                }
                (
                    source.entry,
                    BaseTask {
                        source: source.entry,
                        candidates: source
                            .candidates
                            .iter()
                            .map(|candidate| candidate.pc)
                            .collect(),
                        ancestors,
                    },
                )
            })
            .collect();
        Self {
            entry,
            interface: &XDP_INTERFACE,
            sources,
            migrations,
            predecessors,
            tasks,
        }
    }
}

impl Flow {
    fn is_migration(self) -> bool {
        matches!(self, Self::Jump(_) | Self::Compare(_) | Self::Unresolved)
    }
}
