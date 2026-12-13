use std::collections::BTreeMap;

use serde::Serialize;

use super::Image;
use crate::whole_model::ebpf::AccessRule;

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
        _ => Flow::Indirect { resume: None },
    }
}

impl SourceNodes {
    pub(super) fn decode(image: &Image) -> Self {
        let positions = image
            .instructions
            .iter()
            .map(|(&pc, i)| (pc, (flow(pc, i.word), next(pc, i.word))))
            .collect();
        let partition = control::partition(image.entry, &positions);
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
                    .filter_map(|instruction| {
                        let SailInstruction { pc, word, .. } = *instruction;
                        let access = AccessRule::decode(word);
                        let helper = word as u8 == 0x85;
                        let finish = matches!(positions[&pc].0, Flow::Exit);
                        (access.is_some() || helper || finish).then_some(Candidate {
                            pc,
                            access,
                            helper,
                            finish,
                        })
                    })
                    .collect();
                (
                    entry,
                    Source {
                        entry,
                        ir: body,
                        interface: &XDP_INTERFACE,
                        exits: segment.exits,
                        candidates,
                    },
                )
            })
            .collect();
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
        let predecessors = control::predecessors(
            sources
                .values()
                .flat_map(|s| &s.exits)
                .chain(migrations.values().flat_map(|m| &m.edges)),
        );
        let tasks = control::base_tasks(
            &predecessors,
            sources
                .values()
                .map(|s| (s.entry, s.candidates.iter().map(|c| c.pc).collect())),
        );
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
