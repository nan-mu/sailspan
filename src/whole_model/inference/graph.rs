use std::collections::BTreeMap;

use serde::Serialize;

use super::{Image, ObservationKey, Value};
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
    pub step: &'static str,
    /// If supplied, a live step records the direction independently of
    /// its destination, even for a zero-distance conditional transfer.
    pub redirect: Option<&'static str>,
    pub alignment: u64,
    pub architectural_pc: Option<(&'static str, u32)>,
    pub entities: &'static [&'static str],
}

pub(in crate::whole_model::local) static XDP_INTERFACE: SailInterface = SailInterface {
    step: "xdp_step",
    redirect: None,
    alignment: 8,
    architectural_pc: None,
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
    pub interface: &'static SailInterface,
    pub decode: Decode,
    pub entry: Address,
    pub sources: BTreeMap<Address, Source>,
    pub migrations: BTreeMap<Address, Migration>,
}

/// Decoder facts, keyed by the linked PC. An absent role list says the
/// roles are supplied by the local compiler, not that the step is silent.
#[derive(Default, Debug, Serialize)]
pub struct Decode {
    #[serde(skip)]
    pub constructors: BTreeMap<Address, Value>,
    pub roles: BTreeMap<Address, Vec<ObservationKey>>,
    pub unresolved: BTreeMap<Address, String>,
}

#[derive(Debug, Serialize)]
pub struct SourceGraph {
    pub decode: Decode,
    // A dynamic transfer may select the interior of a straight segment.
    // No instruction, template or original source is duplicated.
    pub(super) owners: BTreeMap<Address, (Address, usize)>,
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
        _ => Flow::Unsupported,
    }
}

impl SourceNodes {
    pub(in crate::whole_model::local) fn decode(image: &Image) -> Self {
        let positions = image
            .instructions
            .iter()
            .map(|(&pc, i)| (pc, (flow(pc, i.word), next(pc, i.word))))
            .collect();
        Self::partition(
            image,
            &XDP_INTERFACE,
            positions,
            Decode::default(),
            |i, flow| {
                let access = AccessRule::decode(i.word);
                let helper = i.word as u8 == 0x85;
                let finish = matches!(flow, Flow::Exit);
                (access.is_some() || helper || finish).then_some(Candidate {
                    pc: i.pc,
                    access,
                    helper,
                    finish,
                })
            },
        )
    }

    pub(in crate::whole_model) fn partition(
        image: &Image,
        interface: &'static SailInterface,
        positions: BTreeMap<Address, (Flow, Option<Address>)>,
        decode: Decode,
        candidate: impl Fn(SailInstruction, Flow) -> Option<Candidate>,
    ) -> Self {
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
                    .filter_map(|&i| candidate(i, positions[&i.pc].0))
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
            sources,
            migrations,
        }
    }

    /// Build reverse edges and base tasks without executing instructions.
    pub fn into_graph(self) -> SourceGraph {
        SourceGraph::connect(
            self.entry,
            self.interface,
            self.decode,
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

    pub(super) fn build(image: &Image) -> Self {
        SourceNodes::decode(image).into_graph()
    }

    #[cfg(test)]
    pub(super) fn from_parts(
        entry: Address,
        sources: BTreeMap<Address, Source>,
        migrations: BTreeMap<Address, Migration>,
    ) -> Self {
        Self::connect(
            entry,
            &XDP_INTERFACE,
            Decode::default(),
            sources,
            migrations,
        )
    }

    fn connect(
        entry: Address,
        interface: &'static SailInterface,
        decode: Decode,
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
            interface,
            decode,
            owners,
            sources,
            migrations,
            predecessors,
            tasks,
        }
    }
}
