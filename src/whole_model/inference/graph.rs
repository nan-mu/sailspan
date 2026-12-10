use std::collections::{BTreeMap, BTreeSet};

use serde::Serialize;

use super::Image;
use crate::whole_model::ebpf::AccessRule;

pub type Address = u64;

/// One executable fragment of the linked Sail instruction stream.
#[derive(Debug, Serialize)]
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
    pub exits: Vec<Edge>,
    pub candidates: Vec<Candidate>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Arm {
    Sequential,
    Jump,
    Taken,
    Fallthrough,
    Unresolved,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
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

#[derive(Debug, Serialize)]
pub struct Candidate {
    pub pc: Address,
    pub access: Option<AccessRule>,
    pub helper: bool,
    pub finish: bool,
}

#[derive(Debug, Serialize)]
pub struct SourceGraph {
    pub entry: Address,
    pub sources: BTreeMap<Address, Source>,
    pub migrations: BTreeMap<Address, Migration>,
    pub predecessors: BTreeMap<Address, Vec<Edge>>,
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
        0x85 if (word >> 12) & 0xf == 0 => Flow::Sequential,
        0x95 => Flow::Exit,
        _ if matches!(opcode >> 4, 1..=7 | 10..=13) => Flow::Compare(relative(off)),
        _ => Flow::Unresolved,
    }
}

impl SourceGraph {
    pub(super) fn build(image: &Image) -> Self {
        let mut leaders = BTreeSet::from([image.entry]);
        let mut flows = BTreeMap::new();
        let mut previous_next = None;
        for (&pc, instruction) in &image.instructions {
            let following = next(pc, instruction.word);
            let flow = flow(pc, instruction.word);
            if previous_next != Some(pc) || matches!(flow, Flow::Exit) {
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
        let mut predecessors = BTreeMap::<_, Vec<_>>::new();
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
            if body.is_empty() {
                entry = pc;
            }
            let following = next(pc, image.instructions[&pc].word);
            let edge = |arm, target| Edge {
                source: entry,
                arm,
                target,
            };
            let ir = linked(pc);
            let edges = match flow {
                Flow::Sequential => {
                    body.push(ir);
                    if following.is_some_and(|pc| flows.contains_key(&pc) && !leaders.contains(&pc))
                    {
                        continue;
                    }
                    vec![edge(Arm::Sequential, following)]
                }
                Flow::Exit => {
                    body.push(ir);
                    Vec::new()
                }
                Flow::Jump(target) => vec![edge(Arm::Jump, target)],
                Flow::Compare(target) => {
                    vec![edge(Arm::Taken, target), edge(Arm::Fallthrough, following)]
                }
                Flow::Unresolved => vec![edge(Arm::Unresolved, None)],
            };
            if matches!(flow, Flow::Jump(_) | Flow::Compare(_) | Flow::Unresolved) {
                migrations.insert(
                    entry,
                    Migration {
                        instruction: linked(pc),
                        edges: edges.clone(),
                    },
                );
            }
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
            for &edge in &edges {
                if let Some(target) = edge.target {
                    predecessors.entry(target).or_default().push(edge);
                }
            }
            sources.insert(
                entry,
                Source {
                    entry,
                    ir: std::mem::take(&mut body),
                    exits: edges,
                    candidates,
                },
            );
        }
        predecessors.retain(|target, _| sources.contains_key(target));
        Self {
            entry: image.entry,
            sources,
            migrations,
            predecessors,
        }
    }
}
