//! Inspect the same Sail decode entry points that try_step uses. Only
//! structural successors and possible observation roles come from the
//! decoder. Local step predicates and updates come from xdp_step.
use super::*;
use crate::whole_model::control::{self, Address, Arm, BaseTask, Edge, Flow, Segment};
use isla_lib::bitvector::BV;
use std::collections::BTreeSet;

#[derive(Debug)]
pub struct SourceGraph {
    pub entry: Address,
    /// Linked fetches indexed by runtime PC, including overlapping decodings.
    pub instructions: BTreeMap<Address, Instruction>,
    /// Precomputed directions keyed by linked PC. These never replace
    /// an instruction outside the proved operand and machine profile.
    pub relations: BTreeMap<Address, Vec<LocalExit>>,
    /// Why an attempted instruction needs a live step. Absence from
    /// both directories means no request, never infeasibility.
    pub deferred: BTreeMap<Address, String>,
    /// Truncated fetches and positions without a static rule.
    pub unresolved: BTreeMap<Address, String>,
    /// Validated zero-based dispatcher sites in a portable image.
    pub zero_helper_calls: BTreeSet<Address>,
    pub sources: BTreeMap<Address, Segment>,
    /// The unresolved arm of a register jump denotes the remaining targets.
    pub migrations: BTreeMap<Address, Vec<Edge>>,
    /// Explicit links only. An open target can add predecessors.
    pub predecessors: BTreeMap<Address, Vec<Edge>>,
    pub tasks: BTreeMap<Address, BaseTask>,
    /// Role alternatives in static slot order. Calls and returns can occur
    /// at a control step as well as inside a straight-line source.
    pub candidates: BTreeMap<Address, Vec<ObservationKey>>,
}

/// Build a structural graph without running any program instruction.
pub fn source_graph(
    machine: &[u8],
    layout: Option<&str>,
    binding: &Binding,
    limits: &Limits,
) -> Result<SourceGraph, String> {
    with_graph(
        machine,
        layout,
        binding,
        limits,
        None,
        false,
        |graph, _, _, _| Ok(graph),
    )
}

/// Request local steps at every decoded position, independently of reachability.
/// Forward inference uses the same compiler when an instruction is needed.
pub fn local_graph(
    machine: &[u8],
    layout: Option<&str>,
    binding: &Binding,
    limits: &Limits,
) -> Result<SourceGraph, String> {
    with_graph(
        machine,
        layout,
        binding,
        limits,
        None,
        true,
        |graph, _, _, _| Ok(graph),
    )
}

pub(super) fn with_graph<T>(
    machine: &[u8],
    layout: Option<&str>,
    binding: &Binding,
    limits: &Limits,
    pins: Option<&BTreeMap<String, u64>>,
    compile: bool,
    run: impl for<'ir> FnOnce(
        SourceGraph,
        &Engine<'_, 'ir>,
        Frame<'ir>,
        Checkpoint<B129>,
    ) -> Result<T, String>,
) -> Result<T, String> {
    let image = load(machine, layout, binding, limits)?;
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        with_initial(
            &image,
            binding,
            limits,
            pins,
            |shared, inputs, _, _, state| {
                let checkpoint =
                    checkpoint::entry(shared, inputs, &state.frame, state.checkpoint().clone());
                let engine = Engine {
                    shared,
                    inputs,
                    image: &image,
                    limits,
                };
                let mut graph = SourceGraph::build(&engine, &state.frame, &checkpoint, binding)?;
                if compile {
                    let formals = relations::Formals::new(&engine, &state.frame, &checkpoint)?;
                    for &pc in image.instructions.keys() {
                        graph.prepare(pc, &formals, &engine);
                    }
                }
                run(graph, &engine, state.frame, checkpoint)
            },
        )
    }))
    .map_err(panic_detail)?
}

impl SourceGraph {
    fn build<'ir>(
        engine: &Engine<'_, 'ir>,
        frame: &Frame<'ir>,
        checkpoint: &Checkpoint<B129>,
        binding: &Binding,
    ) -> Result<Self, String> {
        let image = engine.image;
        let mut instructions = BTreeMap::new();
        let mut unresolved = BTreeMap::new();
        let mut positions = BTreeMap::new();
        let mut candidates = BTreeMap::new();
        // Decoding depends on the initialized ISA profile and the encoding.
        // Cache only within this invocation. Targets are computed per PC.
        let mut decoded = BTreeMap::new();
        for (&pc, insn) in &image.instructions {
            if let Some(reason) = &insn.unresolved {
                unresolved.insert(pc, reason.clone());
                continue;
            }
            let key = (insn.extra, insn.word);
            if let std::collections::btree_map::Entry::Vacant(entry) = decoded.entry(key) {
                let function = match insn.extra {
                    2 => "ext_decode_compressed",
                    4 => "ext_decode",
                    _ => return Err("unsupported RV32 fetch width".into()),
                };
                let mut outcomes = collect_model(
                    engine.shared,
                    frame,
                    &TaskState::new(),
                    checkpoint.clone(),
                    function,
                    &[bv(insn.word, (insn.extra * 8) as u32)],
                    |result, _| result.map(|(value, _)| value),
                )?;
                if outcomes.len() != 1 {
                    return Err(format!("nonunique Sail decode at {pc:#x}"));
                }
                entry.insert(outcomes.pop().unwrap()?);
            }
            let instruction = Instruction {
                file_offset: insn.file_offset,
                width: insn.extra,
                word: insn.word,
                decoded: decoded[&key].clone(),
            };
            let next = u64::from((pc as u32).wrapping_add(insn.extra as u32));
            let (flow, roles) = classify(
                engine.shared,
                pc,
                next,
                &instruction,
                binding.lookup_target,
                image.zero_helper_calls.contains(&pc),
            )?;
            if matches!(flow, Flow::Unsupported) {
                unresolved.insert(
                    pc,
                    "Sail decoded an illegal or unclassified operation".into(),
                );
            }
            if !roles.is_empty() {
                candidates.insert(pc, roles);
            }
            positions.insert(pc, (flow, Some(next)));
            instructions.insert(pc, instruction);
        }
        let control::Partition {
            sources,
            migrations,
        } = control::partition(image.entry, &positions);
        let predecessors = control::predecessors(
            sources
                .values()
                .flat_map(|s| &s.exits)
                .chain(migrations.values().flatten()),
        );
        let tasks = control::base_tasks(
            &predecessors,
            sources.iter().map(|(&entry, s)| {
                (
                    entry,
                    s.instructions
                        .iter()
                        .filter(|pc| candidates.contains_key(pc))
                        .copied()
                        .collect(),
                )
            }),
        );
        Ok(Self {
            entry: image.entry,
            instructions,
            relations: BTreeMap::new(),
            deferred: BTreeMap::new(),
            unresolved,
            zero_helper_calls: image.zero_helper_calls.clone(),
            sources,
            migrations,
            predecessors,
            tasks,
            candidates,
        })
    }

    /// The compiler has only the pristine formal frame. A first visit
    /// chooses the PC, never the register values or guards to specialize.
    pub(super) fn prepare<'ir>(
        &mut self,
        pc: Address,
        formals: &relations::Formals<'ir>,
        engine: &Engine<'_, 'ir>,
    ) {
        let Some(insn) = self.instructions.get(&pc) else {
            return;
        };
        if self.relations.contains_key(&pc) || self.deferred.contains_key(&pc) {
            return;
        }
        let compiled = if self.candidates.contains_key(&pc) {
            Err("requires live observation cutoffs".to_owned())
        } else if self.unresolved.contains_key(&pc)
            || self
                .migrations
                .get(&pc)
                .is_some_and(|edges| edges.iter().any(|e| e.arm == Arm::Unresolved))
        {
            Err("requires live control resolution".to_owned())
        } else {
            formals.compile(engine, pc, insn)
        };
        match compiled {
            Ok(arms) => {
                self.relations.insert(pc, arms);
            }
            Err(reason) => {
                self.deferred.insert(pc, reason);
            }
        }
    }

    /// A concrete transfer must agree with its static arm. An indirect
    /// target is justified by the native execution, never by the open edge.
    /// Recover the actual arm, retaining equal-target conditional edges.
    pub(super) fn direction(&self, pc: Address, redirected: bool, target: Address) -> Option<Edge> {
        let edge = |arm| Edge {
            source: pc,
            arm,
            target: Some(target),
        };
        if let Some(edges) = self.migrations.get(&pc) {
            if let Some(found) = edges.iter().find(|e| {
                e.target == Some(target)
                    && match e.arm {
                        Arm::Taken | Arm::Jump => redirected,
                        Arm::Fallthrough | Arm::Sequential => !redirected,
                        Arm::Unresolved => false,
                    }
            }) {
                return Some(*found);
            }
            return edges.iter().any(|e| e.arm == Arm::Unresolved).then(|| {
                edge(if redirected {
                    Arm::Jump
                } else {
                    Arm::Sequential
                })
            });
        }
        let i = self.instructions.get(&pc)?;
        let next = u64::from((pc as u32).wrapping_add(i.width as u32));
        if next != target {
            return None;
        }
        if !redirected {
            return Some(edge(Arm::Sequential));
        }
        self.candidates
            .get(&pc)?
            .iter()
            .any(|a| a.kind == "helper_call")
            .then(|| edge(Arm::Jump))
    }
}

// This accesses Sail tuple positions through the IR's tuplestruct pragma.
// Field iteration order and generated field names are irrelevant.
fn operand<'a>(shared: &State, body: &'a Value, index: usize) -> Result<&'a Value, String> {
    if let Value::Struct(fields) = body {
        fields
            .iter()
            .find_map(|(name, value)| {
                (shared.symtab.tuple_struct_field_number(*name) == Some(index)).then_some(value)
            })
            .ok_or_else(|| format!("missing Sail instruction operand {index}"))
    } else if index == 0 {
        Ok(body)
    } else {
        Err(format!("no operand {index} in unary Sail instruction"))
    }
}

fn classify(
    shared: &State,
    pc: Address,
    next: Address,
    instruction: &Instruction,
    lookup: Option<Address>,
    zero_dispatch: bool,
) -> Result<(Flow, Vec<ObservationKey>), String> {
    let Value::Ctor(tag, body) = &instruction.decoded else {
        return Err(format!("invalid upstream decode at {pc:#x}"));
    };
    let op = shared.symtab.to_str(*tag);
    let arg =
        |i| as_u64(operand(shared, body, i)?).ok_or_else(|| format!("symbolic operand at {pc:#x}"));
    let relative = |compressed: bool| -> Result<Address, String> {
        let Value::Bits(imm) = operand(shared, body, 0)? else {
            return Err(format!("expected a signed Sail displacement at {pc:#x}"));
        };
        // The base decoder has already appended bit 0. Zca ExecuteAs
        // appends that bit to the decoded compressed displacement.
        let sign = 1u32 << (imm.len() - 1);
        let delta = ((imm.lower_u64() as u32) ^ sign).wrapping_sub(sign) << u32::from(compressed);
        Ok(u64::from((pc as u32).wrapping_add(delta)))
    };
    let mut candidates = Vec::new();
    let mut emit = |ordinal, kinds: &[&'static str]| {
        candidates.extend(kinds.iter().map(|&kind| ObservationKey {
            pc: instruction.file_offset,
            ordinal,
            kind,
        }));
    };
    let mut helper = false;
    let flow = match op {
        "zBTYPE" | "zC_BEQZ" | "zC_BNEZ" => Flow::Compare(Some(relative(op != "zBTYPE")?)),
        "zJAL" | "zC_J" | "zC_JAL" => {
            let target = relative(op != "zJAL")?;
            let link = op == "zC_JAL" || (op == "zJAL" && arg(1)? == 1);
            helper = link && target != 0 && lookup == Some(target);
            if helper {
                Flow::Sequential
            } else {
                Flow::Jump(Some(target))
            }
        }
        "zJALR" | "zC_JALR" | "zC_JR" => {
            let (link, returns) = match op {
                "zC_JALR" => (true, false),
                "zC_JR" => (false, arg(0)? == 1),
                _ => (arg(2)? == 1, arg(2)? == 0 && arg(1)? == 1 && arg(0)? == 0),
            };
            helper = link && (zero_dispatch || lookup.is_some_and(|p| p != 0));
            if returns {
                emit(0, &["finish"]);
            }
            Flow::Indirect {
                resume: helper.then_some(next),
            }
        }
        "zLOAD" | "zC_LW" | "zC_LWSP" => {
            emit(
                0,
                &[
                    "packet_read",
                    "context_read",
                    "rodata_read",
                    "map_read",
                    "runtime_packet_bounds",
                    "runtime_uninitialized_stack",
                ],
            );
            Flow::Sequential
        }
        "zSTORE" | "zC_SW" | "zC_SWSP" => {
            emit(
                0,
                &[
                    "packet_write",
                    "context_write",
                    "map_write",
                    "runtime_packet_bounds",
                ],
            );
            Flow::Sequential
        }
        "zITYPE" | "zUTYPE" | "zRTYPE" | "zSHIFTIOP" | "zMUL" | "zDIV" | "zREM" | "zFENCE"
        | "zFENCEI" | "zC_ADD" | "zC_ADDI" | "zC_ADDI16SP" | "zC_ADDI4SPN" | "zC_AND"
        | "zC_ANDI" | "zC_LI" | "zC_LUI" | "zC_MV" | "zC_NOP" | "zC_OR" | "zC_SLLI" | "zC_SRAI"
        | "zC_SRLI" | "zC_SUB" | "zC_XOR" => Flow::Sequential,
        // Illegal encodings and non-IMC extensions have no assumed fallthrough.
        _ => Flow::Unsupported,
    };
    if helper {
        emit(0, &["helper_call"]);
        emit(
            1,
            &[
                "packet_read",
                "rodata_read",
                "map_read",
                "runtime_uninitialized_stack",
                "runtime_packet_bounds",
            ],
        );
        emit(2, &["map_lookup"]);
    }
    Ok((flow, candidates))
}
