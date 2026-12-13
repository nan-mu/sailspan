//! Inspect the same Sail decode entry points that try_step uses. Only
//! structural successors and possible observation roles come from the
//! decoder. Local step predicates and updates come from xdp_step.
use super::*;
use crate::whole_model::{
    control::{Address, Flow},
    inference::{Candidate, Decode, ObservationKey, SourceNodes},
};
use isla_lib::bitvector::BV;

pub(in crate::whole_model) fn decode<'ir>(
    engine: &Engine<'_, 'ir>,
    frame: &Frame<'ir>,
    checkpoint: &Checkpoint<B129>,
    lookup: Option<u64>,
) -> Result<SourceNodes, String> {
    let image = engine.image;
    let mut constructors = BTreeMap::new();
    let mut unresolved = BTreeMap::new();
    let mut positions = BTreeMap::new();
    let mut candidates = BTreeMap::new();
    // Decoding depends on the initialized ISA profile and the encoding.
    // Cache only within this invocation. Targets are computed per PC.
    let mut decoded = BTreeMap::new();
    for (&pc, insn) in &image.instructions {
        if let Some(reason) = &insn.unresolved {
            unresolved.insert(pc, reason.clone());
            positions.insert(pc, (Flow::Unsupported, None));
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
        let instruction = decoded[&key].clone();
        let next = u64::from((pc as u32).wrapping_add(insn.extra as u32));
        let (flow, roles) = classify(
            engine.shared,
            pc,
            next,
            &instruction,
            lookup,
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
        constructors.insert(pc, instruction);
    }

    let sites = candidates
        .iter()
        .map(|(&pc, roles)| {
            (
                pc,
                Candidate {
                    pc,
                    access: None,
                    helper: roles.iter().any(|r| r.kind == "helper_call"),
                    finish: roles.iter().any(|r| r.kind == "finish"),
                },
            )
        })
        .collect::<BTreeMap<_, _>>();
    Ok(SourceNodes::partition(
        image,
        &INTERFACE,
        positions,
        Decode {
            constructors,
            roles: candidates,
            unresolved,
        },
        |i, _| sites.get(&i.pc).cloned(),
    ))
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
    instruction: &Value,
    lookup: Option<Address>,
    zero_dispatch: bool,
) -> Result<(Flow, Vec<ObservationKey>), String> {
    let Value::Ctor(tag, body) = instruction else {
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
        candidates.extend(
            kinds
                .iter()
                .map(|&kind| ObservationKey { pc, ordinal, kind }),
        );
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
