//! Call the model's structural decoder on the linked instruction directory.
//! The instruction constructor remains an Isla value. The structure can
//! suggest destinations and observation sites, never a feasible path.
use super::*;
use crate::whole_model::{
    LinkedPair,
    access::AccessRule,
    control::Flow,
    inference::{Address, Candidate, Decode, ObservationKey, SourceNodes},
};

impl SourceNodes {
    pub(in crate::whole_model) fn decode<'ir>(
        image: &Image,
        interface: &'static inference::SailInterface,
        shared: &State<'ir>,
        declarations: Arc<inference::Declarations>,
        frame: &Frame<'ir>,
        checkpoint: &Checkpoint<B129>,
    ) -> Result<SourceNodes, String> {
        let task = TaskState::new();
        let mut decode = Decode::new(declarations);
        let mut positions = BTreeMap::new();
        let mut candidates = BTreeMap::new();
        let mut errors = image.link_errors.clone();
        for (&pc, insn) in &image.instructions {
            let offset = insn.file_offset;
            let binding = image.outer_exits.get(&offset);
            let inspect = || -> Result<_, String> {
                if let Some(reason) = &insn.unresolved {
                    return Err(reason.clone());
                }
                let mut outcomes = collect_model(
                    shared,
                    frame,
                    &task,
                    checkpoint.clone(),
                    "xdp_decode",
                    &[
                        bv(pc, 64),
                        bv(insn.word, 64),
                        bv(insn.extra, 64),
                        Value::Bool(image.zero_helper_calls.contains(&pc)),
                    ],
                    |reply, _| reply.map(|(v, _)| v),
                )?;
                if outcomes.len() != 1 {
                    return Err(format!("nonunique structural decode at {pc:#x}"));
                }
                let reply = outcomes.pop().unwrap()?;
                let Value::Ctor(_, body) = &reply else {
                    return Err("unexpected Sail decoder result".into());
                };
                let Value::Struct(fields) = body.as_ref() else {
                    return Err("no complete Sail instruction constructor".into());
                };
                let get = |k: &str| {
                    fields
                        .get(&name(shared, k)?)
                        .ok_or_else(|| format!("missing {k} from xdp_decode at {pc:#x}"))
                };
                let scalar =
                    |k: &str| as_u64(get(k)?).ok_or_else(|| format!("nonconstant {k} at {pc:#x}"));
                let decoded = get("decoded")?;
                let category = match decoded {
                    Value::Ctor(id, _) => isla_lib::zencode::decode(shared.symtab.to_str(*id)),
                    _ => return Err("missing native instruction category".into()),
                };
                let fall = scalar("sequential")?;
                let target = scalar("destination")?;
                let role = scalar("role")?;
                let code = scalar("flow")?;
                if binding.is_some() && (code, role) != (3, 4) {
                    let nature = match code {
                        3 => "indirect control transfer",
                        5 => "illegal or unclassified operation",
                        _ => "invalid binding",
                    };
                    return Err(format!(
                        "{category}: {nature}, not a native outer return form"
                    ));
                }
                let pair = image.pairs.get(&pc);
                if let Some(link) = pair {
                    let expected = match link {
                        LinkedPair::Internal { .. } => 0,
                        LinkedPair::Dispatcher { .. } => 3,
                    };
                    if code != 3 || role != expected {
                        return Err(format!(
                            "{category}: linked pair contradicts Sail control classification"
                        ));
                    }
                }
                let flow = match code {
                    0 => Flow::Sequential,
                    1 => Flow::Compare(Some(target)),
                    2 => Flow::Jump(Some(target)),
                    3 if binding.is_some() => Flow::Exit,
                    3 if let Some(LinkedPair::Internal { target }) = pair => {
                        Flow::Jump(Some(*target))
                    }
                    3 if matches!(pair, Some(LinkedPair::Dispatcher { .. })) => Flow::Sequential,
                    3 if role == 4 => {
                        return Err(format!(
                            "{category}: indirect return form without a certified outer exit"
                        ));
                    }
                    3 => return Err(format!("{category}: indirect control transfer")),
                    4 => Flow::Exit,
                    5 => {
                        return Err(format!(
                            "{category}: illegal or unclassified Sail operation"
                        ));
                    }
                    _ => return Err(format!("{category}: unknown Sail flow {code}")),
                };
                let mut candidate = None;
                let mut roles = Vec::new();
                if role != 0 {
                    let base = scalar("base_reg")?;
                    let access = if base == 0xff {
                        None
                    } else {
                        let direction = match role {
                            1 => Direction::Read,
                            2 => Direction::Write,
                            3 => Direction::LookupKey,
                            _ => return Err(format!("unexpected address operand at {pc:#x}")),
                        };
                        let width = scalar("width")? as u8;
                        if !matches!(width, 1 | 2 | 4 | 8) {
                            return Err(format!("invalid native width at {pc:#x}"));
                        }
                        Some(AccessRule {
                            base_register: base as usize,
                            displacement: scalar("displacement")? as i16,
                            width,
                            direction,
                        })
                    };
                    candidate = Some(Candidate {
                        pc,
                        access,
                        helper: role == 3,
                        finish: role == 4,
                    });
                    roles = static_roles(pc, role)?;
                }
                Ok((decoded.clone(), flow, fall, candidate, roles))
            };
            match inspect() {
                Err(detail) => errors.push(format!("offset {offset} (pc {pc:#x}): {detail}")),
                Ok((constructor, flow, fall, candidate, roles)) => {
                    decode.constructors.insert(pc, constructor);
                    positions.insert(pc, (flow, Some(fall)));
                    if let Some(c) = candidate {
                        candidates.insert(pc, c);
                        decode.roles.insert(pc, roles);
                    }
                    if let Some(basis) = binding {
                        decode.outer_exits.insert(offset, basis.clone());
                    }
                }
            }
        }
        // Check actual successors, including every untaken arm of a
        // conditional. A partition boundary alone imposes no successor.
        if image.pairs.contains_key(&image.entry) {
            errors.push(format!(
                "entry {:#x} bypasses the upper instruction of a linked pair",
                image.entry
            ));
        }
        for (&pc, &(flow, next)) in &positions {
            let offset = image.instructions[&pc].file_offset;
            let mut check = |target: Option<u64>, arm: &str, sequential: bool| {
                let Some(to) = target.filter(|t| image.instructions.contains_key(t)) else {
                    let target = target.map_or_else(|| "unknown".into(), |t| format!("{t:#x}"));
                    errors.push(format!("offset {offset} (pc {pc:#x}): {arm} target {target} is not an instruction start"));
                    return;
                };
                if image.pairs.contains_key(&to)
                    && !(sequential && matches!(flow, Flow::Sequential) && pc + 4 == to)
                {
                    errors.push(format!("offset {offset} (pc {pc:#x}): {arm} to {to:#x} bypasses the upper instruction of a linked pair"));
                }
            };
            match flow {
                Flow::Sequential => check(next, "sequential", true),
                Flow::Compare(target) => {
                    check(target, "taken", false);
                    check(next, "fallthrough", true);
                }
                Flow::Jump(target) => check(target, "jump", false),
                Flow::Exit => {}
            }
        }
        decode
            .additional_entries
            .clone_from(&image.additional_entries);
        decode.linked_pairs.clone_from(&image.pairs);
        if !errors.is_empty() {
            return Err(format!(
                "instruction table rejected ({} errors):\n{}",
                errors.len(),
                errors.join("\n")
            ));
        }
        Ok(SourceNodes::partition(
            image, interface, positions, decode, candidates,
        ))
    }
}

// A high-level role can have more than one object or outcome. Typed
// templates refine this upper bound with their actual guarded actions.
fn static_roles(pc: Address, role: u64) -> Result<Vec<ObservationKey>, String> {
    let mut sites = vec![];
    let mut emit = |ordinal, kinds: &[&'static str]| {
        sites.extend(
            kinds
                .iter()
                .map(|&kind| ObservationKey { pc, ordinal, kind }),
        );
    };
    match role {
        1 => emit(
            0,
            &[
                "packet_read",
                "context_read",
                "rodata_read",
                "map_read",
                "runtime_packet_bounds",
                "runtime_uninitialized_stack",
            ],
        ),
        2 => emit(
            0,
            &[
                "packet_write",
                "context_write",
                "map_write",
                "runtime_packet_bounds",
            ],
        ),
        3 => {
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
        4 => emit(0, &["finish"]),
        _ => return Err(format!("unknown observation role at {pc:#x}")),
    }
    Ok(sites)
}
