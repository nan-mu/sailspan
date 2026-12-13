//! Call the model's structural decoder on the linked instruction directory.
//! The instruction constructor remains an Isla value. The structure can
//! suggest destinations and observation sites, never a feasible path.
use super::*;
use crate::whole_model::{
    access::AccessRule,
    control::Flow,
    inference::{Address, Candidate, Decode, ObservationKey, SourceNodes},
};

impl SourceNodes {
    pub(in crate::whole_model) fn decode<'ir>(
        image: &Image,
        interface: &'static inference::SailInterface,
        shared: &State<'ir>,
        frame: &Frame<'ir>,
        checkpoint: &Checkpoint<B129>,
    ) -> Result<SourceNodes, String> {
        let task = TaskState::new();
        let mut decode = Decode::default();
        let mut positions = BTreeMap::new();
        let mut candidates = BTreeMap::new();
        for (&pc, insn) in &image.instructions {
            if let Some(reason) = &insn.unresolved {
                decode.unresolved.insert(pc, reason.clone());
                positions.insert(pc, (Flow::Unsupported, None));
                continue;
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
            let reply = outcomes.pop().unwrap();
            let data = match &reply {
                Ok(Value::Ctor(_, body)) if matches!(**body, Value::Unit) => None,
                Ok(Value::Ctor(_, body)) => Some(body),
                Err(_) => None,
                _ => return Err(format!("unexpected decoder result at {pc:#x}")),
            };
            let Some(Value::Struct(fields)) = data.map(|v| v.as_ref()) else {
                let detail = reply
                    .err()
                    .unwrap_or_else(|| "no complete instruction constructor".into());
                decode.unresolved.insert(pc, detail);
                positions.insert(pc, (Flow::Unsupported, None));
                continue;
            };
            let get = |k: &str| {
                fields
                    .get(&name(shared, k)?)
                    .ok_or_else(|| format!("missing {k} from xdp_decode at {pc:#x}"))
            };
            let scalar =
                |k: &str| as_u64(get(k)?).ok_or_else(|| format!("nonconstant {k} at {pc:#x}"));
            decode.constructors.insert(pc, get("decoded")?.clone());
            let fall = scalar("sequential")?;
            let target = scalar("destination")?;
            let role = scalar("role")?;
            let flow = match scalar("flow")? {
                0 => Flow::Sequential,
                1 => Flow::Compare(Some(target)),
                2 => Flow::Jump(Some(target)),
                3 => Flow::Indirect {
                    resume: (role == 3).then_some(fall),
                },
                4 => Flow::Exit,
                5 => {
                    decode.unresolved.insert(
                        pc,
                        "Sail decoded an illegal or unclassified operation".into(),
                    );
                    Flow::Unsupported
                }
                _ => return Err(format!("unknown Sail flow at {pc:#x}")),
            };
            positions.insert(pc, (flow, Some(fall)));
            if role == 0 {
                continue;
            }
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
            candidates.insert(
                pc,
                Candidate {
                    pc,
                    access,
                    helper: role == 3,
                    finish: role == 4,
                },
            );
            decode.roles.insert(pc, static_roles(pc, role)?);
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
