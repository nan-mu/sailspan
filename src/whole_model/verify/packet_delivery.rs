//! Project the terminal Sail state and its ordered external effects.
use crate::equivalence::{CapturedExecution, Execution, Obligation, Observation, PacketExit, Path};

use std::collections::BTreeSet;

pub(in crate::whole_model) fn changed_offsets(
    left: &CapturedExecution,
    right: &CapturedExecution,
) -> BTreeSet<usize> {
    left.completed
        .iter()
        .chain(&right.completed)
        .filter_map(|p| p.packet_exit.as_ref())
        .flat_map(|p| p.changed_bytes.keys().copied())
        .collect()
}

pub(in crate::whole_model) fn project(
    capture: &CapturedExecution,
    in_place: bool,
    offsets: Option<&BTreeSet<usize>>,
) -> Execution {
    project_with_faults(capture, in_place, offsets, FaultPolicy::Kind)
}

/// Observable fields of a failed access in a packet projection.
#[derive(Clone, Copy, serde::Serialize)]
#[serde(rename_all = "snake_case")]
pub enum FaultPolicy {
    /// Preserve the fault kind and all committed effects.
    Kind,
    /// Also compare the failed request's logical offset and width.
    Access,
}

pub(super) fn project_with_faults(
    capture: &CapturedExecution,
    in_place: bool,
    offsets: Option<&BTreeSet<usize>>,
    faults: FaultPolicy,
) -> Execution {
    let execution = &capture.execution;
    let mut projected = Execution {
        composition: execution.composition.clone(),
        paths: Vec::new(),
        obligations: execution.obligations.clone(),
    };
    for (i, path) in execution.paths.iter().enumerate() {
        let packet = capture
            .completed
            .get(i)
            .and_then(|done| done.packet_exit.as_ref());
        if let Err(detail) = project_path(path, packet, in_place, offsets, faults, &mut projected) {
            projected.obligations.push(Obligation {
                pc: path.observations.last().map(|event| event.pc),
                detail,
                relation: Some(path.relation.clone()),
            });
        }
    }
    projected
}

fn project_path(
    path: &Path,
    packet: Option<&PacketExit>,
    in_place: bool,
    offsets: Option<&BTreeSet<usize>>,
    faults: FaultPolicy,
    projected: &mut Execution,
) -> Result<(), String> {
    let (terminal, prefix) = path
        .observations
        .split_last()
        .ok_or("missing terminal observation")?;
    let packet = packet.ok_or("missing actual final packet state")?;
    let mut effects = Vec::new();
    for event in prefix {
        match event.kind.as_str() {
            "packet_write" | "packet_read" | "context_read" | "rodata_read" | "map_read" => (),
            "helper_call" | "map_lookup" | "map_write" | "context_write" => {
                effects.push(event.clone())
            }
            other => return Err(format!("unclassified external effect {other}")),
        }
    }
    let (kind, action) = match terminal.kind.as_str() {
        "runtime_packet_bounds" => ("packet_fault", None),
        "runtime_uninitialized_stack" => ("runtime_uninitialized_stack", None),
        "finish" => (
            if in_place {
                "in_place_response"
            } else {
                "packet_delivery"
            },
            Some(
                terminal
                    .fields
                    .get("action")
                    .ok_or("missing final action")?,
            ),
        ),
        other => return Err(format!("unclassified terminal {other}")),
    };
    let mut fields = packet.map.clone();
    for (i, byte) in &packet.context {
        fields.insert(format!("ctx_{i}"), byte.clone());
    }
    if let Some(action) = action {
        fields.insert("action".into(), action.clone());
    } else if matches!(faults, FaultPolicy::Access) {
        // A faulting access commits no memory event, but its interval
        // distinguishes otherwise identical failed executions.
        for name in ["offset", "width"] {
            let value = terminal
                .fields
                .get(name)
                .ok_or("fault lacks access interval")?;
            fields.insert(name.into(), value.clone());
        }
    }
    // EXB2 callers inspect the buffer on every return. Ingress exposes it
    // on PASS and TX. A fault exposes the committed prefix and fault type.
    let mut guards = vec![format!(
        "(bvule {} (_ bv{} 64))",
        packet.length, packet.capacity
    )];
    let visible = match (in_place, action.map(String::as_str)) {
        (true, _) | (_, None) | (false, Some("#x0000000000000002" | "#x0000000000000003")) => {
            "true".into()
        }
        (false, Some("#x0000000000000000" | "#x0000000000000001")) => "false".into(),
        (false, Some(action)) => {
            guards.push(format!("(bvule {action} (_ bv3 64))"));
            format!("(or (= {action} (_ bv2 64)) (= {action} (_ bv3 64)))")
        }
    };
    let guard = format!("(and {})", guards.join(" "));
    let mut pending = path.relation.clone();
    pending.predicate = format!("(and {} (not {guard}))", pending.predicate);
    projected.obligations.push(Obligation {
        pc: Some(terminal.pc),
        detail: "unclassified action or terminal length beyond the captured packet".into(),
        relation: Some(pending),
    });
    // Keep the field schema uniform even between constant and symbolic actions.
    let length = match visible.as_str() {
        "true" => packet.length.clone(),
        "false" => "(_ bv0 64)".into(),
        _ => format!("(ite {visible} {} (_ bv0 64))", packet.length),
    };
    fields.insert("packet_length".into(), length.clone());
    let indices: Box<dyn Iterator<Item = usize> + '_> = match offsets {
        Some(offsets) => Box::new(offsets.iter().copied()),
        None => Box::new(0..packet.capacity),
    };
    for i in indices {
        let key = format!("packet_{i}");
        let byte = packet
            .changed_bytes
            .get(&i)
            .or_else(|| path.relation.inputs.get(&key))
            .ok_or_else(|| format!("missing terminal {key}"))?;
        let value = if visible == "false" {
            "#x00".into()
        } else {
            format!("(ite (bvult (_ bv{i} 64) {length}) {byte} #x00)")
        };
        fields.insert(key, value);
    }
    effects.push(Observation {
        kind: kind.into(),
        pc: terminal.pc,
        fields,
    });
    projected.paths.push(Path {
        relation: {
            let mut relation = path.relation.clone();
            relation.predicate = format!("(and {} {guard})", relation.predicate);
            relation
        },
        observations: effects,
        helper_calls: path.helper_calls.clone(),
    });
    Ok(())
}

/// A stored counterexample carries the complete visible buffer for standalone
/// replay. Every omitted byte was identical to this logical input on every
/// completed path of both sides. Bytes outside the visible length are zero.
pub(super) fn restore_input_bytes(
    claim: &mut crate::equivalence::Counterexample,
    capacity: usize,
) -> anyhow::Result<()> {
    for side in [&mut claim.left, &mut claim.right] {
        let Some(last) = side.last_mut() else {
            anyhow::bail!("missing terminal observation");
        };
        let len = last
            .fields
            .get("packet_length")
            .and_then(|s| s.strip_prefix("#x"))
            .ok_or_else(|| anyhow::anyhow!("missing concrete packet length"))?;
        let live = usize::try_from(u64::from_str_radix(len, 16)?)?;
        anyhow::ensure!(live <= capacity, "witness exceeds packet capacity");
        for i in 0..capacity {
            let key = format!("packet_{i}");
            if let std::collections::btree_map::Entry::Vacant(entry) = last.fields.entry(key) {
                let value = if i < live {
                    claim
                        .input
                        .get(entry.key())
                        .ok_or_else(|| anyhow::anyhow!("missing witness {}", entry.key()))?
                        .clone()
                } else {
                    "#x00".to_owned()
                };
                entry.insert(value);
            }
        }
    }
    Ok(())
}
