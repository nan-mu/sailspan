//! Observable delivery for paths within the ordinary packet-only XDP profile.
use crate::equivalence::{CapturedExecution, Execution, Obligation, Observation, PacketExit, Path};
use std::collections::BTreeMap;

pub(super) fn project(capture: &CapturedExecution) -> Execution {
    let execution = &capture.execution;
    let mut projected = Execution {
        composition: execution.composition.clone(),
        paths: Vec::new(),
        obligations: execution.obligations.clone(),
    };
    for (path, metadata) in execution.paths.iter().zip(&capture.completed) {
        if let Err(detail) = project_path(path, metadata.packet_exit.as_ref(), &mut projected) {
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
    projected: &mut Execution,
) -> Result<(), String> {
    let Some((terminal, prefix)) = path.observations.split_last() else {
        return Err("packet delivery has no terminating observation".into());
    };
    if let Some(event) = prefix.iter().find(|event| event.kind != "packet_write") {
        return Err(format!(
            "packet delivery has no observation rule for {}",
            event.kind
        ));
    }
    if terminal.kind != "finish" {
        return Err(format!(
            "packet delivery has no terminal rule for {}",
            terminal.kind
        ));
    }
    let action = terminal
        .fields
        .get("action")
        .ok_or("missing final action")?;
    let packet = packet.ok_or("missing actual final packet state")?;
    let unchanged = |name: &str, value: &str| {
        path.relation
            .inputs
            .get(name)
            .map(|input| format!("(= {value} {input})"))
            .ok_or_else(|| format!("missing original input {name}"))
    };
    let mut invariant = vec![unchanged("packet_length", &packet.length)?];
    for (offset, value) in &packet.context {
        invariant.push(unchanged(&format!("ctx_{offset}"), value)?);
    }
    let invariant = format!("(and {})", invariant.join(" "));
    let mut unresolved = path.relation.clone();
    unresolved.predicate = format!("(and {} (not {invariant}))", unresolved.predicate);
    projected.obligations.push(Obligation {
        pc: Some(terminal.pc),
        detail: "packet delivery requires unchanged length and context".into(),
        relation: Some(unresolved),
    });
    let cases = match action.as_str() {
        "#x0000000000000002" | "#x0000000000000003" => vec![(true, None)],
        "#x0000000000000000" | "#x0000000000000001" if prefix.is_empty() => vec![(false, None)],
        _ => {
            // Each case uses the actual Sail expression and the same path
            // predicate. Unresolved actions explicitly retain the complement.
            let delivered = format!("(or (= {action} (_ bv2 64)) (= {action} (_ bv3 64)))");
            let discarded = if prefix.is_empty() {
                format!("(or (= {action} (_ bv0 64)) (= {action} (_ bv1 64)))")
            } else {
                "false".into()
            };
            let mut unresolved = path.relation.clone();
            unresolved.predicate = format!(
                "(and {} (not (or {delivered} {discarded})))",
                unresolved.predicate
            );
            projected.obligations.push(Obligation {
                pc: Some(terminal.pc),
                detail: "packet delivery has no observation rule for this action and prefix".into(),
                relation: Some(unresolved),
            });
            vec![(true, Some(delivered)), (false, Some(discarded))]
        }
    };
    for (delivers, guard) in cases {
        let mut result = path.clone();
        result.relation.predicate = match guard {
            None => format!("(and {} {invariant})", path.relation.predicate),
            Some(guard) => format!("(and {} {invariant} {guard})", path.relation.predicate),
        };
        result.observations = vec![delivery(terminal.pc, action, packet, delivers)];
        projected.paths.push(result);
    }
    Ok(())
}

fn delivery(pc: u64, action: &str, packet: &PacketExit, delivers: bool) -> Observation {
    let mut fields = BTreeMap::from([("action".into(), action.to_owned())]);
    if delivers {
        fields.insert("packet_length".into(), packet.length.clone());
        for (index, byte) in packet.bytes.iter().enumerate() {
            fields.insert(
                format!("packet_{index}"),
                format!(
                    "(ite (bvult (_ bv{index} 64) {}) {byte} #x00)",
                    packet.length
                ),
            );
        }
    }
    Observation {
        kind: "packet_delivery".into(),
        pc,
        fields,
    }
}
