//! Observable delivery for paths within the ordinary packet-only XDP profile.
use crate::equivalence::{Execution, Obligation, Observation, Path};
use std::collections::BTreeMap;

pub(super) fn project(execution: &Execution) -> Execution {
    let mut projected = Execution {
        composition: execution.composition.clone(),
        paths: Vec::new(),
        obligations: execution.obligations.clone(),
    };
    for path in &execution.paths {
        match delivery(path) {
            Ok((observation, invariant)) => {
                let mut unresolved = path.relation.clone();
                unresolved.predicate = format!("(and {} (not {invariant}))", unresolved.predicate);
                projected.obligations.push(Obligation {
                    pc: Some(observation.pc),
                    detail: "packet delivery requires unchanged length and context".into(),
                    relation: Some(unresolved),
                });
                let mut path = path.clone();
                path.relation.predicate = format!("(and {} {invariant})", path.relation.predicate);
                path.observations = vec![observation];
                projected.paths.push(path);
            }
            Err(detail) => projected.obligations.push(Obligation {
                pc: path.observations.last().map(|event| event.pc),
                detail,
                relation: Some(path.relation.clone()),
            }),
        }
    }
    projected
}

fn delivery(path: &Path) -> Result<(Observation, String), String> {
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
    let delivers = matches!(action.as_str(), "#x0000000000000002" | "#x0000000000000003");
    if !delivers
        && (!prefix.is_empty()
            || !matches!(action.as_str(), "#x0000000000000000" | "#x0000000000000001"))
    {
        return Err("packet delivery has no observation rule for this action and prefix".into());
    }
    let packet = path
        .packet_exit
        .as_ref()
        .ok_or("missing actual final packet state")?;
    let unchanged = |name: &str, value: &str| {
        path.relation
            .inputs
            .get(name)
            .map(|input| format!("(= {value} {input})"))
            .ok_or_else(|| format!("missing original input {name}"))
    };
    let mut invariant = vec![unchanged("packet_length", &packet.length)?];
    for (offset, value) in (8..16).zip(&packet.context) {
        invariant.push(unchanged(&format!("ctx_{offset}"), value)?);
    }
    let mut fields = BTreeMap::from([("action".into(), action.clone())]);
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
    Ok((
        Observation {
            kind: "packet_delivery".into(),
            pc: terminal.pc,
            fields,
        },
        format!("(and {})", invariant.join(" ")),
    ))
}
