//! Machine-only entry point for two-sided inclusion. Never accept path
//! expressions, proof flags or solver responses from a previous run.
mod rv;
use super::{Loaded, ObservationMode, Pair, concrete, contract};
use crate::{
    equivalence::{
        Execution,
        joint::{self, Comparison},
    },
    whole_model::{self, Isa, Limits, ebpf},
};
use anyhow::Result;
use serde_json::{Value, json};
use std::{collections::BTreeMap, fs, path::Path, process::Command};

fn execute(
    side: &Loaded<'_>,
    limits: &Limits,
    pins: &BTreeMap<String, u64>,
) -> Result<Execution, String> {
    let binding = &side.side.binding;
    if matches!(binding.isa, Isa::Rv32) {
        return rv::capture(side, limits, pins).map(|capture| capture.execution);
    }
    if side.model != ebpf::IR {
        return Err("ordered reads and effects require the pinned typed eBPF model".into());
    }
    whole_model::execute_with_pins(
        &side.model,
        &side.code,
        binding,
        limits,
        Some(pins),
        side.layout.as_deref(),
    )
}

fn evaluate(
    pair: &Pair,
    left: &Loaded<'_>,
    right: &Loaded<'_>,
    limits: &Limits,
    evidence: &mut Value,
    include_paths: bool,
) -> Result<Comparison, String> {
    if !matches!(pair.observation, None | Some(ObservationMode::OrderedTrace)) {
        return Err("joint comparison requires the ordered_trace contract".into());
    }
    if pair.witness_inputs.is_some()
        || pair.jit_boundaries.is_some()
        || pair.loop_invariant.is_some()
        || pair.ranked_certificate.is_some()
    {
        return Err("joint comparison requires full-domain exploration without external certificates or witness hints".into());
    }
    if left.side.binding.packet_base != right.side.binding.packet_base {
        return Err(
            "different packet bases require a relation for pointer-valued context reads".into(),
        );
    }
    let domain = &pair.contract;
    let contract = contract(domain, limits).map_err(|e| e.to_string())?;
    let mut pins = domain.fixed_inputs.clone();
    for (i, b) in &domain.fixed_bytes {
        pins.entry(format!("packet_{i}")).or_insert(u64::from(*b));
    }
    if domain.max_packet_length == domain.min_packet_length {
        pins.entry("packet_length".into())
            .or_insert(domain.max_packet_length as u64);
    }
    let run = |values: &BTreeMap<String, u64>| {
        let l = execute(left, limits, values).map_err(|e| format!("left: {e}"))?;
        let r = execute(right, limits, values).map_err(|e| format!("right: {e}"))?;
        Ok::<_, String>((l, r))
    };
    let (l, r) = run(&pins)?;
    evidence["logical_inputs"] = json!(contract);
    evidence["composition"] = json!({"left":l.composition,"right":r.composition});
    evidence["completed_paths"] = json!({"left":l.paths.len(),"right":r.paths.len()});
    if include_paths {
        evidence["expressions"] = json!({"left":l,"right":r});
    }
    Ok(joint::compare(&contract, &l, &r, |x| {
        run(&concrete(x).map_err(|e| e.to_string())?)
    }))
}

/// Return the input bindings, model and binary digests, and all solver queries.
/// With `include_paths`, also retain the actual scoped path expressions.
pub fn compare_pair(manifest: &Path, include_paths: bool) -> Result<Value> {
    let pair: Pair = serde_json::from_slice(&fs::read(manifest)?)?;
    let dir = manifest.parent().unwrap_or(Path::new("."));
    let left = Loaded::read(dir, &pair.left)?;
    let right = Loaded::read(dir, &pair.right)?;
    let limits = pair.contract.limits(pair.max_steps, pair.max_paths);
    let solver = Command::new("z3")
        .arg("-version")
        .output()
        .ok()
        .and_then(|o| String::from_utf8(o.stdout).ok())
        .map(|s| s.trim().to_string());
    let mut evidence = json!({"left":left.evidence(),"right":right.evidence(),"contract":pair.contract,
        "limits":limits,"solver":solver,"method":"bidirectional_joint_inclusion",
        "observation":pair.observation.unwrap_or(ObservationMode::OrderedTrace)});
    let result = evaluate(&pair, &left, &right, &limits, &mut evidence, include_paths)
        .unwrap_or_else(Comparison::unknown);
    evidence["result"] = serde_json::to_value(result)?;
    Ok(evidence)
}
