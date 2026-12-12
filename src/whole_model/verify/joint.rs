//! Machine-only entry point for two-sided inclusion. Never accept path
//! expressions, proof flags or solver responses from a previous run.
mod packet_writes;
mod rv;
pub use super::packet_delivery::FaultPolicy;
use super::{Loaded, ObservationMode, Pair, concrete, contract, packet_delivery};
use crate::{
    equivalence::{
        CapturedExecution, Execution,
        joint::{self, Comparison},
    },
    whole_model::{self, Isa, Limits, ebpf},
};
use anyhow::Result;
use serde_json::{Value, json};
use std::{collections::BTreeMap, fs, path::Path, process::Command};

/// Observation choices for the joint comparator. The default keeps native order.
#[derive(Clone, Copy)]
pub struct CompareOptions {
    pub include_paths: bool,
    pub faults: FaultPolicy,
    /// The caller permits adjacent disjoint writes to one private packet to commute.
    /// Only valid for ordered_trace.
    pub independent_packet_writes: bool,
}

impl Default for CompareOptions {
    fn default() -> Self {
        Self {
            include_paths: false,
            faults: FaultPolicy::Kind,
            independent_packet_writes: false,
        }
    }
}

fn execute(
    side: &Loaded<'_>,
    limits: &Limits,
    pins: &BTreeMap<String, u64>,
    mode: ObservationMode,
) -> Result<CapturedExecution, String> {
    let binding = &side.side.binding;
    if matches!(binding.isa, Isa::Rv32) {
        return rv::capture(side, limits, pins);
    }
    if side.model != ebpf::IR {
        return Err("ordered reads and effects require the pinned typed eBPF model".into());
    }
    whole_model::execute_for(
        &side.model,
        &side.code,
        binding,
        limits,
        Some(pins),
        side.layout.as_deref(),
        mode.profile(),
    )
}

fn evaluate(
    pair: &Pair,
    left: &Loaded<'_>,
    right: &Loaded<'_>,
    limits: &Limits,
    evidence: &mut Value,
    options: CompareOptions,
) -> Result<Comparison, String> {
    let mode = pair.observation.unwrap_or(ObservationMode::OrderedTrace);
    if options.independent_packet_writes && !matches!(mode, ObservationMode::OrderedTrace) {
        return Err("--independent-packet-writes requires ordered_trace".into());
    }
    if pair.witness_inputs.is_some()
        || pair.jit_boundaries.is_some()
        || pair.loop_invariant.is_some()
        || pair.ranked_certificate.is_some()
    {
        return Err("joint comparison requires full-domain exploration without external certificates or witness hints".into());
    }
    if !mode.packet_delivery() && left.side.binding.packet_base != right.side.binding.packet_base {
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
        let l = execute(left, limits, values, mode).map_err(|e| format!("left: {e}"))?;
        let r = execute(right, limits, values, mode).map_err(|e| format!("right: {e}"))?;
        Ok::<_, String>((l, r))
    };
    let (left_capture, right_capture) = run(&pins)?;
    // The symbolic execution fixes the set of possibly modified bytes in
    // both projections. A pinned replay often writes a byte to its original
    // value. That must not make the field disappear from its word.
    let offsets = mode
        .packet_delivery()
        .then(|| packet_delivery::changed_offsets(&left_capture, &right_capture));
    let project = |side: &str, capture: CapturedExecution| -> Result<Execution, String> {
        if options.independent_packet_writes {
            return packet_writes::project(capture.execution, limits.packet_capacity)
                .map_err(|e| format!("{side} {e}"));
        }
        Ok(match &offsets {
            None => capture.execution,
            Some(offsets) => packet_delivery::project_with_faults(
                &capture,
                matches!(mode, ObservationMode::InPlaceResponse),
                Some(offsets),
                options.faults,
            ),
        })
    };
    if let Some(indices) = &offsets {
        evidence["packet_offsets"] = json!(indices);
    }
    if options.include_paths && (offsets.is_some() || options.independent_packet_writes) {
        evidence["native_events"] = json!({
            "left": left_capture.execution.paths.iter().map(|path|&path.observations).collect::<Vec<_>>(),
            "right": right_capture.execution.paths.iter().map(|path|&path.observations).collect::<Vec<_>>(),
        });
    }
    let (l, r) = (
        project("left", left_capture)?,
        project("right", right_capture)?,
    );
    evidence["logical_inputs"] = json!(contract);
    evidence["composition"] = json!({"left":l.composition,"right":r.composition});
    evidence["completed_paths"] = json!({"left":l.paths.len(),"right":r.paths.len()});
    if options.include_paths {
        evidence["expressions"] = json!({"left":l,"right":r});
    }
    let mut comparison = joint::compare(&contract, &l, &r, |x| {
        let (a, b) = run(&concrete(x).map_err(|e| e.to_string())?)?;
        if let Some(indices) = &offsets
            && !packet_delivery::changed_offsets(&a, &b).is_subset(indices)
        {
            return Err("replay changed a byte absent from both symbolic projections".into());
        }
        Ok((project("left", a)?, project("right", b)?))
    });
    if mode.packet_delivery()
        && let Some(claim) = &mut comparison.counterexample
    {
        packet_delivery::restore_input_bytes(claim, limits.packet_capacity)
            .map_err(|e| e.to_string())?;
    }
    Ok(comparison)
}

/// Return the input bindings, model and binary digests, and all solver queries.
/// With `include_paths`, also retain the actual scoped path expressions.
pub fn compare_pair(manifest: &Path, include_paths: bool) -> Result<Value> {
    compare_pair_with_faults(manifest, include_paths, FaultPolicy::Kind)
}

/// Select the treatment of faulting accesses in packet projections.
/// Ordered traces always retain the interval of a failed access.
pub fn compare_pair_with_faults(
    manifest: &Path,
    include_paths: bool,
    faults: FaultPolicy,
) -> Result<Value> {
    compare_pair_with_options(
        manifest,
        CompareOptions {
            include_paths,
            faults,
            ..Default::default()
        },
    )
}

/// Compare the two machine executions under explicitly selected observations.
pub fn compare_pair_with_options(manifest: &Path, options: CompareOptions) -> Result<Value> {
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
    let policy = if pair
        .observation
        .is_some_and(ObservationMode::packet_delivery)
    {
        options.faults
    } else {
        FaultPolicy::Access
    };
    evidence["fault_policy"] = json!(policy);
    if options.independent_packet_writes {
        evidence["independent_packet_writes"] = json!(true);
    }
    let result = evaluate(&pair, &left, &right, &limits, &mut evidence, options)
        .unwrap_or_else(Comparison::unknown);
    evidence["result"] = serde_json::to_value(result)?;
    Ok(evidence)
}
