//! Manifest entry for representative packet length coverage.
use super::{Domain, Loaded, Side, add_fixed_bytes, add_fixed_inputs, contract_with_offsets};
use crate::{
    equivalence::{Contract, coverage},
    whole_model::ExecutionProfile,
};
use anyhow::{Result, ensure};
use serde::Deserialize;
use serde_json::json;
use std::{collections::BTreeMap, fs, path::Path};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Manifest {
    object: Side,
    contract: Domain,
    samples: Vec<Sample>,
    max_steps: Option<usize>,
    max_paths: Option<usize>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Sample {
    length: usize,
    #[serde(default)]
    fixed_bytes: BTreeMap<usize, u8>,
    #[serde(default)]
    fixed_inputs: BTreeMap<String, u64>,
}

impl Sample {
    fn predicate(&self, contract: &Contract, capacity: usize) -> Result<coverage::Sample> {
        let mut terms = vec![format!("(= packet_length (_ bv{} 64))", self.length)];
        add_fixed_inputs(&mut terms, &contract.inputs, &self.fixed_inputs)?;
        add_fixed_bytes(&mut terms, self.length.min(capacity), &self.fixed_bytes);
        Ok(coverage::Sample {
            length: self.length,
            predicate: format!("(and {})", terms.join(" ")),
        })
    }
}

pub fn run(path: &Path) -> Result<()> {
    let manifest: Manifest = serde_json::from_slice(&fs::read(path)?)?;
    ensure!(
        !manifest.samples.is_empty(),
        "provide at least one packet length"
    );
    let loaded = Loaded::read(path.parent().unwrap_or(Path::new(".")), &manifest.object)?;
    let limits = manifest
        .contract
        .limits(manifest.max_steps, manifest.max_paths);
    let offsets = manifest.samples.iter().flat_map(|sample| {
        sample.fixed_bytes.keys().copied().chain(
            sample
                .fixed_inputs
                .keys()
                .filter_map(|name| name.strip_prefix("packet_")?.parse::<usize>().ok()),
        )
    });
    let contract = contract_with_offsets(&manifest.contract, &limits, offsets)?;
    let samples = manifest
        .samples
        .iter()
        .map(|sample| sample.predicate(&contract, limits.packet_capacity))
        .collect::<Result<Vec<_>>>()?;
    // Execute once. Each sample is a restriction of the same actual path
    // relations, including constraints from data_end and successful accesses.
    let mut report = serde_json::to_value(coverage::check(&contract, &samples, || {
        loaded.execute_for(&limits, None, ExecutionProfile::LengthCoverage)
    }))?;
    report["object"] = loaded.evidence();
    report["contract"] = json!(manifest.contract);
    report["limits"] = json!(limits);
    println!("{}", serde_json::to_string_pretty(&report)?);
    Ok(())
}
