//! Check length representatives against completed local-relation derivations.
use super::{
    CapturedExecution, Composition, Contract, Obligation, Query, Report, Verdict, check_contract,
    check_obligations, model_values,
    smt::{BoundRelation, or},
};
use serde::Serialize;
use std::collections::BTreeMap;

#[derive(Serialize)]
pub(crate) struct Sample {
    pub length: usize,
    pub predicate: String,
}

#[derive(Serialize)]
struct SampleResult<'a> {
    #[serde(flatten)]
    sample: &'a Sample,
    legal: Option<bool>,
    classes: Vec<usize>,
}

#[derive(Serialize)]
struct Class {
    id: usize,
    regions: Vec<u64>,
    observations: Vec<EventLocation>,
    #[serde(skip_serializing_if = "Option::is_none")]
    missing_witness: Option<BTreeMap<String, String>>,
}

#[derive(Serialize)]
struct EventLocation {
    kind: String,
    pc: u64,
}

#[derive(Serialize)]
#[serde(rename_all = "snake_case")]
enum Status {
    Covered,
    Missing,
    Undecided,
    InvalidContract,
}

#[derive(Serialize)]
pub(crate) struct Coverage<'a> {
    status: Status,
    composition: Composition,
    samples: Vec<SampleResult<'a>>,
    classes: Vec<Class>,
    obligations: Vec<Obligation>,
    queries: Vec<Query>,
}

pub(crate) fn check<'a>(
    contract: &Contract,
    samples: &'a [Sample],
    execute: impl FnOnce() -> CapturedExecution,
) -> Coverage<'a> {
    let mut coverage = Coverage {
        status: Status::Undecided,
        composition: Composition::default(),
        samples: samples
            .iter()
            .map(|sample| SampleResult {
                sample,
                legal: None,
                classes: Vec::new(),
            })
            .collect(),
        classes: Vec::new(),
        obligations: Vec::new(),
        queries: Vec::new(),
    };
    let mut report = Report {
        verdict: Verdict::Undecided,
        queries: Vec::new(),
        obligations: Vec::new(),
        counterexample: None,
    };
    if let Err(error) = evaluate(contract, execute, &mut coverage, &mut report) {
        report.pending(error);
    }
    coverage.status = if matches!(report.verdict, Verdict::InvalidContract) {
        Status::InvalidContract
    } else if !report.obligations.is_empty() {
        Status::Undecided
    } else if coverage
        .classes
        .iter()
        .any(|class| class.missing_witness.is_some())
    {
        Status::Missing
    } else {
        Status::Covered
    };
    coverage.obligations = report.obligations;
    coverage.queries = report.queries;
    coverage
}

fn evaluate(
    contract: &Contract,
    execute: impl FnOnce() -> CapturedExecution,
    coverage: &mut Coverage<'_>,
    report: &mut Report,
) -> Result<(), String> {
    let (inputs, base) = check_contract(contract, report)?;
    let capture = execute();
    let execution = capture.execution;
    coverage.composition = execution.composition.clone();
    check_obligations(&base, &execution, "program", &inputs, report);
    let mut domains = Vec::new();
    let mut gap = base.clone();
    let mut sample_bases = Vec::new();
    for (i, sample) in coverage.samples.iter_mut().enumerate() {
        let script = format!("{base}(assert {})\n", sample.sample.predicate);
        let legal = report.query(&format!("sample {i} legal input"), script.clone())?;
        sample.legal = Some(legal);
        sample_bases.push(script);
    }
    let keys = inputs.keys().cloned().collect::<Vec<_>>();
    for (id, (path, metadata)) in execution.paths.iter().zip(capture.completed).enumerate() {
        // The shared input vocabulary is retained, while each local
        // derivation's private symbols are alpha-renamed independently.
        let relation = BoundRelation::new(&path.relation, &format!("__class_{id}"), &inputs, &[])?;
        gap.push_str(&relation.commands);
        domains.push(relation.coverage);
        let suffix = format!("{}(assert {})\n", relation.commands, relation.predicate);
        let reachable = format!("{base}{suffix}");
        if !report.query(
            &format!("class {id} original-domain reachability"),
            reachable.clone(),
        )? {
            continue;
        }
        let mut represented = false;
        for (i, (sample, script)) in coverage.samples.iter_mut().zip(&sample_bases).enumerate() {
            if sample.legal == Some(true)
                && report.query(
                    &format!("class {id} sample {i} reachability"),
                    format!("{script}{suffix}"),
                )?
            {
                sample.classes.push(id);
                represented = true;
            }
        }
        let missing_witness = if represented {
            None
        } else {
            let values = model_values(
                report,
                &format!("class {id} omitted legal input"),
                reachable,
                &keys,
            )?;
            Some(keys.iter().cloned().zip(values).collect())
        };
        coverage.classes.push(Class {
            id,
            regions: metadata.regions,
            observations: path
                .observations
                .iter()
                .map(|event| EventLocation {
                    kind: event.kind.clone(),
                    pc: event.pc,
                })
                .collect(),
            missing_witness,
        });
    }
    gap.push_str(&format!("(assert (not {}))\n", or(&domains)));
    if report.query("original-domain completed class gap", gap)? {
        report.pending("completed path classes do not cover the original contract");
    }
    Ok(())
}
