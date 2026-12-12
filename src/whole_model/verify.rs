//! File-oriented entry points for paired execution and concrete witness replay.
mod coverage;
mod joint;
pub use joint::{FaultPolicy, compare_pair, compare_pair_with_faults};
pub(super) mod packet_delivery;
pub mod summary;
pub use coverage::run as run_coverage;

use crate::{
    equivalence::{self, CapturedExecution, Contract, Execution, Obligation, Verdict},
    whole_model::{self, Binding, ExecutionProfile, Limits},
};
use anyhow::{Context, Result, anyhow, bail, ensure};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    borrow::Cow,
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Side {
    program: PathBuf,
    model: PathBuf,
    binding: Binding,
    checker: Option<PathBuf>,
    layout: Option<PathBuf>,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Domain {
    max_packet_length: usize,
    #[serde(default)]
    min_packet_length: usize,
    #[serde(default)]
    fixed_bytes: BTreeMap<usize, u8>,
    map: Option<whole_model::MapContract>,
    #[serde(default)]
    parameters: BTreeMap<String, u32>,
    #[serde(default)]
    fixed_inputs: BTreeMap<String, u64>,
}

impl Domain {
    fn limits(&self, max_steps: Option<usize>, max_paths: Option<usize>) -> Limits {
        let defaults = Limits::default();
        Limits {
            packet_capacity: self.max_packet_length,
            map: self.map.clone(),
            parameters: self.parameters.clone(),
            max_steps: max_steps.unwrap_or(defaults.max_steps),
            max_paths: max_paths.unwrap_or(defaults.max_paths),
        }
    }
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Pair {
    left: Side,
    right: Side,
    contract: Domain,
    witness_inputs: Option<PathBuf>,
    max_steps: Option<usize>,
    max_paths: Option<usize>,
    jit_boundaries: Option<PathBuf>,
    loop_invariant: Option<whole_model::LoopInvariant>,
    ranked_certificate: Option<PathBuf>,
    observation: Option<ObservationMode>,
}

#[derive(Clone, Copy, Deserialize, Serialize)]
#[serde(rename_all = "snake_case")]
enum ObservationMode {
    OrderedTrace,
    PacketDelivery,
    InPlaceResponse,
}

impl ObservationMode {
    fn packet_delivery(self) -> bool {
        matches!(self, Self::PacketDelivery | Self::InPlaceResponse)
    }

    fn profile(self) -> ExecutionProfile {
        match self {
            Self::OrderedTrace => ExecutionProfile::Trace,
            Self::PacketDelivery | Self::InPlaceResponse => ExecutionProfile::PacketDelivery,
        }
    }

    /// Ordinary ordered comparison needs read occurrences from both executions.
    /// Only the typed eBPF path exports them from the native trace. Empty event
    /// slots in the other exporters cannot establish that no read occurred.
    fn missing_read_evidence(self, left: &Loaded<'_>, right: &Loaded<'_>) -> Option<String> {
        if self.packet_delivery() {
            return None;
        }
        let supported = |loaded: &Loaded<'_>| {
            matches!(loaded.side.binding.isa, whole_model::Isa::Ebpf)
                && loaded.model == super::ebpf::IR
        };
        let missing = match (supported(left), supported(right)) {
            (true, true) => return None,
            (false, true) => "the left side",
            (true, false) => "the right side",
            (false, false) => "both sides",
        };
        Some(format!(
            "ordered_trace lacks complete non-stack read evidence on {missing}"
        ))
    }

    fn project<'a>(
        self,
        capture: &'a CapturedExecution,
        offsets: Option<&std::collections::BTreeSet<usize>>,
    ) -> Cow<'a, Execution> {
        match self {
            Self::OrderedTrace => Cow::Borrowed(&capture.execution),
            Self::PacketDelivery | Self::InPlaceResponse => Cow::Owned(packet_delivery::project(
                capture,
                matches!(self, Self::InPlaceResponse),
                offsets,
            )),
        }
    }
}

struct Loaded<'a> {
    side: &'a Side,
    code: Vec<u8>,
    model: String,
    layout: Option<String>,
    checker: Option<String>,
}

impl<'a> Loaded<'a> {
    fn read(dir: &Path, side: &'a Side) -> Result<Self> {
        let code = dir.join(&side.program);
        let model = dir.join(&side.model);
        Ok(Self {
            checker: match &side.checker {
                Some(path) => Some(
                    fs::read_to_string(dir.join(path))
                        .with_context(|| path.display().to_string())?,
                ),
                None if matches!(side.binding.isa, whole_model::Isa::Ebpf)
                    && side.layout.is_none() =>
                {
                    Some(include_str!("../../model/checker.ir").to_owned())
                }
                None => None,
            },
            side,
            layout: side
                .layout
                .as_ref()
                .map(|p| fs::read_to_string(dir.join(p)).with_context(|| p.display().to_string()))
                .transpose()?,
            code: fs::read(&code).with_context(|| code.display().to_string())?,
            model: fs::read_to_string(&model).with_context(|| model.display().to_string())?,
        })
    }

    fn evidence(&self) -> Value {
        json!({
            "source": self.side,
            "checker_sha256": self.checker.as_deref().map(|v| format!("{:x}", Sha256::digest(v.as_bytes()))),
            "layout_sha256": self.layout.as_deref().map(|v| format!("{:x}", Sha256::digest(v.as_bytes()))),
            "program_sha256": format!("{:x}", Sha256::digest(&self.code)),
            "model_sha256": format!("{:x}", Sha256::digest(self.model.as_bytes()))
        })
    }

    fn step_inputs(&self) -> (&str, &[u8], &Binding, Option<&str>) {
        (
            &self.model,
            &self.code,
            &self.side.binding,
            self.layout.as_deref(),
        )
    }

    fn execute_for(
        &self,
        limits: &Limits,
        input: Option<&BTreeMap<String, u64>>,
        profile: ExecutionProfile,
    ) -> CapturedExecution {
        whole_model::execute_for(
            &self.model,
            &self.code,
            &self.side.binding,
            limits,
            input,
            self.layout.as_deref(),
            profile,
        )
        .unwrap_or_else(|detail| CapturedExecution {
            execution: Execution {
                obligations: vec![Obligation {
                    pc: None,
                    detail,
                    relation: None,
                }],
                ..Default::default()
            },
            completed: Vec::new(),
        })
    }
}

fn concrete(input: &BTreeMap<String, String>) -> Result<BTreeMap<String, u64>> {
    input
        .iter()
        .map(|(name, value)| {
            let bits = if let Some(hex) = value.strip_prefix("#x") {
                u64::from_str_radix(hex, 16)?
            } else if let Some(binary) = value.strip_prefix("#b") {
                u64::from_str_radix(binary, 2)?
            } else {
                bail!("invalid SMT bit-vector for {name}")
            };
            Ok((name.clone(), bits))
        })
        .collect()
}

fn helper_site_evidence(left: &Execution, right: &Execution) -> Option<Value> {
    let sites = |execution: &Execution| {
        execution
            .paths
            .iter()
            .filter(|path| !path.helper_calls.is_empty())
            .map(|path| json!({"relation": path.relation, "calls": path.helper_calls}))
            .collect::<Vec<_>>()
    };
    let left = sites(left);
    let right = sites(right);
    (!left.is_empty() || !right.is_empty()).then(|| json!({"left": left, "right": right}))
}

fn raw_witness(
    contract: &Contract,
    left: &Execution,
    right: &Execution,
    input: &BTreeMap<String, String>,
) -> Result<(Value, Vec<equivalence::Query>), String> {
    let (left, mut queries) = equivalence::raw_witness(contract, left, input)?;
    let (right, right_queries) = equivalence::raw_witness(contract, right, input)?;
    queries.extend(right_queries);
    Ok((json!({"left": left, "right": right}), queries))
}

fn contract(domain: &Domain, limits: &Limits) -> Result<Contract> {
    contract_with_offsets(domain, limits, [])
}

fn contract_with_offsets(
    domain: &Domain,
    limits: &Limits,
    additional_offsets: impl IntoIterator<Item = usize>,
) -> Result<Contract> {
    let inputs = if limits.packet_capacity > whole_model::MAX_PACKET_LENGTH {
        // Unconstrained byte variables can be omitted from a satisfiability
        // query. Execution reports the backing-object limit before allocating it.
        let pinned_offsets = domain
            .fixed_inputs
            .keys()
            .filter_map(|name| name.strip_prefix("packet_")?.parse::<usize>().ok());
        let offsets: std::collections::BTreeSet<_> = domain
            .fixed_bytes
            .keys()
            .copied()
            .chain(pinned_offsets)
            .chain(additional_offsets)
            .filter(|offset| *offset < limits.packet_capacity)
            .collect();
        whole_model::inputs_with_packet_offsets(limits, offsets)
    } else {
        whole_model::inputs(limits)
    };
    let mut predicates = vec![
        format!(
            "(bvule packet_length (_ bv{} 64))",
            domain.max_packet_length
        ),
        format!(
            "(bvuge packet_length (_ bv{} 64))",
            domain.min_packet_length
        ),
    ];
    add_fixed_inputs(&mut predicates, &inputs, &domain.fixed_inputs)?;
    if let Some(map) = &domain.map {
        predicates.push(map.predicate());
    }
    add_fixed_bytes(
        &mut predicates,
        domain.max_packet_length,
        &domain.fixed_bytes,
    );
    Ok(Contract {
        inputs,
        predicate: format!("(and {})", predicates.join(" ")),
    })
}

fn add_fixed_inputs(
    predicates: &mut Vec<String>,
    inputs: &[equivalence::Input],
    fixed_inputs: &BTreeMap<String, u64>,
) -> Result<()> {
    for (key, value) in fixed_inputs {
        let field = inputs
            .iter()
            .find(|f| &f.name == key)
            .with_context(|| format!("unknown logical input {key}"))?;
        ensure!(
            field.width > 0 && field.width <= 64,
            "invalid width for {key}"
        );
        if field.width < 64 && *value >= 1u64 << field.width {
            predicates.push("false".into());
        } else {
            predicates.push(format!("(= {key} (_ bv{value} {}))", field.width));
        }
    }
    Ok(())
}

fn add_fixed_bytes(
    predicates: &mut Vec<String>,
    capacity: usize,
    fixed_bytes: &BTreeMap<usize, u8>,
) {
    for (offset, byte) in fixed_bytes {
        if *offset >= capacity {
            predicates.push("false".into());
            break;
        }
        predicates.push(format!("(bvugt packet_length (_ bv{offset} 64))"));
        predicates.push(format!("(= packet_{offset} (_ bv{byte} 8))"));
    }
}

pub fn run(manifest: &Path, replay: Option<&Path>, check: bool) -> Result<()> {
    let pair: Pair = serde_json::from_slice(&fs::read(manifest)?)?;
    ensure!(
        pair.loop_invariant.is_none() || pair.ranked_certificate.is_none(),
        "choose one termination certificate"
    );
    let dir = manifest.parent().unwrap_or(Path::new("."));
    let left = Loaded::read(dir, &pair.left)?;
    let right = Loaded::read(dir, &pair.right)?;
    let domain = &pair.contract;
    let observation = pair.observation.unwrap_or(ObservationMode::OrderedTrace);
    let limits = domain.limits(pair.max_steps, pair.max_paths);
    let mut evidence =
        json!({"left":left.evidence(),"right":right.evidence(),"contract":domain,"limits":limits});
    if let Some(mode) = pair.observation {
        evidence["observation"] = json!(mode);
    }
    let mut equal_step = None;
    if matches!(
        (left.side.binding.isa, right.side.binding.isa),
        (whole_model::Isa::Ebpf, whole_model::Isa::Ebpf)
    ) {
        let check = whole_model::equal_ebpf_steps(left.step_inputs(), right.step_inputs(), &limits);
        evidence["equal_step"] = match check {
            Ok(proof) => {
                let evidence = json!({"established": proof});
                equal_step = Some(proof);
                evidence
            }
            Err(detail) => json!({"unavailable": detail}),
        };
    }
    let candidate: Option<BTreeMap<String, u64>> = pair
        .witness_inputs
        .as_ref()
        .map(|path| -> Result<_> { Ok(serde_json::from_slice(&fs::read(dir.join(path))?)?) })
        .transpose()?;
    if let Some(candidate) = &candidate {
        evidence["witness_inputs"] = json!(candidate);
    }
    let mut jit_validation = None;
    if let Some(path) = pair
        .jit_boundaries
        .as_ref()
        .filter(|_| replay.is_none() && !observation.packet_delivery())
    {
        let offsets: Vec<u64> = serde_json::from_slice(&fs::read(dir.join(path))?)
            .with_context(|| format!("invalid JIT boundary offsets in {}", path.display()))?;
        evidence["jit_steps"] = match whole_model::validate_jit_steps(
            left.step_inputs(),
            right.step_inputs(),
            &limits,
            &offsets,
        ) {
            Ok(validation) => {
                let evidence = json!({"validation": &validation});
                jit_validation = Some(validation);
                evidence
            }
            Err(detail) => json!({"unavailable": detail}),
        };
        if left.model != right.model {
            evidence["jit_xdp_access"] = match super::jit::check_upstream_xdp_access(
                left.step_inputs(),
                right.step_inputs(),
                &limits,
            ) {
                Ok(queries) => json!({"queries": queries}),
                Err(detail) => json!({"unavailable": detail}),
            };
        }
    }
    evidence["load_time"] = json!({
        "left": left.checker.as_deref().map(|ir| crate::checker::check(ir,&left.code,&left.side.binding,limits.max_paths)),
        "right": right.checker.as_deref().map(|ir| crate::checker::check(ir,&right.code,&right.side.binding,limits.max_paths))
    });
    let saved = replay
        .map(|path| -> Result<Value> {
            let report: Value = serde_json::from_slice(&fs::read(path)?)?;
            for field in [
                "left",
                "right",
                "contract",
                "limits",
                "witness_inputs",
                "observation",
            ] {
                ensure!(
                    report.get(field) == evidence.get(field),
                    "replay {field} differs from original comparison"
                );
            }
            ensure!(
                report["result"]["verdict"] == "different",
                "replay requires a difference report"
            );
            Ok(report)
        })
        .transpose()?;
    let contract = contract(domain, &limits)?;
    let replay_values = saved
        .as_ref()
        .map(|report| -> Result<_> {
            let input: BTreeMap<String, String> =
                serde_json::from_value(report["result"]["counterexample"]["input"].clone())?;
            let values = concrete(&input)?;
            ensure!(
                values.len() == contract.inputs.len(),
                "witness input has wrong size"
            );
            if let Some(candidate) = &candidate {
                ensure!(
                    candidate
                        .iter()
                        .all(|(name, value)| values.get(name) == Some(value)),
                    "replay input falls outside the recorded witness subdomain"
                );
            }
            Ok(values)
        })
        .transpose()?;
    let ranked_certificate: Option<whole_model::RankedCertificate> = pair
        .ranked_certificate
        .as_ref()
        .map(|path| -> Result<_> { Ok(serde_json::from_slice(&fs::read(dir.join(path))?)?) })
        .transpose()?;
    let certificate = pair
        .loop_invariant
        .as_ref()
        .map(Certificate::Loop)
        .or_else(|| ranked_certificate.as_ref().map(Certificate::Ranked));
    let witness_scope = replay_values.as_ref().or(candidate.as_ref());
    let mut initial = domain.fixed_inputs.clone();
    for (&offset, &byte) in &domain.fixed_bytes {
        initial
            .entry(format!("packet_{offset}"))
            .or_insert(u64::from(byte));
    }
    if domain.min_packet_length == domain.max_packet_length {
        initial
            .entry("packet_length".into())
            .or_insert(domain.max_packet_length as u64);
    }
    if let Some(pins) = witness_scope {
        initial.extend(pins.iter().map(|(key, &value)| (key.clone(), value)));
    }
    let exact_upstream_identity = equal_step.is_some()
        && matches!(certificate, Some(Certificate::Ranked(_)))
        && super::local::ranked::is_upstream_ebpf(&left.model);
    let report = if let Some(certificate) = certificate.filter(|_| {
        witness_scope.is_none()
            && !check
            && (!observation.packet_delivery() || exact_upstream_identity)
    }) {
        let mut report = equivalence::check_contract_only(&contract);
        if report.obligations.is_empty() {
            match prove_lockstep(
                (&left, &right),
                &limits,
                certificate,
                equal_step.as_ref(),
                jit_validation.as_ref(),
                observation.packet_delivery(),
                &mut evidence,
            ) {
                Ok(LockstepProof::IdenticalTerminatingSteps) => {
                    report.verdict = Verdict::Equivalent;
                    if observation.packet_delivery() {
                        evidence["observation_proof"] = json!("identical_terminating_steps");
                    }
                }
                Ok(LockstepProof::TerminatingRefinement) if !observation.packet_delivery() => {
                    report.verdict = Verdict::Equivalent;
                }
                Ok(LockstepProof::TerminatingRefinement) => report.obligations.push(Obligation {
                    pc: None,
                    detail: "packet delivery requires compatible upstream refinement".into(),
                    relation: None,
                }),
                Err(details) => {
                    report
                        .obligations
                        .extend(details.into_iter().map(|detail| Obligation {
                            pc: None,
                            detail,
                            relation: None,
                        }))
                }
            }
        }
        report
    } else if let Some(detail) = observation.missing_read_evidence(&left, &right) {
        // Lockstep above proves equality from the transitions themselves.
        // A saved difference, like a new path comparison, needs both traces.
        ensure!(saved.is_none() && !check, "undecided: {detail}");
        let mut report = equivalence::check_contract_only(&contract);
        if report.obligations.is_empty() {
            report.obligations.push(Obligation {
                pc: None,
                detail,
                relation: None,
            });
        }
        report
    } else {
        let a = left.execute_for(&limits, Some(&initial), observation.profile());
        let b = right.execute_for(&limits, Some(&initial), observation.profile());
        let offsets = (replay_values.is_none() && observation.packet_delivery())
            .then(|| packet_delivery::changed_offsets(&a, &b));
        let projected_a = observation.project(&a, offsets.as_ref());
        let projected_b = observation.project(&b, offsets.as_ref());
        if let Some(offsets) = &offsets {
            evidence["packet_projection"] = json!({"capacity":limits.packet_capacity,
                "compared_offsets":offsets, "remaining":"same_logical_input_byte"});
        }
        if check {
            let saved = saved.context("missing certificate")?;
            ensure!(
                saved.get("helper_call_sites")
                    == helper_site_evidence(&a.execution, &b.execution).as_ref(),
                "certificate helper call sites differ from fresh execution"
            );
            let claim: equivalence::Counterexample =
                serde_json::from_value(saved["result"]["counterexample"].clone())?;
            let mut queries =
                equivalence::check_certificate(&contract, &projected_a, &projected_b, &claim)
                    .map_err(anyhow::Error::msg)?;
            if observation.packet_delivery() {
                let (events, checks) =
                    raw_witness(&contract, &a.execution, &b.execution, &claim.input)
                        .map_err(anyhow::Error::msg)?;
                ensure!(
                    saved.get("raw_witness") == Some(&events),
                    "certificate raw events differ from fresh execution"
                );
                queries.extend(checks);
            }
            serde_json::to_writer_pretty(
                std::io::stdout().lock(),
                &json!({"checked": true, "queries": queries}),
            )?;
            println!();
            return Ok(());
        }
        evidence["composition"] =
            json!({"left": a.execution.composition, "right": b.execution.composition});
        let mut helper_call_sites = None;
        let mut raw_witness_evidence = None;
        let replay = |model: &BTreeMap<String, String>| {
            let input = concrete(model).map_err(|e| e.to_string())?;
            let (source, target) = if let Some(expected) = &replay_values {
                if &input != expected {
                    return Err("replay solver selected a different input".into());
                }
                // The standalone command already executed both models with
                // this exact input, independently of the archived report.
                (Cow::Borrowed(&a), Cow::Borrowed(&b))
            } else {
                (
                    Cow::Owned(left.execute_for(&limits, Some(&input), observation.profile())),
                    Cow::Owned(right.execute_for(&limits, Some(&input), observation.profile())),
                )
            };
            helper_call_sites = helper_site_evidence(&source.execution, &target.execution);
            if observation.packet_delivery() {
                raw_witness_evidence = Some(raw_witness(
                    &contract,
                    &source.execution,
                    &target.execution,
                    model,
                )?);
            }
            if let Some(offsets) = &offsets {
                let actual = packet_delivery::changed_offsets(&source, &target);
                if !actual.is_subset(offsets) {
                    return Err("concrete replay changed an omitted packet byte".into());
                }
            }
            Ok((
                observation.project(&source, offsets.as_ref()).into_owned(),
                observation.project(&target, offsets.as_ref()).into_owned(),
            ))
        };
        let mut report = match witness_scope {
            Some(pins) => equivalence::verify_witness_with_replay(
                &contract,
                &projected_a,
                &projected_b,
                pins,
                replay,
            ),
            None => equivalence::verify_with_replay(&contract, &projected_a, &projected_b, replay),
        };
        if offsets.is_some()
            && let Some(claim) = &mut report.counterexample
        {
            packet_delivery::restore_input_bytes(claim, limits.packet_capacity)?;
        }
        if matches!(report.verdict, Verdict::Different)
            && let Some((events, queries)) = raw_witness_evidence
        {
            evidence["raw_witness"] = events;
            report.queries.extend(queries);
        }
        if matches!(report.verdict, Verdict::Different)
            && let Some(sites) = helper_call_sites
        {
            evidence["helper_call_sites"] = sites;
        }
        report
    };
    evidence["solver"] = String::from_utf8(
        std::process::Command::new("z3")
            .arg("-version")
            .output()?
            .stdout,
    )?
    .trim()
    .into();
    evidence["result_basis"] = json!("isla_smt");
    evidence["result"] = serde_json::to_value(report)?;
    if let Some(old) = saved {
        ensure!(
            old.get("raw_witness") == evidence.get("raw_witness"),
            "replay raw events differ from fresh execution"
        );
        ensure!(
            old.get("helper_call_sites") == evidence.get("helper_call_sites"),
            "replay helper call sites differ from fresh execution"
        );
        ensure!(
            evidence["result"]["verdict"] == "different"
                && evidence["result"]["counterexample"].is_object()
                && old["result"]["counterexample"] == evidence["result"]["counterexample"],
            "replay did not reproduce the recorded observations and first difference"
        );
    }
    serde_json::to_writer_pretty(std::io::stdout().lock(), &evidence).map_err(|e| anyhow!(e))?;
    println!();
    Ok(())
}

#[derive(Clone, Copy)]
enum Certificate<'a> {
    Loop(&'a whole_model::LoopInvariant),
    Ranked(&'a whole_model::RankedCertificate),
}

/// The source traversal and the selected local rules are produced by the
/// same invocation over the loaded artifacts. Reports never enter this type.
#[derive(Serialize)]
#[serde(untagged)]
enum SourceProof {
    Loop(whole_model::Termination),
    Ranked(whole_model::RankedProof),
}

impl SourceProof {
    fn covers_packet_only(&self) -> bool {
        matches!(self, Self::Ranked(proof) if proof.observations.iter()
            .all(|kind| matches!(kind.as_str(), "packet_write" | "finish")))
    }
}

pub(super) struct JitSourceProof<'a>(&'a SourceProof);

impl JitSourceProof<'_> {
    pub(super) fn premises(
        &self,
    ) -> (
        &std::collections::BTreeSet<u64>,
        Option<&whole_model::JitMemory>,
    ) {
        match self.0 {
            SourceProof::Loop(proof) => (&proof.modeled_pcs, proof.jit_memory.as_ref()),
            SourceProof::Ranked(proof) => (&proof.modeled_pcs, proof.jit_memory.as_ref()),
        }
    }
}

impl Certificate<'_> {
    fn prove(
        self,
        side: &Loaded<'_>,
        limits: &Limits,
        jit: Option<&whole_model::JitValidation>,
    ) -> Result<SourceProof, String> {
        let (ir, bytes, binding, layout) = side.step_inputs();
        match self {
            Self::Loop(hint) => {
                let result = match jit {
                    Some(jit) => whole_model::prove_ebpf_termination_for_jit(
                        ir, bytes, binding, layout, limits, hint, jit,
                    ),
                    None => whole_model::prove_ebpf_termination(
                        ir, bytes, binding, layout, limits, hint,
                    ),
                };
                result.map(SourceProof::Loop)
            }
            Self::Ranked(certificate) => {
                let result = match jit {
                    Some(jit) => whole_model::prove_ranked_ebpf_for_jit(
                        ir,
                        bytes,
                        binding,
                        layout,
                        limits,
                        certificate,
                        jit,
                    ),
                    None => whole_model::prove_ranked_ebpf(
                        ir,
                        bytes,
                        binding,
                        layout,
                        limits,
                        certificate,
                    ),
                };
                result.map(SourceProof::Ranked)
            }
        }
    }
}

fn export_termination(proof: Result<SourceProof, String>) -> Value {
    match proof {
        Ok(proof) => json!({"established": proof}),
        Err(detail) => json!({"unavailable": detail}),
    }
}

/// This token can only be produced by the machine checks below. The contract
/// in `run` uses the same packet capacity, map and parameters as `limits`;
/// its additional length and byte constraints restrict the proved domain.
enum LockstepProof {
    IdenticalTerminatingSteps,
    TerminatingRefinement,
}

fn prove_lockstep(
    (left, right): (&Loaded<'_>, &Loaded<'_>),
    limits: &Limits,
    certificate: Certificate<'_>,
    identity: Option<&whole_model::EqualStep>,
    jit: Option<&whole_model::JitValidation>,
    packet_only: bool,
    evidence: &mut Value,
) -> Result<LockstepProof, Vec<String>> {
    let left_proof = certificate.prove(left, limits, jit);
    let mut result = Err(Vec::new());
    let right_report = if let (Ok(source), Some(jit)) = (&left_proof, jit) {
        let source_proof = JitSourceProof(source);
        let composition = jit.compose(&source_proof);
        evidence["jit_composition"] = json!(composition);
        if composition.established {
            let bound = match source {
                SourceProof::Loop(proof) => {
                    Some(json!(jit.native_step_bound(proof.max_machine_steps)))
                }
                SourceProof::Ranked(proof) => proof
                    .max_machine_steps
                    .parse()
                    .ok()
                    .and_then(|steps| jit.checked_native_step_bound(steps))
                    .map(|steps| json!(steps.to_string())),
            };
            match bound {
                Some(bound) => {
                    result = Ok(LockstepProof::TerminatingRefinement);
                    json!({"derived_from": "jit_composition", "max_machine_steps": bound})
                }
                None => {
                    result = Err(vec![
                        "JIT termination bound exceeds supported arithmetic".into(),
                    ]);
                    json!({"unavailable": "JIT termination bound exceeds supported arithmetic"})
                }
            }
        } else {
            result = Err(composition
                .remaining
                .iter()
                .map(|detail| detail.to_string())
                .collect());
            json!({"unavailable": "JIT composition obligations remain"})
        }
    } else {
        let right_proof = certificate.prove(right, limits, None);
        let matches_profile = !packet_only
            || [&left_proof, &right_proof]
                .into_iter()
                .all(|proof| proof.as_ref().is_ok_and(SourceProof::covers_packet_only));
        if left_proof.is_ok() && right_proof.is_ok() && identity.is_some() && matches_profile {
            result = Ok(LockstepProof::IdenticalTerminatingSteps);
        } else if let Err(details) = &mut result {
            if !matches_profile {
                details.push("packet-only operation coverage is unproved".into());
            }
            if left_proof.is_err() {
                details.push("left termination or operation coverage is unproved".into());
            }
            if right_proof.is_err() {
                details.push("right termination or operation coverage is unproved".into());
            }
            if identity.is_none() {
                let missing = match (left.side.binding.isa, right.side.binding.isa) {
                    (whole_model::Isa::Ebpf, whole_model::Isa::Ebpf) => {
                        "eBPF machine step identity is unproved"
                    }
                    _ => "cross-ISA translation refinement is unproved",
                };
                details.push(missing.into());
            }
        }
        export_termination(right_proof)
    };
    let mut report = json!({"left": export_termination(left_proof), "right": right_report});
    match certificate {
        Certificate::Loop(hint) => report["invariant"] = json!(hint),
        Certificate::Ranked(certificate) => report["ranked_certificate"] = json!(certificate),
    }
    evidence["termination"] = report;
    result
}
