//! Compare ordered observations from two independently executed models.
pub(crate) mod coverage;
mod smt;

use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};

use crate::relation::Relation;
use smt::{BoundRelation, and, or};

#[derive(Debug, Clone, Deserialize, Serialize)]
pub struct Input {
    pub name: String,
    pub width: u32,
}

#[derive(Debug, Clone, Deserialize, Serialize)]
pub struct Contract {
    pub inputs: Vec<Input>,
    pub predicate: String,
}

#[derive(Debug, Clone, Default, Serialize)]
pub struct Execution {
    pub composition: Composition,
    pub paths: Vec<Path>,
    pub obligations: Vec<Obligation>,
}

#[derive(Debug, Clone, Default, Serialize)]
pub struct Composition {
    pub node_evaluations: usize,
    pub boundary_evaluations: usize,
    pub node_relations: usize,
    pub boundary_relations: usize,
    pub machine_steps: usize,
}

#[derive(Debug, Clone, Serialize)]
pub struct Path {
    pub relation: Relation,
    pub observations: Vec<Observation>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub helper_calls: Vec<HelperCallSite>,
}

/// Metadata produced alongside completed paths for the corresponding
/// file-oriented analysis. The library's raw execution API stays separate.
#[derive(Clone, Default)]
pub(crate) struct CapturedExecution {
    pub execution: Execution,
    pub completed: Vec<CompletedPath>,
}

#[derive(Clone, Default)]
pub(crate) struct CompletedPath {
    pub regions: Vec<u64>,
    pub packet_exit: Option<PacketExit>,
}

/// Values exported from the actual terminating Sail frame.
#[derive(Debug, Clone)]
pub(crate) struct PacketExit {
    pub length: String,
    pub capacity: usize,
    pub changed_bytes: BTreeMap<usize, String>,
    pub context: BTreeMap<usize, String>,
    pub map: BTreeMap<String, String>,
}

/// Diagnostic argument and stack values captured by Sail at a helper call.
/// Expressions use the enclosing path relation's symbol names.
#[derive(Debug, Clone, Serialize)]
pub struct HelperCallSite {
    pub pc: u64,
    pub id: u64,
    pub arg_width: u64,
    pub arguments: Vec<String>,
    pub frame_base: u64,
    pub frame_top: u64,
    pub frame_bytes: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Deserialize, Serialize)]
pub struct Observation {
    pub kind: String,
    pub pc: u64,
    pub fields: BTreeMap<String, String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct Obligation {
    pub pc: Option<u64>,
    pub detail: String,
    pub relation: Option<Relation>,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Verdict {
    Equivalent,
    Different,
    Undecided,
    InvalidContract,
}

#[derive(Debug, Serialize)]
pub struct Query {
    pub purpose: String,
    pub smtlib: String,
    pub result: String,
}

#[derive(Debug, Deserialize, Serialize)]
pub struct Counterexample {
    pub input: BTreeMap<String, String>,
    pub left: Vec<Observation>,
    pub right: Vec<Observation>,
    pub first_difference: usize,
    pub fresh_model_execution: bool,
}

#[derive(Debug, Serialize)]
pub struct Report {
    pub verdict: Verdict,
    pub obligations: Vec<Obligation>,
    pub queries: Vec<Query>,
    pub counterexample: Option<Counterexample>,
}

impl Report {
    fn pending(&mut self, detail: impl Into<String>) {
        self.obligations.push(Obligation {
            pc: None,
            detail: detail.into(),
            relation: None,
        });
    }

    fn query(&mut self, purpose: &str, script: String) -> Result<bool, String> {
        let result = self.run(purpose, script, &[])?;
        match result.trim() {
            "sat" => Ok(true),
            "unsat" => Ok(false),
            output => Err(format!("{purpose}: {output}")),
        }
    }

    fn run(&mut self, purpose: &str, script: String, terms: &[String]) -> Result<String, String> {
        let mut script = smt::slice(&script, terms)?;
        script.push_str("(check-sat)\n");
        if !terms.is_empty() {
            script.push_str(&format!("(get-value ({}))\n", terms.join(" ")));
        }
        let outcome = smt::solve(&script);
        self.queries.push(Query {
            purpose: purpose.into(),
            smtlib: script,
            result: match &outcome {
                Ok(value) | Err(value) => value.trim().into(),
            },
        });
        outcome.map_err(|e| format!("{purpose}: {e}"))
    }
}

struct PreparedPath {
    relation: BoundRelation,
    observations: Vec<Observation>,
}

fn prepare(
    execution: &Execution,
    side: &str,
    inputs: &BTreeMap<String, String>,
) -> Result<Vec<PreparedPath>, String> {
    execution
        .paths
        .iter()
        .enumerate()
        .map(|(i, path)| {
            let observed = path
                .observations
                .iter()
                .flat_map(|event| event.fields.values())
                .chain(
                    path.helper_calls
                        .iter()
                        .flat_map(|call| call.arguments.iter().chain(&call.frame_bytes)),
                )
                .map(String::as_str)
                .collect::<Vec<_>>();
            let relation =
                BoundRelation::new(&path.relation, &format!("{side}_{i}"), inputs, &observed)
                    .map_err(|e| format!("{side} path {i}: {e}"))?;
            let observations = path
                .observations
                .iter()
                .map(|obs| {
                    let fields = obs
                        .fields
                        .iter()
                        .map(|(key, value)| Ok((key.clone(), relation.resolve(value)?)))
                        .collect::<Result<_, String>>()?;
                    Ok(Observation {
                        kind: obs.kind.clone(),
                        pc: obs.pc,
                        fields,
                    })
                })
                .collect::<Result<_, String>>()?;
            Ok(PreparedPath {
                relation,
                observations,
            })
        })
        .collect()
}

fn differences(left: &[Observation], right: &[Observation]) -> String {
    if left.len() != right.len() {
        return "true".into();
    }
    let mut differences = Vec::new();
    for (left, right) in left.iter().zip(right) {
        if left.kind != right.kind {
            return "true".into();
        }
        // A runtime fault's observable identity is its type. The concrete trace
        // also preserves the attempted offset and width for source diagnosis.
        if left.kind == "runtime_packet_bounds" {
            continue;
        }
        if left.fields.keys().ne(right.fields.keys()) {
            return "true".into();
        }
        for (key, left) in &left.fields {
            let right = &right.fields[key];
            if left != right {
                differences.push(format!("(distinct {left} {right})"));
            }
        }
    }
    or(&differences)
}

fn opposite_first_difference(left: &[Observation], right: &[Observation], first: usize) -> String {
    let left_event = left.get(first..=first).unwrap_or_default();
    let right_event = right.get(first..=first).unwrap_or_default();
    or(&[
        differences(&left[..first], &right[..first]),
        format!("(not {})", differences(left_event, right_event)),
    ])
}

fn check_obligations(
    base: &str,
    execution: &Execution,
    side: &str,
    inputs: &BTreeMap<String, String>,
    report: &mut Report,
) {
    for (i, obligation) in execution.obligations.iter().enumerate() {
        let purpose = format!("{side} obligation {i} reachability");
        let reachable = obligation.relation.as_ref().map(|relation| {
            let relation =
                BoundRelation::new(relation, &format!("__{side}_obligation_{i}"), inputs, &[])?;
            report.query(
                &purpose,
                format!(
                    "{base}{}(assert {})\n",
                    relation.commands, relation.predicate
                ),
            )
        });
        if matches!(reachable, Some(Ok(false))) {
            continue;
        }
        let mut obligation = obligation.clone();
        obligation.detail = format!("{side}: {}", obligation.detail);
        if let Some(Err(error)) = reachable {
            obligation.detail.push_str(&format!(" ({error})"));
        }
        report.obligations.push(obligation);
    }
}

type Replay<'a> =
    dyn FnMut(&BTreeMap<String, String>) -> Result<(Execution, Execution), String> + 'a;

/// Compare the model relations, and replay a witness by pinning every input.
#[cfg(test)]
fn verify(contract: &Contract, left: &Execution, right: &Execution) -> Report {
    verify_inner(contract, left, right, None, None)
}

/// Repeat both model executions for a candidate witness, then verify that its
/// pinned traces reproduce the difference.
pub(crate) fn verify_with_replay(
    contract: &Contract,
    left: &Execution,
    right: &Execution,
    mut replay: impl FnMut(&BTreeMap<String, String>) -> Result<(Execution, Execution), String>,
) -> Report {
    verify_inner(contract, left, right, None, Some(&mut replay))
}

/// Search only the pinned subdomain for a counterexample to the original contract.
pub(crate) fn verify_witness_with_replay(
    contract: &Contract,
    left: &Execution,
    right: &Execution,
    pins: &BTreeMap<String, u64>,
    mut replay: impl FnMut(&BTreeMap<String, String>) -> Result<(Execution, Execution), String>,
) -> Report {
    verify_inner(contract, left, right, Some(pins), Some(&mut replay))
}

fn verify_inner(
    contract: &Contract,
    left: &Execution,
    right: &Execution,
    pins: Option<&BTreeMap<String, u64>>,
    replay: Option<&mut Replay<'_>>,
) -> Report {
    let mut report = Report {
        verdict: Verdict::Undecided,
        obligations: Vec::new(),
        queries: Vec::new(),
        counterexample: None,
    };
    if let Err(error) = evaluate(contract, left, right, pins, replay, &mut report) {
        report.pending(error);
    }
    report
}

fn declarations(contract: &Contract) -> Result<BTreeMap<String, String>, String> {
    let mut inputs = BTreeMap::new();
    for input in &contract.inputs {
        let name = &input.name;
        if !name.as_bytes().first().is_some_and(u8::is_ascii_alphabetic)
            || !name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
            || matches!(name.as_str(), "true" | "false")
            || input.width == 0
        {
            return Err(format!("invalid input declaration {name}"));
        }
        if inputs
            .insert(name.clone(), format!("(_ BitVec {})", input.width))
            .is_some()
        {
            return Err(format!("duplicate logical input {name}"));
        }
    }
    Ok(inputs)
}

/// Check the domain without drawing a conclusion about machine behavior.
///
/// The former contract-only API could return equivalence for a satisfiable
/// predicate without taking any machine inputs.
///
/// ```compile_fail
/// use sailspan::equivalence::{Contract, verify_lockstep_contract};
/// let contract = Contract { inputs: vec![], predicate: "true".into() };
/// verify_lockstep_contract(&contract, &[]);
/// ```
pub(crate) fn check_contract_only(contract: &Contract) -> Report {
    let mut report = Report {
        verdict: Verdict::Undecided,
        obligations: Vec::new(),
        queries: Vec::new(),
        counterexample: None,
    };
    if let Err(error) = check_contract(contract, &mut report) {
        report.pending(error);
    }
    report
}

fn check_contract(
    contract: &Contract,
    report: &mut Report,
) -> Result<(BTreeMap<String, String>, String), String> {
    let (inputs, predicate) = match declarations(contract)
        .and_then(|inputs| Ok((inputs, smt::term(&contract.predicate)?)))
    {
        Ok(value) => value,
        Err(error) => {
            report.verdict = Verdict::InvalidContract;
            return Err(error);
        }
    };
    let mut base = String::from("(set-option :timeout 10000)\n");
    for (name, sort) in &inputs {
        base.push_str(&format!("(declare-const {name} {sort})\n"));
    }
    base.push_str(&format!("(assert {predicate})\n"));
    match report.query("contract satisfiability", base.clone()) {
        Ok(true) => {}
        Ok(false) => {
            report.verdict = Verdict::InvalidContract;
            return Err("contract has no legal input".into());
        }
        Err(error) => {
            if error.contains("(error ") {
                report.verdict = Verdict::InvalidContract;
            }
            return Err(error);
        }
    }
    Ok((inputs, base))
}

fn evaluate(
    contract: &Contract,
    left: &Execution,
    right: &Execution,
    pins: Option<&BTreeMap<String, u64>>,
    mut replay: Option<&mut Replay<'_>>,
    report: &mut Report,
) -> Result<(), String> {
    let (inputs, mut base) = check_contract(contract, report)?;
    if let Some(pins) = pins {
        let widths = contract
            .inputs
            .iter()
            .map(|input| (&input.name, input.width))
            .collect::<BTreeMap<_, _>>();
        for (name, value) in pins {
            let &width = widths
                .get(name)
                .ok_or_else(|| format!("unknown witness input {name}"))?;
            if width < 64 && *value >= 1u64 << width {
                return Err(format!("witness input {name} exceeds its bit width"));
            }
            base.push_str(&format!("(assert (= {name} (_ bv{value} {width})))\n"));
        }
        if !report.query(
            "witness subdomain satisfiability under original contract",
            base.clone(),
        )? {
            return Err("witness subdomain has no input in the original contract".into());
        }
    }
    check_obligations(&base, left, "left", &inputs, report);
    check_obligations(&base, right, "right", &inputs, report);
    // A difference only needs a single fully resolved shared input. Exclude
    // the entire input projection of each reachable, unfinished model path.
    let mut witness_domain = base.clone();
    for (i, obligation) in report.obligations.iter().enumerate() {
        let Some(relation) = &obligation.relation else {
            return Ok(());
        };
        let path = BoundRelation::new(relation, &format!("__pending_{i}"), &inputs, &[])?;
        witness_domain.push_str(&path.commands);
        witness_domain.push_str(&format!("(assert (not {}))\n", path.coverage));
    }
    let left_fresh = prepare(left, "__left_fresh", &inputs)?;
    let right_fresh = prepare(right, "__right_fresh", &inputs)?;
    let left = prepare(left, "__left", &inputs)?;
    let right = prepare(right, "__right", &inputs)?;

    for (side, paths, fresh) in [
        ("left", &left, &left_fresh),
        ("right", &right, &right_fresh),
    ] {
        // A second copy also checks nondeterminism within a single path.
        let mut determinism = PairQuery::new(&base, paths, fresh);
        for (i, first) in paths.iter().enumerate() {
            for (j, second) in fresh.iter().enumerate().skip(i) {
                determinism.add(i, j, first, second);
            }
        }
        if report.query(
            &format!("{side} observation determinism"),
            determinism.finish(),
        )? {
            return Err(format!(
                "{side} model permits distinct observations for one input; missing coupling or observable result-set proof"
            ));
        }
        let mut coverage = base.clone();
        let mut fields = BTreeSet::new();
        for path in paths {
            coverage.push_str(&path.relation.commands);
            fields.extend(path.observations.iter().flat_map(|obs| obs.fields.values()));
        }
        for value in fields {
            // Validate even identical terms, which need no difference query.
            coverage.push_str(&format!("(assert (= {value} {value}))\n"));
        }
        let domains = paths
            .iter()
            .map(|p| p.relation.coverage.clone())
            .collect::<Vec<_>>();
        coverage.push_str(&format!("(assert (not {}))\n", or(&domains)));
        if report.query(&format!("{side} path coverage gap"), coverage)? {
            let scope = if pins.is_some() {
                "witness subdomain"
            } else {
                "contract"
            };
            report.pending(format!("{side} completed paths do not cover the {scope}"));
        }
    }

    let mut cross = PairQuery::new(&witness_domain, &left, &right);
    for (i, left) in left.iter().enumerate() {
        for (j, right) in right.iter().enumerate() {
            cross.add(i, j, left, right);
        }
    }
    let keys = inputs.keys().cloned().collect::<Vec<_>>();
    let mut terms = keys.clone();
    terms.extend(cross.names.iter().cloned());
    let indices = std::mem::take(&mut cross.indices);
    let query = cross.finish();
    if !report.query("cross-program difference", query.clone())? {
        if pins.is_some() {
            report.pending("witness subdomain established no difference in the original contract");
        } else if report.obligations.is_empty() {
            report.verdict = Verdict::Equivalent;
        }
        return Ok(());
    }
    let mut values = model_values(report, "shared counterexample input", query, &terms)?;
    let chosen = values
        .split_off(keys.len())
        .iter()
        .position(|value| value == "true")
        .ok_or("solver did not identify a differing pair of paths")?;
    let (i, j) = indices[chosen];
    let input = keys.into_iter().zip(values).collect::<BTreeMap<_, _>>();
    let mut pinned = base;
    for (name, value) in &input {
        pinned.push_str(&format!("(assert (= {name} {value}))\n"));
    }
    if !report.query("fixed input satisfies contract", pinned.clone())? {
        return Err("witness input violates the contract".into());
    }
    let left_trace = concrete_trace(report, &pinned, "left witness", &left[i])?;
    let right_trace = concrete_trace(report, &pinned, "right witness", &right[j])?;
    let fresh_model_execution = replay.is_some();
    if let Some(run) = replay.as_mut() {
        let (new_left, new_right) = run(&input)?;
        confirm_replay(report, &pinned, &inputs, &new_left, &left_trace, "left")?;
        confirm_replay(report, &pinned, &inputs, &new_right, &right_trace, "right")?;
    }
    let first_difference = left_trace
        .iter()
        .zip(&right_trace)
        .position(|(l, r)| differences(std::slice::from_ref(l), std::slice::from_ref(r)) != "false")
        .unwrap_or(left_trace.len().min(right_trace.len()));
    if first_difference == left_trace.len() && first_difference == right_trace.len() {
        return Err("pinned witness did not reproduce the observation difference".into());
    }
    let l = &left[i];
    let r = &right[j];
    let pair = format!(
        "{pinned}{}{}(assert {})\n(assert {})\n",
        l.relation.commands, r.relation.commands, l.relation.predicate, r.relation.predicate,
    );
    if !report.query("fixed input dual reachability", pair.clone())? {
        return Err("witness paths are not jointly reachable".into());
    }
    let opposing = opposite_first_difference(&l.observations, &r.observations, first_difference);
    if report.query(
        "fixed input opposite first difference",
        format!("{pair}(assert {opposing})\n"),
    )? {
        return Err("witness paths permit an opposing first difference".into());
    }
    report.counterexample = Some(Counterexample {
        input,
        left: left_trace,
        right: right_trace,
        first_difference,
        fresh_model_execution,
    });
    report.verdict = Verdict::Different;
    Ok(())
}

struct PairQuery {
    script: String,
    names: Vec<String>,
    indices: Vec<(usize, usize)>,
}

impl PairQuery {
    fn new(base: &str, left: &[PreparedPath], right: &[PreparedPath]) -> Self {
        let mut script = base.to_string();
        for (side, paths) in [("first", left), ("second", right)] {
            for (i, path) in paths.iter().enumerate() {
                script.push_str(&path.relation.commands);
                script.push_str(&format!(
                    "(define-fun __{side}_predicate_{i} () Bool {})\n",
                    path.relation.predicate,
                ));
            }
        }
        Self {
            script,
            names: Vec::new(),
            indices: Vec::new(),
        }
    }

    fn add(&mut self, i: usize, j: usize, left: &PreparedPath, right: &PreparedPath) {
        let difference = differences(&left.observations, &right.observations);
        if difference == "false" {
            return;
        }
        let name = format!("__candidate_{}", self.names.len());
        let condition = and(&[
            format!("__first_predicate_{i}"),
            format!("__second_predicate_{j}"),
            difference,
        ]);
        self.script
            .push_str(&format!("(define-fun {name} () Bool {condition})\n"));
        self.names.push(name);
        self.indices.push((i, j));
    }

    fn finish(mut self) -> String {
        self.script
            .push_str(&format!("(assert {})\n", or(&self.names)));
        self.script
    }
}

fn model_values(
    report: &mut Report,
    purpose: &str,
    query: String,
    terms: &[String],
) -> Result<Vec<String>, String> {
    let result = report.run(purpose, query, terms)?;
    if terms.is_empty() && result.trim() == "sat" {
        return Ok(Vec::new());
    }
    smt::values(&result, terms.len()).map_err(|e| format!("{purpose}: {e}"))
}

fn concrete_trace(
    report: &mut Report,
    base: &str,
    purpose: &str,
    path: &PreparedPath,
) -> Result<Vec<Observation>, String> {
    let query = format!(
        "{base}{}(assert {})\n",
        path.relation.commands, path.relation.predicate
    );
    let terms = path
        .observations
        .iter()
        .flat_map(|obs| obs.fields.values().cloned())
        .collect::<Vec<_>>();
    let values = model_values(report, purpose, query, &terms)?;
    let mut trace = path.observations.clone();
    for (slot, value) in trace
        .iter_mut()
        .flat_map(|obs| obs.fields.values_mut())
        .zip(values)
    {
        *slot = value;
    }
    Ok(trace)
}

/// Extract and independently validate the raw machine events on a known
/// witness input. The caller has already authenticated the input bit-vectors.
pub(crate) fn raw_witness(
    contract: &Contract,
    execution: &Execution,
    concrete: &BTreeMap<String, String>,
) -> Result<(Vec<Observation>, Vec<Query>), String> {
    let mut report = Report {
        verdict: Verdict::Undecided,
        obligations: Vec::new(),
        queries: Vec::new(),
        counterexample: None,
    };
    let (inputs, mut base) = check_contract(contract, &mut report)?;
    for (name, value) in concrete {
        base.push_str(&format!("(assert (= {name} {value}))\n"));
    }
    for path in prepare(execution, "__raw", &inputs)? {
        let query = format!(
            "{base}{}(assert {})\n",
            path.relation.commands, path.relation.predicate,
        );
        if report.query("raw witness reachability", query)? {
            let trace = concrete_trace(&mut report, &base, "raw witness events", &path)?;
            confirm_trace(&mut report, &base, &inputs, execution, &trace, "raw", true)?;
            return Ok((trace, report.queries));
        }
    }
    Err("raw witness has no reachable complete trace".into())
}

/// Check a fixed claim against regenerated symbolic paths. Archived SMT scripts
/// and solver results are never used as inputs.
pub(crate) fn check_certificate(
    contract: &Contract,
    left: &Execution,
    right: &Execution,
    claim: &Counterexample,
) -> Result<Vec<Query>, String> {
    let inputs = declarations(contract)?;
    let predicate = smt::term(&contract.predicate)?;
    let mut pinned = String::from("(set-option :timeout 10000)\n");
    for (name, sort) in &inputs {
        pinned.push_str(&format!("(declare-const {name} {sort})\n"));
    }
    pinned.push_str(&format!("(assert {predicate})\n"));
    if claim.input.len() != contract.inputs.len() {
        return Err("certificate input has wrong size".into());
    }
    for field in &contract.inputs {
        let value = claim
            .input
            .get(&field.name)
            .ok_or_else(|| format!("missing certificate input {}", field.name))?;
        let width = value
            .strip_prefix("#x")
            .filter(|digits| digits.bytes().all(|digit| digit.is_ascii_hexdigit()))
            .map(|digits| digits.len().saturating_mul(4))
            .or_else(|| {
                value
                    .strip_prefix("#b")
                    .filter(|digits| digits.bytes().all(|digit| matches!(digit, b'0' | b'1')))
                    .map(str::len)
            });
        if width != Some(field.width as usize) {
            return Err(format!("invalid certificate input {}", field.name));
        }
        pinned.push_str(&format!("(assert (= {} {value}))\n", field.name));
    }
    if !claim
        .left
        .iter()
        .chain(&claim.right)
        .flat_map(|event| event.fields.values())
        .all(|value| {
            let valid = |digits: &str, radix: u32| {
                !digits.is_empty() && digits.chars().all(|digit| digit.is_digit(radix))
            };
            value
                .strip_prefix("#x")
                .is_some_and(|digits| valid(digits, 16))
                || value
                    .strip_prefix("#b")
                    .is_some_and(|digits| valid(digits, 2))
        })
    {
        return Err("certificate observation fields must be bit-vector literals".into());
    }
    let first = claim.first_difference;
    if first > claim.left.len().min(claim.right.len())
        || first == claim.left.len().max(claim.right.len())
    {
        return Err("certificate has an invalid first difference".into());
    }
    let mut report = Report {
        verdict: Verdict::Undecided,
        obligations: Vec::new(),
        queries: Vec::new(),
        counterexample: None,
    };
    if !report.query("fixed input satisfies contract", pinned.clone())? {
        return Err("certificate input violates the contract".into());
    }
    for (side, execution, expected) in [("left", left, &claim.left), ("right", right, &claim.right)]
    {
        confirm_trace(
            &mut report,
            &pinned,
            &inputs,
            execution,
            expected,
            side,
            true,
        )?;
    }
    let opposing = opposite_first_difference(&claim.left, &claim.right, first);
    if report.query(
        "opposite of certified first difference",
        format!("{pinned}(assert {opposing})\n"),
    )? {
        return Err("certificate has an invalid first difference".into());
    }
    Ok(report.queries)
}

fn confirm_replay(
    report: &mut Report,
    pinned: &str,
    inputs: &BTreeMap<String, String>,
    replay: &Execution,
    expected: &[Observation],
    side: &str,
) -> Result<(), String> {
    confirm_trace(report, pinned, inputs, replay, expected, side, false)
}

fn confirm_trace(
    report: &mut Report,
    pinned: &str,
    inputs: &BTreeMap<String, String>,
    replay: &Execution,
    expected: &[Observation],
    side: &str,
    exact: bool,
) -> Result<(), String> {
    let pending = report.obligations.len();
    check_obligations(pinned, replay, side, inputs, report);
    if pending != report.obligations.len() {
        return Err(format!("{side} replay has unresolved obligations"));
    }
    let mut feasible = false;
    for (i, path) in prepare(replay, &format!("__{side}_replay"), inputs)?
        .iter()
        .enumerate()
    {
        let query = format!(
            "{pinned}{}(assert {})\n",
            path.relation.commands, path.relation.predicate
        );
        if report.query(
            &format!("{side} replay path {i} reachability"),
            query.clone(),
        )? {
            feasible = true;
            let difference = if exact {
                if path.observations.len() != expected.len() {
                    "true".into()
                } else {
                    let mut terms = Vec::new();
                    for (actual, claimed) in path.observations.iter().zip(expected) {
                        if actual.pc != claimed.pc
                            || actual.kind != claimed.kind
                            || actual.fields.keys().ne(claimed.fields.keys())
                        {
                            terms.push("true".into());
                            break;
                        }
                        terms.extend(actual.fields.iter().map(|(key, value)| {
                            format!("(distinct {value} {})", claimed.fields[key])
                        }));
                    }
                    or(&terms)
                }
            } else {
                differences(&path.observations, expected)
            };
            if report.query(
                &format!("{side} replay path {i} divergence"),
                format!("{query}(assert {difference})\n"),
            )? {
                return Err(format!(
                    "{side} replay observations differ from the witness"
                ));
            }
        }
    }
    if feasible {
        Ok(())
    } else {
        Err(format!("{side} replay found no feasible completed path"))
    }
}

#[cfg(test)]
mod tests;
