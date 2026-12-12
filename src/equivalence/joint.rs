//! Inclusion of complete observable words, including nondeterministic results.
//! The contract and both path families come from the paired machine runner.
//! Only the logical inputs are shared. A match binds one witness for the
//! entire opposite path, inside the negation of the residual query.
use super::{
    BTreeMap, Contract, Counterexample, Execution, Observation, PreparedPath, Query, Report,
    Verdict, check_contract, check_obligations, concrete_trace, model_values, prepare,
    smt::{and, or},
};
use serde::Serialize;
mod formula;
use formula::{Closure, Formula};

#[derive(Debug, Serialize, PartialEq, Eq)]
pub enum Decision {
    Equivalent,
    Different,
    Unknown,
}

#[derive(Debug, Serialize)]
pub struct Comparison {
    pub verdict: Decision,
    pub obligations: Vec<super::Obligation>,
    pub queries: Vec<Query>,
    pub counterexample: Option<Counterexample>,
    /// The sampled word on this side has no match on the other side.
    pub unmatched: Option<&'static str>,
}

impl Comparison {
    pub(crate) fn unknown(detail: String) -> Self {
        Self {
            verdict: Decision::Unknown,
            obligations: vec![super::Obligation {
                pc: None,
                detail,
                relation: None,
            }],
            queries: vec![],
            counterexample: None,
            unmatched: None,
        }
    }
}

// Native request widths are concrete eight-bit values. Check this
// discriminant before emitting equalities for differently sorted payloads.
// Leave nonliteral terms to the solver.
fn byte_width(event: &Observation) -> Option<u8> {
    let term = event.fields.get("width")?;
    if let Some(hex) = term.strip_prefix("#x").filter(|digits| digits.len() == 2) {
        return u8::from_str_radix(hex, 16).ok();
    }
    let binary = term.strip_prefix("#b").filter(|digits| digits.len() == 8)?;
    u8::from_str_radix(binary, 2).ok()
}

// Event coordinates are retained for diagnosis. Equality uses logical
// fields in semantic order after ISA-specific projection.
fn word_eq(a: &[Observation], b: &[Observation]) -> String {
    if a.len() != b.len() {
        return "false".into();
    }
    let mut equal = Vec::new();
    for (x, y) in a.iter().zip(b) {
        if x.kind != y.kind || x.fields.keys().ne(y.fields.keys()) {
            return "false".into();
        }
        if let (Some(a), Some(b)) = (byte_width(x), byte_width(y))
            && a != b
        {
            return "false".into();
        }
        for (key, left) in &x.fields {
            let right = &y.fields[key];
            if left != right {
                equal.push(format!("(= {left} {right})"));
            }
        }
    }
    and(&equal)
}

type Inputs = BTreeMap<String, String>;

struct JointPath {
    raw: PreparedPath,
    formula: Formula,
}

struct Candidate<'a> {
    guard: &'a str,
    closure: &'a Closure,
    equal: String,
}

// For each input (and arbitrary source assignment), any target satisfying
// the pinned query is also an unrestricted match. Thus only UNSAT can
// discharge the gap. Keep both attempts in the report on fallback.
fn gap(
    report: &mut Report,
    purpose: &str,
    prefix: String,
    candidates: &[Candidate<'_>],
) -> Result<Option<String>, String> {
    let query = |restrict| {
        let mut script = prefix.clone();
        let mut cases = Vec::new();
        for c in candidates {
            if restrict {
                script.push_str(&c.closure.pins);
            }
            cases.push(c.closure.close(c.guard, &c.equal, restrict));
        }
        script.push_str(&format!("(assert (not {}))\n", or(&cases)));
        script
    };
    if candidates.iter().any(|c| !c.closure.pins.is_empty()) {
        let result = report.run(
            &format!("{purpose} (zero-array witnesses)"),
            query(true),
            &[],
        )?;
        match result.trim() {
            "unsat" => return Ok(None),
            "sat" | "unknown" => {}
            other => return Err(format!("{purpose}: {other}")),
        }
    }
    let full = query(false);
    Ok(report.query(purpose, full.clone())?.then_some(full))
}

fn checked_paths(
    report: &mut Report,
    base: &str,
    inputs: &Inputs,
    side: &str,
    execution: &Execution,
) -> Result<Vec<JointPath>, String> {
    check_obligations(base, execution, side, inputs, report);
    if !report.obligations.is_empty() {
        return Err(format!("{side} has unresolved execution prefixes"));
    }
    let paths = prepare(execution, &format!("__{side}"), inputs)?;
    let paths = paths
        .into_iter()
        .map(|raw| {
            Ok(JointPath {
                formula: Formula::new(&raw)?,
                raw,
            })
        })
        .collect::<Result<Vec<_>, String>>()?;
    let mut query = base.to_owned();
    let mut domains = Vec::new();
    for JointPath { raw: p, formula } in &paths {
        let Some((last, prefix)) = p.observations.split_last() else {
            return Err(format!("{side} completed path lacks a terminal event"));
        };
        let terminal = |event: &Observation| {
            matches!(
                event.kind.as_str(),
                "finish"
                    | "runtime_packet_bounds"
                    | "runtime_uninitialized_stack"
                    | "packet_delivery"
                    | "in_place_response"
                    | "packet_fault"
            )
        };
        if !terminal(last)
            || prefix.iter().any(terminal)
            || (matches!(
                last.kind.as_str(),
                "finish" | "packet_delivery" | "in_place_response"
            ) && !last.fields.contains_key("action"))
            || (matches!(
                last.kind.as_str(),
                "packet_delivery" | "in_place_response" | "packet_fault"
            ) && !last.fields.contains_key("packet_length"))
        {
            return Err(format!("{side} invalid or missing terminal event"));
        }
        query.push_str(&formula.commands);
        for term in p.observations.iter().flat_map(|o| o.fields.values()) {
            query.push_str(&format!("(assert (= {term} {term}))\n"));
        }
        domains.push(Candidate {
            guard: &p.relation.predicate,
            closure: &formula.guard,
            equal: "true".into(),
        });
    }
    if gap(
        report,
        &format!("{side} completed input coverage gap"),
        query,
        &domains,
    )?
    .is_some()
    {
        return Err(format!("{side} has uncovered legal inputs"));
    }
    Ok(paths)
}

struct Witness {
    input: Inputs,
    word: Vec<Observation>,
    pinned: String,
}

// Choose the source word and the input in ONE model. Re-solving only the
// path predicate at the same input could pick a different, matched word.
fn residual(
    report: &mut Report,
    base: &str,
    inputs: &Inputs,
    label: &str,
    source: &[JointPath],
    target: &[JointPath],
) -> Result<Option<Witness>, String> {
    for (index, JointPath { raw: s, formula }) in source.iter().enumerate() {
        let mut prefix = format!(
            "{base}{}(assert {})\n",
            formula.commands, s.relation.predicate
        );
        let mut matches = Vec::new();
        for JointPath { raw: t, formula } in target {
            let equal = word_eq(&s.observations, &t.observations);
            if equal != "false" {
                prefix.push_str(&formula.commands);
                matches.push(Candidate {
                    guard: &t.relation.predicate,
                    closure: &formula.word,
                    equal,
                });
            }
        }
        let purpose = format!("{label} residual for path {index}");
        let Some(query) = gap(report, &purpose, prefix, &matches)? else {
            continue;
        };
        let mut terms: Vec<_> = inputs.keys().cloned().collect();
        terms.extend(
            s.observations
                .iter()
                .flat_map(|o| o.fields.values().cloned()),
        );
        let mut values =
            model_values(report, &format!("{purpose} witness"), query, &terms)?.into_iter();
        let input: Inputs = inputs.keys().cloned().zip(values.by_ref()).collect();
        let mut word = s.observations.clone();
        for value in word.iter_mut().flat_map(|o| o.fields.values_mut()) {
            *value = values.next().ok_or("missing observable in witness")?;
        }
        let mut pinned = base.to_owned();
        for (name, value) in &input {
            pinned.push_str(&format!("(assert (= {name} {value}))\n"));
        }
        if !report.query("witness satisfies input contract", pinned.clone())? {
            return Err("invalid witness input".into());
        }
        return Ok(Some(Witness {
            input,
            word,
            pinned,
        }));
    }
    Ok(None)
}

fn contains(
    report: &mut Report,
    pinned: &str,
    paths: &[JointPath],
    word: &[Observation],
    purpose: &str,
    same_sites: bool,
) -> Result<bool, String> {
    let mut query = pinned.to_owned();
    let mut cases = Vec::new();
    for JointPath { raw: p, .. } in paths {
        if same_sites
            && p.observations
                .iter()
                .map(|o| o.pc)
                .ne(word.iter().map(|o| o.pc))
        {
            continue;
        }
        query.push_str(&p.relation.commands);
        cases.push(and(&[
            p.relation.predicate.clone(),
            word_eq(&p.observations, word),
        ]));
    }
    query.push_str(&format!("(assert {})\n", or(&cases)));
    report.query(purpose, query)
}

fn sample(
    report: &mut Report,
    pinned: &str,
    paths: &[JointPath],
) -> Result<Vec<Observation>, String> {
    for JointPath { raw: p, .. } in paths {
        let query = format!(
            "{pinned}{}(assert {})\n",
            p.relation.commands, p.relation.predicate
        );
        if report.query("opposite witness reachability", query)? {
            return concrete_trace(report, pinned, "opposite witness events", p);
        }
    }
    Err("no opposite behavior at witness".into())
}

fn check_pair(
    report: &mut Report,
    witness: &Witness,
    source: &[JointPath],
    target: &[JointPath],
    other: &[Observation],
    label: &str,
) -> Result<(), String> {
    let Witness { pinned, word, .. } = witness;
    if !contains(
        report,
        pinned,
        source,
        word,
        &format!("{label} source word"),
        true,
    )? || !contains(
        report,
        pinned,
        target,
        other,
        &format!("{label} opposite word"),
        true,
    )? || contains(
        report,
        pinned,
        target,
        word,
        &format!("{label} any matching opposite word"),
        false,
    )? {
        return Err(format!("{label} did not confirm the unmatched behavior"));
    }
    Ok(())
}

pub(crate) fn compare(
    contract: &Contract,
    left: &Execution,
    right: &Execution,
    mut replay: impl FnMut(&Inputs) -> Result<(Execution, Execution), String>,
) -> Comparison {
    let mut report = Report {
        verdict: Verdict::Undecided,
        obligations: vec![],
        queries: vec![],
        counterexample: None,
    };
    let mut unmatched = None;
    let result = (|| -> Result<Decision, String> {
        let (inputs, base) = check_contract(contract, &mut report)?;
        let l = checked_paths(&mut report, &base, &inputs, "left", left)?;
        let r = checked_paths(&mut report, &base, &inputs, "right", right)?;
        for (side, source, target) in [("left", &l, &r), ("right", &r, &l)] {
            let Some(w) = residual(&mut report, &base, &inputs, side, source, target)? else {
                continue;
            };
            let other = sample(&mut report, &w.pinned, target)?;
            check_pair(&mut report, &w, source, target, &other, "symbolic")?;
            let (a, b) = replay(&w.input)?;
            let (a, b) = if side == "left" { (a, b) } else { (b, a) };
            let fresh = checked_paths(&mut report, &w.pinned, &inputs, "replay_source", &a)?;
            let opposite = checked_paths(&mut report, &w.pinned, &inputs, "replay_target", &b)?;
            check_pair(
                &mut report,
                &w,
                &fresh,
                &opposite,
                &other,
                "fresh execution",
            )?;
            let (left, right) = if side == "left" {
                (w.word, other)
            } else {
                (other, w.word)
            };
            let first_difference = left
                .iter()
                .zip(&right)
                .position(|(a, b)| a.kind != b.kind || a.fields != b.fields)
                .unwrap_or(left.len().min(right.len()));
            if first_difference == left.len().max(right.len()) {
                return Err("replayed words have no divergence".into());
            }
            report.counterexample = Some(Counterexample {
                input: w.input,
                left,
                right,
                first_difference,
                fresh_model_execution: true,
            });
            unmatched = Some(side);
            return Ok(Decision::Different);
        }
        Ok(Decision::Equivalent)
    })();
    let verdict = result.unwrap_or_else(|detail| {
        report.pending(detail);
        Decision::Unknown
    });
    Comparison {
        verdict,
        obligations: report.obligations,
        queries: report.queries,
        counterexample: report.counterexample,
        unmatched,
    }
}

#[cfg(test)]
mod tests;
