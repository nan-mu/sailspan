//! Research only. Coverage of selected packet lengths for one fixed
//! inference. This module never certifies program equivalence.
//!
//! For every legal input and each of its terminal classes, ask whether
//! some nominated length realizes the same class while preserving the
//! non-packet inputs and every byte below the smaller length. Different
//! classes may use different representatives. Longer packets can use
//! arbitrary additional bytes subject to the original contract.
//!
//! The supplied inference must cover the *entire* stated length range at
//! one capacity. The caller chooses the classification, including which
//! native comparisons matter. A proof concerns that classification only.

//!
//! Let C(x,k) mean that legal input x enables local class k, and J(x,y)
//! preserve the non-packet fields and common bytes. For candidates D
//! the checked statement is
//!
//! ```text
//! forall x,k. C(x,k) => exists y. len(y) in D && J(x,y) && C(y,k)
//! ```
//!
//! Each witness function chooses one length and substitutes a finite
//! set of bytes. It is usable only outside the common prefix and with
//! the contract pins unchanged. Proving the disjunction of these
//! choices on each entire source guard is sufficient. On a residual
//! model, fix the source assignment and check *all* legal completions
//! at each candidate. Only their joint exclusion certifies a gap.
//! Otherwise learn a new substitution, recheck progress and continue.
//! A bounded search can return `Unknown` even when coverage holds.
//!
//! The input uses a padded buffer of one fixed capacity. To interpret
//! the result over variable-sized packets the producer and classifier
//! must be insensitive to padding. The marker callback must select
//! actual operands of that terminal history, at their original cuts.
//!
//! # Checking distinct terminal cases
//!
//! ```
//! use sailspan::whole_model::tree_verification::{
//!     InputContract, ObservationIndex, lengths::{cover, replay, Coverage},
//! };
//!
//! fn check(index: &impl ObservationIndex, contract: &InputContract) -> Result<(), String> {
//!     let candidates = [1, 2];
//!     let claim = cover(index, contract, &candidates, 8, |_, id| Ok((id, vec![])));
//!     match &claim {
//!         Coverage::Unknown(reason) => Err(reason.clone()),
//!         _ => replay(index, contract, &candidates, |_, id| Ok((id, vec![])), &claim),
//!     }
//! }
//! ```
//!
//! Successful replay validates the stated claim, including a negative
//! one. Separate coverage on two programs cannot lift agreement to
//! untested lengths. Two straight-line programs can return zero and
//! the length's low bit, respectively. The single even length 2 covers
//! both control classes and hides their disagreement at 1.

mod bounds;
mod classes;
pub use bounds::{Bound, Hull, lower_bound};

#[derive(Clone, Copy)]
pub(super) enum Target {
    Original,
    At(usize),
    Any,
}
use std::collections::{BTreeMap, BTreeSet};

use super::{
    InputContract, ObservationIndex,
    proof::ProofIndex,
    solver::{Engine, Scope, and, combine, eq, not, or},
};
use crate::whole_model::{Value, inference::Expression as E};
use classes::{Classes, Label, Rows};
use isla_lib::smt::{self, smtlib::bits64};

/// Classification operands borrowed from the producer. Supply each
/// value at its own native cut. The callback establishes provenance.
/// The verifier checks the guard implication and private independence.
pub type Markers<'a, S> = Vec<(&'a S, &'a Value)>;
/// A local class consists of the key and the ordered typed operands.
pub type Class<'a, S, K> = Result<(K, Markers<'a, S>), String>;

/// A total assignment and the missing local class. The reference
/// identifies the originating case in the same input forest.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Gap<R> {
    pub origin: R,
    pub source: BTreeMap<String, u64>,
    /// Bit width and unsigned value, in the supplied operand order.
    pub fields: Vec<(u32, u64)>,
}

/// One witness function. Keep all input bytes except this finite
/// substitution. Its domain excludes changes in the common prefix.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Extension {
    pub length: usize,
    pub fill: BTreeMap<usize, u8>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Coverage<R> {
    /// The checker also tries every length with the entire buffer retained.
    /// These are the additional witness functions needed by the proof.
    Covered(Vec<Extension>),
    Uncovered(Gap<R>),
    Unknown(String),
}

/// Check length coverage. The callback runs once per canonical finish
/// reference. Use the identity of that reference as the key to preserve
/// the individual terminal case. A coarser key explicitly admits other
/// cases. The budget counts extra witness functions, never executions.
pub fn cover<'a, I: ObservationIndex, K: Ord>(
    index: &'a I,
    contract: &InputContract,
    lengths: &[usize],
    refinements: usize,
    classify: impl Fn(&'a I, I::Ref) -> Class<'a, I::Scope, K>,
) -> Coverage<I::Ref> {
    decide(index, contract, lengths, refinements, classify, None).unwrap_or_else(Coverage::Unknown)
}

/// Recheck a positive certificate by universal queries or a negative
/// witness by input binding and existential exclusion at every length.
/// Uses a fresh solver and the original inference, without execution.
pub fn replay<'a, I: ObservationIndex, K: Ord>(
    index: &'a I,
    contract: &InputContract,
    lengths: &[usize],
    classify: impl Fn(&'a I, I::Ref) -> Class<'a, I::Scope, K>,
    result: &Coverage<I::Ref>,
) -> Result<(), String> {
    if matches!(result, Coverage::Unknown(_)) {
        return Err("no coverage evidence".into());
    }
    if &decide(index, contract, lengths, 0, classify, Some(result))? != result {
        return Err("coverage claim did not replay".into());
    }
    Ok(())
}

fn decide<'a, I: ObservationIndex, K: Ord>(
    index: &'a I,
    contract: &InputContract,
    lengths: &[usize],
    mut refinements: usize,
    classify: impl Fn(&'a I, I::Ref) -> Class<'a, I::Scope, K>,
    replay: Option<&Coverage<I::Ref>>,
) -> Result<Coverage<I::Ref>, String> {
    let lengths: BTreeSet<_> = lengths.iter().copied().collect();
    for &n in &lengths {
        if n < contract.min_packet_length
            || n > contract.packet_capacity
            || contract
                .fixed_inputs
                .get("packet_length")
                .is_some_and(|&m| m != n as u64)
        {
            return Err(format!("length {n} is outside the contract"));
        }
    }
    let context = context();
    let engine = &mut Engine::new(&context, contract)?;
    let (classes, original) = prepare(engine, index, classify)?;

    if let Some(Coverage::Uncovered(gap)) = replay {
        let group = classes
            .groups
            .iter()
            .find(|g| g.contains(&gap.origin))
            .ok_or("unknown coverage origin")?;
        if alternative(engine, gap, &lengths, group, &original)?.is_some() {
            return Err("a representative realizes this class".into());
        }
        return Ok(Coverage::Uncovered(gap.clone()));
    }
    let mut extra = match replay {
        Some(Coverage::Covered(xs)) => xs.clone(),
        _ => Vec::new(),
    };
    let mut targets = Vec::new();
    for length in &lengths {
        let unchanged = Extension {
            length: *length,
            fill: BTreeMap::new(),
        };
        targets.push(image(engine, &unchanged, &classes, index)?);
    }
    for plan in &extra {
        if !lengths.contains(&plan.length) {
            return Err("noncandidate extension".into());
        }
        targets.push(image(engine, plan, &classes, index)?);
    }

    for group in &classes.groups {
        for &r in group {
            let source = &original[&r];
            let matches = |target: &(E, Rows<I::Ref>)| {
                and(target.0.clone(), source.matching(group, &target.1))
            };
            let mut represented =
                engine.bind(combine(targets.iter().map(matches).collect(), false));
            loop {
                let missing = and(source.guard.clone(), not(represented.clone()));
                if !engine.residual(&missing)? {
                    break;
                }
                if replay.is_some() {
                    return Err("the witness functions leave a gap".into());
                }
                let gap = source.witness(engine, r)?;
                let Some(plan) = alternative(engine, &gap, &lengths, group, &original)? else {
                    return Ok(Coverage::Uncovered(gap));
                };
                if refinements == 0 {
                    return Err(format!("additional packet completions needed at {r:?}"));
                }
                refinements -= 1;
                let next = image(engine, &plan, &classes, index)?;
                let disjunct = engine.bind(matches(&next));
                let fixed = engine.compatible(&gap.source, Target::Original)?;
                engine.exclude(
                    and(fixed, not(disjunct.clone())),
                    "extension failed to cover its originating assignment",
                )?;
                represented = engine.bind(or(represented, disjunct));
                extra.push(plan);
                targets.push(next);
            }
        }
    }
    Ok(Coverage::Covered(extra))
}

/// Substitution is admissible exactly where each replaced index lies
/// outside the common prefix. A changed byte i below the target length
/// therefore requires the original length to be at most i.
fn image<I: ObservationIndex>(
    engine: &mut Engine<'_>,
    plan: &Extension,
    classes: &Classes<'_, I>,
    index: &I,
) -> Result<(E, Rows<I::Ref>), String> {
    let allowed = match plan.fill.first_key_value() {
        Some((&i, _)) if i < plan.length => {
            E::Bvule(engine.packet_length().into(), bits64(i as u64, 64).into())
        }
        _ => E::Bool(true),
    };
    let rows = engine.at_representative(plan, |e| classes.image(e, index))?;
    Ok((allowed, rows))
}

/// The same-length buffer witness is sufficient for a proof, but its
/// failure is insufficient for a counterexample. Quantify *all* allowed
/// completions in a fresh query per candidate using the original guards.
fn alternative<R: Ord>(
    engine: &mut Engine<'_>,
    gap: &Gap<R>,
    lengths: &BTreeSet<usize>,
    group: &[R],
    original: &Rows<R>,
) -> Result<Option<Extension>, String> {
    let target = matching(engine, gap, group, original)?;
    for &length in lengths {
        let legal = engine.compatible(&gap.source, Target::At(length))?;
        if engine.sat(&and(legal, target.clone()))? {
            let assignment = engine.assignment(engine.model().free_input()?)?;
            let mut fill = BTreeMap::new();
            for i in 0..engine.packet_capacity as usize {
                let name = format!("packet_{i}");
                if assignment[&name] != gap.source[&name] {
                    fill.insert(i, assignment[&name] as u8);
                }
            }
            return Ok(Some(Extension { length, fill }));
        }
    }
    Ok(None)
}

fn context() -> smt::Context {
    let mut config = smt::Config::new();
    config.set_param_value("timeout", "10000");
    config.set_param_value("model", "true");
    smt::Context::new(config)
}

fn prepare<'a, I: ObservationIndex, K: Ord>(
    engine: &mut Engine<'_>,
    index: &'a I,
    classify: impl Fn(&'a I, I::Ref) -> Class<'a, I::Scope, K>,
) -> Result<(Classes<'a, I>, Rows<I::Ref>), String> {
    let expected = ProofIndex::prove(engine, index)?
        .trees
        .into_iter()
        .filter(|t| t.site.kind == "finish")
        .flat_map(|t| t.word)
        .map(|row| row.len())
        .sum();
    let classes = Classes::new(index, expected, classify)?;
    let original = classes.original(engine, index)?;

    Ok((classes, original))
}

fn matching<R: Ord>(
    engine: &mut Engine<'_>,
    gap: &Gap<R>,
    group: &[R],
    original: &Rows<R>,
) -> Result<E, String> {
    let actual = &original[&gap.origin];
    let expected = Label::literals(&gap.fields)?;
    let fixed = engine.compatible(&gap.source, Target::Original)?;
    if !engine.sat(&and(
        fixed,
        and(actual.guard.clone(), actual.same(&expected)),
    ))? {
        return Err("inactive or incorrect source class".into());
    }
    Ok(engine.bind(expected.matching(group, original)))
}
