use super::*;
use crate::equivalence::{Input, Obligation, Path};
use crate::relation::Relation;

fn path(guard: &str, values: &[&str]) -> Path {
    Path {
        relation: Relation {
            smtlib: "(declare-const i (_ BitVec 1))
                      (declare-const k (_ BitVec 1))
                      (define-fun u () (_ BitVec 1) (bvnot k))"
                .into(),
            predicate: guard.into(),
            inputs: BTreeMap::from([("x".into(), "i".into())]),
            registers: BTreeMap::new(),
            memory: None,
            accesses: vec![],
        },
        observations: values
            .iter()
            .enumerate()
            .map(|(i, value)| {
                let (kind, field) = if i + 1 == values.len() {
                    ("finish", "action")
                } else {
                    ("packet_write", "value")
                };
                Observation {
                    kind: kind.into(),
                    pc: i as u64,
                    fields: BTreeMap::from([(field.into(), value.to_string())]),
                }
            })
            .collect(),
        helper_calls: vec![],
    }
}

fn family(paths: Vec<Path>) -> Execution {
    Execution {
        paths,
        ..Execution::default()
    }
}

fn contract() -> Contract {
    Contract {
        inputs: vec![Input {
            name: "x".into(),
            width: 1,
        }],
        predicate: "true".into(),
    }
}

#[test]
fn joint_inclusion() {
    let contract = contract();
    // Every private assignment denotes a whole word. The split family
    // enumerates the same set under a different partition of the input.
    let correlated = family(vec![path("true", &["k", "k"])]);
    let mut split = family(vec![
        path("(= i #b0)", &["#b1", "#b1"]),
        path("(= i #b1)", &["#b1", "#b1"]),
        path("true", &["#b0", "#b0"]),
    ]);
    for p in &mut split.paths {
        for event in &mut p.observations {
            event.pc += 100;
        }
    }
    let opposite = family(vec![path("true", &["k", "u"])]);
    let zero = family(vec![path("true", &["#b0", "#b0"])]);
    let copy = family(vec![path("true", &["i", "i"])]);
    let pinned = family(vec![path("(= k i)", &["k", "k"])]);
    let gap = family(vec![path("(= i #b0)", &["i", "i"])]);
    let mut open = correlated.clone();
    open.obligations.push(Obligation {
        pc: Some(9),
        detail: "unfinished branch".into(),
        relation: Some(path("true", &[]).relation),
    });
    let mut closed = open.clone();
    closed.obligations[0].relation.as_mut().unwrap().predicate = "false".into();
    let mut external = open.clone();
    external.obligations[0].relation = None;
    let missing = family(vec![path("true", &[])]);
    use Decision::*;
    for (label, a, b, decision, side) in [
        ("many to many", &correlated, &split, Equivalent, None),
        (
            "opposite marginals",
            &correlated,
            &opposite,
            Different,
            Some("left"),
        ),
        (
            "strict inclusion",
            &zero,
            &correlated,
            Different,
            Some("right"),
        ),
        ("original input", &copy, &zero, Different, Some("left")),
        ("guard and witness", &pinned, &copy, Equivalent, None),
        ("uncovered", &gap, &copy, Unknown, None),
        (
            "pending despite coverage",
            &correlated,
            &open,
            Unknown,
            None,
        ),
        (
            "unreachable pending",
            &closed,
            &correlated,
            Equivalent,
            None,
        ),
        (
            "unsupported execution",
            &external,
            &correlated,
            Unknown,
            None,
        ),
        ("terminal", &missing, &missing, Unknown, None),
    ] {
        let result = compare(&contract, a, b, |_| Ok((a.clone(), b.clone())));
        assert_eq!(
            result.verdict, decision,
            "{label}: {:?}",
            result.obligations
        );
        assert_eq!(result.unmatched, side, "{label}");
        if let Some(w) = result.counterexample {
            assert!(w.fresh_model_execution);
            assert_eq!(w.input.len(), 1);
            if label == "strict inclusion" {
                assert_eq!(w.right[0].fields["value"], "#b1");
                assert_eq!(w.first_difference, 0);
            }
        }
    }
    // A fresh opposite execution growing a matching case invalidates
    // the original residual, even when the sampled difference persists.
    let changed = compare(&contract, &correlated, &zero, |_| {
        Ok((correlated.clone(), correlated.clone()))
    });
    assert_eq!(changed.verdict, Unknown);
    assert!(changed.counterexample.is_none());
}

fn array_path(guard: &str, values: &[&str]) -> Path {
    let mut p = path(guard, values);
    p.relation.smtlib.push_str(
        "
        (declare-const a (Array (_ BitVec 1) (_ BitVec 1)))
        (define-fun r () (_ BitVec 1) (select a i))",
    );
    p
}

#[test]
fn only_unsat_can_discharge_a_restricted_gap() {
    for bit in ["#b0", "#b1"] {
        let a = family(vec![path("true", &[bit])]);
        let b = family(vec![array_path(&format!("(= r {bit})"), &["r"])]);
        let result = compare(&contract(), &a, &b, |_| panic!("no difference"));
        assert_eq!(
            result.verdict,
            Decision::Equivalent,
            "{:?}",
            result.obligations
        );
        for purpose in [
            "right completed input coverage gap",
            "left residual for path 0",
        ] {
            let queries = result
                .queries
                .iter()
                .filter(|q| q.purpose.starts_with(purpose))
                .collect::<Vec<_>>();
            assert!(queries[0].smtlib.contains("(as const (Array"));
            assert!(!queries[0].smtlib.contains("(exists"));
            if bit == "#b0" {
                assert_eq!(queries.len(), 1);
                assert_eq!(queries[0].result, "unsat");
            } else {
                assert_eq!(queries.len(), 2);
                assert_eq!(queries[0].result, "sat");
                assert_eq!(queries[1].result, "unsat");
                assert!(!queries[1].smtlib.contains("(as const (Array"));
                assert!(queries[1].smtlib.contains("(exists"));
            }
        }
    }
}

#[test]
fn source_array_is_arbitrary_and_replay_can_refute_a_difference() {
    let a = family(vec![array_path("true", &["r", "r"])]);
    let b = family(vec![array_path("(= r #b0)", &["r", "r"])]);
    let result = compare(&contract(), &a, &b, |_| Ok((a.clone(), b.clone())));
    assert_eq!(
        result.verdict,
        Decision::Different,
        "{:?}",
        result.obligations
    );
    assert_eq!(result.unmatched, Some("left"));
    let witness = result.counterexample.unwrap();
    assert!(witness.fresh_model_execution);
    assert_eq!(witness.left[0].fields["value"], "#b1");
    let residuals = result
        .queries
        .iter()
        .filter(|q| q.purpose.contains("residual"))
        .collect::<Vec<_>>();
    assert_eq!(residuals[0].result, "sat");
    assert!(residuals[0].smtlib.contains("(assert (= __right_"));
    assert!(!residuals[0].smtlib.contains("(assert (= __left_"));
    assert_eq!(residuals[1].result, "sat");
    assert!(residuals[2].smtlib.contains("(get-value"));
    assert!(!residuals[2].smtlib.contains("(as const (Array"));
    let changed = compare(&contract(), &a, &b, |_| Ok((a.clone(), a.clone())));
    assert_eq!(changed.verdict, Decision::Unknown);
    assert!(changed.counterexample.is_none());
}

#[test]
fn unknown_probe_retries_and_preserves_inconclusive_evidence() {
    let mut report = Report {
        verdict: Verdict::Undecided,
        obligations: vec![],
        queries: vec![],
        counterexample: None,
    };
    let (inputs, base) = check_contract(&contract(), &mut report).unwrap();
    let a = family(vec![array_path("(= r #b1)", &["r"])]);
    let outcome = checked_paths(
        &mut report,
        &format!("{base}(set-option :rlimit 1)\n"),
        &inputs,
        "left",
        &a,
    );
    assert!(matches!(outcome, Err(ref msg) if msg.contains("unknown")));
    assert_eq!(report.queries.len(), 3);
    assert_eq!(report.queries[1].result, "unknown");
    assert_eq!(report.queries[2].result, "unknown");
    assert!(report.queries[1].smtlib.contains("(as const (Array"));
    assert!(report.queries[2].smtlib.contains("(exists"));
}

#[test]
fn masked_reads_match_the_original_even_when_stores_alias() {
    let mut p = path("true", &["out"]);
    p.relation.smtlib.push_str(
        "
        (declare-const q (_ BitVec 1))
        (declare-const a (Array (_ BitVec 1) (_ BitVec 1)))
        (declare-const b (Array (_ BitVec 1) (_ BitVec 1)))
        (define-fun f () (Array (_ BitVec 1) (_ BitVec 1))
            (store a i (bvxor (select a i) #b1)))
        (define-fun g () (Array (_ BitVec 1) (_ BitVec 1))
            (store f k (bvxor (select a k) #b0)))
        (define-fun out () (_ BitVec 1) (bvxor (select g q) (select a q)))",
    );
    let other = family(vec![
        path("true", &["#b0"]),
        path("(distinct i k)", &["#b1"]),
    ]);
    let raw = family(vec![p.clone()]);
    let result = compare(&contract(), &raw, &other, |_| panic!("no difference"));
    assert_eq!(
        result.verdict,
        Decision::Equivalent,
        "{:?}",
        result.obligations
    );
    assert!(result.queries.iter().all(|q| !q.smtlib.contains("Array")));
    // Independently compare the rewritten expression to the original array
    // for arbitrary private keys, including i=k and misses.
    let inputs = BTreeMap::from([("x".into(), "(_ BitVec 1)".into())]);
    let path = prepare(&raw, "__test", &inputs).unwrap().pop().unwrap();
    let formula = Formula::new(&path).unwrap();
    let out = &path.observations[0].fields["action"];
    let script = format!(
        "(declare-const x (_ BitVec 1))\n{}{}(assert (distinct {out} optimized))\n(check-sat)\n",
        path.relation.commands,
        formula
            .commands
            .lines()
            .find(|line| line.starts_with(&format!("(define-fun {out} ")))
            .unwrap()
            .replace(out, "optimized")
    );
    assert_eq!(super::super::smt::solve(&script).unwrap().trim(), "unsat");
    for (original, changed) in [
        ("(select a k)", "(select a i)"),
        ("(select a k)", "(select b k)"),
        ("(select a q)", "(select a i)"),
        ("(store a i", "(store b i"),
        ("(bvxor (select a k)", "(bvadd (select a k)"),
    ] {
        let mut near = p.clone();
        near.relation.smtlib = near.relation.smtlib.replace(original, changed);
        let path = prepare(&family(vec![near]), "__test", &inputs)
            .unwrap()
            .pop()
            .unwrap();
        assert!(
            Formula::new(&path).unwrap().commands.contains("Array"),
            "{changed}"
        );
    }
}

#[test]
fn full_size_masked_lookup_needs_no_array_quantifiers() {
    use std::fmt::Write;
    let mut p = path("(bvule out (_ bv256 64))", &["out"]);
    let sort = "(Array (_ BitVec 33) (_ BitVec 64))";
    let smt = &mut p.relation.smtlib;
    writeln!(smt, "(declare-const a0 {sort})").unwrap();
    for i in 0..256 {
        let key = format!("(_ bv{i} 33)");
        writeln!(
            smt,
            "(define-fun a{} () {sort} (store a{i} {key} (bvxor (select a0 {key}) (_ bv{} 64))))",
            i + 1,
            i + 1
        )
        .unwrap();
    }
    smt.push_str("(define-fun out () (_ BitVec 64) (bvxor (select a256 i) (select a0 i)))");
    let mut direct = path(
        "true",
        &["(ite (bvult i (_ bv256 33)) (bvadd ((_ zero_extend 31) i) (_ bv1 64)) (_ bv0 64))"],
    );
    let mut domain = contract();
    domain.inputs[0].width = 33;
    for case in [&mut p, &mut direct] {
        case.relation.smtlib =
            case.relation
                .smtlib
                .replacen("i (_ BitVec 1)", "i (_ BitVec 33)", 1);
    }
    let result = compare(&domain, &family(vec![p]), &family(vec![direct]), |_| {
        panic!("no difference")
    });
    assert_eq!(
        result.verdict,
        Decision::Equivalent,
        "{:?}",
        result.obligations
    );
    assert!(
        result
            .queries
            .iter()
            .all(|q| !q.smtlib.contains("Array") && !q.smtlib.contains("exists"))
    );
}

#[test]
fn zero_arrays_leave_other_target_choices_existential() {
    let mut p = array_path("(= r #b0)", &["y", "y"]);
    p.relation
        .smtlib
        .push_str("(define-fun y () (_ BitVec 1) (bvxor k r))");
    let a = family(vec![path("true", &["k", "k"])]);
    let b = family(vec![p]);
    let result = compare(&contract(), &a, &b, |_| panic!("no difference"));
    assert_eq!(
        result.verdict,
        Decision::Equivalent,
        "{:?}",
        result.obligations
    );
    let left = result
        .queries
        .iter()
        .filter(|q| q.purpose.starts_with("left residual"))
        .collect::<Vec<_>>();
    assert_eq!(left.len(), 1);
    assert_eq!(left[0].result, "unsat");
    assert!(left[0].smtlib.contains("(as const (Array"));
    assert!(left[0].smtlib.contains("(exists"));
}

#[test]
fn a_real_coverage_gap_is_still_unknown_after_fallback() {
    let a = family(vec![array_path("(and (= r #b1) (= i #b0))", &["r"])]);
    let result = compare(&contract(), &a, &a, |_| panic!("incomplete domain"));
    assert_eq!(result.verdict, Decision::Unknown);
    assert_eq!(result.queries.len(), 3);
    assert_eq!(result.queries[1].result, "sat");
    assert_eq!(result.queries[2].result, "sat");
    assert!(result.obligations[0].detail.contains("uncovered"));
}
