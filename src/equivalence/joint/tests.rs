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

#[test]
fn joint_inclusion() {
    let contract = Contract {
        inputs: vec![Input {
            name: "x".into(),
            width: 1,
        }],
        predicate: "true".into(),
    };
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
