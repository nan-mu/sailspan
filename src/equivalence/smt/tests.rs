use super::*;
use crate::equivalence::{
    Contract, Execution, Input, Observation, Path,
    joint::{self, Decision},
};

fn path(commands: &str, guard: &str, output: &str) -> Execution {
    Execution {
        paths: vec![Path {
            relation: Relation {
                smtlib: format!("(declare-const i (_ BitVec 1))\n{commands}"),
                inputs: BTreeMap::from([("x".into(), "i".into())]),
                predicate: guard.into(),
                registers: BTreeMap::new(),
                memory: None,
                accesses: vec![],
            },
            observations: vec![Observation {
                kind: "finish".into(),
                pc: 0,
                fields: BTreeMap::from([("action".into(), output.into())]),
            }],
            helper_calls: vec![],
        }],
        ..Execution::default()
    }
}

fn compare(left: &Execution, right: &Execution) -> joint::Comparison {
    let contract = Contract {
        inputs: vec![Input {
            name: "x".into(),
            width: 1,
        }],
        predicate: "(bvule x #b1)".into(),
    };
    joint::compare(&contract, left, right, |_| {
        Ok((left.clone(), right.clone()))
    })
}

fn unknown(execution: &Execution) {
    let result = compare(execution, execution);
    assert_eq!(
        result.verdict,
        Decision::Unknown,
        "{:?}",
        execution.paths[0]
    );
    assert!(!result.obligations.is_empty());
    assert_eq!(result.queries.len(), 1, "only the contract should reach Z3");
    assert!(result.counterexample.is_none());
}

#[test]
fn local_binders_cannot_capture_a_logical_input() {
    let zero = path("", "true", "#b0");
    for binder in ["x", "|x|"] {
        let capture = path("", "true", &format!("(let (({binder} #b0)) i)"));
        assert_eq!(compare(&capture, &zero).verdict, Decision::Unknown);
    }
    unknown(&path("", "(exists ((x (_ BitVec 1))) (= i x))", "i"));
    unknown(&path(
        "(define-fun a () Bool (forall ((x Bool)) x))",
        "a",
        "i",
    ));
}

#[test]
fn quoted_private_symbol_remains_independent_of_the_logical_input() {
    let copy = path("", "true", "i");
    let private = path("(declare-const x (_ BitVec 1))", "true", "|x|");
    let result = compare(&private, &copy);
    assert_eq!(
        result.verdict,
        Decision::Different,
        "{:?}",
        result.obligations
    );
    let witness = result.counterexample.unwrap();
    assert!(witness.fresh_model_execution);
    assert_ne!(witness.left[0].fields["action"], witness.input["x"]);
    assert_eq!(witness.right[0].fields["action"], witness.input["x"]);
}

#[test]
fn undeclared_names_cannot_bind_to_the_contract_or_another_path() {
    for name in ["x", "|x|", "__left_0_1", "__right_0_1", "missing"] {
        unknown(&path("(declare-const k (_ BitVec 1))", "true", name));
    }
    unknown(&path("", "(= x i)", "i"));
    unknown(&path("(define-fun dead () (_ BitVec 1) x)", "true", "i"));
}

#[test]
fn conflicting_symbols_are_rejected_before_slicing() {
    for commands in [
        "(declare-const |i| (_ BitVec 1))",
        "(declare-const |true| Bool)",
        "(declare-const bvadd (_ BitVec 1))",
        "(declare-datatype T ((A) (|A|)))",
        "(declare-datatype T ((i)))",
        "(declare-datatype T ((A))) (declare-const |T| Bool)",
    ] {
        unknown(&path(commands, "true", "i"));
    }
}

#[test]
fn definitions_must_follow_their_dependencies_even_when_unused() {
    for commands in [
        "(define-fun a () Bool a)",
        "(define-fun a () Bool b) (define-fun b () Bool a)",
        "(define-fun a () Bool |b|) (declare-const b Bool)",
        "(declare-const c T) (declare-datatype T ((A)))",
    ] {
        unknown(&path(commands, "true", "i"));
    }
}

const SELECTOR: &str = "(declare-const tag (_ BitVec 32))
    (define-fun low () (_ BitVec 1) ((_ extract 0 0) |tag|))
    (define-fun out () (_ BitVec 1) |low|)";
const DOMAIN: &str = "(or (= tag #x00000000) false)";

#[test]
fn observation_keeps_selector_domain_through_definitions() {
    let zero = path("", "true", "#b0");
    let selected = path(SELECTOR, DOMAIN, "out");
    assert_eq!(compare(&zero, &selected).verdict, Decision::Equivalent);
    let one = path(SELECTOR, &DOMAIN.replace("00000000", "00000001"), "out");
    assert_eq!(compare(&zero, &one).verdict, Decision::Different);
}

#[test]
fn repeated_domains_and_guard_dependencies_are_not_projected_away() {
    for clause in ["(or (= |tag| #x00000001) false)", "(= out #b1)"] {
        let unsat = path(SELECTOR, &format!("(and {DOMAIN} {clause})"), "i");
        let result = compare(&unsat, &unsat);
        assert_eq!(result.verdict, Decision::Unknown);
        assert!(result.obligations[0].detail.contains("uncovered"));
    }
}

#[test]
fn guard_and_word_share_the_same_transitive_definition_dependencies() {
    let copy = path("", "true", "i");
    let derived = path(
        "(declare-const k (_ BitVec 1))
         (define-fun neg () (_ BitVec 1) (bvnot k))
         (define-fun out () (_ BitVec 1) (bvnot |neg|))
         (define-fun guard () Bool (= |out| i))",
        "guard",
        "out",
    );
    assert_eq!(compare(&copy, &derived).verdict, Decision::Equivalent);
    let free = path("(declare-const k (_ BitVec 1))", "true", "k");
    assert_eq!(compare(&free, &derived).verdict, Decision::Different);
}

#[test]
fn independent_selector_domain_can_still_be_removed() {
    let execution = path(SELECTOR, DOMAIN, "i");
    let inputs = BTreeMap::from([("x".into(), "(_ BitVec 1)".into())]);
    let bound = BoundRelation::new(&execution.paths[0].relation, "__p", &inputs, &["i"]).unwrap();
    assert_eq!(bound.predicate, "true");
    assert_eq!(bound.coverage, "true");
}

#[test]
fn enum_constructors_sorts_and_quoted_inputs_resolve_by_role() {
    let mut chosen = path(
        "(declare-datatype |Choice| ((|A|) (B)))
         (declare-const c Choice)
         (define-fun selected () |Choice| (ite (= |i| #b0) A |B|))",
        "(= c selected)",
        "(ite (= c |A|) #b0 #b1)",
    );
    chosen.paths[0]
        .relation
        .inputs
        .insert("x".into(), "|i|".into());
    assert_eq!(
        compare(&chosen, &path("", "true", "i")).verdict,
        Decision::Equivalent
    );
}

#[test]
fn unsupported_or_ill_typed_terms_fail_even_in_dead_definitions() {
    for rhs in [
        "(let ((x #b0)) i)",
        "(bvnot i i)",
        "(bvadd i #b00)",
        "((_ extract 1 1) i)",
        "(_ bv2 1)",
        "(ite i #b0 #b1)",
        "(unknown i)",
        "(= i #b0)",
        "#b2",
    ] {
        unknown(&path(
            &format!("(define-fun dead () (_ BitVec 1) {rhs})"),
            "true",
            "i",
        ));
    }
    unknown(&path("(define-fun f ((b Bool)) Bool b)", "true", "i"));
    unknown(&path("(declare-const bad (_ BitVec 0))", "true", "i"));
    unknown(&path("", "i", "i"));
}

#[test]
fn logical_inputs_need_distinct_declared_symbols_of_the_right_sort() {
    for commands in [
        "(declare-const i Bool)",
        "(define-fun i () (_ BitVec 1) #b0)",
        "(declare-const other (_ BitVec 1))",
    ] {
        let mut invalid = path("", "true", "#b0");
        invalid.paths[0].relation.smtlib = commands.into();
        unknown(&invalid);
    }
    let mut pair = path("", "true", "i");
    let relation = &mut pair.paths[0].relation;
    relation.inputs.insert("y".into(), "|i|".into());
    let inputs = BTreeMap::from([
        ("x".into(), "(_ BitVec 1)".into()),
        ("y".into(), "(_ BitVec 1)".into()),
    ]);
    assert!(BoundRelation::new(relation, "__p", &inputs, &["i"]).is_err());
}

#[test]
fn array_dependencies_and_indices_are_checked_before_slicing() {
    let array = "(declare-const a (Array (_ BitVec 1) (_ BitVec 1)))";
    let stored = path(
        &format!("{array} (define-fun b () (Array (_ BitVec 1) (_ BitVec 1)) (store |a| i i))"),
        "true",
        "(select |b| i)",
    );
    assert_eq!(
        compare(&stored, &path("", "true", "i")).verdict,
        Decision::Equivalent
    );
    for rhs in [
        "(select a x)",
        "(select a #b00)",
        "(select (store a i #b00) i)",
    ] {
        unknown(&path(
            &format!("{array} (define-fun dead () (_ BitVec 1) {rhs})"),
            "true",
            "i",
        ));
    }
}
