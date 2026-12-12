use super::*;
use crate::{
    equivalence::{
        Contract, Execution, Observation, Path,
        joint::{Decision, compare, word_eq},
        prepare,
        smt::solve,
    },
    relation::Relation,
};

const ARRAY: &str = "(declare-const a (Array (_ BitVec 1) (_ BitVec 1)))";

fn family(commands: &str, guard: &str, fields: &[&str]) -> Execution {
    let raw = Relation {
        smtlib: commands.into(),
        predicate: guard.into(),
        inputs: BTreeMap::new(),
        registers: BTreeMap::new(),
        memory: None,
        accesses: vec![],
    };
    let observations = fields
        .iter()
        .map(|field| Observation {
            pc: 0,
            kind: "finish".into(),
            fields: BTreeMap::from([("action".into(), field.to_string())]),
        })
        .collect();
    Execution {
        paths: vec![Path {
            relation: raw,
            observations,
            helper_calls: vec![],
        }],
        ..Execution::default()
    }
}

fn path(commands: &str, guard: &str, fields: &[&str]) -> PreparedPath {
    prepare(
        &family(commands, guard, fields),
        "__right",
        &BTreeMap::new(),
    )
    .unwrap()
    .pop()
    .unwrap()
}

fn matching(p: &PreparedPath, values: &[&str], expected: &str) -> String {
    let mut source = p.observations.clone();
    assert_eq!(source.len(), values.len());
    for (obs, value) in source.iter_mut().zip(values) {
        obs.fields.insert("action".into(), value.to_string());
    }
    let equal = word_eq(&source, &p.observations);
    let formula = Formula::new(p).unwrap();
    let body = formula.word.close(&p.relation.predicate, &equal, false);
    for forbidden in ["Array", "select", "store", "=>"] {
        assert!(!body.contains(forbidden), "{body}");
    }
    check(
        &formula.word.exact.close(&p.relation.predicate, &equal),
        expected,
    );
    check(&body, expected);
    body
}

fn check(body: &str, status: &str) {
    let result = solve(&format!("(assert {body})\n(check-sat)\n")).unwrap();
    assert_eq!(result.trim(), status, "{body}");
}

#[test]
fn guard_and_whole_word_share_all_alias_constraints() {
    let p = path(
        &format!(
            "{ARRAY}
            (declare-const i (_ BitVec 1))
            (define-fun j () (_ BitVec 1) (bvnot i))
            (define-fun r () (_ BitVec 1) (select a i))"
        ),
        "(= r #b1)",
        &["(select a j)", "(select a (bvnot j))"],
    );
    // First and last keys coincide. Adjacent pairs alone would miss it.
    let conflict = matching(&p, &["#b0", "#b0"], "unsat");
    assert_eq!(conflict.matches("(or (not (=").count(), 3);
    matching(&p, &["#b0", "#b1"], "sat");
    // Without congruence the conflicting word spuriously has a witness.
    check(&conflict.replace("(or (not (=", "(or true (not (="), "sat");
    let f = Formula::new(&p).unwrap();
    let guard = f.guard.close(&p.relation.predicate, "true", false);
    assert!(!guard.contains("Array"));
    check(&guard, "sat");
}

#[test]
fn different_arrays_have_independent_cells_even_at_the_same_key() {
    let p = path(
        &format!("{ARRAY} (declare-const b (Array (_ BitVec 1) (_ BitVec 1)))"),
        "(= (select a #b1) #b1)",
        &["(select b (select a #b1))", "(select b #b1)"],
    );
    matching(&p, &["#b0", "#b0"], "sat");
    matching(&p, &["#b0", "#b1"], "unsat");
}

#[test]
fn stores_preserve_the_high_address_bit_overwrites_and_misses() {
    let p = path(
        "(declare-const a (Array (_ BitVec 33) (_ BitVec 8)))
         (declare-const i (_ BitVec 33))
         (define-fun b () (Array (_ BitVec 33) (_ BitVec 8))
            (store a i (select a (_ bv4294967296 33))))
         (define-fun c () (Array (_ BitVec 33) (_ BitVec 8))
            (store b (_ bv0 33) #x12))",
        "(and (= i (_ bv0 33)) (= (select a (_ bv4294967296 33)) #x34))",
        &[
            "(select c i)",
            "(select c (_ bv4294967296 33))",
            "(select a i)",
        ],
    );
    let body = matching(&p, &["#x12", "#x34", "#x56"], "sat");
    assert!(body.contains("(_ BitVec 33)"));
    assert!(body.contains("(ite "));
    matching(&p, &["#x34", "#x34", "#x56"], "unsat");
    matching(&p, &["#x12", "#x56", "#x56"], "unsat");
}

#[test]
fn escape_unsupported_array_terms_and_excessive_reads_keep_exact_scope() {
    let arrays = format!("{ARRAY} (declare-const b (Array (_ BitVec 1) (_ BitVec 1)))");
    for p in [
        path(&arrays, "(= a b)", &["(select a #b0)"]),
        path(&arrays, "true", &["(= a b)"]),
        path(&arrays, "true", &["(select (ite true a b) #b1)"]),
        path(ARRAY, "true", &["(select a #b0)"; 65]),
    ] {
        let f = Formula::new(&p).unwrap();
        assert!(f.word.finite.is_none());
        let guard = &p.relation.predicate;
        assert_eq!(
            f.word.close(guard, "true", false),
            f.word.exact.close(guard, "true")
        );
        assert!(f.word.exact.binders.contains("Array"));
    }
}

#[test]
fn cycles_forward_references_and_local_binders_are_ineligible() {
    for commands in [
        "(define-fun x () Bool x)",
        "(define-fun x () Bool y) (define-fun y () Bool x)",
        "(define-fun x () Bool y) (declare-const y Bool)",
        "(define-fun x () Bool (let ((x true)) x))",
    ] {
        assert!(!ackermann::eligible(
            &parse(commands).unwrap(),
            &term("true").unwrap(),
            &[]
        ));
    }
}

#[test]
fn malformed_aliases_and_large_expansions_keep_array_quantifiers() {
    // Bypass the importer to exercise the fallback even when an upstream
    // type checker would reject the malformed alias first.
    let mut p = path(ARRAY, "true", &["(select a #b0)"]);
    p.relation.commands = format!(
        "{ARRAY}
        (define-fun b () (Array (_ BitVec 2) (_ BitVec 1)) a)"
    );
    p.observations[0]
        .fields
        .insert("action".into(), "(select b #b00)".into());
    assert!(Formula::new(&p).unwrap().word.finite.is_none());

    let mut commands = ARRAY.to_string();
    let mut prev = "a".to_string();
    for i in 0..100 {
        writeln!(
            commands,
            "(define-fun b{i} () (Array (_ BitVec 1) (_ BitVec 1))
            (store {prev} #b0 #b1))"
        )
        .unwrap();
        prev = format!("b{i}");
    }
    let p = path(&commands, "true", &["(select b99 #b0)"]);
    assert!(Formula::new(&p).unwrap().word.finite.is_none());
}

#[test]
fn missing_congruence_would_hide_a_replayable_difference() {
    let left = family(ARRAY, "true", &["(select a #b0)"]);
    let right = family(ARRAY, "(= (select a #b1) #b1)", &["(select a (bvnot #b0))"]);
    let contract = Contract {
        inputs: vec![],
        predicate: "true".into(),
    };
    let result = compare(&contract, &left, &right, |_| {
        Ok((left.clone(), right.clone()))
    });
    assert_eq!(
        result.verdict,
        Decision::Different,
        "{:?}",
        result.obligations
    );
    assert_eq!(result.unmatched, Some("left"));
    assert!(
        result
            .queries
            .iter()
            .any(|q| q.purpose == "left residual for path 0"
                && q.smtlib.contains("(select __left_")
                && q.smtlib.contains("(or (not (= __ack_"))
    );
    let witness = result.counterexample.unwrap();
    assert!(witness.fresh_model_execution);
    assert_eq!(witness.left[0].fields["action"], "#b0");
    assert_eq!(witness.right[0].fields["action"], "#b1");
}
