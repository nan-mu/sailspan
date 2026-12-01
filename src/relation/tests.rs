use super::*;
use isla_lib::{
    bitvector::BV,
    ir::Val,
    smt::{
        Config, Context, Event, ReadOpts, WriteOpts,
        smtlib::{Exp, Ty, bits64},
    },
    source_loc::SourceLoc,
};

#[test]
fn little_endian_store_crosses_the_end_of_the_address_space() {
    // The high byte of a halfword stored at 2^64-1 wraps to byte zero.
    // Reading a full halfword from zero must preserve byte one from entry memory.
    let ctx = Context::new(Config::new());
    let mut solver = Solver::new(&ctx);
    let loc = SourceLoc::unknown();
    let memory = solver.declare_const(
        Ty::Array(Box::new(Ty::BitVec(64)), Box::new(Ty::BitVec(8))),
        loc,
    );
    let read = solver.declare_const(Ty::BitVec(16), loc);
    let ok = solver.declare_const(Ty::Bool, loc);
    solver.add_event(Event::WriteMem {
        value: ok,
        write_kind: Val::Unit,
        address: Val::Bits(B129::from_u64(u64::MAX)),
        data: Val::Bits(B129::new(0x1234, 16)),
        bytes: 2,
        tag_value: None,
        opts: WriteOpts::default(),
        region: "test",
    });
    solver.add_event(Event::ReadMem {
        value: Val::Symbolic(read),
        read_kind: Val::Unit,
        address: Val::Bits(B129::from_u64(0)),
        bytes: 2,
        tag_value: None,
        opts: ReadOpts::default(),
        region: "test",
    });
    apply_memory(&mut solver, memory, 0).unwrap();
    solver.assert(Exp::Var(ok));
    solver.assert(Exp::Eq(
        Box::new(Exp::Select(
            Box::new(Exp::Var(memory)),
            Box::new(bits64(1, 64)),
        )),
        Box::new(bits64(0xab, 8)),
    ));
    assert!(solver.check_sat(loc).is_sat().unwrap());
    assert!(
        solver
            .check_sat_with(
                &Exp::Neq(Box::new(Exp::Var(read)), Box::new(bits64(0xab12, 16))),
                loc
            )
            .is_unsat()
            .unwrap()
    );
}

pub(crate) fn solve_path(relation: &Relation, assertions: &[String]) -> String {
    use std::{
        io::Write,
        process::{Command, Stdio},
    };
    let mut child = Command::new("z3")
        .args(["-in", "-smt2"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let mut stdin = child.stdin.take().unwrap();
    writeln!(stdin, "{}", relation.smtlib).unwrap();
    writeln!(stdin, "(assert {})", relation.predicate).unwrap();
    for term in assertions {
        writeln!(stdin, "(assert {term})").unwrap();
    }
    writeln!(stdin, "(check-sat)").unwrap();
    drop(stdin);
    let output = child.wait_with_output().unwrap();
    assert!(
        output.status.success(),
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).unwrap().trim().to_owned()
}

#[test]
fn modeled_store_load_and_register_copy_compose_in_one_node() {
    use crate::model::{Item, Step, analyze};
    let ir = std::fs::read_to_string("model/ebpf.ir").unwrap();
    // *(u8*)r1 = 42; r3 = *(u8*)r2; r4 = r3. Without sequential byte
    // memory or register versioning, a solver can falsify the last value.
    let words = [
        [0x72, 0x01, 0, 0, 42, 0, 0, 0],
        [0x71, 0x23, 0, 0, 0, 0, 0, 0],
        [0xbf, 0x34, 0, 0, 0, 0, 0, 0],
    ];
    let item = Item {
        boundary: false,
        steps: words
            .into_iter()
            .enumerate()
            .map(|(slot, word)| Step {
                id: slot,
                slot,
                bytes: word.to_vec(),
                binding: None,
                addend: 0,
                symbolic_call_operand: false,
            })
            .collect(),
    };
    let groups = analyze(&ir, &[item]).unwrap();
    let mut successful = 0;
    let mut failed = 0;
    for path in groups[0].as_ref().unwrap() {
        let rel = path.relation.as_ref().unwrap();
        assert_eq!(solve_path(rel, &[]), "sat", "reported infeasible path");
        if path.result == "Illegal_Instruction" {
            failed += 1;
            assert_eq!(path.instruction_ids, [0]);
            assert!(path.error.is_some());
            assert!(matches!(
                rel.accesses.as_slice(),
                [Access::Write {
                    instruction_id: Some(0),
                    ..
                }]
            ));
            let entry = &rel.inputs["memory"];
            let exit = rel.memory.as_deref().unwrap();
            assert_eq!(
                solve_path(rel, &[format!("(distinct {entry} {exit})")]),
                "unsat"
            );
            continue;
        }
        assert_eq!(path.result, "Retire_Success", "{:?}", path.error);
        successful += 1;
        assert_eq!(path.instruction_ids, [0, 1, 2]);
        assert!(matches!(
            rel.accesses.as_slice(),
            [
                Access::Write {
                    instruction_id: Some(0),
                    ..
                },
                Access::Read {
                    instruction_id: Some(1),
                    ..
                }
            ]
        ));
        let (p, q, m) = (&rel.inputs["r1"], &rel.inputs["r2"], &rel.inputs["memory"]);
        let alias = format!("(= {p} {q})");
        let disjoint_zero = format!("(and (distinct {p} {q}) (= (select {m} {q}) #x00))");
        let copied = &rel.registers["r4"];
        for (premise, expected) in [(alias, 42), (disjoint_zero, 0)] {
            assert_eq!(solve_path(rel, std::slice::from_ref(&premise)), "sat");
            let counterexample = format!("(distinct {copied} (_ bv{expected} 64))");
            assert_eq!(solve_path(rel, &[premise, counterexample]), "unsat");
        }
    }
    assert!(
        successful > 0 && failed > 0,
        "expected feasible write success and failure"
    );
}
