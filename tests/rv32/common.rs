use isla_lib::{
    bitvector::b129::B129,
    ir::Val,
    primop_util::smt_value,
    smt::{
        self, Event, SmtResult, Solver, Sym,
        smtlib::{Def, Exp},
    },
    source_loc::SourceLoc,
};
use object::{Object, ObjectSection};
use sailspan::rv32::{Forest, NativeScope};
use std::{
    io::Write,
    process::{Command, Stdio},
};

pub fn assemble(source: &str) -> Vec<u8> {
    let mut assembler = Command::new("llvm-mc")
        .args(["-triple=riscv32", "-mattr=+m,+c", "-filetype=obj"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("install LLVM with the RISC-V target");
    writeln!(
        assembler.stdin.take().unwrap(),
        ".option norelax\n.option norvc\n{source}"
    )
    .unwrap();
    let output = assembler.wait_with_output().unwrap();
    assert!(output.status.success());
    let elf = object::File::parse(output.stdout.as_slice()).unwrap();
    let code = elf.section_by_name(".text").unwrap();
    assert!(code.relocations().next().is_none());
    code.data().unwrap().to_vec()
}

pub fn term(value: &Val<B129>) -> Exp<Sym> {
    smt_value(value, SourceLoc::unknown()).unwrap()
}

pub fn eq(a: Exp<Sym>, b: Exp<Sym>) -> Exp<Sym> {
    Exp::Eq(Box::new(a), Box::new(b))
}

/// Borrow the exported definitions, independently replay them, and require a
/// witness before proving the claim. Missing declarations must fail the test.
pub fn prove(scope: &NativeScope, claim: Exp<Sym>) {
    let ctx = smt::Context::new(smt::Config::new());
    let mut solver = Solver::<B129>::new(&ctx);
    for def in scope.definitions() {
        if let Def::DeclareConst(id, _) | Def::DeclareFun(id, ..) | Def::DefineConst(id, _) = def {
            assert!(scope.symbol_scope(*id).is_some());
        }
        solver.add(def.clone());
    }
    for sym in claim.variables() {
        assert!(scope.symbol_scope(sym).is_some(), "unbound symbol {sym}");
    }
    let loc = SourceLoc::unknown();
    assert_eq!(solver.check_sat(loc), SmtResult::Sat);
    assert_eq!(
        solver.check_sat_with(&Exp::Not(Box::new(claim)), loc),
        SmtResult::Unsat
    );
}

pub fn registers(forest: &Forest, scope: &NativeScope) -> Vec<(u8, bool)> {
    scope
        .local_events()
        .filter_map(|event| match event {
            Event::ReadReg(id, ..) => Some((*forest.gprs.get(id)?, false)),
            Event::WriteReg(id, ..) => Some((*forest.gprs.get(id)?, true)),
            _ => None,
        })
        .collect()
}

#[allow(dead_code)]
pub fn finished_history(forest: &Forest) -> Vec<sailspan::rv32::ObservationRef> {
    let [end] = forest.ends[..] else {
        panic!("expected one exit")
    };
    let reference = *forest.migrations[end].observations.last().unwrap();
    assert_eq!(forest.occurrence(reference).unwrap().event.kind, "finish");
    forest.history(reference).unwrap()
}
