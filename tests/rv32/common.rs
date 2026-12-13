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
use sailspan::rv32::{Forest, NativeScope};
#[path = "../common/assembly.rs"]
mod assembly;
pub use assembly::assemble;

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

/// The order of the original native transfers, independent of how the
/// producer schedules siblings or numbers the arrival and result tables.
#[allow(dead_code)]
pub fn retired_pcs(forest: &Forest, result: usize) -> Vec<u64> {
    forest
        .result_history(result)
        .unwrap()
        .into_iter()
        .map(|id| &forest.migrations[id])
        .filter(|m| m.step.is_some())
        .map(|m| forest.arrivals[m.from].pc)
        .collect()
}
