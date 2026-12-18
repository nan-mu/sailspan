use isla_lib::{
    bitvector::b129::B129,
    ir::Val,
    primop_util::smt_value,
    smt::{
        self, SmtResult, Solver, Sym,
        smtlib::{Def, Exp},
    },
    source_loc::SourceLoc,
};
use sailspan::whole_model::{
    inference::{
        Forest, GlobalRelation, Instance, LocalProgram, LocalStep, MigrationStep, ObservationKey,
        ObservationRef, ObservationTree,
    },
    tree_verification::NativeScope,
};
#[path = "../common/assembly.rs"]
mod assembly;
pub use assembly::assemble;
use sailspan::whole_model;
#[path = "../common/returns.rs"]
pub mod returns;

pub fn term(value: &Val<B129>) -> Exp<Sym> {
    smt_value(value, SourceLoc::unknown()).unwrap()
}

pub fn eq(a: Exp<Sym>, b: Exp<Sym>) -> Exp<Sym> {
    Exp::Eq(Box::new(a), Box::new(b))
}

/// Borrow the exported definitions, independently replay them, and require a
/// witness before proving the claim. Missing declarations must fail the test.
pub fn prove(scope: &GlobalRelation, claim: Exp<Sym>) {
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

pub fn ends(f: &Forest) -> Vec<usize> {
    f.instances
        .iter()
        .enumerate()
        .filter_map(|(id, n)| n.terminated.then_some(id))
        .collect()
}

#[allow(dead_code)]
pub fn finished_history(f: &Forest) -> Vec<ObservationRef> {
    let ids = ends(f);
    let [end] = ids[..] else {
        panic!("expected exactly one terminal path, saw {}", ids.len())
    };
    let last = f.instances[end].observations.last().unwrap();
    assert_eq!(last.event.kind, "finish");
    f.history(last.reference).unwrap()
}

/// Static observation coordinates use the linked PC, not the dynamic ordinal.
#[allow(dead_code)]
pub fn at(f: &Forest, pc: u64, ordinal: usize, kind: &'static str) -> ObservationTree {
    f.query_site(ObservationKey { pc, ordinal, kind })
        .expect("confirmed observation")
}

#[allow(dead_code)]
pub fn step(program: &LocalProgram, pc: u64) -> &LocalStep {
    program
        .migrations
        .get(&pc)
        .or_else(|| {
            program
                .sources
                .values()
                .flat_map(|s| &s.factors)
                .find(|i| i.instruction.pc == pc)
        })
        .unwrap()
}

#[allow(dead_code)]
pub fn ancestry(f: &Forest, end: usize) -> Vec<&Instance> {
    let mut path = Vec::new();
    let mut current = Some(end);
    while let Some(id) = current {
        let n = &f.instances[id];
        path.push(n);
        current = n.predecessor.as_ref().map(|p| p.predecessor);
    }
    path.reverse();
    path
}

#[allow(dead_code)]
pub fn directions(mut m: Option<&MigrationStep>) -> Vec<&MigrationStep> {
    let mut steps = Vec::new();
    while let Some(node) = m {
        steps.push(node);
        m = node.previous.as_deref();
    }
    steps.reverse();
    steps
}

/// Interleave the straight-line prefixes with their actual control
/// histories. Connectors between segments are not retired instructions.
#[allow(dead_code)]
pub fn retired_pcs(f: &Forest, end: usize) -> Vec<u64> {
    let mut pcs = Vec::new();
    let mut seen = 0;
    for n in ancestry(f, end) {
        let moves = directions(n.migrations.as_deref());
        for m in &moves[seen..] {
            if f.program.migrations.contains_key(&m.edge.source) {
                pcs.push(m.edge.source);
            }
        }
        seen = moves.len();
        let path = f
            .program
            .sources
            .values()
            .find_map(|s| {
                let start = s
                    .factors
                    .iter()
                    .position(|step| step.instruction.pc == n.source)?;
                Some(&s.factors[start..start + n.steps])
            })
            .unwrap();
        pcs.extend(path.iter().map(|s| s.instruction.pc));
    }
    pcs
}
