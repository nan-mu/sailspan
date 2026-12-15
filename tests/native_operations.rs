//! All counts below use a single test process. Task IDs are process-wide.
#[allow(dead_code)]
#[path = "common/assembly.rs"]
mod assembly;

use isla_lib::{
    bitvector::b129::B129,
    executor::TaskId,
    ir::Val,
    primop_util::smt_value,
    smt::{
        self, SmtResult, Solver,
        smtlib::{Exp, bits64},
    },
    source_loc::SourceLoc,
};
use sailspan::whole_model::{
    Limits,
    inference::{FactorChoice, NativeExit, Phase, SourceRelation, with_xdp_sources},
};

fn select<'a>(src: &'a SourceRelation, tags: &[u64]) -> Vec<&'a NativeExit> {
    let mut parent = None;
    let mut selected = Vec::new();
    for (step, &case) in src.factors.iter().zip(tags) {
        let pc = step.instruction.pc;
        let path = &step.relation.as_ref().expect("source relation").cases[&case];
        let mut iter = path.exits.iter().enumerate().filter(|(_, e)| {
            e.origin.parent == parent && e.disposition == Some(0) && e.fault.is_none()
        });
        let (exit, e) = iter
            .next()
            .unwrap_or_else(|| panic!("no successful access at {pc}"));
        assert!(iter.next().is_none(), "more than one normal path at {pc}");
        assert_eq!(e.origin.instruction.pc, pc);
        parent = Some(FactorChoice { pc, case, exit });
        selected.push(e);
    }
    assert_eq!(selected.len(), tags.len());
    selected
}

#[test]
fn operation_identity_and_byte_transfer() {
    let program = assembly::xdp(
        "r6 = r7\nr6 += 1\n*(u32 *)(r10 - 8) = r6\nr8 = *(u8 *)(r10 - 7)\nr0 = r8\nexit",
    );
    let limits = Limits {
        packet_capacity: 1,
        ..Default::default()
    };
    with_xdp_sources(&program, &limits, None, |mut sources| {
        let before = TaskId::fresh().as_usize();
        let mut report = Vec::new();
        sources.compile_reporting(|event| report.push(event));
        sources.compile_reporting(|_| panic!("already prepared segment ran twice"));
        use sailspan::whole_model::inference::PreparationEvent::*;
        assert!(matches!(report.as_slice(),[
            Started{pc:0,instructions:6},Executed{pc:0,paths,..},Extracted{pc:0,exits,..}
        ] if *paths>0&&exits>=paths));
        sources.compile_all();
        assert_eq!(
            TaskId::fresh().as_usize() - before,
            2,
            "one executor call for the entire source"
        );
        let source = &sources.program().sources[&0];
        let cuts = select(source, &[0, 0, 3, 3]);
        let uses = cuts
            .iter()
            .map(|e| e.register_uses().collect::<Vec<_>>())
            .collect::<Vec<_>>();
        let register = |i: usize, r: usize, write| {
            uses[i]
                .iter()
                .find(|u| u.slot.index == Some(r) && u.access.write == write)
                .unwrap()
        };
        let input = register(0, 7, false);
        let copy = register(0, 6, true);
        let old = register(1, 6, false);
        let add = register(1, 6, true);
        let stored = register(2, 6, false);
        let output = register(3, 8, true);
        let Val::Symbolic(x) = input.access.value else {
            panic!("entry was specialized")
        };
        assert_eq!(input.bits, 0..64);
        assert!(input.definition.is_none() && copy.committed && add.committed && output.committed);
        assert_eq!(input.access.value, copy.access.value);
        assert_eq!(copy.access.value, old.access.value);
        assert_eq!(stored.access.value, add.access.value);
        assert!(input.access.at < copy.access.at && copy.access.at < old.access.at);
        assert!(std::ptr::eq(copy.access.event, old.definition.unwrap()));
        assert!(std::ptr::eq(stored.definition.unwrap(), add.access.event));
        for (phase, update) in [(Phase::Load, false), (Phase::Save, true)] {
            let items = cuts[0]
                .origin
                .vector_items()
                .filter(|v| v.phase == phase && v.root == Some(copy.slot.register))
                .collect::<Vec<_>>();
            for index in 0..=10 {
                let item = items
                    .iter()
                    .find(|v| v.index == &Val::I128(index))
                    .expect("actual vector operand");
                assert_eq!(item.update, update);
                if (update && index == 6) || index == 7 {
                    assert_eq!(item.value, input.access.value);
                }
            }
        }
        let store = cuts[2].origin.memory_requests().next().unwrap();
        let load = cuts[3].origin.memory_requests().next().unwrap();
        assert!(store.success.is_some() && load.success.is_none());
        assert_eq!((store.bytes, load.bytes), (4, 1));
        assert_ne!(store.before, store.version);
        assert_eq!(store.register, load.register);
        assert_eq!(store.version, load.before);
        assert!(store.at < load.at && load.at < output.access.at);
        let loc = SourceLoc::unknown();
        let ctx = smt::Context::new(smt::Config::new());
        let mut solver = Solver::<B129>::new(&ctx);
        for def in cuts[3].origin.definitions() {
            solver.add(def.clone());
        }
        let x = Exp::Var(*x);
        solver.assert(Exp::Bvule(x.clone().into(), bits64(255, 64).into()));
        let carry = Exp::Eq(x.into(), bits64(255, 64).into());
        let test = |s: &mut Solver<B129>, condition: &Exp<_>| s.check_sat_with(condition, loc);
        assert_eq!(test(&mut solver, &carry), SmtResult::Sat);
        assert_eq!(
            test(&mut solver, &Exp::Not(carry.clone().into())),
            SmtResult::Sat
        );
        for (actual, want) in [
            (store.address, bits64(0x4000 - 8, 64)),
            (load.address, bits64(0x4000 - 7, 64)),
            (
                output.access.value,
                Exp::Ite(carry.into(), bits64(1, 64).into(), bits64(0, 64).into()),
            ),
        ] {
            let mismatch = Exp::Neq(smt_value(actual, loc).unwrap().into(), want.into());
            assert_eq!(test(&mut solver, &mismatch), SmtResult::Unsat);
        }
        let invalid = source.factors[0].relation.as_ref().unwrap().cases[&0]
            .exits
            .iter()
            .find(|e| e.disposition == Some(0x11))
            .unwrap();
        assert!(
            invalid
                .register_uses()
                .filter(|r| r.access.write)
                .all(|r| !r.committed)
        );
        let before = TaskId::fresh().as_usize();
        let _result = sources.build_graph().infer()?.finish();
        assert_eq!(TaskId::fresh().as_usize(), before + 1);
        Ok(())
    })
    .unwrap();
}
