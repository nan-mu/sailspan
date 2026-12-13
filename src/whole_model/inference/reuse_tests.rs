//! Reuse a real terminal computation under two alternative native pasts.
use super::*;
use crate::whole_model::assembly::xdp;
use isla_lib::{
    executor::{freeze_frame, unfreeze_frame},
    primop_util::smt_value,
    smt::{
        self, Event, Solver,
        smtlib::{Exp, bits64},
    },
    source_loc::SourceLoc,
};

#[test]
fn sharing_a_symbolic_write_and_return_keeps_each_history_and_rebinds_local_names() {
    let code = xdp("r2=*(u32*)(r1+0)\nr3=*(u8*)(r2+0)\nr3+=1\n*(u8*)(r2+0)=r3\nr0=2\nexit");
    let limits = Limits {
        packet_capacity: 1,
        ..Limits::default()
    };
    let pins = [("packet_length".into(), 1)].into();
    with_xdp_sources(&code, &limits, Some(&pins), |sources| {
        let XdpPlan {
            graph,
            program,
            execution,
        } = sources.build_graph();
        let Execution {
            mut evaluator,
            original,
            initial,
            ..
        } = execution;
        let entities = evaluator.inference_interface;
        let scope = fresh_scope()?;
        let entry = Arc::new(GlobalRelation::initial(scope, original, &initial, entities));
        let mut forest = Forest {
            scope: Some(scope),
            program,
            entry: Some(entry.clone()),
            ..Forest::default()
        };
        let mut reuse = Continuations::default();
        let mut histories = Histories::default();
        let loc = SourceLoc::unknown();
        let x = smt_value(&entry.original["packet_0"], loc).unwrap();
        let sum = Exp::Bvadd(Box::new(x.clone()), Box::new(bits64(1, 8)));
        // An ordinary first visit need not be cached. The subsequent
        // entries have distinct, state-preserving read histories. No
        // machine branch is pruned to manufacture an equal condition.
        let mut former = vec![];
        for preceding in [None, Some("xdp_regs"), Some("xdp_pc")] {
            let ctx = smt::Context::new(smt::Config::new());
            let mut solver = Solver::from_checkpoint(&ctx, initial.checkpoint().clone());
            if let Some(name) = preceding {
                let r = crate::model::name(evaluator.shared, name)?;
                let value = reg(&initial.frame, r)
                    .ok_or("missing test register")?
                    .clone();
                solver.add_event(Event::ReadReg(r, vec![], value));
            }
            assert_eq!(solver.check_sat(loc), SmtResult::Sat);
            let cut = smt::checkpoint(&mut solver);
            let global = OutputRelation::record_prefix(
                fresh_scope()?,
                &mut Definitions::default(),
                &InputRelation::bind(entry.clone()),
                &cut,
                &entry.state,
                entry.bindings(),
                Some((std::iter::empty::<&Value>(), &[])),
            )?
            .global;
            let mut state =
                MachineState::reachable(unfreeze_frame(&freeze_frame(&initial.frame)), cut.clone());
            state.provenance = initial.provenance.clone();
            let item = WorkItem {
                pc: graph.entry,
                history: 0,
                state,
                remaining: limits.max_steps,
                global,
                incoming: None,
                migrations: None,
            };
            let index = forest.instances.len();
            forward::explore(item, 1, |item, queue| {
                item.apply_source(
                    queue,
                    &graph,
                    &mut forest,
                    &mut histories,
                    &mut evaluator,
                    &mut reuse,
                )
            })?;
            assert!(forest.pending.is_empty());
            let node = &forest.instances[index];
            assert!(node.terminated && node.fault.is_none());
            let [ctx, read, write, finish] = node.observations.as_slice() else {
                panic!("missing event")
            };
            assert_eq!(
                [ctx, read, write, finish].map(|o| o.event.kind),
                ["context_read", "packet_read", "packet_write", "finish"]
            );
            assert_eq!(
                forest.history(finish.reference).unwrap(),
                [ctx, read, write, finish].map(|o| o.reference)
            );
            for (o, key, expected) in [
                (read, "value", x.clone()),
                (write, "value", sum.clone()),
                (finish, "action", bits64(2, 64)),
            ] {
                assert_eq!(o.reference.instance, index);
                let at = &o.relation.global;
                let actual = smt_value(&o.event.fields[key], loc).unwrap();
                let test = Exp::Eq(Box::new(actual), Box::new(expected));
                assert_eq!(at.check(&test)?, SmtResult::Sat);
                assert_eq!(at.check(&Exp::Not(Box::new(test)))?, SmtResult::Unsat);
                let trace = fresh_domains::suffix(&cut, at.checkpoint())?;
                let writes = trace
                    .iter()
                    .filter(|e| matches!(e, Event::WriteMem { .. }))
                    .count();
                assert_eq!(writes, usize::from(o.pc >= write.pc));
            }
            for prior in &former {
                assert!(fresh_domains::suffix(prior, write.relation.global.checkpoint()).is_err());
            }
            if preceding.is_some() {
                former.push(cut);
            }
        }
        let (&current, &original) = forest
            .reused
            .iter()
            .next()
            .expect("equal entries should reuse at least one expansion");
        assert_ne!(current, original);
        let local = |i: usize| {
            let write = &forest.instances[i].observations[2];
            let v = &write.event.fields["value"];
            let Value::Symbolic(s) = v else {
                panic!("symbolic update required")
            };
            write.relation.mapping[s]
        };
        let a = local(original);
        let b = local(current);
        assert_ne!(a, b);
        let other = &forest.instances[current].output.global;
        assert!(
            other
                .check_scoped(&Exp::Eq(Box::new(Exp::Var(a)), Box::new(Exp::Var(a))))
                .is_err()
        );
        Ok(())
    })
    .unwrap();
}
