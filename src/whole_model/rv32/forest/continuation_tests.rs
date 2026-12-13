//! Check sharing independently of the queue's policy for selecting joins.
use super::*;
use crate::whole_model::{assembly::assemble, continuation::same_frame, fresh_domains::suffix};
use isla_lib::executor::{freeze_frame, unfreeze_frame};

#[test]
fn replay_the_native_step_on_two_distinct_pasts_and_keep_the_live_counter() {
    let mut binding = Binding::new(Isa::Rv32, "0".into());
    binding.code_base = 0x8000;
    binding.ctx_base = 0x30000;
    binding.stack_top = 0x40000;
    let limits = Limits {
        packet_capacity: 1,
        ..Limits::default()
    };
    let pins = BTreeMap::from([("packet_length".into(), 1)]);
    let code = assemble("li a1,1\nli a0,2\nret");
    graph::with_graph(
        &code,
        None,
        &binding,
        &limits,
        Some(&pins),
        |graph, engine, frame, checkpoint| {
            let entry = NativeScope::entry(engine, &pins, checkpoint)?;
            // The first fetch initializes extra architectural registers.
            // Its new declarations must not be replayed as existing ones.
            let first = engine.fetch(graph.entry)?;
            let mut occurrences = vec![];
            let mut recorder = Recorder::new(&mut occurrences, 0, None, first.file_offset, &entry);
            let mut frame = frame;
            let mut init = recorder.step(engine, graph.entry, first, &mut frame)?;
            assert_eq!(init.len(), 1);
            let step = init.pop().unwrap();
            let (frame, _, None) = step.result? else {
                panic!("initializing instruction must retire")
            };
            let entry = step.output;
            let pc = as_u64(field(engine.shared, &frame, "xdp_pc")?).unwrap();
            // These two admissible prior reads use different registers.
            // Both leave the same live state and the same entry marker.
            let with_read = |register: &str| -> Result<NativeScope, String> {
                let r = name(engine.shared, register)?;
                let ctx = smt::Context::new(smt::Config::new());
                let mut solver = Solver::from_checkpoint(&ctx, entry.checkpoint().clone());
                let value = reg(&frame, r).ok_or("uninitialized argument")?.clone();
                solver.add_event(Event::ReadReg(r, vec![], value));
                entry.extend(&mut solver, &HashMap::new())
            };
            let left = with_read("x10")?;
            let right = with_read("x2")?;
            let insn = engine.fetch(pc)?;
            let mut cache = Continuations::default();
            let input = cache.begin(pc, true, &frame, left.checkpoint()).unwrap();
            let evaluate = |prefix: &NativeScope| -> Result<NativeStep<'_>, String> {
                let mut before = unfreeze_frame(&freeze_frame(&frame));
                let mut occurrences = vec![];
                let mut recorder =
                    Recorder::new(&mut occurrences, 0, None, insn.file_offset, prefix);
                let mut results = recorder.step(engine, pc, insn, &mut before)?;
                assert_eq!(results.len(), 1);
                assert!(occurrences.is_empty());
                Ok(results.pop().unwrap())
            };
            let first = evaluate(&left)?;
            let (next, transition, outcome) = first.result?;
            assert!(!transition.redirected && transition.access.is_none() && outcome.is_none());
            cache.remember(input, 0, 1, &next, first.output.checkpoint());
            let direct = evaluate(&right)?;
            let (expected, _, _) = direct.result?;
            let mut other = unfreeze_frame(&freeze_frame(&frame));
            assert!(
                cache
                    .find(pc, &mut other, right.checkpoint(), 0, |_| true)
                    .is_none()
            );
            assert!(
                cache
                    .find(pc, &mut other, right.checkpoint(), 1, |_| false)
                    .is_none()
            );
            let hit = cache
                .find(pc, &mut other, right.checkpoint(), 1, |_| true)
                .expect("equivalent native entries");
            let output = right.replayed(hit.output)?;
            assert_eq!(as_u64(field(engine.shared, &other, "x10")?), Some(2));
            assert_eq!(
                as_u64(field(engine.shared, &other, "xdp_pc")?),
                Some(pc + 4)
            );
            assert!(same_frame(&other, &expected));
            assert!(suffix(left.checkpoint(), output.checkpoint()).is_err());
            assert_eq!(
                suffix(right.checkpoint(), output.checkpoint())?.len(),
                direct.output.local_events().count()
            );
            let count = name(engine.shared, "minstret")?;
            let mut different = unfreeze_frame(&freeze_frame(&frame));
            let after = reg(&expected, count).ok_or("missing counter")?.clone();
            assert_ne!(Some(&after), reg(&different, count));
            different.regs_mut().assign(count, after, engine.shared);
            assert!(
                cache
                    .find(pc, &mut different, right.checkpoint(), 1, |_| true)
                    .is_none()
            );
            Ok(())
        },
    )
    .unwrap();
}
