//! Check sharing independently of the queue's policy for selecting joins.
use super::*;
use crate::whole_model::{assembly::assemble, continuation::same_frame, fresh_domains::suffix};
use isla_lib::executor::{freeze_frame, unfreeze_frame};

#[test]
fn replay_the_native_step_on_two_distinct_pasts_and_keep_the_live_counter() {
    check_replay("li a0,2", false);
}

#[test]
fn a_reused_load_has_its_own_read_cut_and_history() {
    check_replay("lw a0,0(a0)", true);
}

fn check_replay(instruction: &str, read: bool) {
    let mut binding = Binding::new(Isa::Rv32, "0".into());
    binding.code_base = 0x8000;
    binding.ctx_base = 0x30000;
    binding.stack_top = 0x40000;
    let limits = Limits {
        packet_capacity: 1,
        ..Limits::default()
    };
    let pins = BTreeMap::from([("packet_length".into(), 1)]);
    let setup = if read { "lw a1,0(a0)" } else { "li a1,1" };
    let code = assemble(&format!("{setup}\n{instruction}\nret"));
    graph::with_graph(
        &code,
        None,
        &binding,
        &limits,
        Some(&pins),
        false,
        |graph, engine, frame, checkpoint| {
            let entry = NativeScope::entry(engine, &pins, checkpoint)?;
            // The first fetch initializes extra architectural registers.
            // Its new declarations must not be replayed as existing ones.
            let first = engine.fetch(graph.entry)?;
            let mut occurrences = vec![];
            let mut recorder = Recorder::new(&mut occurrences, 0, None, first.file_offset, &entry);
            let mut frame = frame;
            engine.prepare_site(graph.entry, &mut frame)?;
            let mut init = recorder.execute(engine, graph.entry, first, &frame)?;
            assert_eq!(init.len(), 1);
            let step = init.pop().unwrap();
            let (frame, _, None) = step.result? else {
                panic!("initializing instruction must retire")
            };
            let entry = step.output;
            let prior = occurrences.last().map(|o| o.reference);
            assert_eq!(prior.is_some(), read);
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
            let evaluate = |prefix: &NativeScope,
                            dst: &mut Vec<Occurrence>,
                            arrival,
                            last|
             -> Result<NativeStep<'_>, String> {
                let mut before = unfreeze_frame(&freeze_frame(&frame));
                let mut recorder = Recorder::new(dst, arrival, last, insn.file_offset, prefix);
                engine.prepare_site(pc, &mut before)?;
                let mut results = recorder.execute(engine, pc, insn, &before)?;
                assert_eq!(results.len(), 1);
                let step = results.pop().unwrap();
                assert_eq!(step.events.len(), usize::from(read));
                Ok(step)
            };
            let first = evaluate(&left, &mut occurrences, 1, None)?;
            let (next, transition, outcome) = first.result?;
            assert!(!transition.redirected && outcome.is_none());
            assert_eq!(transition.access.is_some(), read);
            assert!(transition.can_replay(&occurrences, &first.output, &first.events));
            cache.remember(
                input,
                0,
                1,
                &next,
                first.output.checkpoint(),
                first
                    .events
                    .iter()
                    .map(|id| occurrences[id.index].prefix.checkpoint()),
            );
            let direct = evaluate(&right, &mut occurrences, 2, prior)?;
            let (expected, _, _) = direct.result?;
            let mut other = unfreeze_frame(&freeze_frame(&frame));
            assert!(
                cache
                    .find(pc, &mut other, right.checkpoint(), 0, |_, _| true)
                    .is_none()
            );
            assert!(
                cache
                    .find(pc, &mut other, right.checkpoint(), 1, |_, _| false)
                    .is_none()
            );
            let hit = cache
                .find(pc, &mut other, right.checkpoint(), 1, |_, _| true)
                .expect("equivalent native entries");
            let mut recorder = Recorder::new(&mut occurrences, 3, prior, insn.file_offset, &right);
            let (output, replay) = recorder.replay(&first.events, hit)?;
            if read {
                let old = &occurrences[first.events[0].index];
                let fresh = &occurrences[replay[0].index];
                let expected = &occurrences[direct.events[0].index];
                assert_ne!(fresh.reference, old.reference);
                assert_eq!(fresh.arrival, 3);
                assert_eq!(fresh.previous, prior);
                assert_eq!(fresh.event.kind, "context_read");
                assert_eq!(fresh.event.fields, expected.event.fields);
                assert_eq!(fresh.access, expected.access);
                assert!(suffix(left.checkpoint(), fresh.prefix.checkpoint()).is_err());
                suffix(right.checkpoint(), fresh.prefix.checkpoint())?;
                let field = |key: &str| as_u64(&fresh.event.fields[key]);
                assert_eq!(field("offset"), Some(0));
                assert_eq!(field("width"), Some(4));
                assert_eq!(field("value"), Some(binding.packet_base));
                let dest = name(engine.shared, "x10")?;
                let writes_dest = |scope: &NativeScope| {
                    scope
                        .local_events()
                        .any(|e| matches!(e,Event::WriteReg(id,_,_) if *id == dest))
                };
                assert!(!writes_dest(&fresh.prefix));
                assert!(writes_dest(&output));
            } else {
                assert!(replay.is_empty());
                assert_eq!(as_u64(field(engine.shared, &other, "x10")?), Some(2));
            }
            assert_eq!(
                as_u64(field(engine.shared, &other, "xdp_pc")?),
                Some(pc + 4)
            );
            assert!(same_frame(&other, &expected));
            assert!(suffix(left.checkpoint(), output.checkpoint()).is_err());
            suffix(right.checkpoint(), output.checkpoint())?;
            let count = name(engine.shared, "minstret")?;
            let mut different = unfreeze_frame(&freeze_frame(&frame));
            let after = reg(&expected, count).ok_or("missing counter")?.clone();
            assert_ne!(Some(&after), reg(&different, count));
            different.regs_mut().assign(count, after, engine.shared);
            assert!(
                cache
                    .find(pc, &mut different, right.checkpoint(), 1, |_, _| true)
                    .is_none()
            );
            Ok(())
        },
    )
    .unwrap();
}
