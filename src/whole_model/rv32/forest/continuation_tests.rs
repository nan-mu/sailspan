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
            let mut input = cache.begin(pc, true, &frame, left.checkpoint()).unwrap();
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
            input.record(
                0,
                &next,
                first.output.checkpoint(),
                first
                    .events
                    .iter()
                    .map(|id| occurrences[id.index].prefix.checkpoint()),
            );
            cache.remember(input, 1, 1);
            let direct = evaluate(&right, &mut occurrences, 2, prior)?;
            let (expected, _, _) = direct.result?;
            let other = unfreeze_frame(&freeze_frame(&frame));
            assert!(
                cache
                    .find(pc, &other, right.checkpoint(), 0, |_, _| true)
                    .is_none()
            );
            assert!(
                cache
                    .find(pc, &other, right.checkpoint(), 1, |_, _| false)
                    .is_none()
            );
            let [(other, hit)]: [_; 1] = cache
                .find(pc, &other, right.checkpoint(), 1, |_, _| true)
                .expect("equivalent native entries")
                .try_into()
                .ok()
                .unwrap();
            let mut recorder = Recorder::new(&mut occurrences, 3, prior, insn.file_offset, &right);
            let (output, replay) =
                recorder.replay(&first.events, &first.output, hit, &mut HashMap::new())?;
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
                    .find(pc, &different, right.checkpoint(), 1, |_, _| true)
                    .is_none()
            );
            Ok(())
        },
    )
    .unwrap();
}

#[test]
fn replay_both_native_branch_guards_from_the_current_register_history() {
    use isla_lib::{primop_util::smt_value, smt::smtlib::Exp, source_loc::SourceLoc};
    let mut binding = Binding::new(Isa::Rv32, "0".into());
    binding.code_base = 0x8000;
    binding.ctx_base = 0x30000;
    binding.stack_top = 0x40000;
    let limits = Limits {
        packet_capacity: 1,
        ..Limits::default()
    };
    let code = assemble(
        ".option norvc\nlw a1,0(a0)\nlw a2,4(a0)\nbeq a1,a2,empty\nli a0,2\nret\nempty:\nli a0,1\nret",
    );
    graph::with_graph(
        &code,
        None,
        &binding,
        &limits,
        None,
        false,
        |graph, engine, mut frame, checkpoint| {
            let mut incoming = NativeScope::entry(engine, &BTreeMap::new(), checkpoint)?;
            let mut occurrences = Vec::new();
            let mut pc = graph.entry;
            for i in 0..2 {
                let insn = engine.fetch(pc)?;
                engine.prepare_site(pc, &mut frame)?;
                let last = occurrences.last().map(|o: &Occurrence| o.reference);
                let mut recorder =
                    Recorder::new(&mut occurrences, i, last, insn.file_offset, &incoming);
                let mut results = recorder.execute(engine, pc, insn, &frame)?;
                assert_eq!(results.len(), 1);
                let r = results.pop().unwrap();
                let (next, _, None) = r.result? else {
                    panic!("context read did not retire")
                };
                pc = as_u64(field(engine.shared, &next, "xdp_pc")?).unwrap();
                frame = next;
                incoming = r.output;
            }
            let insn = engine.fetch(pc)?;
            let prior = occurrences.last().map(|o| o.reference);
            let mut prepared = unfreeze_frame(&freeze_frame(&frame));
            engine.prepare_site(pc, &mut prepared)?;
            let mut cache = Continuations::default();
            let mut start = cache
                .begin(pc, true, &frame, incoming.checkpoint())
                .unwrap();
            let mut recorder =
                Recorder::new(&mut occurrences, 2, prior, insn.file_offset, &incoming);
            let original = recorder.execute(engine, pc, insn, &prepared)?;
            assert_eq!(original.len(), 2);
            for (i, branch) in original.iter().enumerate() {
                let Ok((next, _, None)) = &branch.result else {
                    panic!("incomplete split")
                };
                assert!(branch.events.is_empty());
                start.record(i, next, branch.output.checkpoint(), std::iter::empty());
            }
            // A completed arm alongside a new private choice is not
            // a certified partition. No subset may escape into the cache.
            let mut incomplete = Continuations::default();
            let mut partial = incomplete
                .begin(pc, true, &frame, incoming.checkpoint())
                .unwrap();
            let mut private = incomplete
                .begin(pc, true, &frame, incoming.checkpoint())
                .unwrap();
            for (i, branch) in original.iter().enumerate() {
                let (next, _, _) = branch.result.as_ref().unwrap();
                let cut = branch.output.checkpoint();
                if i == 0 {
                    partial.record(i, next, cut, std::iter::empty());
                    private.record(i, next, cut, std::iter::empty());
                } else {
                    let ctx = smt::Context::new(smt::Config::new());
                    let mut solver = Solver::from_checkpoint(&ctx, cut.clone());
                    solver.declare_const(smt::smtlib::Ty::Bool, SourceLoc::unknown());
                    private.record(i, next, &smt::checkpoint(&mut solver), std::iter::empty());
                }
            }
            for invalid in [partial, private] {
                incomplete.remember(invalid, 1, original.len());
                assert!(
                    incomplete
                        .find(pc, &frame, incoming.checkpoint(), 1, |_, _| true)
                        .is_none()
                );
            }
            cache.remember(start, 1, original.len());
            let ctx = smt::Context::new(smt::Config::new());
            let mut solver = Solver::from_checkpoint(&ctx, incoming.checkpoint().clone());
            let name = name(engine.shared, "x10")?;
            solver.add_event(Event::ReadReg(
                name,
                vec![],
                reg(&frame, name).unwrap().clone(),
            ));
            let right = incoming.extend(&mut solver, &HashMap::new())?;
            assert!(
                cache
                    .find(pc, &frame, right.checkpoint(), 1, |&i, _| i == 0)
                    .is_none()
            );
            let hits = cache
                .find(pc, &frame, right.checkpoint(), 1, |_, _| true)
                .expect("both guarded arms reusable");
            assert_eq!(hits.len(), 2);
            let loc = SourceLoc::unknown();
            let n = smt_value(&right.inputs()["packet_length"], loc).unwrap();
            let empty = Exp::Eq(Box::new(n), Box::new(bits64(0, 64)));
            let mut recorder = Recorder::new(&mut occurrences, 3, prior, insn.file_offset, &right);
            let mut scopes = HashMap::new();
            let mut successors = BTreeSet::new();
            for (next, hit) in hits {
                let old = &original[hit.result].output;
                let (output, events) = recorder.replay(&[], old, hit, &mut scopes)?;
                assert!(events.is_empty());
                let target = as_u64(field(engine.shared, &next, "xdp_pc")?).unwrap();
                successors.insert(target);
                suffix(right.checkpoint(), output.checkpoint())?;
                let ctx = smt::Context::new(smt::Config::new());
                let mut solver = Solver::from_checkpoint(&ctx, output.checkpoint().clone());
                for (test, enabled) in [
                    (&empty, target == pc + 12),
                    (&Exp::Not(Box::new(empty.clone())), target == pc + 4),
                ] {
                    assert_eq!(
                        solver.check_sat_with(test, loc),
                        if enabled {
                            SmtResult::Sat
                        } else {
                            SmtResult::Unsat
                        }
                    );
                }
                // Numeric IDs may move because the original Isla step
                // also allocated discarded temporaries.
                let owners = |scope: &NativeScope| {
                    scope
                        .local_events()
                        .filter_map(|event| match event {
                            Event::Smt(def, ..) => native::binding(def),
                            _ => None,
                        })
                        .map(|name| scope.symbol_scope(name).unwrap())
                        .collect::<Vec<_>>()
                };
                let prior = owners(old);
                let fresh = owners(&output);
                assert_eq!(prior.len(), fresh.len());
                for (a, b) in prior.into_iter().zip(fresh) {
                    assert_ne!(a, b);
                    assert_eq!(scopes.get(&a), Some(&b));
                }
            }
            assert_eq!(successors, [pc + 4, pc + 12].into());
            Ok(())
        },
    )
    .unwrap();
}

#[test]
fn delayed_entry_replays_descendants_and_their_observations() {
    let mut binding = Binding::new(Isa::Rv32, "0".into());
    binding.code_base = 0x8000;
    binding.ctx_base = 0x30000;
    binding.stack_top = 0x40000;
    let limits = Limits {
        packet_capacity: 1,
        ..Limits::default()
    };
    let pins = BTreeMap::from([("packet_length".into(), 1), ("packet_0".into(), 41)]);
    let code = assemble(
        ".option norvc\nli a1,1\nlw a2,0(a0)\naddi a3,a2,1\nlbu a4,0(a2)\naddi a5,a4,1\nsb a5,0(a2)\nret",
    );
    graph::with_graph(
        &code,
        None,
        &binding,
        &limits,
        Some(&pins),
        false,
        |graph, engine, mut frame, checkpoint| {
            let mut pc = graph.entry;
            let first = engine.fetch(pc)?;
            let entry = NativeScope::entry(engine, &pins, checkpoint)?;
            let mut events = Vec::new();
            let mut recorder = Recorder::new(&mut events, 0, None, first.file_offset, &entry);
            engine.prepare_site(pc, &mut frame)?;
            let [init]: [_; 1] = recorder
                .execute(engine, pc, first, &frame)?
                .try_into()
                .ok()
                .unwrap();
            let (mut frame, _, None) = init.result? else {
                panic!("did not retire")
            };
            let initial = freeze_frame(&frame);
            pc = as_u64(field(engine.shared, &frame, "xdp_pc")?).unwrap();
            let entry_pc = pc;
            let with_read = |r: &str| -> Result<NativeScope, String> {
                let id = name(engine.shared, r)?;
                let ctx = smt::Context::new(smt::Config::new());
                let mut solver = Solver::from_checkpoint(&ctx, init.output.checkpoint().clone());
                solver.add_event(Event::ReadReg(id, vec![], reg(&frame, id).unwrap().clone()));
                init.output.extend(&mut solver, &HashMap::new())
            };
            let mut original = with_read("x10")?;
            let delayed = with_read("x2")?;
            let mut cache = Continuations::default();
            let mut steps = Vec::new();
            let mut via = None;
            // The second request is made only once this entire suffix is known.
            for i in 0..5 {
                let insn = engine.fetch(pc)?;
                cache.arrive(via.as_ref());
                let mut start = cache
                    .begin(pc, i == 0, &frame, original.checkpoint())
                    .unwrap();
                let last = events.last().map(|o| o.reference);
                let mut recorder =
                    Recorder::new(&mut events, 1 + i, last, insn.file_offset, &original);
                engine.prepare_site(pc, &mut frame)?;
                let [step]: [_; 1] = recorder
                    .execute(engine, pc, insn, &frame)?
                    .try_into()
                    .ok()
                    .unwrap();
                let (next, op, None) = step.result? else {
                    panic!("incomplete step")
                };
                assert!(
                    op.can_replay(&events, &step.output, &step.events),
                    "ineligible step {i}"
                );
                start.record(
                    i,
                    &next,
                    step.output.checkpoint(),
                    step.events
                        .iter()
                        .map(|id| events[id.index].prefix.checkpoint()),
                );
                via = start.ticket(0);
                assert!(via.is_some(), "ineligible trace {i}");
                cache.remember(start, 1, 1);
                steps.push((step.events, step.output.clone(), freeze_frame(&next)));
                pc = as_u64(field(engine.shared, &next, "xdp_pc")?).unwrap();
                original = step.output;
                frame = next;
            }
            via = None;
            let mut fresh = delayed.clone();
            let mut frame = unfreeze_frame(&initial);
            let mut previous = None;
            let mut seen = Vec::new();
            pc = entry_pc;
            for (i, (prior, boundary, expected)) in steps.iter().enumerate() {
                cache.arrive(via.as_ref());
                let [(next, hit)]: [_; 1] = cache
                    .find(pc, &frame, fresh.checkpoint(), 5 - i, |&id, _| id == i)
                    .unwrap_or_else(|| panic!("unshared step {i}"))
                    .try_into()
                    .ok()
                    .unwrap();
                via = Some(hit.next.clone());
                assert!(same_frame(&next, &unfreeze_frame(expected)));
                let mut recorder = Recorder::new(
                    &mut events,
                    10 + i,
                    previous,
                    engine.fetch(pc)?.file_offset,
                    &fresh,
                );
                let (output, replayed) =
                    recorder.replay(prior, boundary, hit, &mut HashMap::new())?;
                for id in replayed {
                    let at = &events[id.index];
                    assert_eq!(at.previous, previous);
                    suffix(delayed.checkpoint(), at.prefix.checkpoint())?;
                    seen.push((at.event.kind, as_u64(&at.event.fields["value"]).unwrap()));
                    previous = Some(id);
                }
                suffix(delayed.checkpoint(), output.checkpoint())?;
                assert!(suffix(boundary.checkpoint(), output.checkpoint()).is_err());
                pc = as_u64(field(engine.shared, &next, "xdp_pc")?).unwrap();
                frame = next;
                fresh = output;
            }
            assert_eq!(
                seen,
                [
                    ("context_read", binding.packet_base),
                    ("packet_read", 41),
                    ("packet_write", 42)
                ]
            );
            Ok(())
        },
    )
    .unwrap();
}
