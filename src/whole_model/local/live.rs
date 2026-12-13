//! Execute a step whose native observation or specialization requires the
//! arriving frame. The resulting cuts go through the same composition and
//! path accounting as every other local application.
use super::*;
use crate::whole_model::rv32;

impl<'ir> Evaluator<'ir, '_> {
    pub(super) fn live(
        &self,
        pc: u64,
        input: &MachineState<'ir>,
    ) -> Result<Vec<LocalOutput<'ir>>, String> {
        let abi::Abi::Registers(machine) = &self.abi else {
            return Err("missing fixed native relation for resolved instruction".into());
        };
        let engine = &machine.engine;
        let insn = &self.image.instructions[&pc];
        let prefix = input.checkpoint();
        let checked = fresh_domains::sat_prefix(prefix);
        let mut scopes = scopes::Scopes::default();
        let mut markers = rv32::Markers::default();
        let results = collect_model(
            self.shared,
            &input.frame,
            &self.task,
            prefix.clone(),
            self.abi.interface().step,
            &[bv(self.isa, 8), bv(insn.word, 64), bv(insn.extra, 64)],
            |result, solver| {
                let result = match fresh_domains::check_extension(Some(&checked), solver) {
                    SmtResult::Unsat => return Ok(None),
                    SmtResult::Unknown => Err("Isla solver returned unknown".into()),
                    SmtResult::Sat => result,
                };
                let next = solver.fresh();
                let raw = smt::checkpoint(solver);
                let trace = fresh_domains::suffix(prefix, &raw)?;
                let mut captured = rv32::Capture::default();
                let cut = rv32::Cut {
                    engine,
                    input,
                    entities: self.inference_interface,
                    pc,
                    next,
                    scopes: &mut scopes,
                };
                let scanned = markers.capture(cut, &trace, &mut captured);
                let result = (|| {
                    scanned?;
                    let (ret, frame) = result?;
                    if let Some((value, loc)) = frame.get_exception() {
                        return Err(format!(
                            "Sail exception at {loc}: {}",
                            value.to_string(self.shared)
                        ));
                    }
                    if !matches!(ret, Value::Unit) {
                        return Err("xdp_step did not return unit".into());
                    }
                    let disposition = captured.completed(engine, &frame, pc)?;
                    Ok((frame, disposition))
                })();
                let ctx = smt::Context::new(smt::Config::new());
                let mut reduced = Solver::from_checkpoint(&ctx, prefix.clone());
                let successor = result.as_ref().ok().map(|(frame, _)| frame);
                rv32::checkpoint::append(
                    self.shared,
                    &mut reduced,
                    trace.clone(),
                    successor,
                    engine.inputs,
                    next,
                );
                let checkpoint = smt::checkpoint(&mut reduced);
                scopes.record(prefix, &trace, &checkpoint, &mut captured.allocations)?;
                let consumed_steps = usize::from(result.is_ok());
                let transfer = match result {
                    Err(detail) => Transfer::Unresolved {
                        detail,
                        checkpoint,
                        prefix: Some(Box::new(self.relation_state(input, &trace))),
                    },
                    Ok((frame, disposition)) if disposition.terminal => Transfer::Terminate {
                        checkpoint,
                        frame: Box::new(frame),
                        fault: disposition.fault,
                        provenance: None,
                    },
                    Ok((frame, _)) => Transfer::Continue {
                        target: reg(&frame, self.pc).and_then(as_u64),
                        state: Box::new(MachineState::reachable(frame, checkpoint)),
                    },
                };
                Ok::<_, String>(Some(LocalOutput {
                    transfer,
                    records: captured.records,
                    accesses: captured.accesses,
                    allocations: captured.allocations,
                    factors: Vec::new(),
                    attempted_factor: None,
                    consumed_steps,
                    location: insn.file_offset,
                }))
            },
        )?;
        results.into_iter().filter_map(Result::transpose).collect()
    }
}
