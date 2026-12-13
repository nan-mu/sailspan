//! Execute a step whose native observation or specialization requires the
//! arriving frame. The resulting cuts go through the same composition and
//! path accounting as every other local application.
use super::*;
use crate::whole_model::rv32;

impl<'ir> Evaluator<'ir, '_> {
    pub(super) fn live(
        &self,
        insn: inference::SailInstruction,
        input: &MachineState<'ir>,
    ) -> Result<Vec<LocalOutput<'ir>>, String> {
        let abi::Abi::Registers(machine) = &self.abi else {
            return Err("missing fixed native relation for resolved instruction".into());
        };
        let engine = &machine.engine;
        let pc = insn.pc;
        let prefix = input.checkpoint();
        let checked = fresh_domains::sat_prefix(prefix);
        let mut scopes = scopes::Scopes::default();
        let mut markers = rv32::Markers::default();
        let results = step::invoke(
            self.shared,
            &input.frame,
            &self.task,
            prefix.clone(),
            insn,
            self.isa,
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
                    let frame = result?;
                    let disposition = step::disposition(self.shared, &frame, insn)?;
                    captured.check_markers(engine, &frame, pc)?;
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
                    Ok((frame, disposition)) => {
                        self.retire(disposition, frame, checkpoint, None, None)
                    }
                };
                Ok::<_, String>(Some(LocalOutput {
                    cursor: None,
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
