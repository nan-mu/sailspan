//! Restrict the retained native outcome to feasible linked successors.
//! Neither a store, a helper nor a branch is executed again here.
use super::*;
use crate::{relation::value_smt, whole_model::control::targets};
use isla_lib::smt::smtlib::{Exp, bits64};

impl<'ir> Evaluator<'ir, '_> {
    pub(super) fn resolve(
        &self,
        exits: Vec<LocalOutput<'ir>>,
        capacity: usize,
    ) -> Result<Vec<LocalOutput<'ir>>, String> {
        let exhausted = exits.len() > capacity;
        let mut spare = capacity.saturating_sub(exits.len());
        let mut resolved = Vec::with_capacity(exits.len());
        let interface = self.abi.interface();
        let (alignment, machine_pc) = (interface.alignment, interface.architectural_pc);
        for branch in exits {
            let Transfer::Continue {
                ref state,
                target: None,
            } = branch.transfer
            else {
                resolved.push(branch);
                continue;
            };
            let destination = reg(&state.frame, self.pc).ok_or("missing successor PC")?;
            let frame = freeze_frame(&state.frame);
            let before = resolved.len();
            targets::split(
                state.checkpoint(),
                destination,
                &self.image.instructions,
                alignment,
                if exhausted { 0 } else { spare + 1 },
                |target, solver| {
                    let mut successor = unfreeze_frame(&frame);
                    let mut selected = target;
                    if let (Ok(dest), Some((id, width))) = (target, machine_pc) {
                        let id = name(self.shared, id)?;
                        let runtime =
                            value_smt(reg(&successor, id).ok_or("missing architectural PC")?)?;
                        let wrong = Exp::Neq(runtime.into(), bits64(dest, width).into());
                        if solver.check_sat_with(&wrong, SourceLoc::unknown()) == SmtResult::Unsat {
                            successor
                                .regs_mut()
                                .assign(id, bv(dest, width), self.shared);
                        } else {
                            selected = Err("could not establish architectural PC on target guard");
                        }
                    }
                    let checkpoint = smt::checkpoint(solver);
                    let transfer = match selected {
                        Ok(dest) => {
                            successor
                                .regs_mut()
                                .assign(self.pc, bv(dest, 64), self.shared);
                            let mut next = MachineState::reachable(successor, checkpoint);
                            next.provenance = state.provenance.clone();
                            Transfer::Continue {
                                state: Box::new(next),
                                target: Some(dest),
                            }
                        }
                        Err(detail) => Transfer::Unresolved {
                            detail: detail.into(),
                            checkpoint,
                            prefix: Some(Box::new(RelationState {
                                entities: self.inference_interface.snapshot(&state.frame),
                                provenance: state.provenance.clone(),
                            })),
                        },
                    };
                    resolved.push(LocalOutput {
                        transfer,
                        allocations: branch.allocations.clone(),
                        records: branch.records.clone(),
                        accesses: branch.accesses.clone(),
                        factors: branch.factors.clone(),
                        attempted_factor: branch.attempted_factor,
                        consumed_steps: branch.consumed_steps,
                        location: branch.location,
                    });
                    Ok(())
                },
            )?;
            if resolved.len() == before {
                return Err("target dispatch lost a feasible step".into());
            }
            spare -= resolved.len() - before - 1;
        }
        Ok(resolved)
    }
}
