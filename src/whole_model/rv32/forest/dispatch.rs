//! Split unresolved native successors only. PC and xdp_pc may be made
//! concrete in a successor frame after proving both values on its guard.
use super::*;
use crate::{relation::value_smt, whole_model::control::targets};
use isla_lib::executor::{freeze_frame, unfreeze_frame};

pub(super) fn resolve<'ir>(
    engine: &Engine<'_, 'ir>,
    pc: u64,
    results: Vec<NativeStep<'ir>>,
    capacity: usize,
) -> Result<Vec<NativeStep<'ir>>, String> {
    let exhausted = results.len() > capacity;
    let mut spare = capacity.saturating_sub(results.len());
    let mut out = Vec::with_capacity(results.len());
    for branch in results {
        let Ok((next, step, None)) = &branch.result else {
            out.push(branch);
            continue;
        };
        let destination = field(engine.shared, next, "xdp_pc")?;
        if as_u64(destination).is_some() {
            out.push(branch);
            continue;
        }
        let frame = freeze_frame(next);
        let runtime = value_smt(field(engine.shared, next, "PC")?)?;
        let before = out.len();
        targets::split(
            branch.output.checkpoint(),
            destination,
            &engine.image.instructions,
            2,
            if exhausted { 0 } else { spare + 1 },
            |target, solver| {
                let mut successor = unfreeze_frame(&frame);
                let target = target.and_then(|dest| {
                    let wrong = Exp::Neq(runtime.clone().into(), bits64(dest, 32).into());
                    if solver.check_sat_with(&wrong, SourceLoc::unknown()) == SmtResult::Unsat {
                        Ok(dest)
                    } else {
                        Err("could not establish architectural PC on target guard")
                    }
                });
                let outcome = match target {
                    Ok(dest) => {
                        for (reg, width) in [("PC", 32), ("xdp_pc", 64)] {
                            successor.regs_mut().assign(
                                name(engine.shared, reg)?,
                                bv(dest, width),
                                engine.shared,
                            );
                        }
                        None
                    }
                    Err(reason) => Some(Outcome::Unresolved {
                        pc,
                        reason: reason.into(),
                    }),
                };
                out.push(NativeStep {
                    result: Ok((successor, step.clone(), outcome)),
                    output: branch.output.restricted(solver)?,
                    events: branch.events.clone(),
                });
                Ok(())
            },
        )?;
        if out.len() == before {
            return Err("target dispatch lost a feasible step".into());
        }
        spare -= out.len() - before - 1;
    }
    Ok(out)
}
