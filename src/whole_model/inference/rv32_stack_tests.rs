//! Exercise both XDP stack policies on the same checked, unmodified image.
use super::*;
use crate::whole_model::{Binding, Rv32Format, Value, bv, name};

#[test]
fn dirty_interval_precedes_stack_initialization() -> Result<(), String> {
    // lbu a0,-1(sp); jal zero,0. The sentinel must never be reached.
    let code = [0xfff14503u32, 0x0000006f].map(u32::to_le_bytes).concat();
    let b = Binding::rv32_raw("0".into(), Rv32Format::Imc);
    let limits = Limits {
        packet_capacity: 1,
        max_steps: 3,
        ..Default::default()
    };
    let image = checked_image(&code, &b, &limits, None)?;
    for dirty in [false, true] {
        with_initial(
            &image,
            &b,
            &limits,
            None,
            |shared, original, isa, pc, mut state, bodies| {
                state.frame.regs_mut().assign(
                    name(shared, "xdp_check_stack_initialization")?,
                    Value::Bool(true),
                    shared,
                );
                if dirty {
                    state.frame.regs_mut().assign(
                        name(shared, "rv32_dirty_stack_top")?,
                        bv(b.stack_top, 64),
                        shared,
                    );
                }
                from_entry(
                    &image,
                    &b,
                    &limits,
                    None,
                    shared,
                    original,
                    isa,
                    pc,
                    state,
                    bodies,
                    |exec| {
                        let trial = exec.compile()?.build_graph().infer()?;
                        let f = trial.forest();
                        assert!(
                            f.instances
                                .iter()
                                .all(|n| n.accesses.is_empty() && n.observations.is_empty())
                        );
                        let faults = f
                            .instances
                            .iter()
                            .filter_map(|n| n.fault.as_ref().map(|v| v.kind))
                            .collect::<Vec<_>>();
                        if dirty {
                            assert!(faults.is_empty());
                            assert_eq!(f.pending.len(), 1);
                            assert_eq!(f.pending[0].location, 0);
                        } else {
                            assert!(
                                f.pending.is_empty(),
                                "{:?}",
                                f.pending.iter().map(|p| &p.detail).collect::<Vec<_>>()
                            );
                            assert_eq!(faults, ["runtime_uninitialized_stack"]);
                        }
                        Ok(())
                    },
                )
            },
        )?;
    }
    Ok(())
}
