//! Static positions and actual occurrences have independent coverage.
//! Run these together because Isla task IDs are process-wide.
#[path = "common/assembly.rs"]
mod assembly;
#[path = "common/returns.rs"]
mod returns;
use std::collections::BTreeMap;

use isla_lib::executor::TaskId;
use sailspan::whole_model::{
    self, Architecture, Binding, Isa, Limits, Rv32Format, ebpf::xdp_binding, with_architecture,
};

type Rows = BTreeMap<(u64, usize, &'static str), usize>;

fn directory(
    arch: &Architecture,
    bytes: &[u8],
    binding: &Binding,
    limits: &Limits,
    x: Option<u64>,
) -> Rows {
    let mut pins = BTreeMap::from([("packet_length".into(), 1)]);
    if let Some(byte) = x {
        pins.insert("packet_0".into(), byte);
    }
    arch.with_sources(bytes, None, binding, limits, Some(&pins), |sources| {
        let tasks = sources.nodes().sources.len() + sources.nodes().migrations.len();
        let a = TaskId::fresh().as_usize();
        let plan = sources.build_graph();
        let b = TaskId::fresh().as_usize();
        assert_eq!(b - a - 1, tasks);
        let directory = &plan.program().sites;
        for (site, alternatives) in directory {
            assert!(!alternatives.is_empty());
            for arm in alternatives {
                let (exit, action) = plan.program().site_prefix(arm).unwrap();
                assert_eq!(site.pc, arm.choice.pc);
                assert_eq!((action.ordinal, action.kind), (site.ordinal, site.kind));
                assert!(action.prefix_definitions <= exit.definitions.len());
            }
        }
        let expected = directory.keys().copied().collect::<Vec<_>>();
        let inference = plan.infer()?.finish();
        assert_eq!(TaskId::fresh().as_usize(), b + 1);
        assert_eq!(
            expected,
            inference.trees.keys().copied().collect::<Vec<_>>()
        );
        assert_eq!(inference.pending.len(), usize::from(limits.max_steps < 5));
        assert!(inference.faults.is_empty());
        let stride = if binding.isa == Isa::Ebpf { 8 } else { 4 };
        Ok(inference
            .trees
            .iter()
            .map(|(k, t)| {
                assert_eq!(&inference.forest.query_site(*k), t);
                if t.leaves.is_empty() {
                    assert_eq!(t.pending, inference.pending);
                }
                (
                    ((k.pc - binding.code_base) / stride, k.ordinal, k.kind),
                    t.leaves.len(),
                )
            })
            .collect())
    })
    .unwrap()
}

#[test]
fn address_sources_determine_positions_before_any_execution_budget_or_byte_restriction()
-> Result<(), String> {
    for isa in [Isa::Ebpf, Isa::Rv32] {
        with_architecture(isa, |arch| {
            if isa == Isa::Ebpf {
                bounded_offsets(arch)?;
            }
            let code = match isa {
                Isa::Ebpf => assembly::xdp("r2=*(u32 *)(r1+0)\nr0=2\nr3=7\n*(u8 *)(r2+0)=r3\nexit"),
                Isa::Rv32 => assembly::assemble("lw a1,0(a0)\nli a0,2\nli t0,7\nsb t0,0(a1)\nret"),
            };
            let leaf = |raw: &[u8], l: &Limits, returns: &[u64]| match isa {
                Isa::Ebpf => xdp_binding(raw).unwrap().0,
                Isa::Rv32 => returns::leaf(
                    &Binding::rv32_raw("0".into(), Rv32Format::Im),
                    l,
                    raw,
                    returns,
                ),
            };
            for max_steps in [3, 4, 5] {
                let l = Limits {
                    packet_capacity: 1,
                    max_steps,
                    ..Default::default()
                };
                let b = leaf(&code, &l, &[16]);
                assert_eq!(
                    directory(arch, &code, &b, &l, None),
                    Rows::from([
                        ((0, 0, "context_read"), 1),
                        ((3, 0, "packet_write"), usize::from(max_steps >= 4)),
                        ((4, 0, "finish"), usize::from(max_steps >= 5))
                    ])
                );
            }

            // The store writes back the same value. It is still an event.
            let code = match isa {
                Isa::Ebpf => assembly::xdp(
                    "r2=*(u32 *)(r1+0)\nr3=*(u8 *)(r2+0)\nr0=2\nif r3==0 goto done\n*(u8 *)(r2+0)=r3\nexit\ndone:\nexit",
                ),
                Isa::Rv32 => assembly::assemble(
                    "lw a1,0(a0)\nlbu t0,0(a1)\nli a0,2\nbeqz t0,done\nsb t0,0(a1)\nret\ndone: ret",
                ),
            };
            let l = Limits {
                packet_capacity: 1,
                max_steps: 20,
                ..Default::default()
            };
            let b = leaf(&code, &l, &[20, 24]);
            for x in [Some(0), Some(23), None] {
                let positive = usize::from(x != Some(0));
                let zero = usize::from(x == Some(0) || x.is_none());
                assert_eq!(
                    directory(arch, &code, &b, &l, x),
                    Rows::from([
                        ((0, 0, "context_read"), 1),
                        ((1, 0, "packet_read"), 1),
                        ((4, 0, "packet_write"), positive),
                        ((5, 0, "finish"), positive),
                        ((6, 0, "finish"), zero),
                    ])
                );
            }
            Ok(())
        })?;
    }
    Ok(())
}

/// The same low bit can move the packet pointer or the private-frame
/// pointer. Propagate its enclosure across a control transfer too.
fn bounded_offsets(arch: &Architecture<'_>) -> Result<(), String> {
    let limits = Limits {
        packet_capacity: 2,
        ..Default::default()
    };
    for (base, delta, expected) in [
        (
            "r2=*(u32 *)(r1+0)",
            "+0",
            vec!["context_read", "context_read", "packet_write", "finish"],
        ),
        ("r2=r10", "-8", vec!["context_read", "finish"]),
    ] {
        let raw = assembly::xdp(&format!(
            "{base}\nr3=*(u8 *)(r1+8)\nr3&=1\nr2+=r3\ngoto store\nstore:r0=2\n*(u8 *)(r2{delta})=r0\nexit"
        ));
        let (binding, _) = xdp_binding(&raw)?;
        arch.with_sources(&raw, None, &binding, &limits, None, |s| {
            let p = s.build_graph();
            p.program().require_prepared()?;
            assert_eq!(
                p.program().sites.keys().map(|k| k.kind).collect::<Vec<_>>(),
                expected
            );
            Ok(())
        })?;
    }
    Ok(())
}
