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
        let edges = sources.nodes().predecessors.clone();
        let plan = sources.build_graph();
        assert_eq!(edges, plan.graph().predecessors);
        let b = TaskId::fresh().as_usize();
        assert_eq!(b - a - 1, tasks);
        let directory = &plan.program().sites;
        assert!(
            plan.program()
                .observations()
                .map(|s| s.site)
                .eq(directory.keys().copied())
        );
        for s in plan.program().observations() {
            for a in &directory[&s.site] {
                let d = &s.direct[&a.choice];
                let (exit, action) = plan.program().site_prefix(a).unwrap();
                assert_eq!(
                    d.at.definitions(exit).unwrap().len(),
                    action.prefix_definitions
                );
                assert_eq!(d.at.event, action.event);
                if s.site.kind == "packet_write" {
                    let req = d.at.storage(exit).unwrap();
                    assert!(req.write);
                    assert_ne!(req.before, req.version);
                    assert_eq!(d.at.written, 255);
                }
            }
        }
        for (site, alternatives) in directory {
            assert!(!alternatives.is_empty());
            for arm in alternatives {
                let (exit, action) = plan.program().site_prefix(arm).unwrap();
                assert_eq!(site.pc, arm.choice.pc);
                assert_eq!((action.ordinal, action.kind), (site.ordinal, site.kind));
                assert!(action.prefix_definitions <= exit.definitions().len());
            }
        }
        let stride = if binding.isa == Isa::Ebpf { 8 } else { 4 };
        assert!(directory.keys().eq(plan.graph().demands.queries.keys()));
        let static_sites = directory
            .keys()
            .map(|k| ((k.pc - binding.code_base) / stride, k.kind))
            .collect::<Vec<_>>();
        let expected = if limits.max_steps <= 5 {
            vec![(0, "context_read"), (3, "packet_write"), (4, "finish")]
        } else {
            vec![
                (0, "context_read"),
                (1, "packet_read"),
                (4, "packet_write"),
                (5, "finish"),
                (6, "finish"),
            ]
        };
        assert_eq!(static_sites, expected);
        let inference = plan.infer()?.finish();
        assert_eq!(TaskId::fresh().as_usize(), b + 1);
        let occurrences = inference
            .forest
            .instances
            .iter()
            .flat_map(|n| n.observations.iter())
            .map(|o| o.observation_key())
            .collect::<std::collections::BTreeSet<_>>();
        assert!(inference.trees.keys().copied().eq(occurrences));
        assert_eq!(inference.pending.len(), usize::from(limits.max_steps < 5));
        assert!(inference.faults.is_empty());
        for &k in inference.forest.program.sites.keys() {
            if !inference.trees.contains_key(&k) {
                assert!(inference.forest.query_site(k).is_none());
                assert_eq!(inference.forest.pending_for(k), inference.pending);
            }
        }
        Ok(inference
            .trees
            .iter()
            .map(|(k, t)| {
                assert_eq!(&inference.forest.query_site(*k).unwrap(), t);
                assert!(!t.leaves.is_empty());
                assert!(t.leaves.iter().all(|l| !l.cases.is_empty()));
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
                let mut actual = Rows::from([((0, 0, "context_read"), 1)]);
                if max_steps >= 4 {
                    actual.insert((3, 0, "packet_write"), 1);
                }
                if max_steps >= 5 {
                    actual.insert((4, 0, "finish"), 1);
                }
                assert_eq!(directory(arch, &code, &b, &l, None), actual);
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
                let mut actual =
                    Rows::from([((0, 0, "context_read"), 1), ((1, 0, "packet_read"), 1)]);
                if x != Some(0) {
                    actual.insert((4, 0, "packet_write"), 1);
                    actual.insert((5, 0, "finish"), 1);
                }
                if x == Some(0) || x.is_none() {
                    actual.insert((6, 0, "finish"), 1);
                }
                assert_eq!(directory(arch, &code, &b, &l, x), actual);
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
