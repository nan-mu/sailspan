//! A single test owns the process-wide Isla task counter.
#[path = "common/assembly.rs"]
mod assembly;
#[path = "common/returns.rs"]
mod returns;
use isla_lib::executor::TaskId;
use sailspan::whole_model::{self, Binding, Limits, Rv32Format, ebpf::xdp_binding, inference};

#[test]
fn skipped_source_and_exit_are_prepared_before_the_first_arrival() {
    let ebpf = assembly::xdp("r0=2\ngoto tail\nr0=3\nexit\ntail:\nexit");
    let (binding, _) = xdp_binding(&ebpf).unwrap();
    let rv = assembly::assemble("li a0,2\nj tail\nli a0,3\nret\ntail:\nret");
    let limits = Limits {
        packet_capacity: 1,
        ..Default::default()
    };
    let rv_binding = returns::leaf(
        &Binding::rv32_raw("0".into(), Rv32Format::Im),
        &limits,
        &rv,
        &[12, 16],
    );
    for (image, binding, stride) in [(&ebpf, &binding, 8), (&rv, &rv_binding, 4)] {
        inference::with_sources(image, None, binding, &limits, None, |src| {
            let n = src.nodes().sources.len() + src.nodes().migrations.len();
            let plan = src.build_graph();
            assert_eq!(n, 4);
            plan.program().require_prepared()?;
            for step in plan
                .program()
                .sources
                .values()
                .flat_map(|s| &s.factors)
                .chain(plan.program().migrations.values())
            {
                let relation = step.relation.as_ref().expect("every static step");
                assert!(relation.cases.values().any(|case| !case.exits.is_empty()));
            }
            let before = TaskId::fresh().as_usize();
            let complete = plan.infer()?.finish();
            assert_eq!(TaskId::fresh().as_usize(), before + 1);
            assert!(complete.pending.is_empty() && complete.faults.is_empty());
            let sites = complete
                .trees
                .iter()
                .map(|(k, t)| {
                    assert_eq!(t, &complete.forest.query_site(*k).unwrap());
                    assert!(t.pending.is_empty());
                    ((k.pc - binding.code_base) / stride, k.kind, t.leaves.len())
                })
                .collect::<Vec<_>>();
            assert_eq!(sites, [(4, "finish", 1)]);
            let dead = inference::ObservationKey {
                pc: binding.code_base + 3 * stride,
                ordinal: 0,
                kind: "finish",
            };
            assert!(complete.forest.program.sites.contains_key(&dead));
            assert!(complete.graph.demands.queries.contains_key(&dead));
            assert!(complete.forest.query_site(dead).is_none());
            assert!(complete.forest.pending_for(dead).is_empty());
            Ok(())
        })
        .unwrap();
    }
}
