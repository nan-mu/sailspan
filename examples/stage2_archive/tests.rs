use super::*;

#[test]
fn isolated_joint_runs_require_a_single_explicit_grant() {
    let grant = "--isolated-map".to_string();
    assert_eq!(joint_options(&[]).unwrap().maps, None);
    assert_eq!(
        joint_options(std::slice::from_ref(&grant)).unwrap().maps,
        Some(MapIsolation::EXCLUSIVE)
    );
    assert!(joint_options(&[grant.clone(), grant]).is_err());
    assert!(joint_options(&["--other".into()]).is_err());
}

#[test]
fn archive_counts_general_transfers_separately() {
    let plan = |blocks: Vec<Value>| {
        json!({
            "swaps": [[], []],
            "steps": blocks.into_iter().map(|block| json!({"block":block})).collect::<Vec<_>>(),
        })
    };
    let old = plan(vec![
        json!("Keep"),
        json!({"Packet16":{}}),
        json!({"Counter32":{}}),
    ]);
    let mut original = summary::Transfers::default();
    assert_eq!(
        original.moves(std::slice::from_ref(&old)).unwrap(),
        (0, 1, 1)
    );
    assert_eq!(
        original.columns("pair\nold\n".into()).unwrap(),
        "pair\nold\n"
    );
    let mut transfers = summary::Transfers::default();
    transfers.moves(&[old]).unwrap();
    let new = plan(vec![
        json!({"PacketBytes":{}}),
        json!({"MapBytes":{}}),
        json!({"MapBytes":{}}),
    ]);
    assert_eq!(transfers.moves(&[new]).unwrap(), (0, 0, 0));
    assert_eq!(
        transfers.columns("pair\nold\nnew\n".into()).unwrap(),
        "pair,packet_bytes,map_bytes\nold,0,0\nnew,1,2\n"
    );
}

// Preserve two independently authenticated machines. Only the left ELF
// changes; every outer-return grant stays with the image it certifies.
#[test]
#[ignore = "requires SAILSPAN_STAGE2_HOST with the original network artifacts"]
fn real_marker_difference_despite_identical_tx_action() -> Result<()> {
    let root = std::path::PathBuf::from(
        env::var_os("SAILSPAN_STAGE2_HOST").context("missing host inputs")?,
    );
    let a = prepare(&root, "case_mark-ebpf", Domain::Range)?;
    let pins = &a.contract.fixed_inputs;
    let left = infer(&a.a, None, &a.left, &a.limits, pins).map_err(anyhow::Error::msg)?;
    for mode in ["ebpf", "jit", "llvm-aot"] {
        let b = prepare(&root, &format!("case_swap-{mode}"), Domain::Range)?;
        ensure!(
            a.metadata["limits"] == b.metadata["limits"]
                && a.metadata["length"] == b.metadata["length"]
        );
        let right =
            infer(&b.b, Some(&b.layout), &b.right, &b.limits, pins).map_err(anyhow::Error::msg)?;
        let report = joint::analyze(&left, &right, &a.contract);
        let mut saved = serde_json::to_value(&report)?;
        joint::replay(&left, &right, &a.contract, &saved).map_err(anyhow::Error::msg)?;
        assert_eq!(
            report.decision,
            joint::Decision::Partial,
            "{mode} {:?}",
            report.reason
        );
        let relation = report.relation.as_ref().unwrap();
        let trace = report.refinement.as_ref().unwrap();
        assert_eq!(trace.verdict, tree_verification::paired::Verdict::Review);
        let blocked = trace
            .no_plan
            .as_ref()
            .context("missing all-peer packet refutation")?;
        assert!(blocked.from_left);
        let [diff] = blocked.against.as_slice() else {
            bail!("expected one peer")
        };
        assert_eq!(
            (diff.write, diff.address, diff.value, diff.counts),
            (true, 77, 1, [1, 0])
        );
        assert!(report.shared.is_none());
        let sample = &trace.samples[blocked.sample];
        let mut sites = Vec::new();
        for s in 0..2 {
            let [terminal] = sample.terminals[s].as_slice() else {
                bail!("ambiguous history")
            };
            assert_eq!(sample.events[s][terminal].fields["action"], 3);
            let mut markers = sample.events[s].iter().filter(|(id, e)| {
                report.cases[s][**id].kind == "packet_write" && e.fields["offset"] == 77
            });
            let (&id, event) = markers.next().context("no marker")?;
            ensure!(markers.next().is_none());
            assert_eq!(event.fields["width"], 1);
            assert_eq!(event.fields["value"], 1 + s as u64);
            let key = report.cases[s][id];
            let unmatched: Vec<_> = relation.directories[s]
                .roles
                .iter()
                .filter(|t| {
                    t.role.kind == "packet_write" && t.vote == tree_verification::Verdict::Different
                })
                .map(|t| t.role)
                .collect();
            assert_eq!(unmatched, [key]);
            sites.push(key);
        }
        let (n, witness) = relation
            .rejected
            .iter()
            .enumerate()
            .find(|(_, failure)| failure.edge.as_slice() == sites)
            .context("missing V8 rejection")?;
        assert_eq!(witness.against.len(), 1);
        assert_eq!(witness.against[0][1], 0);
        assert_eq!(sample.terminals, [vec![blocked.terminal], vec![diff.peer]]);
        println!(
            "{mode} marker PCs {} and {}, offset 77, values 1 and 2, action 3",
            sites[0].pc, sites[1].pc
        );
        saved["refinement"]["no_plan"]["against"][0]["value"] = json!(2);
        assert!(joint::replay(&left, &right, &a.contract, &saved).is_err());
        saved["refinement"]["no_plan"]["against"][0]["value"] = json!(1);
        saved["relation"]["rejected"][n]["against"][0][1] = json!(1);
        assert!(joint::replay(&left, &right, &a.contract, &saved).is_err());
    }
    Ok(())
}
