//! The two inference commands and the native forest expose the same
//! confirmed sites. A pending suffix carries its own evidence.
#[allow(dead_code)]
#[path = "common/assembly.rs"]
mod assembly;
use sailspan::whole_model::{
    Limits,
    inference::{ObservationKey, analyze_xdp},
    tree_verification::ObservationIndex,
};
use serde_json::{Value, json};
use std::{fs, process::Command};

fn infer(dir: &std::path::Path, args: &[&str]) -> Value {
    let out = Command::new(env!("CARGO_BIN_EXE_sailspan"))
        .current_dir(dir)
        .arg("infer")
        .args(args)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    serde_json::from_slice(&out.stdout).unwrap()
}

#[allow(dead_code)]
mod common;

#[test]
fn one_call_row_retains_key_and_membership_roles_without_a_value_load() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::write(dir.join("lookup.o"), common::elf()).unwrap();
    let report = infer(dir, &["lookup.o", "--length", "32"]);
    let trees = report["trees"].as_array().unwrap();
    let rows: Vec<_> = trees.iter().filter(|t| t["pc"] == common::pc(26)).collect();
    let [call] = rows.as_slice() else {
        panic!("expected one call tree")
    };
    let sites = call["sites"].as_array().unwrap();
    let roles: Vec<_> = sites
        .iter()
        .map(|row| {
            let site = &row["site"];
            (
                site["ordinal"].as_u64().unwrap(),
                site["kind"].as_str().unwrap(),
            )
        })
        .collect();
    assert_eq!(
        roles,
        [(0, "helper_call"), (1, "packet_read"), (2, "map_lookup")]
    );
    assert_eq!(sites[2]["cases"], 16);
    assert_eq!(sites[2]["leaves"], 8);
    assert!(
        trees
            .iter()
            .any(|t| t["pc"] == common::pc(28) && t["site"]["kind"] == "map_read")
    );
    assert!(
        trees
            .iter()
            .any(|t| t["pc"] == common::pc(30) && t["site"]["kind"] == "map_write")
    );
}

#[test]
fn both_cli_forms_keep_a_skipped_exit_static_and_the_live_exit_nonempty() {
    let bytes = assembly::xdp("r0=2\ngoto done\nr0=3\nexit\ndone: exit");
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::write(dir.join("exits.o"), &bytes).unwrap();
    let job = |steps| {
        fs::write(
            dir.join("job.json"),
            json!({"left":{"program":"exits.o"},"packet_length":1,"max_steps":steps}).to_string(),
        )
        .unwrap();
        infer(dir, &["job.json"])["result"].clone()
    };
    let direct = infer(dir, &["exits.o", "--length", "1"]);
    let full = job(4);
    assert_eq!(direct["trees"], full["trees"]);
    let t = full["trees"].as_array().unwrap();
    assert_eq!(t.len(), 1);
    assert_eq!(t[0]["site"]["pc"], 32);
    assert_eq!(t[0]["leaves"], 1);
    assert_eq!(t[0]["cases"], 1);
    assert_eq!(t[0]["pending"], json!([]));
    assert_eq!(full["stops"], json!([]));
    for steps in [0, 1, 2] {
        let r = job(steps);
        assert_eq!(r["trees"], json!([]));
        assert_eq!(r["stops"].as_array().unwrap().len(), 1);
        assert!(r["stops"][0].as_str().unwrap().contains("step budget"));
    }
    for args in [
        &["infer", "missing.o", "--length", "1"][..],
        &["infer", "exits.o", "--length", "invalid"],
    ] {
        let error = Command::new(env!("CARGO_BIN_EXE_sailspan"))
            .current_dir(dir)
            .args(args)
            .output()
            .unwrap();
        assert!(!error.status.success() && error.stdout.is_empty() && !error.stderr.is_empty());
    }
}

#[test]
fn an_empty_direction_sequence_gives_one_leaf_and_its_reference_is_required() {
    let bytes = assembly::xdp("r0=2\nexit");
    let mut result = analyze_xdp(&bytes, &Limits::default(), None).unwrap();
    let site = ObservationKey {
        pc: 8,
        ordinal: 0,
        kind: "finish",
    };
    result.validate().unwrap();
    let t = &result.trees[&site];
    assert_eq!(t.leaves.len(), 1);
    assert_eq!(t.leaves[0].cases.len(), 1);
    let r = t.leaves[0].cases[0];
    assert!(result.forest.migration_history(r).unwrap().is_empty());
    let prefixes = result.instruction_prefix_trees().unwrap();
    assert_eq!(prefixes.len(), 1);
    let root = &prefixes[&site.pc].root;
    assert_eq!(root.entry, result.graph.entry);
    assert_ne!(root.entry, site.pc);
    assert!(std::ptr::eq(
        root.relation,
        result.forest.entry.as_deref().unwrap()
    ));
    assert!(root.node.branches.is_empty());
    assert_eq!(root.node.terminals.len(), 1);
    let leaf = &root.node.terminals[&site];
    assert_eq!(leaf.cases(), &[r]);
    assert!(leaf.resolve(r).unwrap().migrations.is_empty());
    let tree = result.trees.remove(&site).unwrap();
    assert!(result.validate().is_err());
    assert!(result.instruction_prefix_trees().is_err());
    for bad in 0..7 {
        let mut fake = tree.clone();
        match bad {
            0 => fake.leaves.clear(),
            1 => fake.leaves[0].cases.clear(),
            2 => fake.leaves[0].cases.push(r),
            3 => fake.leaves[0].cases[0].event += 1,
            4 => fake.leaves.push(tree.leaves[0].clone()),
            5 => fake.pending.push(0),
            _ => fake.leaves[0].history += 1,
        }
        result.trees.insert(site, fake);
        assert!(result.validate().is_err(), "accepted mutation {bad}");
        assert!(
            result.instruction_prefix_trees().is_err(),
            "built mutation {bad}"
        );
    }
    result.trees.insert(site, tree);
    result.validate().unwrap();
}

#[test]
fn no_confirmed_event_allows_an_empty_family_even_with_a_live_loop() {
    let bytes = assembly::xdp("loop: goto loop");
    let result = analyze_xdp(
        &bytes,
        &Limits {
            max_steps: 3,
            ..Default::default()
        },
        None,
    )
    .unwrap();
    assert!(result.trees.is_empty());
    assert!(result.instruction_prefix_trees().unwrap().is_empty());
    assert!(
        result
            .instruction_prefix_tree(result.graph.entry)
            .unwrap()
            .is_none()
    );
    assert!(result.forest.query_where(|_, _| true).is_none());
    assert_eq!(result.pending, [0]);
    assert!(result.forest.pending[0].detail.contains("step budget"));
    result.validate().unwrap();
}

#[test]
fn every_cli_row_keeps_the_forest_pending_indices_after_confirmed_reads() {
    let bytes = assembly::xdp("r2 = *(u32 *)(r1 + 0)\nr3 = *(u32 *)(r1 + 4)\nloop: goto loop");
    let limits = Limits {
        packet_capacity: 1,
        max_steps: 5,
        ..Limits::default()
    };
    let pins = std::collections::BTreeMap::from([("packet_length".into(), 1)]);
    let result = analyze_xdp(&bytes, &limits, Some(&pins)).unwrap();
    let forest = &result.forest;
    let expected = forest.instruction_trees();
    assert_eq!(expected.len(), 2);
    assert!(!forest.pending.is_empty());
    assert!(
        result
            .trees
            .keys()
            .all(|&site| forest.pending_for(site).is_empty())
    );

    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::write(dir.join("reads.o"), bytes).unwrap();
    let job = json!({"left":{"program":"reads.o"}, "packet_length":limits.packet_capacity, "max_steps":limits.max_steps});
    fs::write(dir.join("job.json"), job.to_string()).unwrap();
    let report = infer(dir, &["job.json"]);
    let rows = report["result"]["trees"].as_array().unwrap();
    assert_eq!(rows.len(), expected.len());
    for (row, (pc, tree)) in rows.iter().zip(expected) {
        assert_eq!(row["pc"], pc);
        assert_eq!(tree.pending, (0..forest.pending.len()).collect::<Vec<_>>());
        assert_eq!(row["pending"], json!(tree.pending));
    }
}
