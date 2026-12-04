use serde_json::{Value, json};
use std::{fs, path::Path, process::Command};

fn side(object: &str, entry: &str) -> Value {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    json!({
        "program": root.join("tests/fixtures").join(object),
        "model": root.join("model/ebpf-xdp.ir"),
        "binding": {"isa": "ebpf", "entry":entry}
    })
}

fn run(left: Value, right: Value, contract: Value, verdict: &str) -> Value {
    let dir = tempfile::tempdir().unwrap();
    let manifest = dir.path().join("pair.json");
    fs::write(
        &manifest,
        json!({"left":left,"right":right,"contract":contract,"observation":"packet_delivery"})
            .to_string(),
    )
    .unwrap();
    let call = |command: &str, report: Option<&Path>| {
        let mut cli = Command::new(env!("CARGO_BIN_EXE_sailspan"));
        cli.arg(command).arg(&manifest);
        if let Some(report) = report {
            cli.arg(report);
        }
        cli.output().unwrap()
    };
    let parse = |output: std::process::Output| -> Value {
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        serde_json::from_slice(&output.stdout).unwrap()
    };
    let report = parse(call("verify", None));
    assert_eq!(
        report["result"]["verdict"], verdict,
        "{}",
        report["result"]["obligations"]
    );
    if verdict == "different" {
        let witness = dir.path().join("witness.json");
        fs::write(&witness, report.to_string()).unwrap();
        let replay = parse(call("replay", Some(&witness)));
        assert_eq!(
            replay["result"]["counterexample"],
            report["result"]["counterexample"]
        );
        assert_eq!(
            parse(call("check-certificate", Some(&witness)))["checked"],
            true
        );

        // The projected delivery remains correct, but raw evidence must also
        // match the fresh execution.
        let mut forged = report.clone();
        forged["raw_witness"]["left"][0]["fields"]["value"] = json!("#x00000000000000ff");
        fs::write(&witness, forged.to_string()).unwrap();
        for command in ["replay", "check-certificate"] {
            assert!(!call(command, Some(&witness)).status.success());
        }
    }
    report
}

#[test]
fn independent_writes_and_restoration_preserve_delivery() {
    let object = "xdp/actions.o";
    for (left, right) in [("ordered", "reversed"), ("restore", "pass")] {
        run(
            side(object, left),
            side(object, right),
            json!({"max_packet_length":2}),
            "equivalent",
        );
    }
}

#[test]
fn symbolic_alias_and_consumed_read_change_delivered_bytes() {
    let object = "upstream_xdp/packet_delivery.o";
    // Byte 2 chooses whether the second address overlaps packet[0].
    let ordered = side(object, "forward");
    let reversed = side(object, "reverse");
    run(
        ordered.clone(),
        reversed.clone(),
        json!({"min_packet_length":3,"max_packet_length":3,"fixed_bytes":{"2":1}}),
        "equivalent",
    );
    let report = run(
        ordered,
        reversed,
        json!({"min_packet_length":3,"max_packet_length":3}),
        "different",
    );
    let witness = &report["result"]["counterexample"];
    assert_eq!(witness["left"][0]["fields"]["packet_0"], "#x02");
    assert_eq!(witness["right"][0]["fields"]["packet_0"], "#x01");
    assert_eq!(report["raw_witness"]["left"][0]["kind"], "packet_write");

    let report = run(
        side(object, "dependent"),
        side(object, "independent"),
        json!({"min_packet_length":2,"max_packet_length":2}),
        "different",
    );
    let witness = &report["result"]["counterexample"];
    assert_eq!(witness["left"][0]["fields"]["packet_1"], "#x01");
    assert_eq!(witness["right"][0]["fields"]["packet_1"], "#x02");
}

#[test]
fn unclassified_fault_prefix_is_reported_as_open() {
    let object = "upstream_xdp/packet_delivery.o";
    let report = run(
        side(object, "fault"),
        side(object, "fault"),
        json!({"min_packet_length":1,"max_packet_length":1}),
        "undecided",
    );
    let obligations = report["result"]["obligations"].as_array().unwrap();
    assert!(obligations.iter().any(|obligation| {
        obligation["detail"]
            .as_str()
            .unwrap()
            .contains("runtime_packet_bounds")
    }));
}

#[test]
fn helper_lookup_requires_its_own_observation_rule() {
    let mut lookup = side("whole_state/programs.o", "helper_pass");
    lookup["binding"]["map"] = json!({
        "symbol":"counters","handle":0x6000,"values_base":0x8000
    });
    let report = run(
        lookup.clone(),
        lookup,
        json!({
            "max_packet_length": 2,
            "map":{"id":7,"kind":"array","entries":2,"value_bytes":4}
        }),
        "undecided",
    );
    assert!(
        report["result"]["obligations"]
            .as_array()
            .unwrap()
            .iter()
            .any(|obligation| obligation["detail"]
                .as_str()
                .unwrap()
                .contains("helper_call")),
        "{report}",
    );
}

#[test]
fn a_symbolic_action_can_prove_delivery() {
    let object = "upstream_xdp/packet_delivery.o";
    // Both action codes pass the packet to an observable consumer.
    let side = side(object, "symbolic_action");
    run(
        side.clone(),
        side,
        json!({"min_packet_length":1, "max_packet_length":1}),
        "equivalent",
    );
}
