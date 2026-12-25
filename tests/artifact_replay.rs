//! Reports are bound to actual programs, their layout and the joint input domain.
#[path = "common/assembly.rs"]
mod assembly;
use assembly::{assemble, xdp};
use serde_json::{Value, json};
use std::{
    fs,
    path::Path,
    process::{Command, Output},
};

fn run(dir: &Path, command: &str, manifest: &Value, saved: Option<&Value>) -> Output {
    with_flags(dir, command, manifest, saved, &[])
}

fn with_flags(
    dir: &Path,
    command: &str,
    manifest: &Value,
    saved: Option<&Value>,
    flags: &[&str],
) -> Output {
    fs::write(dir.join("pair.json"), manifest.to_string()).unwrap();
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_sailspan"));
    cmd.current_dir(dir).args([command, "pair.json"]);
    if let Some(report) = saved {
        fs::write(dir.join("report.json"), report.to_string()).unwrap();
        cmd.arg("report.json");
    }
    cmd.args(flags).output().unwrap()
}

fn report(output: Output) -> Value {
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    serde_json::from_slice(&output.stdout).unwrap()
}

fn pair(dir: &Path, left: &str, right: &str) -> Value {
    fs::write(dir.join("left.o"), xdp(left)).unwrap();
    fs::write(dir.join("right.o"), xdp(right)).unwrap();
    json!({"left":{"program":"left.o"},
     "right":{"program":"right.o"},
     "packet_length":1})
}

fn check(dir: &Path, manifest: &Value, verdict: &str) -> Value {
    let value = report(run(dir, "compare", manifest, None));
    assert_eq!(value["result"]["verdict"], verdict, "{value}");
    let out = run(dir, "replay", manifest, Some(&value));
    if verdict == "Unknown" {
        assert!(!out.status.success());
    } else {
        let ack = report(out);
        assert_eq!(ack["checked"], true);
        assert_eq!(ack["verdict"], verdict);
    }
    value
}

fn rejects(dir: &Path, manifest: &Value, saved: &Value) {
    let out = run(dir, "replay", manifest, Some(saved));
    assert!(!out.status.success() && out.stdout.is_empty(), "{out:?}");
}

#[test]
fn a_fresh_comparison_checks_presence_and_binds_the_files() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let read = "r5 = *(u32 *)(r1 + 0)\nr0 = 2\nexit";
    let plain = pair(dir, "r0 = 2\nexit", read);
    let diff = check(dir, &plain, "Different");
    let row = &diff["result"]["witnesses"][0];
    assert_eq!(row["refutation"], "MissingKind");
    assert_eq!(row["left"], json!([]));
    assert_eq!(row["right"][0]["site"]["kind"], "context_read");
    assert_eq!(row["first_divergence"], 0);
    for (key, replacement) in [
        ("/left/machine_sha256", json!("fake")),
        ("/right/model_sha256", json!("fake")),
        ("/right/layout_sha256", json!("fake")),
        ("/right/binding/ctx_base", json!(0)),
        ("/result/left/counts/total", json!(123)),
        ("/result/left/trees/0/family", json!(9876)),
        ("/result/families/0/cuts", json!([9999])),
        ("/result/families/0/separated_pairs", json!(9999)),
        ("/result/witnesses/0/first_divergence", json!(9)),
        ("/result/witnesses/0/right/0/fields/offset", json!(8)),
        ("/result/witnesses", json!([])),
        ("/result/inputs", json!([])),
        ("/result/witnesses/0/input_index", json!(1)),
        ("/result/witnesses/0/input_index", json!(-1)),
        ("/result/witnesses/0/input_index", json!("0")),
        ("/result/inputs/0/packet_length", json!(0)),
        ("/result/inputs/0/packet_0", json!(256)),
        ("/result/verdict", json!("Equivalent")),
    ] {
        let mut changed = diff.clone();
        *changed.pointer_mut(key).unwrap() = replacement;
        rejects(dir, &plain, &changed);
    }
    let mut duplicated = diff.clone();
    duplicated["result"]["inputs"]
        .as_array_mut()
        .unwrap()
        .push(diff["result"]["inputs"][0].clone());
    rejects(dir, &plain, &duplicated);
    duplicated["result"]["witnesses"][0]["input_index"] = json!(1);
    rejects(dir, &plain, &duplicated);
    let mut restricted = plain.clone();
    restricted["fixed_inputs"] = json!({"packet_0":diff["result"]["inputs"][0]["packet_0"]});
    rejects(dir, &restricted, &diff);
    let mut short = plain.clone();
    short["max_steps"] = json!(1);
    check(dir, &short, "Unknown");
    rejects(dir, &short, &diff);
    let both = pair(dir, "r6 = *(u32 *)(r1 + 0)\nr0 = 2\nexit", read);
    let eq = check(dir, &both, "Equivalent");
    let mut forged = eq.clone();
    forged["result"]["families"][0]["cuts"] = json!([0, 100]);
    rejects(dir, &both, &forged);
    let mut forged = eq.clone();
    forged["result"] = diff["result"].clone();
    rejects(dir, &both, &forged);
    // Change a dead destination register. The observations still agree,
    // but the old digest must fail even for an equivalent replacement.
    fs::write(
        dir.join("right.o"),
        xdp("r4 = *(u32 *)(r1 + 0)\nr0 = 2\nexit"),
    )
    .unwrap();
    rejects(dir, &both, &eq);
    check(dir, &both, "Equivalent");
    let mut injected = both.clone();
    injected["right"]["model"] = json!("ebpf-typed-xdp.ir");
    assert!(!run(dir, "compare", &injected, None).status.success());
    rejects(dir, &injected, &eq);
}

#[test]
fn split_private_storage_and_split_shared_reads_have_different_contracts() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let storage = "r6 = *(u32 *)(r1 + 0)\n*(u64 *)(r10 - 8) = r6\nr6 = *(u64 *)(r10 - 8)";
    let split = "r5 = *(u32 *)(r1 + 0)\n*(u32 *)(r10 - 8) = r5\n*(u32 *)(r10 - 4) = 0\nr5 = *(u32 *)(r10 - 8)\nr4 = *(u32 *)(r10 - 4)";
    let private = pair(
        dir,
        &format!("{storage}\nr0 = 2\nexit"),
        &format!("{split}\nr0 = 2\nexit"),
    );
    check(dir, &private, "Equivalent");
    let shared = pair(
        dir,
        &format!("{storage}\nr0 = *(u64 *)(r1 + 8)\nr0 = 2\nexit"),
        &format!("{split}\nr5 = *(u32 *)(r1 + 8)\nr4 = *(u32 *)(r1 + 12)\nr0 = 2\nexit"),
    );
    let split_report = check(dir, &shared, "Different");
    let result = &split_report["result"];
    assert_eq!(result["left"]["counts"]["different"], 1);
    assert_eq!(result["right"]["counts"]["different"], 2);
    assert!(
        result["witnesses"]
            .as_array()
            .unwrap()
            .iter()
            .any(|w| w["left"][0]["fields"]["width"] == 8 && w["right"][0]["fields"]["width"] == 4)
    );
}

#[test]
fn incomplete_analysis_distinguishes_a_future_return_from_an_observed_one() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let mut manifest = pair(dir, "r0 = 2\nexit", "r0 = 2\nexit");
    manifest["max_steps"] = json!(1);
    let compared = check(dir, &manifest, "Unknown");
    for side in ["left", "right"] {
        let result = &compared["result"][side];
        assert_eq!(result["counts"]["complete"], false);
        assert_eq!(result["percentages"], Value::Null);
        let infer = json!({"packet_length":1, "left":manifest[side], "max_steps":1});
        let single = report(run(dir, "infer", &infer, None));
        assert_eq!(single["result"]["stops"].as_array().unwrap().len(), 1);
        for index in [&single["result"], result] {
            assert_eq!(index["trees"], json!([]));
        }
    }
}

#[test]
fn untrusted_return_never_yields_a_comparison_or_a_partial_index() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(
        dir.join("raw.bin"),
        assemble(".option rvc\nc.li a0,2\nc.jr ra"),
    )
    .unwrap();
    fs::write(dir.join("left.o"), xdp("r0 = 2\nexit")).unwrap();
    let raw = json!({"program":"raw.bin","binding":{"isa":"rv32","entry":"0","rv32":{"mode":"raw","format":"rv32imc-le"}}});
    for (command, job) in [
        ("infer", json!({"packet_length":1,"left":raw})),
        (
            "compare",
            json!({"packet_length":1,"left":{"program":"left.o"},"right":raw}),
        ),
    ] {
        let out = run(dir, command, &job, None);
        assert!(!out.status.success() && out.stdout.is_empty());
        let msg = String::from_utf8(out.stderr).unwrap();
        assert!(msg.contains("offset 2 (pc 0x2): C_JR"), "{msg}");
    }
}

#[test]
fn contiguous_plans_require_replayable_complete_evidence() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let program = "r0 = 2\nexit";
    let job = pair(dir, program, program);
    let proof = report(run(dir, "groups", &job, None));
    assert_eq!(proof["result"]["verdict"], "Conditional", "{proof}");
    assert_eq!(
        report(run(dir, "replay-groups", &job, Some(&proof)))["checked"],
        true
    );
    for path in [
        "/result/pairs/0/edges",
        "/result/pairs",
        "/result/terminals/1",
        "/result/cases/0",
        "/left/machine_sha256",
    ] {
        let mut corrupted = proof.clone();
        *corrupted.pointer_mut(path).unwrap() = json!([]);
        assert!(
            !run(dir, "replay-groups", &job, Some(&corrupted))
                .status
                .success(),
            "{path}"
        );
    }
    let other = pair(dir, program, "r0 = 1\nexit");
    let pending = report(run(dir, "groups", &other, None));
    assert_eq!(pending["result"]["verdict"], "Review");
    assert!(
        !run(dir, "replay-groups", &other, Some(&pending))
            .status
            .success()
    );
    assert!(
        !run(dir, "replay-groups", &other, Some(&proof))
            .status
            .success()
    );
}

#[test]
fn fixed_replay_binds_the_exact_supplied_relation() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let job = pair(dir, "r0 = 2\nexit", "r0 = 2\nexit");
    let v = report(run(dir, "groups", &job, None));
    let cases = &v["result"]["cases"];
    let relation = json!([[cases[0][0], cases[1][0]]]);
    fs::write(dir.join("edges.json"), relation.to_string()).unwrap();
    let invoke = |cmd: &str| {
        let mut p = Command::new(env!("CARGO_BIN_EXE_sailspan"));
        p.current_dir(dir).args([cmd, "pair.json", "edges.json"]);
        if cmd.starts_with("replay") {
            p.arg("fixed.json");
        }
        p.output().unwrap()
    };
    let proof = report(invoke("fixed-joint"));
    assert_eq!(proof["result"]["verdict"], "Conditional", "{proof}");
    assert_eq!(proof["result"]["fixed"], relation);
    fs::write(dir.join("fixed.json"), proof.to_string()).unwrap();
    assert_eq!(report(invoke("replay-fixed-joint"))["checked"], true);
    fs::write(dir.join("edges.json"), "[]").unwrap();
    assert!(!invoke("replay-fixed-joint").status.success());
    assert!(
        !run(dir, "replay-groups", &job, Some(&proof))
            .status
            .success()
    );
}

#[test]
fn packet_transfers_and_map_options_require_explicit_replay() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let header = "r2 = *(u32 *)(r1 + 0)\nr3 = *(u32 *)(r1 + 4)";
    let wide = format!("{header}\nr4 = 67305985\n*(u32 *)(r2 + 0) = r4\nr0 = 2\nexit");
    let mut bytes = header.to_string();
    for i in 0..4 {
        bytes.push_str(&format!("\nr4 = {}\n*(u8 *)(r2 + {i}) = r4", i + 1));
    }
    bytes.push_str("\nr0 = 2\nexit");
    let mut job = pair(dir, &wide, &bytes);
    job["packet_length"] = json!(4);
    let joint = report(run(dir, "match", &job, None));
    let plan = &joint["result"]["refinement"]["plans"][0];
    assert_eq!(
        plan["steps"][0]["block"],
        json!({"PacketBytes": {"wide_left": true, "width": 4, "write": true}})
    );
    let receipt = report(run(dir, "replay-match", &job, Some(&joint)));
    assert_eq!(receipt["projection"], "joint-observations-v6");
    assert_eq!(receipt["shared"], "Conditional");
    let mut old = joint.clone();
    old["result"]["projection"] = json!("joint-observations-v5");
    assert!(!run(dir, "replay-match", &job, Some(&old)).status.success());
    // With the v5 alphabet this input had equal byte counts but no
    // way to consume the store. Preserve its original inconclusive result.
    old["result"].as_object_mut().unwrap().remove("shared");
    let legacy = &mut old["result"]["refinement"];
    legacy["verdict"] = json!("Review");
    legacy["plans"] = json!([]);
    legacy["reason"] = json!(format!(
        "no certified plan for side 0 terminal {}",
        plan["terminals"][0]
    ));
    let receipt = report(run(dir, "replay-match", &job, Some(&old)));
    assert_eq!(receipt["projection"], "joint-observations-v5");
    assert_eq!(receipt["refinement"], "Review");
    let flags = ["--packet-bytes"];
    let mut report_v2 = report(with_flags(dir, "groups", &job, None, &flags));
    assert_eq!(
        report_v2["result"]["projection"],
        "ordered-contiguous-groups-v2"
    );
    assert_eq!(report_v2["result"]["verdict"], "Conditional", "{report_v2}");
    assert!(
        report_v2["result"]["pairs"]
            .to_string()
            .contains("PacketBytes")
    );
    assert_eq!(
        report(with_flags(
            dir,
            "replay-groups",
            &job,
            Some(&report_v2),
            &flags
        ))["checked"],
        true
    );
    assert!(
        !run(dir, "replay-groups", &job, Some(&report_v2))
            .status
            .success()
    );
    report_v2["result"]["pairs"][0]["edges"][0]["block"]["PacketBytes"]["width"] = json!(2);
    assert!(
        !with_flags(dir, "replay-groups", &job, Some(&report_v2), &flags)
            .status
            .success()
    );

    let flags = ["--partition-writes", "--isolated-map"];
    let mut proof = report(with_flags(dir, "effects", &job, None, &flags));
    assert_eq!(proof["result"]["verdict"], "Equivalent", "{proof}");
    assert_eq!(
        report(with_flags(
            dir,
            "replay-effects",
            &job,
            Some(&proof),
            &flags
        ))["checked"],
        true
    );
    for subset in [&flags[0..1], &flags[1..2]] {
        assert!(
            !with_flags(dir, "replay-effects", &job, Some(&proof), subset)
                .status
                .success()
        );
    }
    proof["result"]["map_refinement"]["grant"]["exclusive_storage"] = json!(false);
    assert!(
        !with_flags(dir, "replay-effects", &job, Some(&proof), &flags)
            .status
            .success()
    );
    assert!(
        !with_flags(
            dir,
            "effects",
            &job,
            None,
            &["--isolated-map", "--isolated-map"]
        )
        .status
        .success()
    );
}

#[test]
fn guarded_native_offset_covers_both_arms_and_replays_the_second_arm_difference() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let start = "r2 = *(u32 *)(r1 + 0)\nr3 = *(u32 *)(r1 + 4)\nr4 = *(u8 *)(r2 + 0)\nr4 &= 1";
    let dynamic = format!("{start}\nr2 += r4\nr5 = 42\n*(u8 *)(r2 + 0) = r5\nr0 = 2\nexit");
    for value in [42, 43] {
        let branches = format!(
            "{start}\nif r4 == 0 goto even\nr5 = {value}\n*(u8 *)(r2 + 1) = r5\ngoto done\neven:\nr5 = 42\n*(u8 *)(r2 + 0) = r5\ndone:\nr0 = 2\nexit"
        );
        let mut job = pair(dir, &dynamic, &branches);
        job["packet_length"] = json!(2);
        let flags = ["--partition-writes"];
        let mut proof = report(with_flags(dir, "effects", &job, None, &flags));
        let result = &proof["result"];
        assert_eq!(
            result["verdict"],
            if value == 42 {
                "Equivalent"
            } else {
                "Different"
            },
            "{result}"
        );
        assert_eq!(
            result["packet_partitions"][0][0]["alternatives"]
                .as_array()
                .unwrap()
                .len(),
            2,
            "{result}"
        );
        if value == 43 {
            assert_eq!(result["inputs"][0]["packet_0"].as_u64().unwrap() & 1, 1);
            assert_eq!(
                result["witness"]["mismatch_kind"]["PacketByte"]["offset"],
                1
            );
        }
        assert_eq!(
            report(with_flags(
                dir,
                "replay-effects",
                &job,
                Some(&proof),
                &flags
            ))["checked"],
            true
        );
        proof["result"]["packet_partitions"][0][0]["alternatives"]
            .as_array_mut()
            .unwrap()
            .pop();
        assert!(
            !with_flags(dir, "replay-effects", &job, Some(&proof), &flags)
                .status
                .success()
        );
    }
}

#[test]
fn a_second_native_map_store_can_split_without_a_counter_template() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let program = |update: &str| {
        format!(
            r#"
        .pushsection maps,"aw",@progbits
        .globl M
        .type M,@object
    M:
        .long 2,4,4,1,0
        .size M, .-M
        .popsection
        r3 = 0
        *(u32 *)(r10 - 4) = r3
        r2 = r10
        r2 += -4
        r1 = M ll
        call 1
        if r0 == 0 goto done
        r3 = 42
        *(u32 *)(r0 + 0) = r3
        r4 = *(u32 *)(r0 + 0)
        {update}
        r5 = *(u32 *)(r0 + 0)
    done:
        r0 = 2
        exit
    "#
        )
    };
    let wide = program("r3 = 67305985\n*(u32 *)(r0 + 0) = r3");
    let mut stores = String::new();
    for i in 0..4 {
        stores.push_str(&format!("r3 = {}\n*(u8 *)(r0 + {i}) = r3\n", i + 1));
    }
    let job = pair(dir, &wide, &program(&stores));
    let flags = ["--isolated-map"];
    let mut joint = report(with_flags(dir, "match", &job, None, &flags));
    assert_eq!(
        joint["result"]["refinement"]["verdict"], "Conditional",
        "{joint}"
    );
    let steps = &joint["result"]["refinement"]["plans"][0]["steps"];
    assert!(steps.to_string().contains("MapBytes"));
    assert!(!steps.to_string().contains("Counter32"));
    assert_eq!(
        report(with_flags(dir, "replay-match", &job, Some(&joint), &flags))["checked"],
        true
    );
    assert!(
        !run(dir, "replay-match", &job, Some(&joint))
            .status
            .success()
    );
    assert!(
        !with_flags(dir, "match", &job, None, &["--isolated-map"; 2])
            .status
            .success()
    );
    joint["result"]["map_isolation"]["single_live_pointer"] = json!(false);
    assert!(
        !with_flags(dir, "replay-match", &job, Some(&joint), &flags)
            .status
            .success()
    );
    for (command, replay, expected) in [
        ("groups", "replay-groups", "Conditional"),
        ("effects", "replay-effects", "Equivalent"),
    ] {
        let mut proof = report(with_flags(dir, command, &job, None, &flags));
        assert_eq!(proof["result"]["verdict"], expected, "{proof}");
        assert_eq!(
            report(with_flags(dir, replay, &job, Some(&proof), &flags))["checked"],
            true
        );
        if command == "groups" {
            let steps = &proof["result"]["pairs"][0]["edges"];
            assert!(steps.to_string().contains("MapBytes"));
            assert!(!steps.to_string().contains("Counter32"));
            proof["result"]["byte_groups"]["maps"]["single_live_pointer"] = json!(false);
        } else {
            assert_eq!(proof["result"]["erased"][1]["folded_map_writes"], 5);
            proof["result"]["map_refinement"]["histories"][0][0]["lookups"][0]["hit"] =
                json!(false);
        }
        assert!(
            !with_flags(dir, replay, &job, Some(&proof), &flags)
                .status
                .success()
        );
    }
}

#[test]
fn replay_split_packet_read_from_native_objects() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let start = "r2 = *(u32 *)(r1 + 0)\nr3 = *(u32 *)(r1 + 4)";
    let wide = format!("{start}\nr0 = *(u16 *)(r2 + 0)\nexit");
    let bytes =
        format!("{start}\nr0 = *(u8 *)(r2 + 0)\nr4 = *(u8 *)(r2 + 1)\nr4 <<= 8\nr0 |= r4\nexit");
    let mut job = pair(dir, &wide, &bytes);
    job["packet_length"] = json!(2);
    let proof = report(run(dir, "groups", &job, None));
    assert_eq!(
        proof["result"]["verdict"], "Conditional",
        "{}",
        proof["result"]["reason"]
    );
    assert!(proof["result"]["pairs"].to_string().contains("Packet16"));
    assert_eq!(
        report(run(dir, "replay-groups", &job, Some(&proof)))["checked"],
        true
    );
}

#[test]
fn joint_replay_rejects_donating_a_byte_from_a_different_whole_read() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let header = "r2 = *(u32 *)(r1 + 0)\nr3 = *(u32 *)(r1 + 4)";
    let left = format!("{header}\nr4 = *(u16 *)(r2 + 0)\nr5 = *(u8 *)(r2 + 2)\nr0 = 2\nexit");
    let right = format!("{header}\nr4 = *(u8 *)(r2 + 0)\nr5 = *(u16 *)(r2 + 1)\nr0 = 2\nexit");
    let mut job = pair(dir, &left, &right);
    job["packet_length"] = json!(3);
    let mut proof = report(run(dir, "match", &job, None));
    let result = &proof["result"];
    assert_eq!(result["projection"], "joint-observations-v6");
    let diff = &result["refinement"]["no_plan"]["against"][0];
    assert_eq!(diff["counts"], json!([1, 1]));
    assert_eq!(diff["address"], 1);
    assert_eq!(diff["shortage"]["available"], 0);
    assert_eq!(diff["shortage"]["wide"][0]["cases"], json!([[2], []]));
    let receipt = report(run(dir, "replay-match", &job, Some(&proof)));
    assert_eq!(receipt["no_plan"], true);
    assert_eq!(receipt["projection"], result["projection"]);
    proof["result"]["refinement"]["no_plan"]["against"][0]["shortage"]["wide"][0]["cases"][0] =
        json!([3]);
    assert!(
        !run(dir, "replay-match", &job, Some(&proof))
            .status
            .success()
    );
}
#[test]
fn discover_native_relations_and_replay_both_outcomes() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let start = "r2 = *(u32 *)(r1 + 0)\nr3 = *(u32 *)(r1 + 4)";
    let a = format!("{start}\nr4 = *(u8 *)(r2 + 0)\nr5 = *(u8 *)(r2 + 0)\nr0 = 2\nexit");
    let b = format!("{start}\nr6 = 0\nr4 = *(u8 *)(r2 + 0)\nr5 = *(u8 *)(r2 + 0)\nr0 = 2\nexit");
    let job = pair(dir, &a, &b);
    let proof = report(run(dir, "discover", &job, None));
    let result = &proof["result"];
    assert_eq!(result["status"], "Conditional", "{}", result["reason"]);
    assert_eq!(result["family"]["supported"].as_array().unwrap().len(), 7);
    assert_eq!(
        report(run(dir, "replay-discover", &job, Some(&proof)))["checked"],
        true
    );
    fs::write(
        dir.join("edges.json"),
        result["family"]["example"].to_string(),
    )
    .unwrap();
    let fixed = report(
        Command::new(env!("CARGO_BIN_EXE_sailspan"))
            .current_dir(dir)
            .args(["fixed-joint", "pair.json", "edges.json"])
            .output()
            .unwrap(),
    );
    assert_eq!(fixed["result"], result["family"]["verification"]);
    let mut forged = proof.clone();
    forged["left"]["machine_sha256"] = json!("changed");
    assert!(
        !run(dir, "replay-discover", &job, Some(&forged))
            .status
            .success()
    );

    let mismatch = pair(dir, "r0 = 1\nexit", "r0 = 2\nexit");
    let negative = report(run(dir, "discover", &mismatch, None));
    assert_eq!(negative["result"]["status"], "NoOrderedCover");
    assert_eq!(
        report(run(dir, "replay-discover", &mismatch, Some(&negative)))["checked"],
        true
    );
}
#[test]
fn joint_replay_checks_original_images_cuts_and_exchange_proofs() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let header = "r2 = *(u32 *)(r1 + 0)\nr3 = *(u32 *)(r1 + 4)\nr4 = 7\nr5 = 9";
    let x = "*(u8 *)(r2 + 0) = r4";
    let y = "*(u8 *)(r2 + 1) = r5";
    let left = format!("{header}\n{x}\n{y}\nr0 = 2\nexit");
    let right = format!("{header}\n{y}\n{x}\nr0 = 2\nexit");
    let mut job = pair(dir, &left, &right);
    job["packet_length"] = json!(2);
    let proof = report(run(dir, "match", &job, None));
    let output = &proof["result"];
    assert_eq!(
        output["tree_decision"], "Conditional",
        "{}",
        output["reason"]
    );
    assert_eq!(output["refinement"]["verdict"], "Conditional");
    assert_eq!(output["shared"]["verdict"], "Conditional");
    assert_eq!(
        output["relation"]["alignments"][0]["inversions"]
            .as_array()
            .unwrap()
            .len(),
        1
    );
    assert_eq!(
        report(run(dir, "replay-match", &job, Some(&proof)))["checked"],
        true
    );
    for field in [
        "/left/machine_sha256",
        "/result/refinement/plans/0/swaps",
        "/result/relation/alignments/0/cuts",
        "/result/relation/directories/1/rates",
        "/result/shared/example",
        "/result/shared/alignments/0/cuts",
    ] {
        let mut bad = proof.clone();
        *bad.pointer_mut(field).unwrap() = json!(null);
        assert!(
            !run(dir, "replay-match", &job, Some(&bad)).status.success(),
            "{field}"
        );
    }
    let job = pair(dir, "r0 = 1\nexit", "r0 = 2\nexit");
    let diff = report(run(dir, "match", &job, None));
    assert_eq!(diff["result"]["tree_decision"], "Partial");
    assert_eq!(
        diff["result"]["relation"]["directories"][0]["rates"]["difference"],
        1.0
    );
    assert_eq!(diff["result"]["refinement"]["verdict"], "Review");
    assert_eq!(
        report(run(dir, "replay-match", &job, Some(&diff)))["tree_decision"],
        "Partial"
    );
}

#[test]
fn joint_replay_preserves_a_request_stopped_before_the_key_read() {
    let temp = tempfile::tempdir().unwrap();
    for (offset, kind) in [(4, "Fault"), (3, "Pending")] {
        let code = format!(
            r#"
            r1 = M ll
            r2 = r10
            r2 += -{offset}
            call 1
            r0 = 2
            exit
            .pushsection maps,"aw",@progbits
            .globl M
            .type M,@object
        M:
            .long 1,4,4,1,0
            .size M, .-M
            .popsection
        "#
        );
        let dir = temp.path();
        let job = pair(dir, &code, &code);
        let mut proof = report(run(dir, "match", &job, None));
        let r = &proof["result"];
        assert_eq!(r["tree_decision"], "Review");
        assert!(r["relation"].is_null() && r["refinement"].is_null());
        for s in 0..2 {
            let stop = &r["blocked"][s][0];
            assert!(stop["point"][kind].is_object(), "{kind}: {}", r["reason"]);
            let [request] = stop["history"].as_array().unwrap().as_slice() else {
                panic!("expected a request only")
            };
            assert_eq!(request["site"]["kind"], "helper_call");
            assert_eq!(request["fields"], json!({"helper_id":1}));
        }
        let receipt = report(run(dir, "replay-match", &job, Some(&proof)));
        assert_eq!(receipt["tree_decision"], "Review");
        proof["result"]["blocked"][0][0]["history"][0]["fields"]["key"] = json!(0);
        assert!(
            !run(dir, "replay-match", &job, Some(&proof))
                .status
                .success()
        );
    }
}

#[test]
fn symmetric_omissions_do_not_replay_even_when_packet_effects_agree() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let code = "r2 = *(u32 *)(r1 + 0)
        r5 = *(u8 *)(r2 + 0)
        r4 = 7
        *(u8 *)(r2 + 0) = r4
        *(u8 *)(r2 + 0) = r4
        r0 = 2
        exit";
    let job = pair(dir, code, code);
    let saved = report(run(dir, "effects", &job, None));
    assert_eq!(saved["result"]["verdict"], "Equivalent");
    for side in [0, 1] {
        let erased = &saved["result"]["erased"][side];
        assert_eq!(erased["packet_reads"], 1);
        assert_eq!(erased["folded_packet_writes"], 2);
    }
    assert!(
        run(dir, "replay-effects", &job, Some(&saved))
            .status
            .success()
    );
    // Preserve the hashes, verdict and final byte. A producer which lost
    // the same occurrence on both sides would report these lower counts.
    for (field, value) in [("packet_reads", 0), ("folded_packet_writes", 1)] {
        let mut forged = saved.clone();
        for side in [0, 1] {
            forged["result"]["erased"][side][field] = json!(value);
        }
        let replay = run(dir, "replay-effects", &job, Some(&forged));
        assert!(!replay.status.success() && replay.stdout.is_empty());
    }
}

#[test]
fn effects_replays_only_conclusive_bound_reports() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let read = "r2 = *(u32 *)(r1 + 0)\nr3 = *(u8 *)(r2 + 0)\nr4 = *(u32 *)(r1 + 4)\nr5 = *(u32 *)(r1 + 0)\nr0 = 1\nexit";
    let plain = "r0 = 1\nexit";
    let job = pair(dir, read, plain);
    let eq = report(run(dir, "effects", &job, None));
    assert_eq!(eq["result"]["erased"][0]["packet_reads"], 1, "{eq}");
    assert_eq!(eq["result"]["erased"][0]["context_reads"], 3);
    assert_eq!(
        report(run(dir, "replay-effects", &job, Some(&eq))),
        json!({"checked":true,"verdict":"Equivalent"})
    );
    let write = |n| format!("r2 = *(u32 *)(r1 + 0)\nr4 = {n}\n*(u8 *)(r2 + 0) = r4\nr0 = 1\nexit");
    let job = pair(dir, &write(63), &write(64));
    let diff = report(run(dir, "effects", &job, None));
    assert_eq!(
        diff["result"]["witness"]["mismatch_kind"]["PacketByte"]["left"], 63,
        "{diff}"
    );
    assert_eq!(
        report(run(dir, "replay-effects", &job, Some(&diff))),
        json!({"checked":true,"verdict":"Different"})
    );
    for path in [
        "/left/machine_sha256",
        "/right/model_sha256",
        "/limits/max_steps",
        "/result/requires/0",
        "/result/erased/0/folded_packet_writes",
        "/result/witness/input_index",
        "/result/inputs/0/packet_length",
        "/result/verdict",
    ] {
        let mut forged = diff.clone();
        *forged.pointer_mut(path).unwrap() = json!(999);
        assert!(
            !run(dir, "replay-effects", &job, Some(&forged))
                .status
                .success(),
            "{path}"
        );
    }
    let job = pair(dir, "r0 = 3\nexit", plain);
    let tx = report(run(dir, "effects", &job, None));
    assert_eq!(tx["result"]["witness"]["mismatch_kind"], "FinishAction");
    assert_eq!(
        report(run(dir, "replay-effects", &job, Some(&tx)))["verdict"],
        "Different"
    );
    let job = pair(
        dir,
        "r2 = *(u32 *)(r1 + 0)\nr3 = *(u8 *)(r2 + 1)\nr0 = 3\nexit",
        plain,
    );
    let fault = report(run(dir, "effects", &job, None));
    assert_eq!(fault["result"]["verdict"], "Review", "{fault}");
    assert!(
        !run(dir, "replay-effects", &job, Some(&fault))
            .status
            .success()
    );
}
