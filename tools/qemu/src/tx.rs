use super::*;
const PAIRS: [&str; 3] = ["just_tx-ebpf", "just_tx-jit", "just_tx-llvm-aot"];

// The two RV32 modes use the same execution engine. Their identities must
// come from outside the submitted evidence, even if all hashes are refreshed.
fn pinned(pair: &str, model: &Json) -> Result<()> {
    let mode = pair
        .strip_prefix("just_tx-")
        .context("unexpected program")?;
    let mut csv = csv::Reader::from_reader(
        &include_bytes!("../../../docs/stage1-observations/inputs.csv")[..],
    );
    let mut found = false;
    for row in csv.deserialize::<BTreeMap<String, String>>() {
        let row = row?;
        if row["program"] == "just_tx" && row["mode"] == mode {
            ensure!(
                !found
                    && model["mode"] == mode
                    && model["image"] == row["image_sha256"]
                    && model["layout"] == row["layout_sha256"],
                "wrong pinned artifact for {pair}"
            );
            found = true;
        }
    }
    ensure!(found, "missing pinned artifact for {pair}");
    Ok(())
}

fn models(archive: &Path, out: &Path, fresh: Option<&Path>) -> Result<Json> {
    let source = archive.join("just_tx-ebpf.json");
    let doc = load(&source)?;
    pinned("just_tx-ebpf", &doc)?;
    let inputs = &indexed(&doc, 18)?["inputs"];
    let assignment = out.join("inputs.json");
    let guest = out.join("guest.elf");
    if fresh.is_some() {
        create(&assignment)?.write_all(&serde_json::to_vec(inputs)?)?;
        create(&guest)?.write_all(&read(archive.join("guest.elf"))?)?;
    }
    ensure!(load(&assignment)? == *inputs && hash(&guest)? == hash(archive.join("guest.elf"))?);
    let mut report = json!({
        "source": source, "source_sha256": hash(&source)?, "path": 18,
        "inputs_sha256": hash(&assignment)?, "guest_sha256": hash(guest)?, "modes": {}
    });
    for pair in PAIRS {
        let dest = out.join(format!("{pair}.json"));
        if let Some(root) = fresh {
            ensure!(
                sweep::infer(
                    root,
                    out,
                    pair,
                    82,
                    &["--inputs", assignment.to_str().context("input filename")?]
                )?
                .wait()?
                .success(),
                "{pair} inference failed"
            );
        }
        let model = load(&dest)?;
        pinned(pair, &model)?;
        let [p] = array(&model["paths"])? else {
            bail!("expected one path for {pair}")
        };
        ensure!(p["inputs"] == *inputs);
        report["modes"][pair] = json!({
            "image": model["image"], "leaf": p["leaf"], "case": p["case"],
            "instance": p["instance"], "model_sha256": hash(dest)?
        });
    }
    Ok(report)
}
fn compare(
    out: &Path,
    mut report: Json,
    fresh: Option<&Path>,
    format: trace::LogFormat,
) -> Result<Json> {
    let inputs = load(out.join("inputs.json"))?;
    for pair in PAIRS {
        if let Some(root) = fresh {
            trace::run(root, out, pair, 0)?
        }
        check::files(&out.join(pair), 0, fresh.is_some())?;
        let file = out.join(format!("{pair}-0.actual.json"));
        let actual = load(&file)?;
        ensure!(actual["guest"] == report["guest_sha256"]);
        let doc = load(out.join(format!("{pair}.json")))?;
        pinned(pair, &doc)?;
        let code = read(out.join(format!("{pair}.bin")))?;
        let layout = read(out.join(format!("{pair}.layout.json")))?;
        ensure!(
            doc["mode"] == pair.strip_prefix("just_tx-").unwrap()
                && doc["image"] == digest(&code)
                && doc["layout"] == digest(&layout),
            "wrong image or layout for {pair}"
        );
        let layout: Json = serde_json::from_slice(&layout)?;
        ensure!(
            layout["program"] == "just_tx" && layout["mode"] == doc["mode"],
            "wrong layout identity for {pair}"
        );
        let log = read(out.join(format!("{pair}-0.gdb.log")))?;
        trace::audit_mi(
            &doc,
            indexed(&doc, 0)?,
            &actual,
            &code,
            &layout,
            &log,
            format,
        )
        .with_context(|| format!("debugger replay for {pair}"))?;
        let trace = array(&actual["trace"])?;
        let calls = trace
            .iter()
            .enumerate()
            .filter(|(_, r)| r.get("helper").is_some())
            .collect::<Vec<_>>();
        let [(i, call)] = calls.as_slice() else {
            bail!("expected one helper for {pair}")
        };
        let first = call
            .get("post")
            .or_else(|| trace.get(i + 1))
            .context("missing helper result")?;
        let end = &actual["final"];
        let key = num(&call["helper"]["key"])?;
        let before = le(&hex::decode(string(&first["value"])?)?)?;
        let after = le(&hex::decode(string(&end["value"])?)?)?;
        ensure!(
            inputs[format!("map_value_{key}")] == before
                && after == (before + 1) & 0xffff_ffff
                && actual["action"] == 3
        );
        let outcome = json!({
            "action": 3, "packet": end["packet"],
            "ctx_extra": string(&end["ctx"])?.get(16..).context("context")?,
            "length": inputs["packet_length"], "key": key, "before": before, "after": after
        });
        if let Some(prev) = report.get("outcome") {
            ensure!(*prev == outcome, "different outcome for {pair}")
        }
        report["outcome"] = outcome;
        let mode = &mut report["modes"][pair];
        mode["actual_sha256"] = json!(hash(file)?);
        mode["steps"] = json!(trace.len());
        mode["helper_pc"] = call["pc"].clone();
        mode["finish_pc"] = trace.last().context("trace")?["pc"].clone();
    }
    Ok(report)
}
pub fn replay(root: &Path, archive: &Path, out: &Path) -> Result<()> {
    if let Some(parent) = out.parent() {
        fs::create_dir_all(parent)?
    }
    fs::create_dir(out)?;
    let report = models(archive, out, Some(root))?;
    save(&out.join("models.json"), &report)?;
    let container = format!("sailspan-tx-{}", std::process::id());
    let result = runner::with_container(out, &container, || {
        compare(out, report, Some(root), trace::LogFormat::Mi)
    })?;
    save(&out.join("comparison.json"), &result)
}
pub fn audit(archive: &Path, out: &Path, format: trace::LogFormat) -> Result<()> {
    let mut report = models(archive, out, None)?;
    let saved = load(out.join("models.json"))?;
    // The original source path is relative to the recording checkout.
    report["source"] = saved["source"].clone();
    ensure!(report == saved, "models differ");
    ensure!(
        compare(out, report, None, format)? == load(out.join("comparison.json"))?,
        "comparison differs"
    );
    println!("three just_tx modes verified");
    Ok(())
}

#[test]
fn relabelled_jit_cannot_supply_the_aot_artifact() -> Result<()> {
    let mut jit = json!({
        "mode":"jit",
        "image":"4184f3b94fa9a2760929eb4a5556ee2937a033f5ae42b012e82839cdb061c367",
        "layout":"269c77b51ab974f32396473009bb5defd43003e9bc3a6df6599a3bcc74faf284"
    });
    pinned("just_tx-jit", &jit)?;
    jit["mode"] = json!("llvm-aot");
    assert!(pinned("just_tx-llvm-aot", &jit).is_err());
    Ok(())
}

#[test]
#[ignore = "set SAILSPAN_MI_SMOKE to a complete three-mode just_tx MI directory"]
fn every_mode_needs_its_own_mi_and_verified_layout() -> Result<()> {
    let source = PathBuf::from(env::var("SAILSPAN_MI_SMOKE")?);
    let temp = tempfile::tempdir()?;
    let out = temp.path();
    for entry in fs::read_dir(&source)? {
        let entry = entry?;
        if entry.file_type()?.is_file() {
            fs::copy(entry.path(), out.join(entry.file_name()))?;
        }
    }
    let models = load(out.join("models.json"))?;
    let run = || compare(out, models.clone(), None, trace::LogFormat::Mi);
    ensure!(run()? == load(out.join("comparison.json"))?);
    for pair in PAIRS {
        let log = out.join(format!("{pair}-0.gdb.log"));
        fs::rename(&log, out.join("removed"))?;
        assert!(run().is_err(), "accepted missing {pair} log");
        fs::rename(out.join("removed"), &log)?;
    }
    fs::write(out.join("just_tx-ebpf.layout.json"), b"{}")?;
    assert!(run().is_err());
    Ok(())
}
