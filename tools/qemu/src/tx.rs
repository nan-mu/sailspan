use super::*;
const PAIRS: [&str; 3] = ["just_tx-ebpf", "just_tx-jit", "just_tx-llvm-aot"];

fn models(archive: &Path, out: &Path, fresh: Option<&Path>) -> Result<Json> {
    let source = archive.join("just_tx-ebpf.json");
    let doc = load(&source)?;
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
fn compare(out: &Path, mut report: Json, fresh: Option<&Path>) -> Result<Json> {
    let inputs = load(out.join("inputs.json"))?;
    for pair in PAIRS {
        if let Some(root) = fresh {
            trace::run(root, out, pair, 0)?
        }
        check::files(&out.join(pair), 0, fresh.is_some())?;
        let file = out.join(format!("{pair}-0.actual.json"));
        let actual = load(&file)?;
        ensure!(actual["guest"] == report["guest_sha256"]);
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
    let result = runner::with_container(out, &container, || compare(out, report, Some(root)))?;
    save(&out.join("comparison.json"), &result)
}
pub fn audit(archive: &Path, out: &Path) -> Result<()> {
    let mut report = models(archive, out, None)?;
    let saved = load(out.join("models.json"))?;
    // The original source path is relative to the recording checkout.
    report["source"] = saved["source"].clone();
    ensure!(report == saved, "models differ");
    ensure!(
        compare(out, report, None)? == load(out.join("comparison.json"))?,
        "comparison differs"
    );
    println!("three just_tx modes verified");
    Ok(())
}
