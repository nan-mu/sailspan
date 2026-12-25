//! Revisit the original Stage 1 inputs after checking the whole-domain
//! report. The measured right-hand values are never used for matching.
use super::*;
use std::collections::BTreeSet;
use std::fmt::Write as _;
use summary::{array, number};

fn read(path: &Path, expected: &Value) -> Result<Value> {
    let bytes = fs::read(path)?;
    ensure!(
        *expected == sha(&bytes),
        "digest mismatch for {}",
        path.display()
    );
    Ok(serde_json::from_slice(&bytes)?)
}

fn fields(events: &[Value], i: usize, base: u64, len: usize) -> Result<Value> {
    let site = &events[i]["site"];
    let mut f = events[i]["fields"].clone();
    if site["kind"] == "context_read" {
        // The tree proof compares logical pointer slices. Check the raw
        // value against the measured layout before normalizing it.
        let at = number(&f["offset"])?;
        let width = number(&f["width"])?;
        ensure!(at < 8 && matches!(width, 1 | 4) && at % 4 + width <= 4);
        let ptr = base + if at < 4 { 0 } else { len as u64 };
        let value = (ptr >> (8 * (at % 4))) & ((1u64 << (8 * width)) - 1);
        ensure!(f["value"] == value, "wrong measured context value");
        f.as_object_mut().context("context fields")?.remove("value");
    } else if site["kind"] == "helper_call" {
        // The monitor records the key and logical object at lookup. The
        // matcher also projects them back to the corresponding request.
        let next = events.get(i + 1).context("missing lookup")?;
        let lookup = if next["site"]["kind"] == "packet_read" {
            ensure!(next["site"]["pc"] == site["pc"] && next["site"]["ordinal"] == 1);
            let hit = events.get(i + 2).context("missing lookup after key")?;
            ensure!(next["fields"]["value"] == hit["fields"]["key"]);
            hit
        } else {
            next
        };
        ensure!(
            lookup["site"]["kind"] == "map_lookup"
                && lookup["site"]["ordinal"] == 2
                && lookup["site"]["pc"] == site["pc"]
        );
        for key in ["key", "map_id"] {
            f[key] = lookup["fields"][key].clone();
        }
    }
    Ok(f)
}

fn pair(
    root: &Path,
    out: &Path,
    live: &Path,
    row: &Value,
    name: &str,
    csv: &mut String,
    options: joint::Options,
) -> Result<[usize; 4]> {
    let index = read(
        &live.join(format!("{name}.leaves.json")),
        &row["index_sha256"],
    )?;
    let model = read(&live.join(format!("{name}.json")), &index["source_sha256"])?;
    let exp = prepare(root, name, Domain::Historical)?;
    let report: Value = serde_json::from_slice(&fs::read(out.join(format!("{name}.json")))?)?;
    ensure!(
        report["fixture"] == exp.metadata
            && index["pair"] == name
            && row["image"] == index["image"]
            && index["image"] == model["image"]
            && model["image"] == exp.metadata["artifacts"][2]
            && model["layout"] == exp.metadata["artifacts"][3]
            && model["packet_base"] == exp.right.packet_base,
        "different experiment or artifacts"
    );
    let runs = array(&index["runs"])?;
    let paths = array(&model["paths"])?;
    ensure!(runs.len() == paths.len() && row["counts"]["runs"] == runs.len());
    let mut inputs = vec![];
    for (n, (run, path)) in runs.iter().zip(paths).enumerate() {
        ensure!(
            run["path"] == n
                && run["input_sha256"] == sha(&serde_json::to_vec(&json!([path["inputs"]]))?),
            "input mismatch at run {n}"
        );
        inputs.push(serde_json::from_value(path["inputs"].clone())?);
    }
    let pins = &exp.contract.fixed_inputs;
    let left = infer(&exp.a, None, &exp.left, &exp.limits, pins).map_err(anyhow::Error::msg)?;
    let right = infer(&exp.b, Some(&exp.layout), &exp.right, &exp.limits, pins)
        .map_err(anyhow::Error::msg)?;
    let (proof, samples) = joint::replay_at_with(
        &left,
        &right,
        &exp.contract,
        options,
        &report["result"],
        &inputs,
    )
    .map_err(anyhow::Error::msg)?;
    let shared = proof.shared.as_ref().context("missing shared evidence")?;
    ensure!(shared.verdict == joint::SharedVerdict::Conditional);
    let mut covered = BTreeSet::new();
    let mut cases = BTreeSet::new();
    let mut events = 0;
    let mut left_events = 0;
    let mut canonical = BTreeMap::new();
    for item in array(&index["cases"])? {
        let id: [usize; 2] = serde_json::from_value(item["canonical"].clone())?;
        ensure!(
            canonical.insert(id, item).is_none(),
            "duplicate canonical reference"
        );
    }
    let canonical: Vec<_> = canonical.into_values().collect();
    ensure!(canonical.len() == proof.native_cases[1]);
    for (n, sample) in samples.iter().enumerate() {
        let (run, path) = (&runs[n], &paths[n]);
        let check = read(
            &live.join(format!("{name}-{n}.check.json")),
            &run["hashes"][".check.json"],
        )?;
        ensure!(check["image"] == model["image"] && check["checks"]["events"] == true);
        let actual = array(&check["actual"])?;
        let refs = array(&path["refs"])?;
        let [a] = sample.terminals[0].as_slice() else {
            bail!("ambiguous left run {n}")
        };
        let [b] = sample.terminals[1].as_slice() else {
            bail!("ambiguous right run {n}")
        };
        ensure!(
            covered.insert(*b) && shared.alignments.iter().any(|p| p.terminals == [*a, *b]),
            "duplicate or unaligned run {n}"
        );
        let chain = proof.terminals[1]
            .iter()
            .find(|p| p.last() == Some(b))
            .context("foreign terminal")?;
        ensure!(
            chain.len() == actual.len()
                && actual.len() == array(&path["events"])?.len()
                && refs.len() == chain.len()
        );
        events += chain.len();
        left_events += sample.events[0].len();
        let (mut reads, mut writes, mut lookup) = (vec![], vec![], String::new());
        let len = number(&exp.metadata["length"])?;
        for (i, &id) in chain.iter().enumerate() {
            cases.insert(id);
            let site = proof.cases[1][id];
            let event = &sample.events[1][&id];
            let f = &event.fields;
            let old = &path["events"][i];
            let original = canonical[id];
            ensure!(
                original["canonical"] == refs[i]
                    && array(&original["prefix"])? == &refs[..=i]
                    && original["site"] == actual[i]["site"]
                    && actual[i]["site"] == json!(site)
                    && actual[i]["site"] == old["site"]
                    && actual[i]["fields"] == old["fields"]
                    && fields(actual, i, exp.right.packet_base, len)? == json!(f),
                "different event at run {n}, occurrence {i}, case {id}"
            );
            match site.kind {
                "packet_read" => reads.push(format!("{}+{}", f["offset"], f["width"])),
                "packet_write" => writes.push(format!("{}+{}", f["offset"], f["width"])),
                "map_lookup" => lookup = if f["hit"] == 1 { "hit" } else { "miss" }.to_owned(),
                _ => (),
            }
        }
        let action = sample.events[1][b].fields["action"];
        ensure!(sample.events[0][a].fields["action"] == action);
        writeln!(
            csv,
            "{name},{n},{len},{a},{b},{},{},{action},{lookup},{},{},{}",
            sample.events[0].len(),
            chain.len(),
            reads.join(" "),
            writes.join(" "),
            run["input_sha256"].as_str().context("input hash")?
        )?;
    }
    ensure!(
        covered.len() == proof.terminals[1].len()
            && cases.iter().copied().eq(0..proof.native_cases[1]),
        "unaccounted right-hand histories or cases"
    );
    Ok([covered.len(), cases.len(), events, left_events])
}

pub(super) fn check(root: &Path, out: &Path, live: &Path, options: joint::Options) -> Result<()> {
    let doc = summary::leaf_report(live)?;
    let mut total = [0; 4];
    let mut csv = String::from(
        "pair,run,length,left_terminal,right_terminal,left_events,right_events,action,lookup,right_packet_reads,right_packet_writes,input_sha256\n",
    );
    for &(name, length, ..) in FIXTURES {
        if length == 0 {
            continue;
        }
        let row = array(&doc["images"])?
            .iter()
            .find(|v| v["pair"] == name)
            .context("missing network pair")?;
        let counts = pair(root, out, live, row, name, &mut csv, options)
            .with_context(|| format!("checking {name}"))?;
        for (n, count) in total.iter_mut().zip(counts) {
            *n += count;
        }
        eprintln!("verified {name}");
    }
    ensure!(
        total == [216, 772, 4020, 3585],
        "incomplete path or event inventory: {total:?}"
    );
    eprintln!(
        "verified {} runs, {} right cases, {} right and {} left path events",
        total[0], total[1], total[2], total[3]
    );
    print!("{csv}");
    Ok(())
}
