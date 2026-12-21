use super::*;
const DOCS: &str = "docs/stage1-observations";
const FIXTURES: [&str; 3] = ["branch-rv32", "loop-rv32", "t01-ebpf"];
type Counts = BTreeMap<Site, (usize, usize)>;
type Reference = [u64; 2];
type Inventory = BTreeMap<Reference, Json>;

fn identity(parts: Json) -> Result<String> {
    // Identity inputs are arrays of numbers, ASCII role names, and objects.
    // serde_json's default object map keeps canonical lexicographic key order.
    Ok(digest(&serde_json::to_vec(&parts)?))
}
fn aligned(lengths: &[usize]) -> Result<()> {
    ensure!(
        lengths.windows(2).all(|s| s[0] == s[1]),
        "unequal evidence columns {lengths:?}"
    );
    Ok(())
}
fn manifest(pair: &str, doc: &Json, fixture: bool) -> Result<Counts> {
    let mut counts = Counts::new();
    if fixture {
        for item in array(&doc["fixture_counts"])? {
            counts.insert(
                site(&item[0])?,
                (num(&item[1])? as usize, num(&item[2])? as usize),
            );
        }
    } else {
        let name = pair.split_once('-').context("pair")?.0;
        let rows = |file: &str| -> Result<Vec<BTreeMap<String, String>>> {
            let mut rows = csv::Reader::from_path(Path::new(DOCS).join(file))?
                .deserialize()
                .collect::<csv::Result<Vec<BTreeMap<String, String>>>>()?;
            rows.retain(|r| r["program"] == name && doc["mode"] == r["mode"]);
            Ok(rows)
        };
        let inputs = rows("inputs.csv")?;
        let [source] = inputs.as_slice() else {
            bail!("expected one source for {pair}")
        };
        ensure!(doc["image"] == source["image_sha256"] && doc["layout"] == source["layout_sha256"]);
        for row in rows("trees.csv")? {
            let len = row["packet_bytes"].parse::<u64>()?;
            ensure!(
                array(&doc["paths"])?
                    .iter()
                    .all(|p| p["inputs"]["packet_length"] == len)
            );
            let positions = row["pc_ordinal"].split_whitespace().collect::<Vec<_>>();
            let shapes = row["leaves_cases"].split_whitespace().collect::<Vec<_>>();
            aligned(&[positions.len(), shapes.len()])?;
            for (pos, shape) in positions.into_iter().zip(shapes) {
                let (pc, ordinal) = pos.split_once(':').context("site")?;
                let (leaves, cases) = shape.split_once(':').context("shape")?;
                counts.insert(
                    (pc.parse()?, ordinal.parse()?, row["kind"].clone()),
                    (leaves.parse()?, cases.parse()?),
                );
            }
        }
    }
    ensure!(!counts.is_empty());
    Ok(counts)
}
fn reference(r: &Json) -> Result<Reference> {
    Ok(serde_json::from_value(r.clone())?)
}
fn inventory(doc: &Json, counts: &Counts) -> Result<Inventory> {
    let mut refs = Inventory::new();
    let mut groups = BTreeMap::<Site, BTreeMap<u64, usize>>::new();
    let mut cases = BTreeSet::new();
    let mut positions = BTreeSet::new();
    let mut by_index = BTreeMap::new();
    let mut by_history = BTreeMap::new();
    let mut by_edges = BTreeMap::new();
    for item in array(&doc["inventory"])? {
        let k = site(&item["site"])?;
        let r = reference(&item["canonical"])?;
        let leaf = identity(json!([doc["image"], k, item["edges"]]))?;
        let case = identity(json!([leaf, item["factors"]]))?;
        ensure!(
            cases.insert(case.clone()) && !refs.contains_key(&r),
            "duplicate case or reference {r:?}"
        );
        let arrival = num(&item["arrival"])?;
        let index = num(&item["leaf"])?;
        let native = (k.clone(), arrival);
        ensure!(positions.insert((k.clone(), index, num(&item["case"])?)));
        ensure!(
            *by_index.entry((k.clone(), index)).or_insert(arrival) == arrival,
            "inconsistent arrival"
        );
        let history = (index, leaf.clone());
        ensure!(
            *by_history
                .entry(native.clone())
                .or_insert_with(|| history.clone())
                == history
        );
        ensure!(
            *by_edges
                .entry(leaf.clone())
                .or_insert_with(|| native.clone())
                == native
        );
        ensure!(array(&item["prefix"])?.last() == Some(&item["canonical"]));
        *groups.entry(k).or_default().entry(arrival).or_default() += 1;
        let mut node = item.clone();
        node["leaf_id"] = json!(leaf);
        node["case_id"] = json!(case);
        node["witnesses"] = json!([]);
        refs.insert(r, node);
    }
    let shapes = groups
        .into_iter()
        .map(|(k, g)| (k, (g.len(), g.values().sum())))
        .collect::<Counts>();
    ensure!(
        shapes == *counts,
        "native leaf/case counts differ from manifest"
    );
    Ok(refs)
}
fn direction(ins: &[u8], regs: &Json) -> Result<Option<bool>> {
    if ins.len() == 8 {
        let op = ins[0];
        if !matches!(op & 7, 5 | 6) || matches!(op >> 4, 0 | 8 | 9) {
            return Ok(None);
        }
        let shift = if op & 7 == 6 { 32 } else { 0 };
        let mask = u64::MAX >> shift;
        let a = num(&regs[(ins[1] & 15) as usize])? & mask;
        let b = if op & 8 != 0 {
            num(&regs[(ins[1] >> 4) as usize])?
        } else {
            le(&ins[4..])? as i32 as u64
        } & mask;
        let (x, y) = (
            ((a << shift) as i64) >> shift,
            ((b << shift) as i64) >> shift,
        );
        return Ok(Some(match op >> 4 {
            1 => a == b,
            2 => a > b,
            3 => a >= b,
            4 => a & b != 0,
            5 => a != b,
            6 => x > y,
            7 => x >= y,
            10 => a < b,
            11 => a <= b,
            12 => x < y,
            13 => x <= y,
            _ => bail!("unknown branch {op}"),
        }));
    }
    let w = le(ins)? as usize;
    if w & 3 == 1 && matches!((w >> 13) & 7, 6 | 7) {
        return Ok(Some(
            (num(&regs[8 + ((w >> 7) & 7)])? != 0) == (w & 0x2000 != 0),
        ));
    }
    if w & 127 != 99 {
        return Ok(None);
    }
    let a = num(&regs[(w >> 15) & 31])?;
    let b = num(&regs[(w >> 20) & 31])?;
    Ok(Some(match (w >> 12) & 7 {
        0 => a == b,
        1 => a != b,
        4 => (a as i32) < b as i32,
        5 => (a as i32) >= b as i32,
        6 => a < b,
        7 => a >= b,
        _ => bail!("unknown RV32 branch"),
    }))
}
fn finish_ref(p: &Json) -> Result<Reference> {
    reference(array(&p["refs"])?.last().context("missing finish")?)
}
fn verify_path(
    doc: &Json,
    refs: &Inventory,
    p: &Json,
    actual: &Json,
    report: &Json,
    code: &[u8],
) -> Result<Vec<Json>> {
    check::passed(report)?;
    let trace = array(&actual["trace"])?;
    ensure!(
        trace
            .iter()
            .map(|r| num(&r["pc"]))
            .collect::<Result<Vec<_>>>()?
            == check::pcs(p)?
    );
    let observed = array(&report["actual"])?;
    let path = array(&p["refs"])?;
    let events = array(&p["events"])?;
    aligned(&[observed.len(), path.len(), events.len()])?;
    let finish = refs.get(&finish_ref(p)?).context("unknown finish")?;
    ensure!(finish["factors"] == p["segments"] && finish["site"] == p["site"]);
    ensure!(finish["arrival"] == p["history"] && finish["canonical"][0] == p["instance"]);
    ensure!(finish["leaf"] == p["leaf"] && finish["case"] == p["case"]);
    let mut branches = vec![];
    for window in trace.windows(2) {
        let row = &window[0];
        if let Some(taken) = direction(check::instruction(doc, row, code)?, &row["before"])? {
            branches.push(json!({"source":row["pc"],"target":window[1]["pc"],"arm":if taken{"taken"}else{"fallthrough"}}));
        }
    }
    let edges = array(&finish["edges"])?;
    ensure!(
        branches.iter().eq(edges
            .iter()
            .filter(|e| matches!(e["arm"].as_str(), Some("taken" | "fallthrough")))),
        "branch mismatch {branches:?}"
    );
    for (i, r) in path.iter().enumerate() {
        let node = refs
            .get(&reference(r)?)
            .context("unknown canonical reference")?;
        ensure!(
            array(&node["prefix"])? == &path[..=i] && edges.starts_with(array(&node["edges"])?),
            "wrong prefix at {i}"
        );
        let e = &observed[i];
        ensure!(
            node["site"] == events[i]["site"]
                && node["site"] == e["site"]
                && events[i]["fields"] == e["fields"]
        );
        ensure!(trace.get(num(&e["step"])? as usize).context("step")?["pc"] == node["site"]["pc"]);
    }
    Ok(branches)
}

fn validate_sampling(doc: &Json, refs: &Inventory) -> Result<()> {
    let finishes = refs
        .iter()
        .filter_map(|(r, c)| (c["site"]["kind"] == "finish").then_some(*r))
        .collect::<BTreeSet<_>>();
    let mut sampled = BTreeSet::new();
    let mut covered = BTreeSet::new();
    for p in array(&doc["paths"])? {
        ensure!(sampled.insert(finish_ref(p)?), "duplicate finish");
        for r in array(&p["refs"])? {
            covered.insert(reference(r)?);
        }
    }
    ensure!(
        sampled == finishes && refs.keys().all(|r| covered.contains(r)),
        "missing native cases or finish difference"
    );
    Ok(())
}

fn process(out: &Path, pair: &str, fixture: bool, fresh: Option<&Path>) -> Result<Json> {
    ensure_name(pair)?;
    let prefix = out.join(pair);
    let src = prefix.with_extension("json");
    let index = prefix.with_extension("leaves.json");
    let doc = load(&src)?;
    let counts = manifest(pair, &doc, fixture)?;
    let mut refs = inventory(&doc, &counts)?;
    validate_sampling(&doc, &refs)?;
    let guest = hash(out.join("guest.elf"))?;
    let mut runs = vec![];
    for (i, p) in array(&doc["paths"])?.iter().enumerate() {
        let stem = format!("{pair}-{i}");
        if let Some(root) = fresh {
            trace::run(root, out, pair, i)?;
            check::files(&prefix, i, true)?;
        }
        let mut hashes = json!({});
        for ext in [".actual.json", ".check.json", ".gdb.log"] {
            hashes[ext] = json!(hash(out.join(format!("{stem}{ext}")))?);
        }
        let actual = load(out.join(format!("{stem}.actual.json")))?;
        let report = load(out.join(format!("{stem}.check.json")))?;
        ensure!(actual["guest"] == guest && actual["image"] == doc["image"]);
        let code = read(prefix.with_extension("bin"))?;
        ensure!(
            digest(&code) == doc["image"]
                && hash(prefix.with_extension("layout.json"))? == doc["layout"]
        );
        ensure!(
            check::compare(&doc, p, &actual, &code)? == report,
            "{stem} check mismatch"
        );
        let branches =
            verify_path(&doc, &refs, p, &actual, &report, &code).with_context(|| stem.clone())?;
        runs.push(json!({
            "path": i, "effective_seed": p["effective_seed"],
            "case_id": refs[&finish_ref(p)?]["case_id"], "branches": branches,
            "input_sha256": identity(json!([p["inputs"]]))?, "hashes": hashes
        }));
        for (j, r) in array(&p["refs"])?.iter().enumerate() {
            let e = &report["actual"][j];
            let node = refs.get_mut(&reference(r)?).context("witness")?;
            node["witnesses"]
                .as_array_mut()
                .context("witness list")?
                .push(json!({"path":i,"event":j,"step":e["step"],"timing":e["timing"]}));
        }
    }
    ensure!(
        refs.values().all(|c| c["witnesses"] != json!([])),
        "uncovered cases"
    );
    if fresh.is_some() {
        let cases = array(&doc["inventory"])?
            .iter()
            .map(|c| Ok(&refs[&reference(&c["canonical"])?]))
            .collect::<Result<Vec<_>>>()?;
        save(
            &index,
            &json!({
                "pair": pair, "image": doc["image"], "seed": doc["seed"],
                "source_sha256": hash(src)?, "runs": runs, "cases": cases, "missing": []
            }),
        )?;
    } else {
        let saved = load(&index)?;
        ensure!(
            saved["missing"] == json!([])
                && saved["pair"] == pair
                && saved["source_sha256"] == hash(src)?
                && saved["image"] == doc["image"]
        );
        ensure!(
            saved["runs"] == json!(runs),
            "archived runs differ for {pair}"
        );
        let cases = array(&saved["cases"])?;
        ensure!(cases.len() == refs.len());
        for c in cases {
            ensure!(
                refs.remove(&reference(&c["canonical"])?).as_ref() == Some(c),
                "witness mismatch for {pair}"
            )
        }
    }
    let totals = Totals {
        pcs: counts.keys().map(|s| s.0).collect::<BTreeSet<_>>().len(),
        roles: counts.len(),
        leaves: counts.values().map(|c| c.0).sum(),
        cases: counts.values().map(|c| c.1).sum(),
        finish_leaves: counts
            .iter()
            .filter(|(k, _)| k.2 == "finish")
            .map(|(_, c)| c.0)
            .sum(),
        runs: runs.len(),
    };
    println!(
        "{pair} verified {} cases, {} runs",
        totals.cases, totals.runs
    );
    Ok(json!({"pair":pair,"image":doc["image"],"index_sha256":hash(index)?,"counts":totals}))
}
#[derive(Serialize)]
struct Totals {
    pcs: usize,
    roles: usize,
    leaves: usize,
    cases: usize,
    finish_leaves: usize,
    runs: usize,
}
fn names39(out: &Path) -> Result<Vec<String>> {
    let rows = sweep::rows(&out.join("stage1-results39.csv"))?;
    ensure!(rows.len() == 39, "expected 39 distinct images");
    Ok(rows.into_iter().map(|r| r.pair).collect())
}
pub fn run(out: &Path, root: &Path, names: &[&str], fixture: bool) -> Result<()> {
    ensure!(!names.is_empty(), "missing pair");
    let all;
    let names = if !fixture && names == ["--all"] {
        all = names39(out)?;
        all.iter().map(String::as_str).collect::<Vec<_>>()
    } else {
        names.to_vec()
    };
    for pair in names {
        process(out, pair, fixture, Some(root))?;
    }
    Ok(())
}
pub fn audit(out: &Path, names: &[&str]) -> Result<()> {
    ensure!(!names.is_empty(), "specify completed pairs");
    for pair in names {
        process(out, pair, FIXTURES.contains(pair), None)?;
    }
    Ok(())
}
pub fn report(out: &Path) -> Result<()> {
    let mut rows = vec![];
    let mut totals = BTreeMap::<String, u64>::new();
    for pair in names39(out)? {
        let row = process(out, &pair, false, None)?;
        for (k, v) in row["counts"].as_object().context("counts")? {
            *totals.entry(k.clone()).or_default() += num(v)?
        }
        rows.push(row);
    }
    ensure!(
        json!(totals)
            == json!({"pcs":679,"roles":688,"leaves":880,"cases":892,"finish_leaves":231,"runs":240}),
        "{totals:?}"
    );
    let mut fixtures = vec![];
    for pair in FIXTURES {
        fixtures.push(process(out, pair, true, None)?)
    }
    let mut manifests = json!({});
    for file in ["trees.csv", "inputs.csv"] {
        manifests[file] = json!(hash(Path::new(DOCS).join(file))?)
    }
    let summary = json!({
        "totals": totals, "images": rows, "fixtures": fixtures, "missing": [],
        "guest_sha256": hash(out.join("guest.elf"))?, "manifests": manifests
    });
    let path = out.join("report.json");
    if path.exists() {
        ensure!(load(&path)? == summary, "different archived report")
    } else {
        save(&path, &summary)?
    }
    println!("{totals:?}");
    Ok(())
}
#[cfg(test)]
mod tests;
