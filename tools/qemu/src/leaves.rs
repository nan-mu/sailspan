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
fn pair_name(program: &str, mode: &str, length: u64) -> String {
    let suffix = if length == 0 { "-short" } else { "" };
    format!("{program}-{mode}{suffix}")
}
fn manifest(docs: &Path, pair: &str, doc: &Json, fixture: bool) -> Result<Counts> {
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
            let mut rows = csv::Reader::from_path(docs.join(file))?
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
                pair == pair_name(name, string(&doc["mode"])?, len),
                "pair and model disagree: {pair}"
            );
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
const CASE_SCHEMA: &str = "native-reference-v2";

fn archive_ids(saved: &Json, refs: &mut Inventory) -> Result<trace::LogFormat> {
    if let Some(schema) = saved.get("case_schema") {
        ensure!(schema == CASE_SCHEMA, "unknown case schema");
        Ok(trace::LogFormat::Mi)
    } else {
        // Unversioned writers rejected collisions. Never accept an ambiguous legacy index.
        let mut ids = BTreeSet::new();
        for node in refs.values_mut() {
            let id = identity(json!([node["leaf_id"], node["factors"]]))?;
            ensure!(ids.insert(id.clone()), "ambiguous legacy case");
            node["case_id"] = json!(id);
        }
        Ok(trace::LogFormat::Unversioned)
    }
}

fn lookup_hits(doc: &Json) -> Result<BTreeMap<Reference, u64>> {
    let mut hits = BTreeMap::new();
    for path in array(&doc["paths"])? {
        let refs = array(&path["refs"])?;
        let events = array(&path["events"])?;
        aligned(&[refs.len(), events.len()])?;
        for (r, event) in refs.iter().zip(events) {
            if event["site"]["kind"] == "map_lookup" {
                let r = reference(r)?;
                let hit = num(&event["fields"]["hit"])?;
                ensure!(
                    hit <= 1 && *hits.entry(r).or_insert(hit) == hit,
                    "invalid or conflicting lookup hit at {r:?}"
                );
            }
        }
    }
    Ok(hits)
}

fn inventory(doc: &Json, counts: &Counts) -> Result<Inventory> {
    let hits = lookup_hits(doc)?;
    let mut refs = Inventory::new();
    let mut groups = BTreeMap::<Site, Vec<usize>>::new();
    let mut cases = BTreeSet::new();

    let mut by_index = BTreeMap::new();
    let mut by_history = BTreeMap::new();
    let mut by_edges = BTreeMap::new();
    for item in array(&doc["inventory"])? {
        let k = site(&item["site"])?;
        let r = reference(&item["canonical"])?;
        let leaf = identity(json!([doc["image"], k, item["edges"]]))?;
        let arrival = num(&item["arrival"])?;
        let index = num(&item["leaf"])?;
        let ordinal = num(&item["case"])?;
        // all_leaf_paths enumerates leaves per role and cases per leaf from zero.
        let leaves = groups.entry(k.clone()).or_default();
        if index == leaves.len() as u64 {
            leaves.push(0);
        }
        let by_role_index = leaves.len().checked_sub(1).context("missing native leaf")?;
        let next = &mut leaves[by_role_index];
        ensure!(
            index == (by_role_index as u64) && ordinal == *next as u64,
            "invalid native leaf/case at {k:?} {r:?}"
        );
        *next += 1;
        // References are local to this model. Equal factors can describe distinct events.
        let hit = if k.2 == "map_lookup" {
            Some(*hits.get(&r).context("missing lookup hit")?)
        } else {
            None
        };
        let case = identity(json!([
            CASE_SCHEMA,
            doc["image"],
            doc["layout"],
            doc["mode"],
            k,
            index,
            leaf,
            ordinal,
            r,
            hit,
            item["factors"]
        ]))?;
        ensure!(
            cases.insert(case.clone()) && !refs.contains_key(&r),
            "duplicate case or reference {r:?}"
        );
        let native = (k.clone(), arrival);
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
        let mut node = item.clone();
        node["leaf_id"] = json!(leaf);
        node["case_id"] = json!(case);
        node["witnesses"] = json!([]);
        refs.insert(r, node);
    }
    let shapes = groups
        .into_iter()
        .map(|(k, g)| (k, (g.len(), g.iter().sum())))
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
fn native_path<'a>(refs: &'a Inventory, p: &Json) -> Result<&'a [Json]> {
    let path = array(&p["refs"])?;
    let events = array(&p["events"])?;
    aligned(&[path.len(), events.len()])?;
    let finish = refs.get(&finish_ref(p)?).context("unknown finish")?;
    ensure!(finish["factors"] == p["segments"] && finish["site"] == p["site"]);
    ensure!(finish["arrival"] == p["history"] && finish["canonical"][0] == p["instance"]);
    ensure!(finish["leaf"] == p["leaf"] && finish["case"] == p["case"]);
    let edges = array(&finish["edges"])?;
    for (i, r) in path.iter().enumerate() {
        let node = refs
            .get(&reference(r)?)
            .context("unknown canonical reference")?;
        ensure!(
            array(&node["prefix"])? == &path[..=i] && edges.starts_with(array(&node["edges"])?),
            "wrong prefix at {i}"
        );
        ensure!(node["site"] == events[i]["site"]);
    }
    Ok(edges)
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
    let mut branches = vec![];
    let mut branch_steps = vec![];
    for (step, window) in trace.windows(2).enumerate() {
        let row = &window[0];
        if let Some(taken) = direction(check::instruction(doc, row, code)?, &row["before"])? {
            branch_steps.push(step);
            branches.push(json!({"source":row["pc"],"target":window[1]["pc"],"arm":if taken{"taken"}else{"fallthrough"}}));
        }
    }
    let edges = native_path(refs, p)?;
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
        let e = &observed[i];
        ensure!(node["site"] == e["site"] && events[i]["fields"] == e["fields"]);
        let step = num(&e["step"])? as usize;
        ensure!(trace.get(step).context("step")?["pc"] == node["site"]["pc"]);
        let before = branch_steps.partition_point(|&s| s < step);
        verify_visit(node, step, &branches[..before], array(&p["segments"])?)?;
    }
    Ok(branches)
}

// A static PC can be visited repeatedly. Bind this occurrence to its exact
// dynamic step, ignoring the exit selected after a shared observation.
fn verify_visit(node: &Json, step: usize, branches: &[Json], segments: &[Json]) -> Result<()> {
    ensure!(
        array(&node["edges"])?
            .iter()
            .filter(|e| matches!(e["arm"].as_str(), Some("taken" | "fallthrough")))
            .eq(branches),
        "different branch history at step {step}"
    );
    factor_prefix(node, segments)?;
    let (current, prior) = array(&node["factors"])?
        .split_last()
        .context("missing segment")?;
    let start = prior
        .iter()
        .try_fold(0usize, |n, s| Ok::<_, anyhow::Error>(n + array(s)?.len()))?;
    let current = array(current)?;
    let offset = step
        .checked_sub(start)
        .context("observation before its segment")?;
    ensure!(
        current
            .get(offset)
            .context("observation after its segment")?[0]
            == node["site"]["pc"],
        "wrong factor position at step {step}"
    );
    Ok(())
}

// A shared event can precede different exits in the same instance. Match
// completed segments and the instruction prefix through the observation,
// allowing the observation instruction itself to select another exit.
fn factor_prefix(node: &Json, segments: &[Json]) -> Result<bool> {
    let factors = array(&node["factors"])?;
    let (last, prior) = factors.split_last().context("missing factor segment")?;
    if segments.starts_with(factors) {
        return Ok(true);
    }
    ensure!(segments.starts_with(prior), "different preceding segments");
    let actual = array(segments.get(prior.len()).context("short path")?)?;
    let expected = array(last)?;
    let i = expected
        .iter()
        .position(|f| f[0] == node["site"]["pc"])
        .context("missing observation pc")?;
    let at = actual.get(i).context("short factor segment")?;
    ensure!(
        actual[..i] == expected[..i] && at[0] == expected[i][0] && at[1] == expected[i][1],
        "different factors before observation"
    );
    Ok(false)
}

fn validate_sampling(doc: &Json, refs: &Inventory) -> Result<()> {
    let finishes = refs
        .iter()
        .filter_map(|(r, c)| (c["site"]["kind"] == "finish").then_some(*r))
        .collect::<BTreeSet<_>>();
    let mut sampled = BTreeSet::new();
    let mut covered = BTreeSet::new();
    for p in array(&doc["paths"])? {
        native_path(refs, p)?;
        ensure!(sampled.insert(finish_ref(p)?), "duplicate finish");
        for r in array(&p["refs"])? {
            let r = reference(r)?;
            if factor_prefix(&refs[&r], array(&p["segments"])?)? {
                covered.insert(r);
            }
        }
    }
    ensure!(
        sampled == finishes && refs.keys().all(|r| covered.contains(r)),
        "missing native cases or finish difference"
    );
    Ok(())
}

fn verify_archive(pair: &str, saved: &Json, mut refs: Inventory, runs: &[Json]) -> Result<()> {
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
    Ok(())
}

fn process(out: &Path, pair: &str, fixture: bool, fresh: Option<&Path>) -> Result<Json> {
    verify(out, pair, fresh, Domain::Original { fixture })
}

enum Domain {
    Original { fixture: bool },
    Legacy,
    Exb2,
}

fn verify(out: &Path, pair: &str, fresh: Option<&Path>, domain: Domain) -> Result<Json> {
    ensure_name(pair)?;
    let prefix = out.join(pair);
    let src = prefix.with_extension("json");
    let index = prefix.with_extension("leaves.json");
    let doc = load(&src)?;
    let counts = match domain {
        Domain::Original { fixture } => manifest(Path::new(DOCS), pair, &doc, fixture)?,
        Domain::Legacy => manifest(Path::new(DOCS), pair, &doc, FIXTURES.contains(&pair))?,
        Domain::Exb2 => body_counts(pair, &doc)?,
    };
    let mut refs = inventory(&doc, &counts)?;
    validate_sampling(&doc, &refs)?;
    let (saved, format) = if fresh.is_none() {
        let saved = load(&index)?;
        ensure!(
            matches!(domain, Domain::Legacy) || saved["case_schema"] == CASE_SCHEMA,
            "native MI index required for {pair}"
        );
        let format = archive_ids(&saved, &mut refs)?;
        (Some(saved), format)
    } else {
        (None, trace::LogFormat::Mi)
    };
    let guest = hash(out.join("guest.elf"))?;
    let mut runs = vec![];
    for (i, p) in array(&doc["paths"])?.iter().enumerate() {
        let stem = format!("{pair}-{i}");
        if let Some(root) = fresh {
            trace::run(root, out, pair, i)?;
            check::files(&prefix, i, true)?;
        }
        let mut hashes = json!({});
        for ext in [".actual.json", ".check.json"] {
            hashes[ext] = json!(hash(out.join(format!("{stem}{ext}")))?);
        }
        let actual = load(out.join(format!("{stem}.actual.json")))?;
        let report = load(out.join(format!("{stem}.check.json")))?;
        ensure!(actual["guest"] == guest && actual["image"] == doc["image"]);
        let code = read(prefix.with_extension("bin"))?;
        let log = read(out.join(format!("{stem}.gdb.log")))?;
        hashes[".gdb.log"] = json!(digest(&log));
        let layout = read(prefix.with_extension("layout.json"))?;
        ensure!(digest(&code) == doc["image"] && digest(&layout) == doc["layout"]);
        let layout = serde_json::from_slice(&layout)?;
        trace::audit_mi(&doc, p, &actual, &code, &layout, &log, format)
            .with_context(|| format!("MI audit {stem}"))?;
        ensure!(
            check::compare(&doc, p, &actual, &code)? == report,
            "{stem} check mismatch"
        );
        let branches =
            verify_path(&doc, &refs, p, &actual, &report, &code).with_context(|| stem.clone())?;
        if matches!(domain, Domain::Exb2) {
            check_body(pair, &actual)?;
            body_accesses(pair, array(&report["actual"])?)?;
        }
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
                "case_schema": CASE_SCHEMA, "pair": pair, "image": doc["image"], "seed": doc["seed"],
                "source_sha256": hash(src)?, "runs": runs, "cases": cases, "missing": []
            }),
        )?;
    } else if let Some(saved) = saved {
        ensure!(
            saved["missing"] == json!([])
                && saved["pair"] == pair
                && saved["seed"] == doc["seed"]
                && saved["source_sha256"] == hash(src)?
                && saved["image"] == doc["image"]
        );
        verify_archive(pair, &saved, refs, &runs)?;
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
fn names39(out: &Path, docs: &Path) -> Result<Vec<String>> {
    let rows = sweep::rows(&out.join("stage1-results39.csv"))?;
    let mut expected = BTreeMap::new();
    for input in
        csv::Reader::from_path(docs.join("inputs.csv"))?.deserialize::<BTreeMap<String, String>>()
    {
        let input = input?;
        let key = (input["program"].clone(), input["mode"].clone());
        ensure!(
            expected.insert(key, None).is_none(),
            "duplicate program and mode"
        );
    }
    ensure!(
        expected.len() == 39 && rows.len() == 39,
        "expected 39 distinct images"
    );
    for item in
        csv::Reader::from_path(docs.join("trees.csv"))?.deserialize::<BTreeMap<String, String>>()
    {
        let item = item?;
        let length = item["packet_bytes"].parse::<u64>()?;
        let slot = expected
            .get_mut(&(item["program"].clone(), item["mode"].clone()))
            .context("unlisted program or mode")?;
        ensure!(
            slot.replace(length).is_none_or(|old| old == length),
            "inconsistent tree packet length"
        );
    }
    for r in &rows {
        let program = r.pair.split_once('-').context("invalid pair")?.0;
        let len = expected
            .remove(&(program.into(), r.mode.clone()))
            .flatten()
            .context("duplicate or unlisted program and mode")?;
        ensure!(
            r.packet_length == len && r.pair == pair_name(program, &r.mode, len),
            "noncanonical pair or length: {}",
            r.pair
        );
    }
    ensure!(expected.is_empty(), "missing program and mode");
    Ok(rows.into_iter().map(|r| r.pair).collect())
}
pub fn run(out: &Path, root: &Path, names: &[&str], fixture: bool) -> Result<()> {
    ensure!(!names.is_empty(), "missing pair");
    let all;
    let names = if !fixture && names == ["--all"] {
        all = names39(out, Path::new(DOCS))?;
        all.iter().map(String::as_str).collect::<Vec<_>>()
    } else {
        names.to_vec()
    };
    for pair in names {
        process(out, pair, fixture, Some(root))?;
    }
    Ok(())
}
pub fn audit(out: &Path, names: &[&str], legacy: bool) -> Result<()> {
    ensure!(!names.is_empty(), "specify completed pairs");
    for pair in names {
        if legacy {
            verify(out, pair, None, Domain::Legacy)?;
        } else {
            process(out, pair, FIXTURES.contains(pair), None)?;
        }
    }
    Ok(())
}
pub fn report(out: &Path) -> Result<()> {
    let mut rows = vec![];
    let mut totals = BTreeMap::<String, u64>::new();
    for pair in names39(out, Path::new(DOCS))? {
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

pub const PROGRAMS: [&str; 8] = [
    "noop",
    "prime",
    "log2",
    "copy",
    "fletcher32",
    "bsort",
    "strcmp",
    "matmul",
];
pub const MODES: [&str; 3] = ["ebpf", "jit", "llvm-aot"];

fn task(pair: &str) -> Result<(&str, &str)> {
    let (program, mode) = pair.split_once('-').context("expected program-mode")?;
    ensure!(
        PROGRAMS.contains(&program) && MODES.contains(&mode),
        "unknown EXB2 pair {pair}"
    );
    Ok((program, mode))
}

// The short-packet trees.csv describes a different input domain. Here the
// denominator is the exported forest. Cross-check its sites against the
// entire event word of the single fully specified request.
fn body_counts(pair: &str, doc: &Json) -> Result<Counts> {
    let (program, mode) = task(pair)?;
    let (binding, ctx, stack) = exb2::layout(pair).map_err(anyhow::Error::msg)?;
    ensure!(
        doc["binding"] == binding
            && doc["packet_base"] == 0x20000
            && doc["ctx_base"] == ctx
            && doc["stack_top"] == stack,
        "wrong EXB2 memory layout"
    );
    if let Some(contract) = doc.get("exb2") {
        ensure!(
            contract["pending"] == 0
                && contract["faults"] == 0
                && contract["packet_length"] == exb2::LENGTH
                && contract["max_steps"] == exb2::STEP_LIMIT,
            "wrong or incomplete EXB2 inference contract"
        );
    }
    let rows = csv::Reader::from_path(Path::new(DOCS).join("inputs.csv"))?
        .deserialize::<BTreeMap<String, String>>()
        .collect::<csv::Result<Vec<_>>>()?;
    let mut sources = rows
        .iter()
        .filter(|r| r["program"] == program && r["mode"] == mode);
    let source = sources.next().context("missing image")?;
    ensure!(
        sources.next().is_none()
            && doc["seed"] == 42
            && doc["map"].is_null()
            && doc["mode"] == mode
            && doc["image"] == source["image_sha256"]
            && doc["layout"] == source["layout_sha256"],
        "wrong EXB2 image"
    );
    let [p] = array(&doc["paths"])? else {
        bail!("expected one finish for {pair}")
    };
    let (req, _) = exb2::vector(program).map_err(anyhow::Error::msg)?;
    ensure!(
        p["inputs"]["packet_length"] == exb2::LENGTH && check::memory(doc, p)?.0 == req,
        "wrong EXB2 request"
    );
    let mut counts = Counts::new();
    for tree in array(&doc["trees"])? {
        ensure!(
            counts.insert(site(tree)?, (0, 0)).is_none(),
            "duplicate site"
        );
    }
    for event in array(&p["events"])? {
        let count = counts
            .get_mut(&site(&event["site"])?)
            .context("unknown EXB2 event")?;
        count.1 += 1;
    }
    for c in array(&doc["inventory"])? {
        let count = counts
            .get_mut(&site(&c["site"])?)
            .context("unknown EXB2 case")?;
        if c["case"] == 0 {
            count.0 += 1;
        }
    }
    ensure!(
        !counts.is_empty() && counts.values().all(|&(l, c)| l > 0 && c >= l),
        "empty tree"
    );
    Ok(counts)
}

fn check_body(pair: &str, actual: &Json) -> Result<()> {
    let (program, _) = task(pair)?;
    let (request, expected) = exb2::vector(program).map_err(anyhow::Error::msg)?;
    ensure!(actual["action"] == 2, "{pair} did not return XDP_PASS");
    ensure!(
        actual["initial"]["packet"] == hex::encode(request),
        "{pair} initial buffer mismatch"
    );
    let got = hex::decode(string(&actual["final"]["packet"])?)?;
    ensure!(got.len() == expected.len());
    if let Some(i) = got.iter().zip(&expected).position(|(a, b)| a != b) {
        bail!(
            "{pair} wrong output byte {i}, expected {} got {}",
            expected[i],
            got[i]
        );
    }
    Ok(())
}

// A correct end buffer alone cannot establish that the measured instructions
// read the operand bytes or performed all three repeated copies.
fn body_accesses(pair: &str, events: &[Json]) -> Result<()> {
    let (program, _) = task(pair)?;
    let (req, _) = exb2::vector(program).map_err(anyhow::Error::msg)?;
    let field = |i: usize| u32::from_le_bytes(req[i..i + 4].try_into().unwrap()) as usize;
    let scratch = 64 + field(28);
    let end = scratch + field(32);
    let mut reads = vec![0; end];
    let mut writes = vec![0; end];
    let mut round_reads = BTreeSet::new();
    let mut round_writes = BTreeSet::new();
    let mut completed = 0;
    for e in events {
        let write = match string(&e["site"]["kind"])? {
            "packet_read" => false,
            "packet_write" => true,
            _ => continue,
        };
        let offset = usize::try_from(num(&e["fields"]["offset"])?)?;
        let width = usize::try_from(num(&e["fields"]["width"])?)?;
        let stop = offset.checked_add(width).context("access overflow")?;
        ensure!(
            width > 0 && stop <= end,
            "{pair} access outside request data"
        );
        if write {
            ensure!(
                (36..56).contains(&offset) && stop <= 56 || offset >= scratch,
                "{pair} unexpected write to byte {offset}"
            );
        } else if offset >= scratch {
            ensure!(
                writes[offset..stop].iter().all(|&n| n > 0),
                "read before scratch initialization"
            );
        }
        if program == "copy" {
            // Each iteration reloads the volatile scale field at offset 12.
            if !write && offset == 12 && !round_reads.is_empty() {
                ensure!(round_writes.len() == scratch - 64, "incomplete copy round");
                completed += 1;
                round_reads.clear();
                round_writes.clear();
            }
            for addr in offset.max(64)..stop {
                let src = if write { 64 + addr - scratch } else { addr };
                ensure!(src < scratch && width <= 8);
                let value = num(&e["fields"]["value"])?;
                ensure!(
                    (value >> (8 * (addr - offset))) as u8 == req[src],
                    "wrong copied value"
                );
                if write {
                    ensure!(
                        round_reads.contains(&src) && round_writes.insert(src),
                        "unpaired copy write"
                    );
                } else {
                    ensure!(round_reads.insert(src), "duplicate read in copy round");
                }
            }
        }
        let hits = if write { &mut writes } else { &mut reads };
        for n in &mut hits[offset..stop] {
            *n += 1;
        }
    }
    let repetitions = if program == "copy" { field(16) } else { 1 };
    if program == "copy" {
        ensure!(
            round_writes.len() == scratch - 64 && completed + 1 == repetitions,
            "wrong number of copy rounds"
        );
    }
    ensure!(
        reads[64..scratch].iter().all(|&n| n >= repetitions),
        "{pair} missing input read"
    );
    ensure!(
        writes[36..56].iter().all(|&n| n > 0),
        "{pair} missing result write"
    );
    ensure!(
        writes[scratch..end].iter().all(|&n| n >= repetitions),
        "{pair} missing scratch write"
    );
    Ok(())
}

pub fn exb2_run(out: &Path, root: &Path, names: &[&str]) -> Result<()> {
    ensure!(!names.is_empty());
    for name in names {
        task(name)?;
        verify(out, name, Some(root), Domain::Exb2)?;
    }
    Ok(())
}

pub fn exb2_report(out: &Path) -> Result<()> {
    let mut images = Vec::new();
    let mut totals = BTreeMap::<String, u64>::new();
    for program in PROGRAMS {
        for mode in MODES {
            let name = format!("{program}-{mode}");
            let mut row = verify(out, &name, None, Domain::Exb2)?;
            let path = out.join(format!("{name}.json"));
            let model_hash = hash(&path)?;
            let model = load(path)?;
            let (steps, source) = if let Some(contract) = model.get("exb2") {
                (num(&contract["max_steps"])?, "export")
            } else {
                // Original runs predate the inline metadata. Keep their JSON untouched.
                let mut rows = csv::Reader::from_path(out.join("budgets.csv"))?;
                let mut budgets = Vec::new();
                for record in rows.deserialize::<(String, String, u64)>() {
                    let (pair, sha, budget) = record?;
                    if pair == name {
                        ensure!(sha == model_hash, "budget source mismatch for {name}");
                        budgets.push(budget);
                    }
                }
                let [budget] = budgets.as_slice() else {
                    bail!("missing or duplicate budget for {name}")
                };
                ensure!(matches!(budget, 2048 | 8192));
                (
                    *budget,
                    "archived run log and successful all_leaf_paths export",
                )
            };
            let evidence = load(out.join(format!("{name}-0.actual.json")))?;
            ensure!(
                array(&evidence["trace"])?.len() as u64 <= steps,
                "{name} exceeded recorded budget"
            );
            row["inference"] = json!({"model_sha256":model_hash,"max_steps":steps,"source":source,"pending":0,"faults":0});
            let output = hex::decode(string(&evidence["final"]["packet"])?)?;
            let word = |i: usize| u32::from_le_bytes(output[i..i + 4].try_into().unwrap());
            row["body"] = json!({
                "steps": array(&evidence["trace"])?.len(), "action": evidence["action"],
                "status": word(36), "rounds": word(40), "lo": word(44), "hi": word(48),
                "digest": word(52), "output_sha256": digest(&output),
                "packet_sha256": digest(&hex::decode(string(&evidence["initial"]["packet"])?)?)
            });
            for (key, value) in row["counts"].as_object().context("missing counts")? {
                *totals.entry(key.clone()).or_default() += num(value)?;
            }
            images.push(row);
        }
    }
    let summary = json!({"images":images,"totals":totals,"guest_sha256":hash(out.join("guest.elf"))?,"packet_length":exb2::LENGTH,"missing":[]});
    let path = out.join("exb2-report.json");
    if path.exists() {
        ensure!(load(&path)? == summary, "changed EXB2 summary")
    } else {
        save(&path, &summary)?
    }
    println!("{totals:?}");
    Ok(())
}
