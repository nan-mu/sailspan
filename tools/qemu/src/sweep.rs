use super::*;
#[derive(Deserialize)]
pub struct Row {
    pub pair: String,
    pub packet_length: u64,
    pub mode: String,
    right_trees: usize,
    right_ms: u64,
}
pub fn rows(csv: &Path) -> Result<Vec<Row>> {
    let rows = csv::Reader::from_path(csv)?
        .deserialize()
        .collect::<csv::Result<Vec<Row>>>()?;
    let mut seen = BTreeSet::new();
    for row in &rows {
        ensure_name(&row.pair)?;
        ensure!(seen.insert(&row.pair), "duplicate pair {}", row.pair)
    }
    Ok(rows)
}
fn select<'a>(rows: &'a [Row], names: &[&str]) -> Result<Vec<&'a Row>> {
    if names.is_empty() {
        return Ok(rows.iter().collect());
    }
    names
        .iter()
        .map(|n| {
            rows.iter()
                .find(|r| r.pair == *n)
                .with_context(|| format!("unknown pair {n}"))
        })
        .collect()
}

pub fn infer(root: &Path, out: &Path, pair: &str, len: u64, options: &[&str]) -> Result<Child> {
    let dest = out.join(format!("{pair}.json"));
    ensure!(!dest.exists(), "{} already exists", dest.display());
    let log = create(&out.join(format!("{pair}.log")))?;
    Ok(Command::new("target/release/examples/qemu_paths")
        .arg(root)
        .arg(pair)
        .arg(len.to_string())
        .arg(dest)
        .args(options)
        .stdout(log.try_clone()?)
        .stderr(log)
        .spawn()?)
}

#[derive(Default)]
struct Workers(Vec<(String, Child)>);
impl Drop for Workers {
    fn drop(&mut self) {
        for (_, child) in &mut self.0 {
            let _ = child.kill();
            let _ = child.wait();
        }
    }
}
pub fn batch(out: &Path, root: &Path, csv: &Path, seed: u64, names: &[&str]) -> Result<()> {
    let all = env::var("SAILSPAN_ALL_LEAVES").as_deref() == Ok("1");
    let rows = rows(csv)?;
    let mut pending = select(&rows, names)?;
    if names.is_empty() {
        pending.retain(|r| {
            (all || r.pair.ends_with("-short")) && !out.join(format!("{}.json", r.pair)).exists()
        });
        pending.sort_by_key(|r| r.right_ms);
    }
    let seed = seed.to_string();
    let mut options = vec![seed.as_str()];
    if all {
        options.push("--all-leaves")
    }
    let mut active = Workers::default();
    while !pending.is_empty() || !active.0.is_empty() {
        while active.0.len() < 3
            && let Some(row) = pending.pop()
        {
            let child = infer(root, out, &row.pair, row.packet_length, &options)?;
            active.0.push((row.pair.clone(), child))
        }
        for i in (0..active.0.len()).rev() {
            if let Some(status) = active.0[i].1.try_wait()? {
                let (name, mut child) = active.0.swap_remove(i);
                child.wait()?;
                ensure!(status.success(), "{name}: {status}");
                println!("{name} {status}")
            }
        }
        if !active.0.is_empty() {
            std::thread::sleep(std::time::Duration::from_millis(500))
        }
    }
    Ok(())
}
fn wanted(doc: &Json, row: &Row) -> Result<BTreeSet<Site>> {
    let set = array(&doc["trees"])?
        .iter()
        .map(site)
        .collect::<Result<BTreeSet<_>>>()?;
    ensure!(
        set.len() == row.right_trees,
        "unexpected tree count for {}",
        row.pair
    );
    Ok(set)
}
fn choose(sites: &[BTreeSet<Site>], todo: &BTreeSet<Site>) -> Result<usize> {
    let (i, count) = sites
        .iter()
        .enumerate()
        .rev()
        .map(|(i, s)| (i, s.intersection(todo).count()))
        .max_by_key(|p| p.1)
        .context("no paths")?;
    ensure!(count > 0, "uncovered {todo:?}");
    Ok(i)
}
pub fn sweep(out: &Path, root: &Path, csv: &Path, seed: u64, names: &[&str]) -> Result<()> {
    for row in select(&rows(csv)?, names)? {
        let pair = &row.pair;
        let prefix = out.join(pair);
        let dest = prefix.with_extension("json");
        if !dest.exists() {
            ensure!(
                infer(root, out, pair, row.packet_length, &[&seed.to_string()])?
                    .wait()?
                    .success(),
                "{pair} inference failed"
            )
        }
        let doc = load(dest)?;
        ensure!(doc["seed"] == seed);
        let mut todo = wanted(&doc, row)?;
        let mut sites = Vec::new();
        for p in array(&doc["paths"])? {
            ensure!(p["inputs"]["packet_length"] == row.packet_length);
            sites.push(
                array(&p["events"])?
                    .iter()
                    .map(|e| site(&e["site"]))
                    .collect::<Result<_>>()?,
            );
        }
        let mut selected = Vec::new();
        while !todo.is_empty() {
            let i = choose(&sites, &todo)?;
            if !out.join(format!("{pair}-{i}.actual.json")).exists() {
                trace::run(root, out, pair, i)?
            }
            check::files(&prefix, i, true)?;
            selected.push(i);
            todo.retain(|s| !sites[i].contains(s));
        }
        let summary = json!({"pair":pair,"seed":seed,"image":doc["image"],"cases":selected,"packet_length":row.packet_length,"sites":doc["trees"]});
        publish(&prefix.with_extension("coverage.json"), &summary)?;
    }
    Ok(())
}
fn publish(path: &Path, report: &Json) -> Result<()> {
    if path.exists() {
        ensure!(
            load(path)? == *report,
            "saved coverage differs at {}",
            path.display()
        );
        Ok(())
    } else {
        save(path, report)
    }
}
pub fn coverage(out: &Path, root: &Path, csv: &Path) -> Result<()> {
    let rows = rows(csv)?;
    let mut images = Vec::new();
    let mut missing = BTreeSet::new();
    let mut short = 0;
    let mut names = fs::read_dir(out)?
        .map(|f| {
            f?.file_name()
                .into_string()
                .map_err(|_| anyhow::anyhow!("non UTF-8 filename"))
        })
        .collect::<Result<Vec<_>>>()?;
    names.sort();
    for row in &rows {
        let pair = &row.pair;
        let files = names
            .iter()
            .filter_map(|name| {
                let index = name
                    .strip_prefix(&format!("{pair}-"))?
                    .strip_suffix(".actual.json")?
                    .parse::<usize>()
                    .ok()?;
                Some((name, index))
            })
            .collect::<Vec<_>>();
        if files.is_empty() {
            missing.insert(pair);
            continue;
        }
        let prefix = out.join(pair);
        let doc = load(prefix.with_extension("json"))?;
        let binding = &load(root.join(format!("{pair}.pair.json")))?["right"];
        for (field, file) in [("image", "program"), ("layout", "layout")] {
            ensure!(
                doc[field] == hash(root.join(string(&binding[file])?))?,
                "{pair} {field}"
            )
        }
        let mut actual = BTreeSet::new();
        let mut cases = vec![];
        for (name, i) in files {
            let p = indexed(&doc, i)?;
            ensure!(p["inputs"]["packet_length"] == row.packet_length);
            let report = check::files(&prefix, i, false)?;
            for e in array(&report["actual"])? {
                actual.insert(site(&e["site"])?);
            }
            cases.push(json!({"index":i,"leaf":p["leaf"],"case":p["case"],"steps":array(&report["actual_pc"])?.len(),"evidence":name,"sha256":hash(out.join(name))?}))
        }
        ensure!(actual == wanted(&doc, row)?, "coverage differs for {pair}");
        let is_short = pair.ends_with("-short");
        short += usize::from(is_short);
        let pcs = actual.iter().map(|s| s.0).collect::<BTreeSet<_>>();
        images.push(json!({"pair":pair,"image":doc["image"],"seed":doc["seed"],"length":row.packet_length,"cases":cases,"short":is_short,"pcs":pcs,"sites":actual}))
    }
    let report = json!({"images":images,"missing":missing,"verified":images.len(),"total":rows.len(),"short":short});
    publish(&out.join("coverage.json"), &report)?;
    println!("{}/{} images, {short} short", images.len(), rows.len());
    Ok(())
}

#[test]
fn greedy_prefers_first_and_rejects_gaps() {
    let a = (0, 0, "finish".to_owned());
    let b = (1, 0, "finish".to_owned());
    let sites = [
        BTreeSet::from([a.clone()]),
        BTreeSet::from([a.clone(), b.clone()]),
    ];
    assert_eq!(choose(&sites, &BTreeSet::from([a])).unwrap(), 0);
    assert_eq!(choose(&sites, &sites[1]).unwrap(), 1);
    assert!(choose(&sites[..1], &BTreeSet::from([b])).is_err());
}
