//! Extract the network-program ledger from bound reports. Counts of
//! terminals, plans, occurrences and original roles have different units.
use super::*;
use std::collections::BTreeSet;
use std::fmt::Write as _;
use summary::{array, number};

// git show 917cceb77ec0016820a0b0092916873111004022:experiments/<dir>/<program>.c
// The two case programs share the case/ directory.
fn source(program: &str) -> Result<&'static str> {
    Ok(match program {
        "case_mark" => "044844e91843c787e21b5be0b2e614bb767b0b8d967d2d689cad4bac9a5364b3",
        "case_swap" => "e480ef9458850b76ec3190d982637121f9b629df438243a6637850862bcaa039",
        "firewall" => "f07a0f6a51914db826ce98904ff0803d3fafd2cf2816ca1bcf74a767aba33e90",
        "just_drop" => "670a4c20d4c21238ff3b782194a04d18d4d2a17ce0bf60e060cd7103e7296b80",
        "just_tx" => "76f3ffe190865db78e9b528939d161122871d304306270d93b9c8b9545fa041b",
        _ => bail!("not a network program"),
    })
}

fn check_index(root: &Path, name: &str, fixture: &Value, digest: &str) -> Result<()> {
    let (program, mode) = name.split_once('-').context("missing mode")?;
    let dir = root.join("artifacts").join(program);
    let index: Value = toml::from_str(&fs::read_to_string(dir.join("index.toml"))?)?;
    ensure!(index["schema"] == "libbpf-mcu.program-index.v3" && index["program"] == program);
    let mut modes = array(&index["mode"])?.iter().filter(|m| m["name"] == mode);
    let image = modes.next().context("no such mode")?;
    ensure!(modes.next().is_none(), "duplicate mode");
    let verify = |entry: &Value, path: String| -> Result<String> {
        ensure!(entry["path"] == path);
        let bytes = fs::read(dir.join(path))?;
        let hash = sha(&bytes);
        ensure!(entry["size_bytes"] == bytes.len() && entry["sha256"] == hash);
        Ok(hash)
    };
    ensure!(verify(&index["source"], format!("{program}.c"))? == source(program)?);
    let hashes = [
        sha(&fs::read(root.join(format!("{name}.pair.json")))?),
        verify(&index["bpf"], format!("objects/{program}_bpf.o"))?,
        verify(&image["image"], format!("images/{mode}.bin"))?,
        verify(&image["layout"], format!("images/{mode}.json"))?,
    ];
    ensure!(fixture["artifacts"] == json!(hashes) && sha(hashes.concat().as_bytes()) == digest);
    Ok(())
}

fn directory(side: &Value) -> Result<String> {
    let counts = &side["counts"];
    let total = number(&counts["total"])?;
    let matched = number(&counts["equivalent"])?;
    let roles = array(&side["roles"])?;
    let mut missing = Vec::new();
    for role in roles {
        let peers = array(&role["peers"])?;
        match role["vote"].as_str() {
            Some("Equivalent") => ensure!(!peers.is_empty()),
            Some("Different") => {
                ensure!(peers.is_empty());
                let r = &role["role"];
                missing.push(format!(
                    "{}@{}.{}",
                    r["kind"].as_str().context("kind")?,
                    number(&r["pc"])?,
                    number(&r["ordinal"])?
                ));
            }
            _ => bail!("unsettled vote"),
        }
    }
    ensure!(
        counts["complete"] == true
            && counts["unknown"] == 0
            && total == roles.len()
            && counts["different"] == missing.len()
            && matched.checked_add(missing.len()) == Some(total)
    );
    Ok(format!("{matched}/{total},{}", missing.join(" ")))
}

// Identify a path by the original terminal case ID. Multiple plan witnesses
// may use the same path. Count its occurrences only once in the inventory.
fn inventory(result: &Value, side: usize) -> Result<String> {
    let cases = array(&result["cases"][side])?;
    let mut by_terminal = BTreeMap::new();
    let mut seen = BTreeSet::new();
    for path in array(&result["terminals"][side])? {
        let ids: Vec<usize> = serde_json::from_value(path.clone())?;
        let terminal = *ids.last().context("empty path")?;
        ensure!(cases.get(terminal).is_some_and(|c| c["kind"] == "finish"));
        seen.extend(ids);
        ensure!(by_terminal.insert(terminal, BTreeSet::new()).is_none());
    }
    ensure!(seen.iter().copied().eq(0..cases.len()) && result["native_cases"][side] == cases.len());
    let trace = &result["refinement"];
    for plan in array(&trace["plans"])? {
        let id = number(&plan["terminals"][side])?;
        let sample = &trace["samples"][number(&plan["sample"])?];
        ensure!(array(&sample["terminals"][side])?.contains(&json!(id)));
        let action = number(&sample["events"][side][id.to_string()]["fields"]["action"])?;
        by_terminal
            .get_mut(&id)
            .context("foreign terminal")?
            .insert(action);
    }
    let mut outcomes = [0; 4];
    for actions in by_terminal.values() {
        ensure!(actions.len() == 1, "missing or ambiguous sampled action");
        *outcomes
            .get_mut(*actions.first().unwrap())
            .context("unknown action")? += 1;
    }
    let kinds = [
        "context_read",
        "packet_read",
        "packet_write",
        "helper_call",
        "map_lookup",
        "map_read",
        "map_write",
        "finish",
    ];
    let occurrences = kinds.map(|kind| cases.iter().filter(|c| c["kind"] == kind).count());
    ensure!(
        occurrences.iter().sum::<usize>() == cases.len() && occurrences[7] == by_terminal.len()
    );
    let join = |xs: &[usize]| {
        xs.iter()
            .map(usize::to_string)
            .collect::<Vec<_>>()
            .join("/")
    };
    Ok(format!(
        "{},{},{}",
        by_terminal.len(),
        join(&outcomes),
        join(&occurrences)
    ))
}

// Stronger, fixture-specific property. A shared peer need not in general
// use the same matching of duplicate reads. In these five programs check
// each ordinary step against the actual selected (case,case) links and
// account for exactly the remaining original roles via the split groups.
fn account(result: &Value) -> Result<(usize, usize)> {
    let trace = &result["refinement"];
    let shared = &result["shared"];
    let mut links = BTreeMap::new();
    for a in array(&shared["alignments"])? {
        let pair: [usize; 2] = serde_json::from_value(a["terminals"].clone())?;
        let mut ids = BTreeSet::new();
        for link in array(&a["links"])? {
            let [edge, l, r]: [usize; 3] = serde_json::from_value(link.clone())?;
            ensure!(array(&shared["example"])?.contains(&json!(edge)));
            let ends = &result["relation"]["candidates"][edge];
            ensure!(
                ends[0] == result["cases"][0][l] && ends[1] == result["cases"][1][r],
                "link endpoints differ from the selected edge"
            );
            ensure!(ids.insert([l, r]), "repeated link");
        }
        ensure!(links.insert(pair, ids).is_none(), "duplicate alignment");
    }
    let mut grouped = [BTreeSet::new(), BTreeSet::new()];
    let mut kept = [BTreeSet::new(), BTreeSet::new()];
    let mut pairs = BTreeSet::new();
    let (mut direct, mut context_splits) = (0, 0);
    ensure!(
        array(&shared["rounds"])?.is_empty(),
        "this ledger expects the original plans alone"
    );
    for plan in array(&trace["plans"])? {
        let pair: [usize; 2] = serde_json::from_value(plan["terminals"].clone())?;
        pairs.insert(pair);
        let mut ordinary = BTreeSet::new();
        let mut used = [vec![], vec![]];
        let mut consume = |[a, b]: [Vec<usize>; 2], split: bool| -> Result<()> {
            if split {
                for (s, ids) in [&a, &b].into_iter().enumerate() {
                    for &id in ids {
                        grouped[s].insert(id);
                    }
                }
            } else {
                ensure!(a.len() == b.len());
                kept[0].extend(a.iter().copied());
                kept[1].extend(b.iter().copied());
                ordinary.extend(
                    a.iter()
                        .copied()
                        .zip(b.iter().copied())
                        .map(|(l, r)| [l, r]),
                );
            }
            used[0].extend(a);
            used[1].extend(b);
            Ok(())
        };
        let [x, y] = [0, 1].map(|s| &trace["initial"][s][pair[s].to_string()]);
        if !x.is_null() || !y.is_null() {
            for field in ["data", "data_end"] {
                let left: Vec<usize> = serde_json::from_value(x[field].clone())?;
                let right: Vec<usize> = serde_json::from_value(y[field].clone())?;
                let split = left.len() != right.len();
                context_splits += usize::from(split);
                consume([left, right], split)?;
            }
        }
        for step in array(&plan["steps"])? {
            consume(
                serde_json::from_value(step["cases"].clone())?,
                step["block"] != "Keep",
            )?;
        }
        ensure!(
            links.get(&pair) == Some(&ordinary),
            "unaligned ordinary step for {pair:?}"
        );
        direct += ordinary.len();
        for (s, ids) in used.iter_mut().enumerate() {
            let path = array(&result["terminals"][s])?
                .iter()
                .find(|p| p.as_array().and_then(|v| v.last()) == Some(&json!(pair[s])))
                .context("unknown plan terminal")?;
            let mut expected: Vec<usize> = serde_json::from_value(path.clone())?;
            expected.sort_unstable();
            ids.sort_unstable();
            ensure!(
                *ids == expected,
                "omitted, repeated or foreign original event"
            );
        }
    }
    ensure!(pairs.iter().eq(links.keys()), "unused aligned pair");
    for (s, ids) in grouped.iter().enumerate() {
        let dirs = &result["relation"]["directories"][s];
        for (id, site) in array(&result["cases"][s])?.iter().enumerate() {
            let ticket = array(&dirs["roles"])?
                .iter()
                .find(|r| r["role"] == *site)
                .context("missing role")?;
            ensure!(
                ids.contains(&id) == (ticket["vote"] == "Different")
                    && kept[s].contains(&id) == (ticket["vote"] == "Equivalent"),
                "unaccounted split at {site}"
            );
        }
    }
    Ok((direct, context_splits))
}

pub(super) fn render(root: &Path, out: &Path, range: bool) -> Result<()> {
    let mut totals = [0; 4];
    let mut transfers = summary::Transfers::default();
    let mut csv = String::from(
        "pair,length,left_paths,left_actions,left_cases,right_paths,right_actions,right_cases,tree_decision,left_matched,left_unmatched,right_matched,right_unmatched,rejected,alignments,plans,swaps,packet16,counter32,refinement,shared,shared_pairs,direct_links,context_splits,source_sha256,report_sha256\n",
    );
    for &(name, length, digest, _) in FIXTURES {
        if length == 0 {
            continue;
        }
        let raw = fs::read(out.join(format!("{name}.json")))?;
        let report: Value = serde_json::from_slice(&raw)?;
        let ack: Value = serde_json::from_slice(&fs::read(out.join(format!("{name}.ack")))?)?;
        let (f, r) = (&report["fixture"], &report["result"]);
        let hash = sha(&raw);
        let domain = if range {
            Domain::Range
        } else {
            Domain::Historical
        };
        ensure!(
            *f == prepare(root, name, domain)?.metadata
                && ack["pair"] == name
                && ack["digest"] == digest
                && ack["length"] == f["length"],
            "wrong input, limits or bindings for {name}"
        );
        check_index(root, name, f, digest)
            .with_context(|| format!("source or machine mismatch for {name}"))?;
        let rel = &r["relation"];
        let trace = &r["refinement"];
        let decision = r["tree_decision"].as_str().context("tree decision")?;
        let plans = array(&trace["plans"])?;
        ensure!(
            ack["replay"] == "checked"
                && ack["report_sha256"] == hash
                && matches!(decision, "Partial" | "Conditional")
                && ack["decision"] == decision
                && ack["refinement"] == "Conditional"
                && trace["verdict"] == "Conditional"
                && ack["plans"] == plans.len()
                && !plans.is_empty(),
            "unsettled or unbound report for {name}"
        );
        let length = if range {
            "0..1518".to_owned()
        } else {
            length.to_string()
        };
        write!(
            csv,
            "{name},{length},{},{},{decision}",
            inventory(r, 0)?,
            inventory(r, 1)?
        )?;
        for s in 0..2 {
            let d = &rel["directories"][s];
            ensure!(d["counts"] == ack["counts"][s]);
            write!(csv, ",{}", directory(d)?)?;
        }
        let (swaps, packets, counters) = transfers.moves(plans)?;
        let shared = &r["shared"];
        ensure!(
            matches!(
                r["projection"].as_str(),
                Some(
                    "joint-observations-v2"
                        | "joint-observations-v3"
                        | "joint-observations-v4"
                        | "joint-observations-v5"
                        | "joint-observations-v6"
                )
            ) && ack["shared"] == "Conditional"
                && shared["verdict"] == "Conditional"
                && !array(&shared["example"])?.is_empty()
                && ack["exclusions"] == array(&rel["rejected"])?.len()
                && ack["supported"] == array(&rel["supported"])?.len()
                && ack["rounds"] == array(&rel["rounds"])?.len(),
            "missing or inconsistent shared evidence for {name}"
        );
        let pairs = array(&shared["alignments"])?.len();
        ensure!(pairs > 0);
        let (direct, context_splits) =
            account(r).with_context(|| format!("checking plan links for {name}"))?;
        for (sum, count) in totals
            .iter_mut()
            .zip([direct, context_splits, packets, counters])
        {
            *sum += count;
        }
        writeln!(
            csv,
            ",{},{},{},{swaps},{packets},{counters},Conditional,Conditional,{pairs},{direct},{context_splits},{},{hash}",
            array(&rel["rejected"])?.len(),
            array(&rel["alignments"])?.len(),
            plans.len(),
            source(name.split_once('-').unwrap().0)?
        )?;
    }
    let [direct, contexts, packets, counters] = totals;
    eprintln!(
        "{direct} direct links, {contexts} split context fields, {packets} packet splits, {counters} increments"
    );
    print!("{}", transfers.columns(csv)?);
    Ok(())
}
