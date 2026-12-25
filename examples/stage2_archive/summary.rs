//! Check all report and receipt bindings before printing a single row.
//! For semantic verification use --replay with the original machines.
use super::*;

pub(super) fn array(v: &Value) -> Result<&[Value]> {
    v.as_array()
        .map(Vec::as_slice)
        .context("missing evidence list")
}
pub(super) fn number(v: &Value) -> Result<usize> {
    v.as_u64()
        .context("missing count")?
        .try_into()
        .map_err(Into::into)
}

pub(super) fn render(out: &Path, body: bool) -> Result<()> {
    let mut transfers = Transfers::default();
    let mut report = String::from(
        "pair,length,tree_decision,left_total,left_agree,left_differ,right_total,right_agree,right_differ,supported_edges,refinement,plans,swaps,packet16,counter32,report_sha256\n",
    );
    for &(name, length, digest, _) in FIXTURES {
        let (name, length) = if body {
            let Some(n) = name.strip_suffix("-short") else {
                continue;
            };
            (n, FULL_LENGTH)
        } else {
            (name, length)
        };
        let bytes = fs::read(out.join(format!("{name}.json")))?;
        let data: Value = serde_json::from_slice(&bytes)?;
        let ack: Value = serde_json::from_slice(&fs::read(out.join(format!("{name}.ack")))?)?;
        let (fixture, result) = (&data["fixture"], &data["result"]);
        let hash = sha(&bytes);
        if body {
            ensure!(
                fixture["request_sha256"] == request(name)?.1 && fixture["max_steps"] == 8192,
                "wrong full request for {name}"
            );
        }
        ensure!(
            fixture["digest"] == digest
                && fixture["pair"] == name
                && fixture["length"] == length
                && ack["pair"] == name
                && ack["digest"] == digest
                && ack["length"] == length
                && ack["report_sha256"] == hash
                && ack["replay"] == "checked",
            "unbound receipt for {name}"
        );
        let rel = &result["relation"];
        let trace = &result["refinement"];
        let plans = array(&trace["plans"])?;
        let n = array(&rel["supported"])?.len();
        let status = result["tree_decision"]
            .as_str()
            .context("missing tree decision")?;
        ensure!(
            matches!(status, "Conditional" | "Partial")
                && ack["decision"] == status
                && trace["verdict"] == "Conditional"
                && ack["refinement"] == trace["verdict"]
                && ack["supported"] == n
                && ack["plans"] == plans.len(),
            "incomplete or inconsistent results for {name}"
        );
        let mut row = format!("{name},{length},{status}");
        for s in 0..2 {
            let side = &rel["directories"][s];
            let c = &side["counts"];
            let total = number(&c["total"])?;
            let agree = number(&c["equivalent"])?;
            let different = number(&c["different"])?;
            ensure!(
                total > 0
                    && c["complete"] == true
                    && c["unknown"] == 0
                    && total == array(&side["roles"])?.len()
                    && agree.checked_add(different) == Some(total)
                    && *c == ack["counts"][s],
                "incomplete votes for {name}"
            );
            row.push_str(&format!(",{total},{agree},{different}"));
        }
        let (moves, packets, counters) = transfers.moves(plans)?;
        report.push_str(&format!(
            "{row},{n},Conditional,{},{moves},{packets},{counters},{hash}\n",
            plans.len()
        ));
    }
    print!("{}", transfers.columns(report)?);
    Ok(())
}

// Keep historical ledgers byte-for-byte stable. General map accesses
// cannot be counted as increments, nor wider stores as Packet16 reads.
#[derive(Default)]
pub(super) struct Transfers(Vec<[usize; 2]>);

impl Transfers {
    pub(super) fn moves(&mut self, plans: &[Value]) -> Result<(usize, usize, usize)> {
        let (mut moves, mut packets, mut counters) = (0, 0, 0);
        let mut bytes = [0, 0];
        for plan in plans {
            for swaps in array(&plan["swaps"])? {
                moves += array(swaps)?.len();
            }
            for step in array(&plan["steps"])? {
                let block = &step["block"];
                if block.get("Packet16").is_some() {
                    packets += 1;
                } else if block.get("Counter32").is_some() {
                    counters += 1;
                } else if block.get("PacketBytes").is_some() {
                    bytes[0] += 1;
                } else if block.get("MapBytes").is_some() {
                    bytes[1] += 1;
                } else {
                    ensure!(block == "Keep", "unknown block");
                }
            }
        }
        self.0.push(bytes);
        Ok((moves, packets, counters))
    }

    pub(super) fn columns(self, csv: String) -> Result<String> {
        if self.0.iter().all(|c| *c == [0, 0]) {
            return Ok(csv);
        }
        let mut lines = csv.lines();
        let header = lines.next().context("missing ledger header")?;
        let mut result = format!("{header},packet_bytes,map_bytes\n");
        for [packet, map] in self.0 {
            let row = lines.next().context("missing transfer row")?;
            result.push_str(&format!("{row},{packet},{map}\n"));
        }
        ensure!(lines.next().is_none(), "extra transfer row");
        Ok(result)
    }
}
// Compare the original right-hand cases with the pinned, independently
// checked Stage 1 models. The full indices and GDB logs are external.
pub(super) fn check_models(out: &Path, live: &Path) -> Result<()> {
    let index = fs::read(live.join("exb2-report.json"))?;
    ensure!(
        sha(&index) == "d0bd2336b207a5d493598887388acd0c5c4fe9ff87473fbdf9785b0e88f30823",
        "expected the EXB2 report from 9ea20a3"
    );
    let report: Value = serde_json::from_slice(&index)?;
    let mut total = 0;
    let mut pairs = 0;
    for &(archived, _, digest, _) in FIXTURES {
        let Some(name) = archived.strip_suffix("-short") else {
            continue;
        };
        let row = array(&report["images"])?
            .iter()
            .find(|v| v["pair"] == name)
            .context("missing Stage 1 model")?;
        let original = fs::read(live.join(format!("{name}.json")))?;
        ensure!(
            row["inference"]["model_sha256"] == sha(&original),
            "changed Stage 1 model {name}"
        );
        let model: Value = serde_json::from_slice(&original)?;
        let proof = fs::read(out.join(format!("{name}.json")))?;
        let receipt: Value = serde_json::from_slice(&fs::read(out.join(format!("{name}.ack")))?)?;
        ensure!(
            receipt["report_sha256"] == sha(&proof) && receipt["replay"] == "checked",
            "changed replay {name}"
        );
        let proof: Value = serde_json::from_slice(&proof)?;
        let (fixture, result) = (&proof["fixture"], &proof["result"]);
        let (bytes, hash) = request(name)?;
        ensure!(
            fixture["pair"] == name
                && fixture["digest"] == digest
                && fixture["request_sha256"] == hash
                && row["body"]["packet_sha256"] == hash
                && fixture["artifacts"][2] == model["image"]
                && fixture["artifacts"][3] == model["layout"]
                && model["image"] == row["image"],
            "different artifacts {name}"
        );
        let [path] = array(&model["paths"])? else {
            bail!("expected one archived path {name}")
        };
        let [chain] = array(&result["terminals"][1])? else {
            bail!("expected one terminal {name}")
        };
        let chain = array(chain)?;
        let events = array(&path["events"])?;
        let refs = array(&path["refs"])?;
        let inventory = array(&model["inventory"])?;
        let [sample] = array(&result["refinement"]["samples"])? else {
            bail!("expected one sample {name}")
        };
        ensure!(
            events.len() == chain.len()
                && events.len() == refs.len()
                && events.len() == inventory.len()
                && events.len() == number(&row["counts"]["cases"])?
                && events.len() == number(&result["native_cases"][1])?,
            "different occurrence count {name}"
        );
        for (n, id) in chain.iter().enumerate() {
            let i = number(id)?;
            let site = &events[n]["site"];
            let occurrence = inventory
                .iter()
                .find(|r| r["canonical"] == refs[n])
                .context("missing native reference")?;
            ensure!(
                array(&occurrence["prefix"])? == &refs[..=n]
                    && occurrence["site"] == *site
                    && result["cases"][1][i] == *site,
                "different prefix or role {name} at {n}"
            );
            let mut fields = events[n]["fields"].clone();
            if site["kind"] == "context_read" {
                let offset = number(&fields["offset"])?;
                let width = number(&fields["width"])?;
                let base = number(&model["packet_base"])?;
                let ptr = base + if offset < 4 { 0 } else { bytes.len() };
                ensure!(
                    offset < 8 && matches!(width, 1 | 4) && offset % 4 + width <= 4,
                    "invalid XDP slice"
                );
                let expected = (ptr >> (8 * (offset % 4))) & ((1usize << (8 * width)) - 1);
                ensure!(
                    number(&fields["value"])? == expected,
                    "pointer value changed"
                );
                fields
                    .as_object_mut()
                    .context("malformed context read")?
                    .remove("value");
            }
            ensure!(
                sample["events"][1][i.to_string()]["fields"] == fields,
                "different fields {name} at {n}"
            );
        }
        pairs += 1;
        total += events.len();
    }
    ensure!(pairs == 24 && total == 2931, "incomplete EXB2 inventory");
    println!(
        "{}",
        json!({"pairs":pairs,"cases":total,"checked":"ordered native roles, prefixes and fields"})
    );
    Ok(())
}
// The original 39 reports cover sets of inputs. Their concrete samples
// need not equal the solver's examples here. Compare every native prefix
// structurally, using the producer's (instance, observation) reference order.
pub(super) fn leaf_report(live: &Path) -> Result<Value> {
    let index = fs::read(live.join("report.json"))?;
    ensure!(
        sha(&index) == "48f7acd55a46f7776812c20b446a098781e43eb5f7581b367c45802430177e3c",
        "expected the original leaf report"
    );
    Ok(serde_json::from_slice(&index)?)
}

pub(super) fn check_prefixes(out: &Path, live: &Path) -> Result<()> {
    let doc = leaf_report(live)?;
    let (mut cases, mut terminals) = (0, 0);
    for &(name, length, digest, _) in FIXTURES {
        let row = array(&doc["images"])?
            .iter()
            .find(|r| r["pair"] == name)
            .context("missing archive row")?;
        let refs = fs::read(live.join(format!("{name}.leaves.json")))?;
        ensure!(
            sha(&refs) == row["index_sha256"],
            "unbound leaf index {name}"
        );
        let refs: Value = serde_json::from_slice(&refs)?;
        let proof = fs::read(out.join(format!("{name}.json")))?;
        let ack: Value = serde_json::from_slice(&fs::read(out.join(format!("{name}.ack")))?)?;
        ensure!(
            ack["report_sha256"] == sha(&proof) && ack["replay"] == "checked",
            "unbound report {name}"
        );
        let proof: Value = serde_json::from_slice(&proof)?;
        let (fixture, result) = (&proof["fixture"], &proof["result"]);
        ensure!(
            fixture["digest"] == digest
                && fixture["pair"] == name
                && fixture["length"] == length
                && fixture["artifacts"][2] == row["image"],
            "fixture changed for {name}"
        );
        let mut ordered = BTreeMap::new();
        for item in array(&refs["cases"])? {
            let id: [usize; 2] = serde_json::from_value(item["canonical"].clone())?;
            ensure!(ordered.insert(id, item).is_none(), "duplicate native ID");
        }
        let roles = array(&result["cases"][1])?;
        ensure!(
            ordered.len() == roles.len() && roles.len() == number(&row["counts"]["cases"])?,
            "different case counts {name}"
        );
        let ordered: Vec<_> = ordered.into_values().collect();
        let mut seen = vec![false; roles.len()];
        let paths = array(&result["terminals"][1])?;
        for word in paths {
            let mut prefix = Vec::new();
            for n in array(word)? {
                let i = number(n)?;
                let item = ordered.get(i).context("foreign index")?;
                prefix.push(item["canonical"].clone());
                ensure!(
                    item["site"] == roles[i] && array(&item["prefix"])? == prefix.as_slice(),
                    "different role or prefix {name}, {i}"
                );
                seen[i] = true;
            }
        }
        ensure!(
            seen.iter().all(|v| *v) && paths.len() == number(&row["counts"]["runs"])?,
            "missing case in {name}"
        );
        cases += roles.len();
        terminals += paths.len();
    }
    ensure!(
        cases == 892 && terminals == 240,
        "incomplete leaf inventory"
    );
    println!(
        "{}",
        json!({"pairs":FIXTURES.len(),"cases":cases,"terminals":terminals,"checked":"native roles and prefixes"})
    );
    Ok(())
}
