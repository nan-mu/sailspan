//! Offline, pinned Stage 2 validation. The exit declarations are the
//! original archive grants used by the QEMU leaf checker, limited to the
//! exact pair manifest, both machines and layout checked here.
use anyhow::{Context, Result, bail, ensure};
use sailspan::whole_model::{
    inference::infer,
    tree_verification::{InputContract, paired::joint},
    *,
};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, env, fs, io::Write, path::Path, time::Instant};
mod fixtures;
mod requests;
mod summary;
use fixtures::{FIXTURES, MODEL};

fn sha(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}
struct Grant<'a> {
    digest: &'a str,
    machine: &'a [u8],
    layout: &'a str,
    exits: &'static [u64],
}
impl TrustedOuterExits for Grant<'_> {
    fn certify(&self, s: &ExitSubject<'_>) -> std::result::Result<BTreeMap<u64, String>, String> {
        if s.machine != self.machine
            || s.layout != Some(self.layout)
            || s.model_sha256 != MODEL
            || s.entry != 0
            || s.binding.stack_top != 262144
            || s.binding.code_base != 0
            || !s.binding.parameter_registers.is_empty()
            || self.exits.is_empty()
        {
            return Err("outside the archived exit grant".into());
        }
        Ok(self
            .exits
            .iter()
            .map(|&pc| {
                (
                    pc,
                    format!(
                        "pinned archive {} certifies XDP outer return at {pc}",
                        self.digest
                    ),
                )
            })
            .collect())
    }
}
fn scan_jit_jumps(bytes: &[u8], layout: &str) -> Vec<Value> {
    let mut jumps = Vec::new();
    let v: Value = match serde_json::from_str(layout) {
        Ok(v) => v,
        Err(_) => return jumps,
    };
    let Some(regions) = v["regions"].as_array() else {
        return jumps;
    };
    for reg in regions {
        if reg["kind"].as_str() != Some("code") {
            continue;
        }
        let start = reg["offset"].as_u64().unwrap_or(0) as usize;
        let size = reg["size"].as_u64().unwrap_or(0) as usize;
        let end = start.saturating_add(size).min(bytes.len());
        let mut off = start;
        while off.saturating_add(8) <= end {
            let w0 = u32::from_le_bytes(bytes[off..off + 4].try_into().unwrap());
            let w1 = u32::from_le_bytes(bytes[off + 4..off + 8].try_into().unwrap());
            let op0 = w0 & 0x7f;
            let op1 = w1 & 0x7f;
            let rd0 = (w0 >> 7) & 0x1f;
            let rd1 = (w1 >> 7) & 0x1f;
            let rs1 = (w1 >> 15) & 0x1f;
            let funct3 = (w1 >> 12) & 0x7;
            // AUIPC rd0, imm20 followed by JALR x0, imm12(rd0)
            if op0 == 0x17 && op1 == 0x67 && funct3 == 0 && rd1 == 0 && rd0 != 0 && rs1 == rd0 {
                let hi = (w0 & 0xfffff000) as i32;
                let lo = (w1 as i32) >> 20;
                let target = (off as i64) + (hi as i64) + (lo as i64);
                if target >= start as i64 && (target as usize) < end && (target % 4 == 0) {
                    jumps.push(json!({
                        "kind": "auipc-jalr",
                        "at": off as u32,
                        "target": target as u32,
                        "rd": 0u32,
                    }));
                }
            }
            off += 4;
        }
    }
    jumps
}
const FULL_LENGTH: usize = 8258;
fn request(name: &str) -> Result<(Vec<u8>, &'static str)> {
    let program = name.split_once('-').context("missing task name")?.0;
    let &(_, head, expected) = requests::REQUESTS
        .iter()
        .find(|v| v.0 == program)
        .context("not an EXB2 task")?;
    let mut data = head.to_vec();
    data.resize(FULL_LENGTH, 0xcc);
    ensure!(sha(&data) == expected, "invalid EXB2 request");
    Ok((data, expected))
}

fn run(root: &Path, name: &str, output: &Path, verify: bool, body: bool) -> Result<()> {
    let start = Instant::now();
    let fixture_name = if body {
        format!("{name}-short")
    } else {
        name.to_owned()
    };
    let &(_, length, digest, exits) = FIXTURES
        .iter()
        .find(|f| f.0 == fixture_name)
        .context("unlisted pair")?;
    let manifest = fs::read(root.join(format!("{fixture_name}.pair.json")))?;
    let pair: Value = serde_json::from_slice(&manifest)?;
    let length = if body {
        let full: Value =
            serde_json::from_slice(&fs::read(root.join(format!("{name}.pair.json")))?)?;
        for k in ["left", "right", "observation", "max_paths"] {
            ensure!(pair[k] == full[k], "changed {k} binding");
        }
        ensure!(
            length == 0 && full["contract"]["max_packet_length"] == FULL_LENGTH,
            "wrong EXB2 contract"
        );
        FULL_LENGTH
    } else {
        length
    };
    let load = |p: &Value| -> Result<Vec<u8>> {
        let rel = Path::new(p.as_str().context("missing artifact")?);
        ensure!(
            rel.components()
                .all(|c| matches!(c, std::path::Component::Normal(_))),
            "invalid artifact path"
        );
        Ok(fs::read(root.join(rel))?)
    };
    let a = load(&pair["left"]["program"])?;
    let b = load(&pair["right"]["program"])?;
    let layout = String::from_utf8(load(&pair["right"]["layout"])?)?;
    let hashes = [sha(&manifest), sha(&a), sha(&b), sha(layout.as_bytes())];
    ensure!(
        sha(hashes.concat().as_bytes()) == digest,
        "archive fingerprint mismatch for {name}"
    );
    let (mut left, map) = ebpf::xdp_binding(&a).map_err(anyhow::Error::msg)?;
    if let Some(base) = pair["left"]["binding"]["packet_base"].as_u64() {
        left.packet_base = base;
    }
    let limits = Limits {
        packet_capacity: length,
        map,
        max_steps: if body {
            8192
        } else {
            pair["max_steps"].as_u64().unwrap_or(2048) as usize
        },
        max_paths: pair["max_paths"].as_u64().unwrap_or(16384) as usize,
        ..Limits::default()
    };
    let mut binding = pair["right"]["binding"].clone();
    if binding["isa"] == "rv32" {
        let jit = name.contains("-jit");
        let mut rv = json!({"format":if jit {"rv32im-le"}else{"rv32imc-le"},
            "image_sha256":hashes[2],"layout_sha256":hashes[3],"mode":if jit{"jit"}else{"llvm-aot"}});
        if jit {
            rv["internal_jumps"] = json!(scan_jit_jumps(&b, &layout));
        }
        binding["rv32"] = rv;
    }
    let mut right: Binding = serde_json::from_value(binding)?;
    if !exits.is_empty() {
        right
            .bind_outer_exits(
                &b,
                Some(&layout),
                &limits,
                &Grant {
                    digest,
                    machine: &b,
                    layout: &layout,
                    exits,
                },
            )
            .map_err(anyhow::Error::msg)?;
    }
    let mut contract = InputContract::from_limits(&limits);
    contract.min_packet_length = length;
    contract
        .fixed_inputs
        .insert("packet_length".into(), length as u64);
    let mut metadata =
        json!({"pair":name,"artifacts":hashes,"length":length,"rv_model":MODEL,"digest":digest});
    if body {
        let (bytes, hash) = request(name)?;
        contract.fixed_inputs.extend(
            bytes
                .into_iter()
                .enumerate()
                .map(|(i, x)| (format!("packet_{i}"), u64::from(x))),
        );
        metadata["request_sha256"] = json!(hash);
        metadata["max_steps"] = json!(limits.max_steps);
    }
    let pins = &contract.fixed_inputs;
    let l = infer(&a, None, &left, &limits, pins).map_err(anyhow::Error::msg)?;
    eprintln!("left {name} in {:?}", start.elapsed());
    let r = infer(&b, Some(&layout), &right, &limits, pins).map_err(anyhow::Error::msg)?;
    eprintln!("inferred {name} in {:?}", start.elapsed());
    let path = output.join(format!("{name}.json"));
    if !verify {
        fs::create_dir_all(output)?;
        let report = joint::analyze(&l, &r, &contract);
        let mut temp = tempfile::NamedTempFile::new_in(output)?;
        serde_json::to_writer(&mut temp, &json!({"fixture":metadata,"result":report}))?;
        temp.flush()?;
        temp.persist_noclobber(&path)?;
        eprintln!(
            "analyzed {name} in {:?}: {:?} {:?}",
            start.elapsed(),
            report.decision,
            report.reason
        );
    }
    let bytes = fs::read(path)?;
    let saved: Value = serde_json::from_slice(&bytes)?;
    ensure!(
        saved["fixture"] == metadata,
        "evidence for a different pair"
    );
    let replayed =
        joint::replay(&l, &r, &contract, &saved["result"]).map_err(anyhow::Error::msg)?;
    let trace = replayed.refinement.as_ref().context("no trace result")?;
    let relation = replayed.relation.as_ref().context("no relation result")?;
    println!(
        "{}",
        json!({"pair":name,"digest":digest,"length":length,"report_sha256":sha(&bytes),
        "decision":replayed.decision,"refinement":trace.verdict,"plans":trace.plans.len(),
        "supported":relation.supported.len(),"exclusions":relation.rejected.len(),"rounds":relation.rounds.len(),
        "counts":relation.directories.each_ref().map(|d|&d.counts),
        "replay":"checked","ms":start.elapsed().as_millis()})
    );
    Ok(())
}

fn main() -> Result<()> {
    let args = env::args().skip(1).collect::<Vec<_>>();
    match args.as_slice() {
        [flag, out, live] if flag == "--check-prefixes" => {
            summary::check_prefixes(Path::new(out), Path::new(live))
        }
        [flag, out, live] if flag == "--check-models" => {
            summary::check_models(Path::new(out), Path::new(live))
        }
        [cmd] if cmd == "--list" => {
            for item in FIXTURES {
                println!("{}", item.0);
            }
            Ok(())
        }
        [cmd] if cmd == "--list-bodies" => {
            for (name, ..) in FIXTURES {
                if let Some(full) = name.strip_suffix("-short") {
                    println!("{full}");
                }
            }
            Ok(())
        }
        [cmd, out] if cmd == "--summary" || cmd == "--summary-bodies" => {
            summary::render(Path::new(out), cmd == "--summary-bodies")
        }
        [root, name, out] => run(Path::new(root), name, Path::new(out), false, false),
        [root, name, out, flag] if flag == "--body" => {
            run(Path::new(root), name, Path::new(out), false, true)
        }
        [root, name, out, flag, replay] if flag == "--body" && replay == "--replay" => {
            run(Path::new(root), name, Path::new(out), true, true)
        }
        [root, name, out, flag] if flag == "--replay" => {
            run(Path::new(root), name, Path::new(out), true, false)
        }
        _ => bail!(
            "usage: stage2_archive --list[-bodies] | --summary[-bodies] OUT | --check-models OUT LIVE | --check-prefixes OUT LIVE | HOST NAME OUT [--body] [--replay]"
        ),
    }
}
