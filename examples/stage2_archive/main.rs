//! Offline, pinned Stage 2 validation. The exit declarations are the
//! original archive grants used by the QEMU leaf checker, limited to the
//! exact pair manifest, both machines and layout checked here.
use anyhow::{Context, Result, bail, ensure};
use sailspan::whole_model::{
    inference::infer,
    tree_verification::{InputContract, effects::MapIsolation, paired::joint},
    *,
};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, env, fs, io::Write, path::Path, time::Instant};
mod effects;
mod fixtures;
mod network;
mod requests;
mod runs;
mod summary;
#[cfg(test)]
mod tests;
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

#[derive(Clone, Copy, PartialEq, Eq)]
enum Domain {
    Historical,
    Body,
    Range,
}

struct Experiment {
    a: Vec<u8>,
    b: Vec<u8>,
    layout: String,
    left: Binding,
    right: Binding,
    limits: Limits,
    contract: InputContract,
    metadata: Value,
}

fn prepare(root: &Path, name: &str, domain: Domain) -> Result<Experiment> {
    let body = domain == Domain::Body;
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
    let length = if domain == Domain::Range {
        ensure!(
            length > 0 && pair["contract"]["max_packet_length"] == 1518,
            "range check requires one of the five network programs"
        );
        1518
    } else if body {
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
    let (mut left, mut map) = ebpf::xdp_binding(&a).map_err(anyhow::Error::msg)?;
    if domain == Domain::Range {
        let binding: Binding = serde_json::from_value(pair["left"]["binding"].clone())?;
        let declared: Option<MapContract> =
            serde_json::from_value(pair["contract"]["map"].clone())?;
        // xdp_binding chooses an ELF symbol number as the logical map ID.
        // In this experiment the manifest names the shared map explicitly.
        if let (Some(elf), Some(shared)) = (&mut map, &declared) {
            elf.id = shared.id;
        }
        ensure!(
            binding.entry == left.entry
                && binding.isa == left.isa
                && binding.rv32.is_none()
                && binding.stack_top == left.stack_top
                && binding.code_base == left.code_base
                && binding.ctx_base == left.ctx_base
                && binding.parameter_registers == left.parameter_registers
                && binding.lookup_target == left.lookup_target
                && map == declared
                && binding.map.as_ref().map(|m| &m.symbol) == left.map.as_ref().map(|m| &m.symbol),
            "manifest and ELF disagree on the entry or map"
        );
        left = binding;
    } else if let Some(base) = pair["left"]["binding"]["packet_base"].as_u64() {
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
    let mut metadata =
        json!({"pair":name,"artifacts":hashes,"length":length,"rv_model":MODEL,"digest":digest});
    if !body && length > 0 {
        ensure!(
            Isa::Ebpf.model_sha256() == fixtures::EBPF_MODEL && Isa::Rv32.model_sha256() == MODEL,
            "different Sail model"
        );
        metadata["ebpf_model"] = json!(fixtures::EBPF_MODEL);
        metadata["limits"] = json!(limits);
        metadata["bindings"] = json!([left, right]);
    }
    if domain == Domain::Range {
        metadata["length"] = json!([0, length]);
    } else {
        contract.min_packet_length = length;
        contract
            .fixed_inputs
            .insert("packet_length".into(), length as u64);
    }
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
    Ok(Experiment {
        a,
        b,
        layout,
        left,
        right,
        limits,
        contract,
        metadata,
    })
}

fn run(
    root: &Path,
    name: &str,
    output: &Path,
    verify: bool,
    domain: Domain,
    options: joint::Options,
) -> Result<()> {
    let start = Instant::now();
    let Experiment {
        a,
        b,
        layout,
        left,
        right,
        limits,
        contract,
        mut metadata,
    } = prepare(root, name, domain)?;
    let pins = &contract.fixed_inputs;
    let l = infer(&a, None, &left, &limits, pins).map_err(anyhow::Error::msg)?;
    eprintln!("left {name} in {:?}", start.elapsed());
    let r = infer(&b, Some(&layout), &right, &limits, pins).map_err(anyhow::Error::msg)?;
    eprintln!("inferred {name} in {:?}", start.elapsed());
    let path = output.join(format!("{name}.json"));
    if !verify {
        fs::create_dir_all(output)?;
        let report = joint::analyze_with(&l, &r, &contract, options);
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
    if domain == Domain::Historical && saved["result"]["projection"] == "joint-observations-v1" {
        // Legacy receipts predate explicit model and resolved binding fields.
        let f = metadata.as_object_mut().context("fixture")?;
        for k in ["ebpf_model", "bindings", "limits"] {
            f.remove(k);
        }
    }
    ensure!(
        saved["fixture"] == metadata,
        "evidence for a different pair"
    );
    let replayed = joint::replay_with(&l, &r, &contract, options, &saved["result"])
        .map_err(anyhow::Error::msg)?;
    let trace = replayed.refinement.as_ref().context("no trace result")?;
    let relation = replayed.relation.as_ref().context("no relation result")?;
    println!(
        "{}",
        json!({"pair":name,"digest":metadata["digest"],"length":metadata["length"],"report_sha256":sha(&bytes),
        "decision":replayed.decision,"refinement":trace.verdict,"plans":trace.plans.len(),
        "shared":replayed.shared.as_ref().map(|s| &s.verdict),
        "supported":relation.supported.len(),"exclusions":relation.rejected.len(),"rounds":relation.rounds.len(),
        "counts":relation.directories.each_ref().map(|d|&d.counts),
        "replay":"checked","ms":start.elapsed().as_millis()})
    );
    Ok(())
}

fn joint_options(flags: &[String]) -> Result<joint::Options> {
    let maps = match flags {
        [] => None,
        [f] if f == "--isolated-map" => Some(MapIsolation::EXCLUSIVE),
        _ => bail!("expected at most one --isolated-map option"),
    };
    Ok(joint::Options { maps })
}

fn main() -> Result<()> {
    let args = env::args().skip(1).collect::<Vec<_>>();
    match args.as_slice() {
        [cmd, root, name, out, flags @ ..] if cmd == "--effects" => {
            effects::run(Path::new(root), name, Path::new(out), flags)
        }
        [flag, root, out, live, flags @ ..] if flag == "--network-runs" => runs::check(
            Path::new(root),
            Path::new(out),
            Path::new(live),
            joint_options(flags)?,
        ),
        [cmd, root, out, flags @ ..] if cmd == "--network" => {
            let range = match flags {
                [] => false,
                [f] if f == "--range" => true,
                _ => bail!("expected --network HOST OUT [--range]"),
            };
            network::render(Path::new(root), Path::new(out), range)
        }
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
        [cmd] if cmd == "--list-range" => {
            for (name, length, ..) in FIXTURES {
                if *length != 0 {
                    println!("{name}");
                }
            }
            Ok(())
        }
        [cmd, out] if cmd == "--summary" || cmd == "--summary-bodies" => {
            summary::render(Path::new(out), cmd == "--summary-bodies")
        }
        [root, name, out, flags @ ..] if !root.starts_with("--") => {
            let (flags, verify) = match flags.split_last() {
                Some((last, rest)) if last == "--replay" => (rest, true),
                _ => (flags, false),
            };
            let (domain, flags) = match flags {
                [f, rest @ ..] if f == "--body" => (Domain::Body, rest),
                [f, rest @ ..] if f == "--range" => (Domain::Range, rest),
                _ => (Domain::Historical, flags),
            };
            run(
                Path::new(root),
                name,
                Path::new(out),
                verify,
                domain,
                joint_options(flags)?,
            )
        }
        _ => bail!(
            "usage: stage2_archive --list[-bodies|-range] | --summary[-bodies] OUT | --network HOST OUT [--range] | --network-runs HOST OUT LIVE [--isolated-map] | --check-models OUT LIVE | --check-prefixes OUT LIVE | --effects HOST NAME OUT [--left NAME] [--range] [--also-isolated-map] [--partition-writes] [--replay] | HOST NAME OUT [--body|--range] [--isolated-map] [--replay]"
        ),
    }
}
