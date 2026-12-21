use sailspan::whole_model::{inference::*, *};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, env, fs, path::Path};

mod authorized;

fn sha(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

struct GrantCert {
    image_sha: String,
    layout_sha: String,
}

impl TrustedOuterExits for GrantCert {
    fn certify(&self, s: &ExitSubject<'_>) -> Result<BTreeMap<u64, String>, String> {
        let layout_sha = sha(s.layout.ok_or("missing layout")?.as_bytes());
        let p = authorized::GRANTS
            .iter()
            .find(|g| g.1 == self.image_sha && g.2 == self.layout_sha)
            .ok_or_else(|| {
                format!(
                    "unapproved fixture image={} layout={}",
                    self.image_sha, self.layout_sha
                )
            })?;
        if sha(s.machine) != p.1
            || layout_sha != p.2
            || s.entry != 0
            || s.model_sha256 != authorized::MODEL
            || s.binding.stack_top != 262144
            || s.binding.code_base != 0
            || !s.binding.parameter_registers.is_empty()
        {
            return Err("out of scope".into());
        }
        Ok(p.4
            .iter()
            .map(|off| {
                (
                    *off,
                    format!(
                        "fixed archive loader {} with {} certifies XDP outer return to 0xfffffffe on every legal arrival at {off}",
                        p.0, p.3
                    ),
                )
            })
            .collect())
    }
}

fn main() {
    if let Err(err) = run() {
        eprintln!("ERR: {err}");
        std::process::exit(1);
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
        let end = (start + size).min(bytes.len());
        let mut off = start;
        while off + 8 <= end {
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

fn run() -> Result<(), String> {
    let mut args: Vec<String> = env::args().skip(1).collect();
    let all = args.last().is_some_and(|s| s == "--all-leaves");
    if all {
        args.pop();
    }
    if args.len() != 5 && !(args.len() == 6 && args[4] == "--inputs") {
        return Err(
            "usage: qemu_paths <host_inputs_dir> <pair_name> <packet_len> <out_json> (<seed> [--all-leaves] | --inputs <assignment.json>)".into(),
        );
    }
    let root = Path::new(&args[0]);
    let pair_name = &args[1];
    let packet_len: usize = args[2].parse().map_err(|e| format!("bad len: {e}"))?;
    let out_path = Path::new(&args[3]);

    let pair_path = root.join(format!("{pair_name}.pair.json"));
    let pair: Value = serde_json::from_slice(&fs::read(&pair_path).map_err(|e| e.to_string())?)
        .map_err(|e| e.to_string())?;

    let left_rel = pair["left"]["program"]
        .as_str()
        .ok_or("missing left.program")?;
    let right_rel = pair["right"]["program"]
        .as_str()
        .ok_or("missing right.program")?;
    let right_layout_rel = pair["right"]["layout"]
        .as_str()
        .ok_or("missing right.layout")?;

    let left_bytes = fs::read(root.join(left_rel)).map_err(|e| e.to_string())?;
    let right_bytes = fs::read(root.join(right_rel)).map_err(|e| e.to_string())?;
    let right_layout =
        fs::read_to_string(root.join(right_layout_rel)).map_err(|e| e.to_string())?;

    let (_, elf_map) = ebpf::xdp_binding(&left_bytes)?;
    let mut right_binding_val = pair["right"]["binding"].clone();
    let is_rv32 = right_binding_val["isa"].as_str() == Some("rv32");
    let mode = if pair_name.contains("-llvm-aot") {
        "llvm-aot"
    } else if pair_name.contains("-jit") {
        "jit"
    } else {
        "ebpf"
    };
    let img_sha = sha(&right_bytes);
    let lay_sha = sha(right_layout.as_bytes());
    if is_rv32 {
        if mode == "jit" {
            let jumps = scan_jit_jumps(&right_bytes, &right_layout);
            right_binding_val["rv32"] = json!({
                "format": "rv32im-le",
                "image_sha256": img_sha,
                "layout_sha256": lay_sha,
                "mode": "jit",
                "internal_jumps": jumps,
            });
        } else {
            right_binding_val["rv32"] = json!({
                "format": "rv32imc-le",
                "image_sha256": img_sha,
                "layout_sha256": lay_sha,
                "mode": mode,
            });
        }
    }
    let mut right_binding: Binding =
        serde_json::from_value(right_binding_val).map_err(|e| format!("binding: {e}"))?;

    let limits = Limits {
        packet_capacity: packet_len,
        max_steps: pair["max_steps"].as_u64().unwrap_or(2048) as usize,
        max_paths: pair["max_paths"].as_u64().unwrap_or(16384) as usize,
        map: elf_map.clone(),
        ..Limits::default()
    };
    let pins = BTreeMap::from([("packet_length".to_string(), packet_len as u64)]);

    if is_rv32 {
        let cert = GrantCert {
            image_sha: img_sha.clone(),
            layout_sha: lay_sha.clone(),
        };
        right_binding.bind_outer_exits(&right_bytes, Some(&right_layout), &limits, &cert)?;
    }

    let mut contract = tree_verification::InputContract::from_limits(&limits);
    contract.min_packet_length = packet_len;
    contract.fixed_inputs = pins.clone();

    let seed = if args.len() == 5 {
        Some(args[4].parse::<u64>().map_err(|e| e.to_string())?)
    } else {
        None
    };
    let result = infer(
        &right_bytes,
        Some(&right_layout),
        &right_binding,
        &limits,
        &pins,
    )?;
    let mut inventory = Vec::new();
    let paths = if all {
        let (cases, paths) = tree_verification::all_leaf_paths(
            &result,
            &contract,
            seed.ok_or("all leaves requires seed")?,
        )?;
        inventory = cases;
        paths
    } else if let Some(seed) = seed {
        tree_verification::sample_paths(&result, &contract, seed)?
    } else {
        let bytes = fs::read(&args[5]).map_err(|e| e.to_string())?;
        let inputs = serde_json::from_slice(&bytes).map_err(|e| e.to_string())?;
        tree_verification::replay_paths(&result, &contract, &inputs)?
    };
    let mut doc = json!({"seed":seed,"map":limits.map,"binding":pair["right"]["binding"],"image":img_sha,"layout":lay_sha,"mode":mode,
        "packet_base":right_binding.packet_base,"ctx_base":right_binding.ctx_base,
        "stack_top":right_binding.stack_top,"trees":result.trees.keys().collect::<Vec<_>>(),"paths":paths});
    if all {
        doc["inventory"] = json!(inventory);
    }
    fs::write(out_path, serde_json::to_vec_pretty(&doc).unwrap()).map_err(|e| e.to_string())
}
