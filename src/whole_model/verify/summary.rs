//! Untrusted two-instruction candidates, independently recomputed against the
//! generated Sail adapter. A local result never decides the pair verdict.
use super::{Loaded, Pair};
use crate::whole_model::{Isa, image::Image, validate_binding};
use anyhow::{Context, Result, anyhow, ensure};
use serde::Serialize;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{fs, path::Path, process::Command};

const THEORIES: &[(&str, &str)] = &[
    (
        "BlockSummary.v",
        include_str!("../../../proof/BlockSummary.v"),
    ),
    ("FirstWrite.v", include_str!("../../../proof/FirstWrite.v")),
    (
        "CompactLoop.v",
        include_str!("../../../proof/CompactLoop.v"),
    ),
    (
        "production/Ebpf.v",
        include_str!("../../../proof/production/Ebpf.v"),
    ),
    (
        "production/LoopIteration.v",
        include_str!("../../../proof/production/LoopIteration.v"),
    ),
    (
        "production/DropImage.v",
        include_str!("../../../proof/production/DropImage.v"),
    ),
];
const SUPPORT_SOURCES: &str = include_str!("../../../proof/production/support-sources.sha256");
const GENERATED: [(&str, &str); 2] = [
    (
        "ebpf_xdp_types",
        "8b1bcd1197d837ee075c52a50f1d16a9e1b2a3325d1b986462d1360d9cf57990",
    ),
    (
        "ebpf_xdp",
        "fa18ff67676764d974a1cff53c9c55c7eb1cdc03295e0040ca34dea708ec7b0e",
    ),
];
fn digest(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

#[derive(Serialize)]
#[serde(tag = "rule", rename_all = "snake_case")]
enum Claim {
    ConstantReturn {
        action: u32,
    },
    FirstFallthrough {
        increment: u64,
        stop_value: u64,
        backedges: &'static str,
    },
}

impl Claim {
    fn preconditions(&self) -> Value {
        match self {
            Self::ConstantReturn { .. } => json!({"byte_pc":0, "observe_gprs":false,"dirty_gprs":0,
                "gprs":"arbitrary","packet":"arbitrary","entry_point":"xdp_initialize_ebpf"}),
            Self::FirstFallthrough { .. } => {
                json!({"slot_pc":0,"host_endian":"little","observe_gprs":true,
                "dirty_gprs":0,"r0":"arbitrary","packet":"arbitrary","entry_point":"execute_ebpf_word"})
            }
        }
    }
}

#[derive(Serialize)]
struct Candidate {
    binding: Value,
    words: [u64; 2],
    file_offsets: [u64; 2],
    claim: Claim,
    preconditions: Value,
}

fn candidate(side: &Loaded<'_>, pair: &Pair) -> Result<Candidate> {
    let binding = &side.side.binding;
    ensure!(
        matches!(binding.isa, Isa::Ebpf),
        "checked summary requires eBPF"
    );
    ensure!(
        crate::whole_model::local::ranked::is_upstream_ebpf(&side.model),
        "unrecognized generated model"
    );
    let limits = pair.contract.limits(pair.max_steps, pair.max_paths);
    validate_binding(binding, &limits, side.code.len()).map_err(|e| anyhow!(e))?;
    let image = Image::load_with_layout(
        &side.code,
        binding,
        side.layout.as_deref(),
        limits.map.as_ref(),
    )
    .map_err(|e| anyhow!(e))?;
    ensure!(image.entry == 0, "summary requires entry zero");
    let mut words = [0; 2];
    let mut file_offsets = [0; 2];
    for (index, pc) in [0, 8].into_iter().enumerate() {
        let instruction = image
            .instructions
            .get(&pc)
            .context("missing aligned instruction")?;
        ensure!(
            instruction.unresolved.is_none() && instruction.extra == 0,
            "requires a resolved single-slot instruction at {pc}"
        );
        let start = usize::try_from(instruction.file_offset)?;
        ensure!(
            side.code.get(start..).and_then(|tail| tail.get(..8))
                == Some(instruction.word.to_le_bytes().as_slice()),
            "instruction differs from file at {start}"
        );
        words[index] = instruction.word;
        file_offsets[index] = instruction.file_offset;
    }
    let claim = match words {
        [mov, 0x95] if mov as u32 == 0xb4 && image.instructions.len() == 2 => {
            Claim::ConstantReturn {
                action: (mov >> 32) as u32,
            }
        }
        [0x0000_0001_0000_0007, 0x0000_0005_fffe_0055] => Claim::FirstFallthrough {
            increment: 1,
            stop_value: 5,
            backedges: "(4 - entry_r0) mod 2^64",
        },
        _ => anyhow::bail!("entry instructions have no checked summary"),
    };
    Ok(Candidate {
        binding: side.evidence(),
        words,
        file_offsets,
        preconditions: claim.preconditions(),
        claim,
    })
}

fn receipt(manifest: &Path) -> Result<(Value, [Candidate; 2], Value)> {
    let bytes = fs::read(manifest)?;
    let pair: Pair = serde_json::from_slice(&bytes)?;
    let dir = manifest.parent().unwrap_or(Path::new("."));
    let left = candidate(&Loaded::read(dir, &pair.left)?, &pair)?;
    let right = candidate(&Loaded::read(dir, &pair.right)?, &pair)?;
    let candidates = [left, right];
    let instantiation = json!({"manifest_sha256":digest(&bytes), "contract":pair.contract,
        "observation":pair.observation.unwrap_or(super::ObservationMode::OrderedTrace)});
    Ok((
        json!({
            "schema": "sailspan.sail-summary.v1", "input_contract":"all typed states satisfying the recorded per-side preconditions",
            "rocq": "9.2 5.2.1", "sail": "0.20.3", "upstream_ebpf": "767a79b954aeec91464303220a65f92008cbdb8f",
            "generated": GENERATED, "support_sources_sha256":digest(SUPPORT_SOURCES.as_bytes()), "rules": THEORIES.iter().map(|(path,src)| (*path,digest(src.as_bytes()))).collect::<std::collections::BTreeMap<_,_>>(),
            "sides": candidates,
        }),
        candidates,
        instantiation,
    ))
}

pub fn summarize(manifest: &Path) -> Result<()> {
    println!("{}", serde_json::to_string_pretty(&receipt(manifest)?.0)?);
    Ok(())
}

pub fn check(manifest: &Path, saved: &Path, support: &Path, generated: &Path) -> Result<()> {
    let (expected, candidates, instantiation) = receipt(manifest)?;
    let received: Value = serde_json::from_slice(&fs::read(saved)?)?;
    ensure!(
        received == expected,
        "summary differs from the current image, binding or rule"
    );
    let work = tempfile::tempdir()?;
    let base = work.path().join("model");
    fs::create_dir(&base)?;
    for (module, hash) in GENERATED {
        let file = format!("{module}.v");
        let bytes = fs::read(generated.join(&file)).with_context(|| file.clone())?;
        ensure!(
            digest(&bytes) == hash,
            "generated source digest mismatch for {module}"
        );
        fs::write(base.join(file), bytes)?;
    }
    let theory = work.path().join("theory");
    fs::create_dir_all(theory.join("production"))?;
    for &(path, source) in THEORIES {
        fs::write(theory.join(path), source)?;
    }
    let mut statements = String::from(
        "From SailStdpp Require Import Base.\nRequire Import ebpf_xdp_types.\nFrom Sailspan.production Require DropImage LoopIteration.\nImport ListNotations.\n",
    );
    for (index, c) in candidates.iter().enumerate() {
        let [first, second] = c.words;
        let words = format!("(Ox\"{first:016x}\") (Ox\"{second:016x}\")");
        match c.claim {
            Claim::ConstantReturn { action } => statements.push_str(&format!(
                "Lemma side{index} : DropImage.returns_constant [Ox\"{first:016x}\"; Ox\"{second:016x}\"] {action}%Z.\nProof. intros regs gprs mem tags output cs. destruct regs. vm_compute. reflexivity. Qed.\n"
            )),
            Claim::FirstFallthrough { .. } => statements.push_str(&format!(
                "Definition side{index} : LoopIteration.describes {words} := LoopIteration.checked_loop.\n"
            )),
        }
        statements.push_str(&format!("Print Assumptions side{index}.\n"));
    }
    let paired_projection = matches!((&candidates[0].claim, &candidates[1].claim),
        (Claim::ConstantReturn { action: left }, Claim::ConstantReturn { action: right }) if left == right);
    if paired_projection {
        statements.push_str("Definition pair_objects := DropImage.same_return_projection _ _ _ side0 side1.\nPrint Assumptions pair_objects.\n");
    }
    fs::write(base.join("Instance.v"), statements)?;
    let version = Command::new("rocq").arg("--print-version").output()?;
    ensure!(
        version.status.success() && version.stdout.trim_ascii() == b"9.2 5.2.1",
        "requires Rocq 9.2 with OCaml 5.2.1"
    );
    // Compile only the pinned sources in a fresh load path. User-supplied
    // compiled objects never enter the proof environment.
    let libraries = work.path().join("libraries");
    let mut modules = Vec::new();
    for line in SUPPORT_SOURCES.lines() {
        let (hash, path) = line
            .split_once("  ")
            .context("invalid support source lock")?;
        let bytes = fs::read(support.join(path)).with_context(|| path.to_owned())?;
        ensure!(
            digest(&bytes) == hash,
            "support source digest mismatch for {path}"
        );
        let destination = libraries.join(path);
        fs::create_dir_all(destination.parent().context("missing source directory")?)?;
        fs::write(&destination, bytes)?;
        modules.push(destination);
    }
    let run = |mode: &str, args: &[&str]| -> Result<()> {
        let mut rocq = Command::new("rocq");
        rocq.current_dir(&base)
            .env_remove("COQPATH")
            .env_remove("ROCQPATH")
            .arg(mode);
        for (path, library) in [
            ("stdpp-stdpp-1.13.0/stdpp", "stdpp"),
            ("stdpp-stdpp-1.13.0/stdpp_bitvector", "stdpp.bitvector"),
            ("coq-sail-0.20.3/src-stdpp", "SailStdpp"),
        ] {
            rocq.arg(if library == "SailStdpp" { "-R" } else { "-Q" })
                .arg(libraries.join(path))
                .arg(library);
        }
        let out = rocq
            .args(["-Q", ".", "", "-Q"])
            .arg(&theory)
            .arg("Sailspan")
            .args(args)
            .output()?;
        ensure!(
            out.status.success(),
            "rocq {mode} {} failed: {}",
            args.join(" "),
            String::from_utf8_lossy(&out.stderr)
        );
        Ok(())
    };
    for module in &modules {
        run(
            "compile",
            &["-q", module.to_str().context("non-UTF8 temporary path")?],
        )?;
    }
    for module in ["ebpf_xdp_types.v", "ebpf_xdp.v"] {
        run("compile", &["-q", module])?;
    }
    for &(path, _) in THEORIES {
        let module = theory.join(path);
        run(
            "compile",
            &["-q", module.to_str().context("non-UTF8 temporary path")?],
        )?;
    }
    run("compile", &["-q", "Instance.v"])?;
    run("check", &["-silent", "-o", "Instance"])?;
    println!(
        "{}",
        json!({"checked_components":candidates.iter().map(|c|json!({"claim": &c.claim, "preconditions": &c.preconditions})).collect::<Vec<_>>(),
        "instantiation":instantiation, "equal_projection_if_entry_objects_agree":paired_projection,
        "summary_sha256":digest(&serde_json::to_vec(&expected)?), "result":{"verdict":crate::equivalence::Verdict::Undecided,"reason":"whole-program certification pending"}})
    );
    Ok(())
}
