//! Untrusted two-instruction candidates, independently recomputed against the
//! generated Sail adapter. Only a complete paired theorem decides equivalence.
use super::{Loaded, Pair};
use crate::whole_model::{Isa, MAX_PACKET_LENGTH, checked_image};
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
    (
        "production/WholeImage.v",
        include_str!("../../../proof/production/WholeImage.v"),
    ),
];
const SUPPORT_SOURCES: &str = include_str!("../../../proof/production/support-sources.sha256");
// Digest of sorted relative source names, NUL separators, and SHA-256 bytes
// from the Stdlib 9.1.0 release installed with the checked Rocq toolchain.
const STDLIB: &str = "2b76ea46179eb2475ccd9f73f48cb49ec9cd18c693f81b9df2046c0e39c739c9";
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
struct BackedgeCount {
    subtract_r0_from: u64,
    modulus_bits: u8,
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
        backedges: BackedgeCount,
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
    ensure!(
        limits.packet_capacity <= MAX_PACKET_LENGTH,
        "packet exceeds model capacity"
    );
    let image = checked_image(&side.code, binding, &limits, side.layout.as_deref())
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
            backedges: BackedgeCount {
                subtract_r0_from: 4,
                modulus_bits: 64,
            },
        },
        _ => anyhow::bail!("entry instructions have no checked summary"),
    };
    Ok(Candidate {
        binding: {
            let mut identity = side.evidence();
            identity["source"] = serde_json::to_value(binding)?;
            identity
        },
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
    let limits = pair.contract.limits(pair.max_steps, pair.max_paths);
    let contract = super::contract(&pair.contract, &limits)?;
    let domain = crate::equivalence::check_contract_only(&contract);
    ensure!(
        domain.obligations.is_empty(),
        "input contract: {}",
        domain
            .obligations
            .iter()
            .map(|o| o.detail.as_str())
            .collect::<Vec<_>>()
            .join(", ")
    );
    let instantiation = json!({"manifest_sha256":digest(&bytes), "contract":pair.contract,
        "sources":[pair.left,pair.right],"contract_queries":domain.queries,
        "observation":pair.observation.unwrap_or(super::ObservationMode::OrderedTrace)});
    Ok((
        json!({
            "schema": "sailspan.sail-summary.v1", "input_contract":"all typed states satisfying the recorded per-side preconditions",
            "rocq": "9.2 5.2.1", "stdlib":{"version":"9.1.0","source_sha256":STDLIB}, "sail": "0.20.3", "upstream_ebpf": "767a79b954aeec91464303220a65f92008cbdb8f",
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

fn check_stdlib(location: &[u8]) -> Result<()> {
    let output = std::str::from_utf8(location)?;
    let (_, location) = output
        .split_once("from file")
        .context("missing resolved Stdlib.All location")?;
    let root = Path::new(location.trim())
        .parent()
        .context("invalid Stdlib location")?;
    let mut directories = vec![root.to_owned()];
    let mut sources = Vec::new();
    while let Some(dir) = directories.pop() {
        for item in fs::read_dir(&dir)? {
            let item = item?;
            let path = item.path();
            if item.file_type()?.is_dir() {
                directories.push(path);
            } else if path.extension().is_some_and(|ext| ext == "v") {
                sources.push(path);
            }
        }
    }
    sources.sort_by_key(|p| p.to_string_lossy().into_owned());
    let mut hash = Sha256::new();
    for file in sources {
        hash.update(
            file.strip_prefix(root)?
                .to_str()
                .context("invalid Stdlib path")?
                .as_bytes(),
        );
        hash.update([0]);
        hash.update(Sha256::digest(fs::read(file)?));
    }
    ensure!(
        format!("{:x}", hash.finalize()) == STDLIB,
        "Stdlib 9.1.0 source identity mismatch"
    );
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
        "From SailStdpp Require Import Base.\nRequire Import ebpf_xdp_types.\nFrom Sailspan.production Require WholeImage LoopIteration.\nImport ListNotations.\n",
    );
    for (index, c) in candidates.iter().enumerate() {
        let [first, second] = c.words;
        let words = format!("(Ox\"{first:016x}\") (Ox\"{second:016x}\")");
        match c.claim {
            Claim::ConstantReturn { action } => statements.push_str(&format!(
                "Lemma side{index} : WholeImage.first_finish [Ox\"{first:016x}\"; Ox\"{second:016x}\"] 1%nat {action}%Z.\nProof. split; [ intros regs gprs mem tags output cs | intros extra regs gprs mem tags output cs ]; destruct regs; vm_compute; reflexivity. Qed.\n"
            )),
            Claim::FirstFallthrough { increment, stop_value, ref backedges } => {
                let bias = backedges.subtract_r0_from;
                let bits = backedges.modulus_bits;
                statements.push_str(&format!(
                    "Definition side{index} : LoopIteration.parameters {words} {increment}%Z {stop_value}%Z {bias}%Z (2^{bits})%Z := LoopIteration.checked_parameters.\n"
                ));
            }
        }
        statements.push_str(&format!("Print Assumptions side{index}.\n"));
    }
    let paired_projection = matches!((&candidates[0].claim, &candidates[1].claim),
        (Claim::ConstantReturn { action: left }, Claim::ConstantReturn { action: right }) if left == right);
    if paired_projection {
        statements.push_str("Definition pair_trace := WholeImage.same_complete_trace _ _ _ _ _ (proj2 side0) (proj2 side1).\nPrint Assumptions pair_trace.\nDefinition pair_packet := WholeImage.same_delivered_packet _ _ _ _ _ (proj2 side0) (proj2 side1).\nPrint Assumptions pair_packet.\n");
    }
    fs::write(base.join("Instance.v"), &statements)?;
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
    let run = |mode: &str, args: &[&str]| -> Result<std::process::Output> {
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
        Ok(out)
    };
    fs::write(base.join("LocateStdlib.v"), "Locate Library Stdlib.All.\n")?;
    check_stdlib(&run("compile", &["-q", "LocateStdlib.v"])?.stdout)?;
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
    let checked = run("compile", &["-q", "Instance.v"])?;
    let assumptions = String::from_utf8(checked.stdout)?;
    let theorem_count = if paired_projection { 4 } else { 2 };
    ensure!(
        assumptions
            .lines()
            .filter(|l| *l == "Closed under the global context")
            .count()
            == theorem_count,
        "instance theorem assumptions are not closed: {assumptions}"
    );
    let recursive = run("check", &["-silent", "-o", "Instance"])?;
    let context = format!(
        "{}{}",
        String::from_utf8(recursive.stdout)?,
        String::from_utf8(recursive.stderr)?
    );
    let certified = paired_projection
        && (instantiation["observation"] == "ordered_trace"
            || matches!(candidates[0].claim, Claim::ConstantReturn { action: 0..=3 }));
    let (certification, result) = if certified {
        let sides = candidates
            .iter()
            .map(|c| {
                let Claim::ConstantReturn { action } = c.claim else {
                    unreachable!()
                };
                json!({"predicate":"WholeImage.first_finish", "entry_pc":0,
                "words":c.words, "file_offsets":c.file_offsets, "binding":c.binding,
                "silent_steps":1, "first_terminal_step":2, "action":action,
                "terminal_trace":[[1,0,0,action,0,0]], "postcondition":"entry_objects_preserved"})
            })
            .collect::<Vec<_>>();
        // GENERATED belongs to the archived Rocq adapter, see
        // docs/sail-rocq-bridge.md. Never attribute its proof to the
        // independently rebuilt native XDP inference adapter.
        let dependencies = json!({"generated":GENERATED, "stdlib_sources_sha256":STDLIB,
            "support_sources":SUPPORT_SOURCES.lines().collect::<Vec<_>>(), "theories":expected["rules"],
            "sail_version":"0.20.3", "sail_commit":"3df54034910b31a1e00d948ee965b2e9603d68e0",
            "upstream_ebpf":expected["upstream_ebpf"], "environment_revision":"be6b773ea648df80261091ff51d13f8140af2f1c",
            "environment_sources": {
                "ebpf-project.patch":"75d3f3d3557cfa4a9599b242b4d2896675f55f2f53a7c5a5459fd5683c664118",
                "ebpf-memory.sail":"eb97709cc91551cd80cf58d7d0064b1d11d0d9bd6a72afda715d7f1b1b8fd58d",
                "xdp-environment.sail":"83a6684539846f5bd76f8739edbfcc52abebc4927c2064bc79f406e736f6d2ea",
                "ebpf-adapter.sail":"4a601428482a08c437ff3c987d797e1f55177850130b0248eed6d86920dec299"}});
        (
            json!({"kind":"whole_program_rocq", "schema":"sailspan.first-finish.v1", "sides":sides,
                "paired_claims":["WholeImage.same_complete_trace","WholeImage.same_delivered_packet"],
                "input_contract":instantiation["contract"], "observation":instantiation["observation"],
                "dependencies":dependencies, "theorems":["side0","side1","pair_trace","pair_packet"]}),
            json!({"verdict":crate::equivalence::Verdict::Equivalent, "obligations":[]}),
        )
    } else {
        (
            Value::Null,
            json!({"verdict":crate::equivalence::Verdict::Undecided,
            "reason":"no complete pair theorem for this observation"}),
        )
    };
    println!(
        "{}",
        json!({"checked_components":candidates.iter().map(|c|json!({"claim": &c.claim, "preconditions": &c.preconditions})).collect::<Vec<_>>(),
        "instantiation":instantiation, "rocq":{"instance_sha256":digest(statements.as_bytes()), "instance_source":statements,
            "checker_binary_sha256":digest(&fs::read(std::env::current_exe()?)?), "instance_assumptions":assumptions,"recursive_context":context}, "equal_projection_if_entry_objects_agree":paired_projection,
        "summary_sha256":digest(&serde_json::to_vec(&expected)?), "certification":certification,"result":result})
    );
    Ok(())
}
