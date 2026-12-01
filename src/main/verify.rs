//! File-oriented entry points for paired execution and concrete witness replay.
use anyhow::{Context, Result, anyhow, bail, ensure};
use sailspan::{
    equivalence::{self, Contract, Execution, Obligation},
    whole_model::{self, Binding, Limits},
};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Side {
    program: PathBuf,
    model: PathBuf,
    binding: Binding,
    checker: Option<PathBuf>,
    layout: Option<PathBuf>,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Domain {
    max_packet_length: usize,
    #[serde(default)]
    min_packet_length: usize,
    #[serde(default)]
    fixed_bytes: BTreeMap<usize, u8>,
    map: Option<whole_model::MapContract>,
    #[serde(default)]
    parameters: BTreeMap<String, u32>,
    #[serde(default)]
    fixed_inputs: BTreeMap<String, u64>,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Pair {
    left: Side,
    right: Side,
    contract: Domain,
    max_steps: Option<usize>,
    max_paths: Option<usize>,
}

struct Loaded<'a> {
    side: &'a Side,
    code: Vec<u8>,
    model: String,
    layout: Option<String>,
    checker: Option<String>,
}

impl<'a> Loaded<'a> {
    fn read(dir: &Path, side: &'a Side) -> Result<Self> {
        let code = dir.join(&side.program);
        let model = dir.join(&side.model);
        Ok(Self {
            checker: match &side.checker {
                Some(path) => Some(
                    fs::read_to_string(dir.join(path))
                        .with_context(|| path.display().to_string())?,
                ),
                None if matches!(side.binding.isa, whole_model::Isa::Ebpf)
                    && side.layout.is_none() =>
                {
                    Some(include_str!("../../model/checker.ir").to_owned())
                }
                None => None,
            },
            side,
            layout: side
                .layout
                .as_ref()
                .map(|p| fs::read_to_string(dir.join(p)).with_context(|| p.display().to_string()))
                .transpose()?,
            code: fs::read(&code).with_context(|| code.display().to_string())?,
            model: fs::read_to_string(&model).with_context(|| model.display().to_string())?,
        })
    }

    fn evidence(&self) -> Value {
        json!({
            "source": self.side,
            "checker_sha256": self.checker.as_deref().map(|v| format!("{:x}", Sha256::digest(v.as_bytes()))),
            "layout_sha256": self.layout.as_deref().map(|v| format!("{:x}", Sha256::digest(v.as_bytes()))),
            "program_sha256": format!("{:x}", Sha256::digest(&self.code)),
            "model_sha256": format!("{:x}", Sha256::digest(self.model.as_bytes()))
        })
    }

    fn step_inputs(&self) -> (&str, &[u8], &Binding, Option<&str>) {
        (
            &self.model,
            &self.code,
            &self.side.binding,
            self.layout.as_deref(),
        )
    }

    fn execute(&self, limits: &Limits, input: Option<&BTreeMap<String, u64>>) -> Execution {
        whole_model::execute_with_layout(
            &self.model,
            &self.code,
            &self.side.binding,
            limits,
            input,
            self.layout.as_deref(),
        )
        .unwrap_or_else(|detail| Execution {
            composition: Default::default(),
            paths: Vec::new(),
            obligations: vec![Obligation {
                pc: None,
                detail,
                relation: None,
            }],
        })
    }
}

fn concrete(input: &BTreeMap<String, String>) -> Result<BTreeMap<String, u64>> {
    input
        .iter()
        .map(|(name, value)| {
            let bits = if let Some(hex) = value.strip_prefix("#x") {
                u64::from_str_radix(hex, 16)?
            } else if let Some(binary) = value.strip_prefix("#b") {
                u64::from_str_radix(binary, 2)?
            } else {
                bail!("invalid SMT bit-vector for {name}")
            };
            Ok((name.clone(), bits))
        })
        .collect()
}

pub(super) fn run(manifest: &Path, replay: Option<&Path>, check: bool) -> Result<()> {
    let pair: Pair = serde_json::from_slice(&fs::read(manifest)?)?;
    let dir = manifest.parent().unwrap_or(Path::new("."));
    let left = Loaded::read(dir, &pair.left)?;
    let right = Loaded::read(dir, &pair.right)?;
    let domain = &pair.contract;
    let mut limits = Limits {
        packet_capacity: domain.max_packet_length,
        map: domain.map.clone(),
        parameters: domain.parameters.clone(),
        ..Limits::default()
    };
    if let Some(steps) = pair.max_steps {
        limits.max_steps = steps;
    }
    if let Some(paths) = pair.max_paths {
        limits.max_paths = paths;
    }
    let mut evidence =
        json!({"left":left.evidence(),"right":right.evidence(),"contract":domain,"limits":limits});
    if matches!(
        (left.side.binding.isa, right.side.binding.isa),
        (whole_model::Isa::Ebpf, whole_model::Isa::Ebpf)
    ) {
        let check = whole_model::equal_ebpf_steps(left.step_inputs(), right.step_inputs(), &limits);
        evidence["equal_step"] = match check {
            Ok(proof) => json!({"established": proof}),
            Err(detail) => json!({"unavailable": detail}),
        };
    }
    evidence["load_time"] = json!({
        "left": left.checker.as_deref().map(|ir| sailspan::checker::check(ir,&left.code,&left.side.binding,limits.max_paths)),
        "right": right.checker.as_deref().map(|ir| sailspan::checker::check(ir,&right.code,&right.side.binding,limits.max_paths))
    });
    let saved = replay
        .map(|path| -> Result<Value> {
            let report: Value = serde_json::from_slice(&fs::read(path)?)?;
            for field in ["left", "right", "contract", "limits"] {
                ensure!(
                    report.get(field) == evidence.get(field),
                    "replay {field} differs from original comparison"
                );
            }
            ensure!(
                report["result"]["verdict"] == "different",
                "replay requires a difference report"
            );
            Ok(report)
        })
        .transpose()?;
    let inputs = if limits.packet_capacity > whole_model::MAX_PACKET_LENGTH {
        // Unconstrained byte variables can be omitted from a satisfiability
        // query. Execution reports the backing-object limit before allocating it.
        let pinned_offsets = domain
            .fixed_inputs
            .keys()
            .filter_map(|name| name.strip_prefix("packet_")?.parse::<usize>().ok());
        let offsets: std::collections::BTreeSet<_> = domain
            .fixed_bytes
            .keys()
            .copied()
            .chain(pinned_offsets)
            .filter(|offset| *offset < limits.packet_capacity)
            .collect();
        whole_model::inputs_with_packet_offsets(&limits, offsets)
    } else {
        whole_model::inputs(&limits)
    };
    let mut predicates = vec![
        format!(
            "(bvule packet_length (_ bv{} 64))",
            domain.max_packet_length
        ),
        format!(
            "(bvuge packet_length (_ bv{} 64))",
            domain.min_packet_length
        ),
    ];
    for (key, value) in &domain.fixed_inputs {
        let field = inputs
            .iter()
            .find(|f| &f.name == key)
            .with_context(|| format!("unknown logical input {key}"))?;
        ensure!(
            field.width > 0 && field.width <= 64,
            "invalid width for {key}"
        );
        if field.width < 64 && *value >= 1u64 << field.width {
            predicates.push("false".into());
        } else {
            predicates.push(format!("(= {key} (_ bv{value} {}))", field.width));
        }
    }
    if let Some(map) = &domain.map {
        predicates.push(map.predicate());
    }
    for (offset, byte) in &domain.fixed_bytes {
        if *offset >= domain.max_packet_length {
            predicates.push("false".into());
            break;
        }
        predicates.push(format!("(bvugt packet_length (_ bv{offset} 64))"));
        predicates.push(format!("(= packet_{offset} (_ bv{byte} 8))"));
    }
    let values = saved
        .as_ref()
        .map(|report| -> Result<_> {
            let input: BTreeMap<String, String> =
                serde_json::from_value(report["result"]["counterexample"]["input"].clone())?;
            let values = concrete(&input)?;
            ensure!(values.len() == inputs.len(), "witness input has wrong size");
            for field in &inputs {
                let value = values
                    .get(&field.name)
                    .with_context(|| format!("missing witness field {}", field.name))?;
                ensure!(
                    field.width == 64 || *value < (1u64 << field.width),
                    "witness value out of range"
                );
                if !check {
                    predicates.push(format!("(= {} (_ bv{value} {}))", field.name, field.width));
                }
            }
            Ok(values)
        })
        .transpose()?;
    let contract = Contract {
        inputs,
        predicate: format!("(and {})", predicates.join(" ")),
    };
    if check {
        let claim = serde_json::from_value(
            saved.context("missing certificate")?["result"]["counterexample"].clone(),
        )?;
        let a = left.execute(&limits, None);
        let b = right.execute(&limits, None);
        let queries = equivalence::check_certificate(&contract, &a, &b, &claim)
            .map_err(anyhow::Error::msg)?;
        serde_json::to_writer_pretty(
            std::io::stdout().lock(),
            &json!({"checked": true, "queries": queries}),
        )?;
        println!();
        return Ok(());
    }
    let a = left.execute(&limits, values.as_ref());
    let b = right.execute(&limits, values.as_ref());
    evidence["composition"] = json!({"left": a.composition, "right": b.composition});
    let report = equivalence::verify_with_replay(&contract, &a, &b, |model| {
        let input = concrete(model).map_err(|e| e.to_string())?;
        Ok((
            left.execute(&limits, Some(&input)),
            right.execute(&limits, Some(&input)),
        ))
    });
    evidence["solver"] = String::from_utf8(
        std::process::Command::new("z3")
            .arg("-version")
            .output()?
            .stdout,
    )?
    .trim()
    .into();
    evidence["result"] = serde_json::to_value(report)?;
    if let Some(old) = saved {
        ensure!(
            evidence["result"]["verdict"] == "different"
                && evidence["result"]["counterexample"].is_object()
                && old["result"]["counterexample"] == evidence["result"]["counterexample"],
            "replay did not reproduce the recorded observations and first difference"
        );
    }
    serde_json::to_writer_pretty(std::io::stdout().lock(), &evidence).map_err(|e| anyhow!(e))?;
    println!();
    Ok(())
}
