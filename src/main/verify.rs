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
                None if matches!(side.binding.isa, whole_model::Isa::Ebpf) => {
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

pub(super) fn run(manifest: &Path, replay: Option<&Path>) -> Result<()> {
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
    // No input may be dropped merely to fit the model's backing object.
    if limits.packet_capacity > whole_model::MAX_PACKET_LENGTH {
        let impossible = domain.min_packet_length > domain.max_packet_length
            || domain
                .fixed_bytes
                .keys()
                .any(|i| *i >= domain.max_packet_length);
        let (verdict, detail) = if impossible {
            (
                "invalid_contract",
                "contract has no legal packet length".to_owned(),
            )
        } else {
            (
                "undecided",
                format!(
                    "model supports packets up to {} bytes, contract requires {}",
                    whole_model::MAX_PACKET_LENGTH,
                    limits.packet_capacity
                ),
            )
        };
        evidence["result"] = json!({"verdict":verdict,"obligations":[{"pc":null,"detail":detail,"relation":null}],
            "queries":[],"counterexample":null});
    } else {
        let inputs = whole_model::inputs(&limits);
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
                    predicates.push(format!("(= {} (_ bv{value} {}))", field.name, field.width));
                }
                Ok(values)
            })
            .transpose()?;
        let contract = Contract {
            inputs,
            predicate: format!("(and {})", predicates.join(" ")),
        };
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
        evidence["result"] = serde_json::to_value(report)?;
    }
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
