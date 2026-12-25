//! Command input and artifact binding. Matching receives only inference outputs.
use anyhow::{Context, Result, bail};
use sailspan::whole_model::{
    Binding, Isa, Limits, MAX_PACKET_LENGTH, MapContract, ebpf, inference,
    tree_verification::{InputContract, ObservationIndex, Report, effects, paired, replay, verify},
};
use serde::Deserialize;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Program {
    program: PathBuf,
    /// Omit for a self-describing eBPF object. RV images require an ABI.
    binding: Option<Binding>,
    layout: Option<PathBuf>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Job {
    left: Program,
    right: Option<Program>,
    packet_length: usize,
    #[serde(default)]
    fixed_inputs: BTreeMap<String, u64>,
    #[serde(default)]
    parameters: BTreeMap<String, u32>,
    map: Option<MapContract>,
    max_steps: Option<usize>,
    max_paths: Option<usize>,
}

struct Image {
    bytes: Vec<u8>,
    binding: Binding,
    layout: Option<String>,
    map: Option<MapContract>,
}

fn digest(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

impl Program {
    fn load(self, dir: &Path) -> Result<Image> {
        let path = dir.join(self.program);
        let bytes = fs::read(&path).with_context(|| path.display().to_string())?;
        let (binding, map) = match self.binding {
            Some(b) if matches!(b.isa, Isa::Rv32) || self.layout.is_some() => (b, None),
            Some(_) => bail!("an XDP ELF supplies its own entry and bindings"),
            None if self.layout.is_some() => bail!("a portable image requires a machine binding"),
            None => ebpf::xdp_binding(&bytes).map_err(anyhow::Error::msg)?,
        };
        let layout = self
            .layout
            .map(|p| fs::read_to_string(dir.join(p)))
            .transpose()?;
        Ok(Image {
            bytes,
            binding,
            layout,
            map,
        })
    }
}

type Assignment = BTreeMap<String, u64>;

fn check(
    left: &impl ObservationIndex,
    right: &impl ObservationIndex,
    contract: &InputContract,
    claims: Option<&[&Assignment]>,
) -> Result<Report> {
    match claims {
        Some(inputs) => replay(left, right, contract, inputs).map_err(anyhow::Error::msg),
        None => Ok(verify(left, right, contract)),
    }
}

impl Image {
    fn evidence(&self) -> Value {
        json!({"machine_sha256": digest(&self.bytes), "model_sha256": self.binding.isa.model_sha256(),
            "layout_sha256":self.layout.as_ref().map(|s|digest(s.as_bytes())), "binding":self.binding})
    }

    fn infer(&self, limits: &Limits, pins: &Assignment) -> Result<inference::Inference> {
        inference::infer(
            &self.bytes,
            self.layout.as_deref(),
            &self.binding,
            limits,
            pins,
        )
        .map_err(anyhow::Error::msg)
    }
}

pub fn summary(index: &inference::Inference) -> Result<Value> {
    let prefixes = index
        .instruction_prefix_trees()
        .map_err(anyhow::Error::msg)?;
    let mut trees = Vec::with_capacity(prefixes.len());
    for (pc, tree) in prefixes {
        let mut roles = BTreeMap::new();
        let mut leaves = 0usize;
        let mut cases = 0usize;
        let mut stack = vec![&tree.root.node];
        while let Some(node) = stack.pop() {
            for leaf in node.terminals.values() {
                let counts = roles.entry(leaf.key).or_insert((0usize, 0usize));
                counts.0 += 1;
                counts.1 += leaf.cases().len();
                leaves += 1;
                cases += leaf.cases().len();
            }
            stack.extend(node.branches.values().map(|branch| &branch.child));
        }
        let pending: Vec<_> = (0..tree.forest_pending.len()).collect();
        let sites: Vec<_> = roles
            .into_iter()
            .map(|(site, (leaves, cases))| json!({"site":site, "leaves":leaves, "cases":cases}))
            .collect();
        let mut row = json!({"pc": pc, "leaves":leaves, "cases":cases, "pending":pending});
        // Keep the original field for instructions with a single role.
        if let [only] = sites.as_slice() {
            row["site"] = only["site"].clone();
        }
        row["sites"] = Value::Array(sites);
        trees.push(row);
    }
    let stops: Vec<_> = index.stops().map(|(_, detail)| detail).collect();
    Ok(json!({"trees":trees,"stops":stops,"unclassified":index.unclassified()}))
}

pub enum Mode<'a> {
    Infer,
    Compare(Option<&'a [&'a Assignment]>),
    Groups(paired::GroupOptions),
    Discover(Option<&'a Value>),
    Effects(effects::Options, Option<&'a Value>),
    Match(paired::joint::Options, Option<&'a Value>),
    Fixed(Vec<[paired::Role; 2]>),
}

fn execute(job: Job, dir: &Path, mode: Mode<'_>) -> Result<Value> {
    if job.right.is_some() == matches!(mode, Mode::Infer) {
        bail!("compare requires left and right, infer requires only left")
    }
    if job.packet_length > MAX_PACKET_LENGTH {
        bail!("packet length exceeds the model capacity")
    }
    let left = job.left.load(dir).context("left program")?;
    let right = job
        .right
        .map(|p| p.load(dir))
        .transpose()
        .context("right program")?;
    let mut pins = job.fixed_inputs;
    if pins
        .insert("packet_length".into(), job.packet_length as u64)
        .is_some_and(|n| n != job.packet_length as u64)
    {
        bail!("conflicting packet lengths")
    }
    let images = std::iter::once(&left).chain(right.as_ref());
    let map = job
        .map
        .or_else(|| images.clone().find_map(|p| p.map.clone()));
    let mut symbol = None;
    for image in images {
        if matches!(image.binding.isa, Isa::Ebpf) && image.layout.is_none() && image.map != map {
            bail!("map shape or logical identity does not agree with the XDP declaration")
        }
        if let Some(name) = image.binding.map.as_ref().and_then(|m| m.symbol.as_ref())
            && symbol.replace(name).is_some_and(|s| s != name)
        {
            bail!("no common binding for the two map names")
        }
    }
    let defaults = Limits::default();
    let limits = Limits {
        packet_capacity: job.packet_length,
        map,
        parameters: job.parameters,
        max_steps: job.max_steps.unwrap_or(defaults.max_steps),
        max_paths: job.max_paths.unwrap_or(defaults.max_paths),
    };
    let mut contract = InputContract::from_limits(&limits);
    contract.min_packet_length = job.packet_length;
    contract.fixed_inputs = pins;

    let mut evidence =
        json!({"limits":limits,"fixed_inputs":contract.fixed_inputs,"left":left.evidence()});
    if let Some(other) = &right {
        evidence["right"] = other.evidence();
    }
    let first = left
        .infer(&limits, &contract.fixed_inputs)
        .context("left inference")?;
    let result = match right {
        Some(other) => {
            let second = other
                .infer(&limits, &contract.fixed_inputs)
                .context("right inference")?;
            match mode {
                Mode::Compare(claims) => {
                    serde_json::to_value(check(&first, &second, &contract, claims)?)?
                }
                Mode::Groups(options) => {
                    serde_json::to_value(paired::analyze_with(&first, &second, &contract, options))?
                }
                Mode::Effects(options, None) => serde_json::to_value(effects::analyze_with(
                    &first, &second, &contract, options,
                ))?,
                Mode::Effects(options, Some(saved)) => serde_json::to_value(
                    effects::replay_with(&first, &second, &contract, options, saved)
                        .map_err(anyhow::Error::msg)?,
                )?,
                Mode::Match(options, None) => serde_json::to_value(paired::joint::analyze_with(
                    &first, &second, &contract, options,
                ))?,
                Mode::Match(options, Some(saved)) => serde_json::to_value(
                    paired::joint::replay_with(&first, &second, &contract, options, saved)
                        .map_err(anyhow::Error::msg)?,
                )?,
                Mode::Discover(None) => {
                    serde_json::to_value(paired::discovery::discover(&first, &second, &contract))?
                }
                Mode::Discover(Some(saved)) => serde_json::to_value(
                    paired::discovery::replay(&first, &second, &contract, saved)
                        .map_err(anyhow::Error::msg)?,
                )?,
                Mode::Fixed(edges) => {
                    serde_json::to_value(paired::analyze_fixed(&first, &second, &contract, &edges))?
                }
                Mode::Infer => unreachable!(),
            }
        }
        None => summary(&first)?,
    };
    evidence["result"] = result;
    Ok(evidence)
}

pub fn run(path: &Path, mode: Mode<'_>) -> Result<()> {
    let job =
        serde_json::from_slice(&fs::read(path)?).context("invalid native analysis manifest")?;
    let dir = path.parent().unwrap_or(Path::new("."));
    let value = execute(job, dir, mode)?;
    println!("{value}");
    Ok(())
}

pub fn replay_discovery(path: &Path, report: &Path) -> Result<()> {
    let saved: Value = serde_json::from_slice(&fs::read(report)?)?;
    let job = serde_json::from_slice(&fs::read(path)?)?;
    let fresh = execute(
        job,
        path.parent().unwrap_or(Path::new(".")),
        Mode::Discover(Some(&saved["result"])),
    )?;
    if fresh != saved {
        bail!("discovery artifact mismatch")
    }
    println!(
        "{}",
        json!({"checked":true,"status":fresh["result"]["status"]})
    );
    Ok(())
}

pub fn replay_effects(path: &Path, report: &Path, options: effects::Options) -> Result<()> {
    let saved: Value = serde_json::from_slice(&fs::read(report)?)?;
    let job = serde_json::from_slice(&fs::read(path)?)?;
    let fresh = execute(
        job,
        path.parent().unwrap_or(Path::new(".")),
        Mode::Effects(options, Some(&saved["result"])),
    )?;
    if fresh != saved {
        bail!("effects artifact mismatch")
    }
    println!(
        "{}",
        json!({"checked":true,"verdict":fresh["result"]["verdict"]})
    );
    Ok(())
}

pub fn replay_match(path: &Path, report: &Path, options: paired::joint::Options) -> Result<()> {
    let saved: Value = serde_json::from_slice(&fs::read(report)?)?;
    let job = serde_json::from_slice(&fs::read(path)?)?;
    let fresh = execute(
        job,
        path.parent().unwrap_or(Path::new(".")),
        Mode::Match(options, Some(&saved["result"])),
    )?;
    if fresh != saved {
        bail!("joint artifact mismatch")
    }
    let r = &fresh["result"];
    let mut receipt = json!({"checked":true,"projection":r["projection"],
        "tree_decision":r["tree_decision"],"refinement":r["refinement"]["verdict"],
        "no_plan": !r["refinement"]["no_plan"].is_null(),"shared":r["shared"]["verdict"]});
    if let Some(local) = r.get("local") {
        let sizes = |k: &str| [0, 1].map(|s| local[k][s].as_array().map(Vec::len));
        receipt["local"] = json!({
            "targets":sizes("targets"), "deferred":sizes("deferred"),
            "shared":local["shared"]["verdict"],
        });
    }
    if let Some(reason) = r.get("local_failure") {
        receipt["local_failure"] = reason.clone();
    }
    println!("{receipt}");
    Ok(())
}

/// Rebuild every transition predicate and both covers in a fresh solver.
pub fn replay_groups(path: &Path, report: &Path, mode: Mode<'_>) -> Result<()> {
    let saved: Value = serde_json::from_slice(&fs::read(report)?)?;
    if saved["result"]["verdict"] != "Conditional" {
        bail!("replay requires a conditional grouping certificate")
    }
    let job = serde_json::from_slice(&fs::read(path)?)?;
    let fresh = execute(job, path.parent().unwrap_or(Path::new(".")), mode)?;
    if fresh != saved {
        bail!("grouping certificate or artifact mismatch")
    }
    println!("{}", json!({"checked":true,"verdict":"Conditional"}));
    Ok(())
}

/// Reconstruct the two inferences from the supplied files. Check each
/// claimed assignment against its original candidate, then compare all
/// evidence, including the image, ABI, model, limits and tree directories.
pub fn replay_report(path: &Path, report: &Path) -> Result<()> {
    let saved: Value = serde_json::from_slice(&fs::read(report)?)?;
    let verdict = &saved["result"]["verdict"];
    if !matches!(verdict.as_str(), Some("Different" | "Equivalent")) {
        bail!("replay requires a conclusive native tree report")
    }
    let witnesses = saved["result"]["witnesses"]
        .as_array()
        .context("missing witnesses")?;
    let table = serde_json::from_value::<Vec<Assignment>>(saved["result"]["inputs"].clone())?;
    let inputs = witnesses
        .iter()
        .map(|w| {
            let id = serde_json::from_value::<usize>(w["input_index"].clone())?;
            table.get(id).context("invalid witness input index")
        })
        .collect::<Result<Vec<_>>>()?;
    let job = serde_json::from_slice(&fs::read(path)?)?;
    let fresh = execute(
        job,
        path.parent().unwrap_or(Path::new(".")),
        Mode::Compare(Some(&inputs)),
    )?;
    if fresh != saved {
        bail!("the report does not match the supplied artifacts and checked tree evidence")
    }
    println!(
        "{}",
        json!({"checked":true, "verdict":verdict,"witnesses":inputs.len()})
    );
    Ok(())
}
