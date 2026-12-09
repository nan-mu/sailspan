//! Run a ranked certificate against both sides of a release pair manifest.
use std::{fs, path::Path};

use anyhow::{Context, Result, anyhow};
use sailspan::whole_model::{Binding, Limits, RankedCertificate, prove_ranked_ebpf};
use serde::Deserialize;

#[derive(Deserialize)]
struct Side {
    model: Option<String>,
    binding: Binding,
    program: String,
    layout: Option<String>,
}

#[derive(Deserialize)]
struct Pair {
    left: Side,
    right: Side,
    contract: Contract,
    max_steps: usize,
    max_paths: usize,
}

#[derive(Deserialize)]
struct Contract {
    max_packet_length: usize,
}

fn main() -> Result<()> {
    let [pair_path, certificate_path]: [String; 2] = std::env::args()
        .skip(1)
        .collect::<Vec<_>>()
        .try_into()
        .map_err(|_| anyhow!("usage: ranked_ebpf PAIR.json CERTIFICATE.json"))?;
    let root = Path::new(&pair_path).parent().context("manifest parent")?;
    let pair: Pair = serde_json::from_slice(&fs::read(&pair_path)?)?;
    let certificate: RankedCertificate = serde_json::from_slice(&fs::read(certificate_path)?)?;
    let limits = Limits {
        packet_capacity: pair.contract.max_packet_length,
        max_steps: pair.max_steps,
        max_paths: pair.max_paths,
        ..Limits::default()
    };
    let mut failed = false;
    for (label, side) in [("elf", pair.left), ("interpreter", pair.right)] {
        let layout = side
            .layout
            .map(|path| fs::read_to_string(root.join(path)))
            .transpose()?;
        let program = fs::read(root.join(side.program))?;
        let model = side
            .model
            .map(|path| fs::read_to_string(root.join(path)))
            .transpose()?;
        match prove_ranked_ebpf(
            model.as_deref().unwrap_or(include_str!("../model/xdp.ir")),
            &program,
            &side.binding,
            layout.as_deref(),
            &limits,
            &certificate,
        ) {
            Ok(proof) => println!("{}", serde_json::json!({"side": label, "proof": proof})),
            Err(error) => {
                failed = true;
                println!("{}", serde_json::json!({"side": label, "error": error}));
            }
        }
    }
    anyhow::ensure!(!failed, "ranked certificate rejected");
    Ok(())
}
