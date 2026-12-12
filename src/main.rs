use anyhow::{Context, Result, bail};
use sailspan::whole_model::{Limits, MAX_PACKET_LENGTH, inference::analyze_xdp};
use serde_json::json;
use std::{
    collections::BTreeMap,
    env, fs,
    path::{Path, PathBuf},
};

fn infer(object: &Path, length: &Path) -> Result<()> {
    let length = length
        .to_str()
        .context("an integer packet length is required")?
        .parse::<usize>()
        .context("invalid packet length")?;
    if length > MAX_PACKET_LENGTH {
        bail!("maximum packet length is {MAX_PACKET_LENGTH}");
    }
    let bytes = fs::read(object).with_context(|| object.display().to_string())?;
    let limits = Limits {
        packet_capacity: length,
        ..Limits::default()
    };
    let pins = BTreeMap::from([("packet_length".to_owned(), length as u64)]);
    let result = analyze_xdp(&bytes, &limits, Some(&pins)).map_err(anyhow::Error::msg)?;
    let trees: Vec<_> = result.trees.iter().map(|(site,tree)| {
        json!({"site":site, "leaves":tree.leaves.len(), "cases":tree.cases.iter().map(Vec::len).sum::<usize>()})
    }).collect();
    let pending: Vec<_> = result
        .forest
        .pending
        .iter()
        .map(|p| json!({"location":p.location, "reason":p.detail}))
        .collect();
    let report = json!({
        "packet_length":length,
        "sources":result.graph.sources.len(),
        "migrations":result.graph.migrations.len(),
        "trees":trees,
        "pending":pending,
        "faults":result.faults.len()
    });
    println!("{report}");
    Ok(())
}

fn dispatch(args: &[PathBuf]) -> Result<()> {
    match args {
        [cmd, manifest] if cmd == Path::new("coverage") => {
            sailspan::whole_model::packet_length_coverage(manifest)
        }
        [cmd, manifest] if cmd == Path::new("summarize") => {
            sailspan::whole_model::summary::summarize(manifest)
        }
        [cmd, manifest, flag, summary, support, generated]
            if cmd == Path::new("verify") && flag == Path::new("--check-summary") =>
        {
            sailspan::whole_model::summary::check(manifest, summary, support, generated)
        }
        [cmd, manifest] if cmd == Path::new("verify") => {
            sailspan::whole_model::verify_pair(manifest, None, false)
        }
        [cmd, manifest, report] if cmd == Path::new("replay") => {
            sailspan::whole_model::verify_pair(manifest, Some(report), false)
        }
        [cmd, manifest, report] if cmd == Path::new("check-certificate") => {
            sailspan::whole_model::verify_pair(manifest, Some(report), true)
        }
        [cmd, object, flag, length]
            if cmd == Path::new("infer") && flag == Path::new("--length") =>
        {
            infer(object, length)
        }
        _ => bail!("usage: sailspan infer OBJECT.o --length BYTES"),
    }
}

fn main() -> std::process::ExitCode {
    match dispatch(
        &env::args_os()
            .skip(1)
            .map(PathBuf::from)
            .collect::<Vec<_>>(),
    ) {
        Ok(()) => std::process::ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("{e:#}");
            std::process::ExitCode::FAILURE
        }
    }
}
