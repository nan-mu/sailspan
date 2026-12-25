mod comparison;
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
    let mut report = comparison::summary(&result)?;
    report["packet_length"] = json!(length);
    report["sources"] = json!(result.graph.sources.len());
    report["migrations"] = json!(result.graph.migrations.len());
    println!("{report}");
    Ok(())
}

fn dispatch(args: &[PathBuf]) -> Result<()> {
    match args {
        [cmd, manifest] if cmd == Path::new("effects") => {
            comparison::run(manifest, comparison::Mode::Effects(None))
        }
        [cmd, manifest, report] if cmd == Path::new("replay-effects") => {
            comparison::replay_effects(manifest, report)
        }
        [cmd, manifest] if cmd == Path::new("match") => {
            comparison::run(manifest, comparison::Mode::Match(None))
        }
        [cmd, manifest, report] if cmd == Path::new("replay-match") => {
            comparison::replay_match(manifest, report)
        }
        [cmd, manifest] if cmd == Path::new("compare") => {
            comparison::run(manifest, comparison::Mode::Compare(None))
        }
        [cmd, manifest] if cmd == Path::new("infer") => {
            comparison::run(manifest, comparison::Mode::Infer)
        }
        [cmd, manifest] if cmd == Path::new("discover") => {
            comparison::run(manifest, comparison::Mode::Discover(None))
        }
        [cmd, manifest, report] if cmd == Path::new("replay-discover") => {
            comparison::replay_discovery(manifest, report)
        }
        [cmd, manifest] if cmd == Path::new("groups") => {
            comparison::run(manifest, comparison::Mode::Groups)
        }
        [cmd, manifest, report] if cmd == Path::new("replay-groups") => {
            comparison::replay_groups(manifest, report, comparison::Mode::Groups)
        }
        [cmd, manifest, edges] if cmd == Path::new("fixed-joint") => comparison::run(
            manifest,
            comparison::Mode::Fixed(serde_json::from_slice(&fs::read(edges)?)?),
        ),
        [cmd, manifest, edges, report] if cmd == Path::new("replay-fixed-joint") => {
            comparison::replay_groups(
                manifest,
                report,
                comparison::Mode::Fixed(serde_json::from_slice(&fs::read(edges)?)?),
            )
        }
        [cmd, manifest, report] if cmd == Path::new("replay") => {
            comparison::replay_report(manifest, report)
        }
        [cmd, object, flag, length]
            if cmd == Path::new("infer") && flag == Path::new("--length") =>
        {
            infer(object, length)
        }
        _ => bail!(
            "usage: sailspan infer OBJECT.o --length BYTES | infer JOB.json | compare JOB.json | replay JOB.json REPORT.json | groups JOB.json | replay-groups JOB.json REPORT.json | fixed-joint JOB.json EDGES.json | replay-fixed-joint JOB.json EDGES.json REPORT.json | effects JOB.json | replay-effects JOB.json REPORT.json | match JOB.json | replay-match JOB.json REPORT.json | discover JOB.json | replay-discover JOB.json REPORT.json"
        ),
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
