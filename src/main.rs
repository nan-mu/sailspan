mod certificate;
mod comparison;
use anyhow::{Context, Result, bail};
use sailspan::whole_model::tree_verification::effects::{MapIsolation, Options};
use sailspan::whole_model::tree_verification::paired::joint;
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

fn effect_options(args: &[PathBuf]) -> Result<Options> {
    let mut options = Options::default();
    for arg in args {
        match arg.to_str() {
            Some("--isolated-map") if options.maps.is_none() => {
                options.maps = Some(MapIsolation::EXCLUSIVE);
            }
            Some("--partition-writes") if !options.partition_packet_writes => {
                options.partition_packet_writes = true;
            }
            _ => bail!("unknown or repeated effects option {}", arg.display()),
        }
    }
    Ok(options)
}

fn group_mode(args: &[PathBuf]) -> Result<comparison::Mode<'static>> {
    let mut options = sailspan::whole_model::tree_verification::paired::GroupOptions::default();
    for arg in args {
        match arg.to_str() {
            Some("--isolated-map") if options.maps.is_none() => {
                options.maps = Some(MapIsolation::EXCLUSIVE);
            }
            Some("--packet-bytes") if !options.packet_bytes => options.packet_bytes = true,
            _ => bail!("unknown or repeated group option {}", arg.display()),
        }
    }
    Ok(comparison::Mode::Groups(options))
}

fn match_options(args: &[PathBuf]) -> Result<joint::Options> {
    let maps = match args {
        [] => None,
        [flag] if flag == Path::new("--isolated-map") => Some(MapIsolation::EXCLUSIVE),
        _ => bail!("expected at most one --isolated-map option"),
    };
    Ok(joint::Options { maps })
}

fn dispatch(args: &[PathBuf]) -> Result<()> {
    match args {
        [cmd, left, right, flags @ ..] if cmd == Path::new("export-cert") => {
            certificate::run(left, right, match_options(flags)?.maps.is_some())
        }
        [cmd, ..] if cmd == Path::new("export-cert") => {
            bail!("usage: sailspan export-cert LEFT.paths.json RIGHT.paths.json [--isolated-map]")
        }
        [cmd, manifest, flags @ ..] if cmd == Path::new("effects") => comparison::run(
            manifest,
            comparison::Mode::Effects(effect_options(flags)?, None),
        ),
        [cmd, manifest, report, flags @ ..] if cmd == Path::new("replay-effects") => {
            comparison::replay_effects(manifest, report, effect_options(flags)?)
        }
        [cmd, manifest, flags @ ..] if cmd == Path::new("match") => comparison::run(
            manifest,
            comparison::Mode::Match(match_options(flags)?, None),
        ),
        [cmd, manifest, report, flags @ ..] if cmd == Path::new("replay-match") => {
            comparison::replay_match(manifest, report, match_options(flags)?)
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
        [cmd, manifest, flags @ ..] if cmd == Path::new("groups") => {
            comparison::run(manifest, group_mode(flags)?)
        }
        [cmd, manifest, report, flags @ ..] if cmd == Path::new("replay-groups") => {
            comparison::replay_groups(manifest, report, group_mode(flags)?)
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
            "usage: sailspan infer OBJECT.o --length BYTES | infer JOB.json | compare JOB.json | replay JOB.json REPORT.json | groups JOB.json [--packet-bytes] [--isolated-map] | replay-groups JOB.json REPORT.json [--packet-bytes] [--isolated-map] | fixed-joint JOB.json EDGES.json | replay-fixed-joint JOB.json EDGES.json REPORT.json | effects JOB.json [--isolated-map] [--partition-writes] | replay-effects JOB.json REPORT.json [--isolated-map] [--partition-writes] | match JOB.json [--isolated-map] | replay-match JOB.json REPORT.json [--isolated-map] | discover JOB.json | replay-discover JOB.json REPORT.json"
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
