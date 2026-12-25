#![forbid(unsafe_code)]

use sailspan_cert_check::{Claim, Mode, check_json};
use std::{env, fs, process::ExitCode};

const USAGE: &str = "usage: sailspan-cert-check [--isolated-map] [--sha256 HEX] FILE.json";

fn run() -> Result<(), String> {
    let mut mode = Mode::Strict;
    let mut pin = None;
    let mut file = None;
    let mut args = env::args_os().skip(1);
    while let Some(arg) = args.next() {
        match arg.to_str() {
            Some("--isolated-map") if mode == Mode::Strict => mode = Mode::Isolated,
            Some("--sha256") if pin.is_none() => {
                pin = Some(
                    args.next()
                        .and_then(|s| s.into_string().ok())
                        .ok_or(USAGE)?,
                );
            }
            Some(s) if s.starts_with('-') => return Err(USAGE.into()),
            _ if file.is_none() => file = Some(arg),
            _ => return Err(USAGE.into()),
        }
    }
    let bytes = fs::read(file.ok_or(USAGE)?).map_err(|e| e.to_string())?;
    let c = check_json(mode, &bytes, pin.as_deref())?;
    let verdict = match c.verdict {
        Claim::Equivalent {} => "Equivalent",
        Claim::Different { .. } => "Different",
        Claim::JointV6 { .. } => "JointV6",
    };
    println!(
        "accepted {verdict} ({mode:?}, {} left, {} right)",
        c.lhs.len(),
        c.rhs.len()
    );
    Ok(())
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("{e}");
            ExitCode::FAILURE
        }
    }
}
