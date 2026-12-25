#![cfg(feature = "json")]

use sailspan_cert_check::{Claim, Mode, check_json, export_json, sha256};
use std::{fs, path::Path, process::Command};

#[test]
fn cli_requires_the_host_policy_and_honors_external_pins() {
    let dir = tempfile::tempdir().unwrap();
    let strict = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../proof/checker/fixtures/firewall-jit.json");
    let isolated = dir.path().join("isolated.json");
    let mut cert = check_json(Mode::Strict, &fs::read(&strict).unwrap(), None).unwrap();
    cert.verdict = Claim::Equivalent {};
    let pin = sha256(Mode::Isolated, &cert).unwrap();
    fs::write(&isolated, export_json(Mode::Isolated, cert).unwrap()).unwrap();

    let run = |file: &Path, args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_sailspan-cert-check"))
            .args(args)
            .arg(file)
            .output()
            .unwrap()
    };
    let accepted = run(&isolated, &["--isolated-map", "--sha256", &pin]);
    assert!(accepted.status.success());
    assert_eq!(
        accepted.stdout,
        b"accepted Equivalent (Isolated, 1 left, 1 right)\n"
    );
    assert_eq!(
        run(&strict, &[]).stdout,
        b"accepted Different (Strict, 1 left, 1 right)\n"
    );
    assert!(!run(&isolated, &[]).status.success());
    assert!(!run(&strict, &["--isolated-map"]).status.success());
    assert!(!run(&strict, &["--sha256", &pin]).status.success());
    assert!(!run(&strict, &["--unrecognized"]).status.success());
}
