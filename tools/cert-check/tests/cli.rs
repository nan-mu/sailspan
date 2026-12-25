#![cfg(feature = "json")]

use std::{path::Path, process::Command};

#[test]
fn cli_requires_the_host_policy_and_honors_external_pins() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../proof/checker/fixtures");
    let strict = dir.join("firewall-jit.json");
    let isolated = dir.join("firewall-jit-isolated.json");
    let offset = dir.join("offset77.json");
    let strict_pin = "e4f564fb320a3ee534f432432f4498346d11b4ae731edeed6799f0e9b9fb8570";
    let isolated_pin = "14dde264b18f8acbaeee936628f843fc2fb1642f24b8c3c44781d1e1f674d780";
    let offset_pin = "e15b399da8d81e53a61826ac06b4ab91fa0784dc57bd9d2222424dcbc821f2dd";

    let run = |file: &Path, args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_sailspan-cert-check"))
            .args(args)
            .arg(file)
            .output()
            .unwrap()
    };
    let accepted = run(&isolated, &["--isolated-map", "--sha256", isolated_pin]);
    assert!(accepted.status.success());
    assert_eq!(
        accepted.stdout,
        b"accepted Equivalent (Isolated, 1 left, 1 right)\n"
    );
    for (path, pin) in [(&strict, strict_pin), (&offset, offset_pin)] {
        let accepted = run(path, &["--sha256", pin]);
        assert!(accepted.status.success());
        assert_eq!(
            accepted.stdout,
            b"accepted Different (Strict, 1 left, 1 right)\n"
        );
    }
    assert!(!run(&isolated, &[]).status.success());
    assert!(!run(&strict, &["--isolated-map"]).status.success());
    assert!(!run(&strict, &["--sha256", isolated_pin]).status.success());
    assert!(!run(&offset, &["--sha256", strict_pin]).status.success());
    assert!(!run(&strict, &["--unrecognized"]).status.success());
}
