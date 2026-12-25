use std::process::Command;

// Fail while opening a missing model, before any guest or container runs.
fn error(args: &[&str], out: Option<&str>) -> String {
    let dir = tempfile::tempdir().unwrap();
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_sailspan-qemu"));
    cmd.current_dir(dir.path())
        .args(args)
        .env_remove("SAILSPAN_QEMU_OUT");
    if let Some(path) = out {
        cmd.env("SAILSPAN_QEMU_OUT", path);
    }
    let result = cmd.output().unwrap();
    assert!(!result.status.success());
    assert!(dir.path().read_dir().unwrap().next().is_none());
    String::from_utf8(result.stderr).unwrap()
}

#[test]
fn run_requires_a_nonempty_evidence_directory() {
    let args = ["run", "inputs", "sample-ebpf"];
    for value in [None, Some("")] {
        assert!(error(&args, value).contains("set SAILSPAN_QEMU_OUT"));
    }
    assert!(error(&args, Some("chosen path")).contains("chosen path/sample-ebpf.json"));
}

#[test]
fn an_explicit_offline_prefix_needs_no_environment_variable() {
    assert!(
        error(&["check", "archive/sample-ebpf", "0"], None).contains("archive/sample-ebpf.json")
    );
}
