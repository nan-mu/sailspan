//! Run with cargo test --locked --test end_to_end_proofs -- --ignored.
use std::{path::Path, process::Command};

#[test]
#[ignore = "requires Rocq and Stdlib"]
fn native_histories_through_both_stages() {
    let script = Path::new(env!("CARGO_MANIFEST_DIR")).join("proof/end-to-end/check.sh");
    let output = Command::new(script)
        .output()
        .expect("run proof/end-to-end/check.sh");
    assert!(
        output.status.success(),
        "joint Rocq check failed ({})\n{}\n{}",
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}
