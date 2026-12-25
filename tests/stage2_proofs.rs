//! Run with cargo test --locked --test stage2_proofs -- --ignored.
use std::{fs, path::Path, process::Command};

fn rocq(dir: &Path, args: &[&str]) -> String {
    let result = Command::new("rocq")
        .args(args)
        .current_dir(dir)
        .output()
        .expect("install Rocq 9.2 and Stdlib");
    assert!(
        result.status.success(),
        "rocq {args:?}\n{}\n{}",
        String::from_utf8_lossy(&result.stdout),
        String::from_utf8_lossy(&result.stderr)
    );
    String::from_utf8(result.stdout).unwrap()
}

#[test]
#[ignore = "requires Rocq and Stdlib"]
fn projected_relations_and_reordered_plans() {
    let temp = tempfile::tempdir().unwrap();
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("proof");
    let mut libraries = vec![];
    let mut closed = 0;
    for (path, name) in [
        ("commutation", "Traces"),
        ("commutation", "Occurrences"),
        ("commutation", "Certificates"),
        ("tree-order", "Visits"),
        ("family-cuts", "Cuts"),
        ("stage2", "ExtractionBridge"),
        ("stage2", "Paired"),
        ("stage2", "Discovery"),
        ("stage2", "Joint"),
        ("stage2", "Choices"),
        ("stage2", "PrivateChunks"),
        ("stage2", "SuffixInvariance"),
        ("stage2", "Tickets"),
        ("stage2", "Refinement"),
        ("stage2", "Coverage"),
        ("stage2", "ReadSupply"),
        ("stage2", "ReadOrder"),
        ("stage2", "Segments"),
        ("stage2", "HelperCuts"),
        ("stage2", "Shared"),
        ("stage2", "Effects"),
        ("stage2", "MapEffects"),
        ("stage2", "WritePartitions"),
        ("stage2", "PacketTransfers"),
        ("stage2", "JointV6"),
        ("stage2", "JointV6Supply"),
    ] {
        let file = format!("{name}.v");
        let source = fs::read_to_string(root.join(path).join(&file)).unwrap();
        fs::write(temp.path().join(&file), &source).unwrap();
        let out = rocq(
            temp.path(),
            &["compile", "-q", "-Q", ".", "Sailspan.commutation", &file],
        );
        if path == "stage2" {
            let checks = source.matches("Print Assumptions ").count();
            assert!(checks > 0);
            assert_eq!(
                out.matches("Closed under the global context").count(),
                checks,
                "{file}: {out}"
            );
            closed += checks;
            println!("{file}  {checks} closed");
        }
        libraries.push(format!("Sailspan.commutation.{name}"));
    }
    let mut args = vec!["check", "-silent", "-Q", ".", "Sailspan.commutation"];
    args.extend(libraries.iter().map(String::as_str));
    rocq(temp.path(), &args);
    println!(
        "{closed} closed Print Assumptions checks, {} libraries verified by rocq check",
        libraries.len()
    );
}
