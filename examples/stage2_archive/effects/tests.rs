use super::*;

#[test]
fn explicit_options_only() {
    let parse = |args: &[&str]| {
        Request::parse(&args.iter().map(|a| a.to_string()).collect::<Vec<_>>())
            .map(|r| (r.both, r.partitions, r.range, r.replay))
    };
    assert_eq!(parse(&[]).unwrap(), (false, false, false, false));
    assert_eq!(
        parse(&["--range", "--replay", "--also-isolated-map"]).unwrap(),
        (true, false, true, true)
    );
    assert_eq!(
        parse(&["--partition-writes"]).unwrap(),
        (false, true, false, false)
    );
    assert!(parse(&["--range", "--range"]).is_err());
    assert!(parse(&["--left"]).is_err());
    assert!(parse(&["--maps"]).is_err());
}

// A new process rebuilds all forests from pinned machines. Tampering is
// confined to in-memory copies. No derived files are trusted as policies.
fn replay_set(domain: &str) -> Result<()> {
    use std::path::PathBuf;
    let root = PathBuf::from(env::var_os("SAILSPAN_STAGE2_HOST").context("missing host inputs")?);
    let reports =
        PathBuf::from(env::var_os("SAILSPAN_STAGE2_EFFECTS").context("missing effects reports")?)
            .join(domain);
    let negative = domain == "negative";
    let request = Request {
        left: negative.then_some("case_mark-ebpf"),
        range: domain != "fixed",
        both: true,
        partitions: false,
        replay: true,
    };
    let mut checked = 0;
    for &(name, length, ..) in FIXTURES {
        if length == 0 || (negative && !name.starts_with("case_swap-")) {
            continue;
        }
        visit(&root, name, &request, |evidence, file| {
            let bytes = fs::read(reports.join(file))?;
            let saved: Value = serde_json::from_slice(&bytes)?;
            let report = evidence.verify(&saved)?;
            let isolated = evidence.options.maps.is_some();
            let mismatch = report.witness.as_ref().map(|w| &w.mismatch_kind);
            if negative {
                ensure!(
                    matches!(
                        mismatch,
                        Some(check::Mismatch::PacketByte {
                            offset: 77,
                            left: 1,
                            right: 2,
                            ..
                        })
                    ),
                    "missing marker refutation for {file}"
                );
            } else if !isolated && matches!(name, "firewall-jit" | "just_tx-jit") {
                ensure!(
                    matches!(mismatch, Some(check::Mismatch::BarrierSequence)),
                    "missing strict barrier refutation for {file}"
                );
            } else {
                ensure!(
                    report.verdict == check::Verdict::Equivalent,
                    "unexpected verdict for {file}"
                );
            }
            let mut tampered = saved.clone();
            let digest = if negative {
                "/fixture/left_fixture/digest"
            } else {
                "/fixture/digest"
            };
            let original = tampered
                .pointer_mut(digest)
                .context("missing fixture digest")?;
            ensure!(original.as_str().is_some_and(|v| v.len() == 64));
            *original = json!("0".repeat(64));
            ensure!(evidence.verify(&tampered).is_err());
            let mut tampered = saved.clone();
            let path = if negative {
                "/result/witness/mismatch_kind/PacketByte/right"
            } else if mismatch.is_some() {
                "/result/witness/left/0/case"
            } else if isolated {
                "/result/map_refinement/grant/single_live_pointer"
            } else {
                "/result/erased/0/packet_reads"
            };
            let target = tampered
                .pointer_mut(path)
                .context("missing tamper target")?;
            *target = if negative {
                json!(1) // falsely claim that both markers agree
            } else if let Some(number) = target.as_u64() {
                json!(number + 1)
            } else {
                ensure!(target == true);
                json!(false)
            };
            ensure!(
                evidence.verify(&tampered).unwrap_err().to_string() == "effects report mismatch"
            );
            println!(
                "{}",
                json!({"domain":domain,"report":file,"report_sha256":sha(&bytes),
                "verdict":report.verdict,"erased":report.erased,"mismatch":mismatch,
                "replay":"checked","rejected":[digest,path]})
            );
            checked += 1;
            Ok(())
        })?;
    }
    ensure!(checked == if negative { 6 } else { 30 });
    Ok(())
}

#[test]
#[ignore = "requires SAILSPAN_STAGE2_HOST and SAILSPAN_STAGE2_EFFECTS/fixed"]
fn replay_fixed_effects() -> Result<()> {
    replay_set("fixed")
}

#[test]
#[ignore = "requires SAILSPAN_STAGE2_HOST and SAILSPAN_STAGE2_EFFECTS/range"]
fn replay_range_effects() -> Result<()> {
    replay_set("range")
}

#[test]
#[ignore = "requires SAILSPAN_STAGE2_HOST and SAILSPAN_STAGE2_EFFECTS/negative"]
fn replay_negative_effects() -> Result<()> {
    replay_set("negative")
}
