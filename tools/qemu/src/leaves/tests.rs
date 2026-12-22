use super::*;

#[test]
fn truncation() {
    for lengths in [&[1, 0][..], &[1, 1, 0], &[0, 1]] {
        assert!(aligned(lengths).is_err())
    }
}

struct Fixture {
    doc: Json,
    counts: Counts,
    refs: Inventory,
    path: Json,
    report: Json,
}
impl Fixture {
    fn new() -> Self {
        let site = json!({"pc":0,"ordinal":0,"kind":"finish"});
        let nodes=(0..2).map(|i|json!({"site":site,"arrival":7,"leaf":0,"case":i,"canonical":[i,0],"prefix":[[i,0]],"edges":[],"factors":[[[0,0,i]]]})).collect::<Vec<_>>();
        let doc = json!({"image":"fixture","mode":"ebpf","paths":[],"inventory":nodes});
        let counts = Counts::from([((0, 0, "finish".into()), (1, 2))]);
        let refs = inventory(&doc, &counts).unwrap();
        let path = json!({"segments":[[[0,0,0]]],"site":site,"history":7,"instance":0,"leaf":0,"case":0,"refs":[[0,0]],"events":[{"site":site,"fields":{"action":3}}]});
        let report = json!({"checks":{"events":true},"actual":[{"step":0,"site":site,"fields":{"action":3}}]});
        Self {
            doc,
            counts,
            refs,
            path,
            report,
        }
    }
    fn verify(&self) -> Result<Vec<Json>> {
        verify_path(
            &self.doc,
            &self.refs,
            &self.path,
            &json!({"trace":[{"pc":0}]}),
            &self.report,
            &[],
        )
    }
}
#[test]
fn wrong_case() {
    let mut f = Fixture::new();
    f.verify().unwrap();
    f.path["case"] = json!(1);
    assert!(f.verify().is_err())
}
#[test]
fn wrong_prefix() {
    let mut f = Fixture::new();
    f.refs.get_mut(&[0, 0]).unwrap()["prefix"] = json!([[1, 0]]);
    assert!(f.verify().is_err())
}
#[test]
fn wrong_value() {
    let mut f = Fixture::new();
    f.report["actual"][0]["fields"]["action"] = json!(1);
    assert!(f.verify().is_err())
}
#[test]
fn missing_leaf() {
    let mut f = Fixture::new();
    f.doc["inventory"] = json!([]);
    assert!(inventory(&f.doc, &f.counts).is_err())
}
#[test]
fn wrong_arrival() {
    let mut f = Fixture::new();
    f.doc["inventory"][1]["arrival"] = json!(8);
    assert!(inventory(&f.doc, &f.counts).is_err())
}
#[test]
fn missing_or_duplicate_finish() {
    let mut f = Fixture::new();
    f.doc["paths"] = json!([f.path]);
    assert!(validate_sampling(&f.doc, &f.refs).is_err());
    f.doc["paths"] = json!([f.path, f.path]);
    assert!(validate_sampling(&f.doc, &f.refs).is_err());
    f.doc["paths"][1]["refs"] = json!([[1, 0]]);
    f.doc["paths"][1]["instance"] = json!(1);
    f.doc["paths"][1]["case"] = json!(1);
    f.doc["paths"][1]["segments"] = json!([[[0, 0, 1]]]);
    validate_sampling(&f.doc, &f.refs).unwrap()
}
#[test]
fn signed_and_compressed_branches() {
    let mut regs = json!([0, 0xffff_ffffu64, 1, 0, 0, 0, 0, 0, 1]);
    assert_eq!(
        direction(&[0xc6, 1, 0, 0, 0, 0, 0, 0], &regs).unwrap(),
        Some(true)
    );
    assert_eq!(
        direction(&[0xc5, 1, 0, 0, 0, 0, 0, 0], &regs).unwrap(),
        Some(false)
    );
    assert_eq!(direction(&[1, 0xe0], &regs).unwrap(), Some(true));
    regs[8] = json!(0);
    assert_eq!(direction(&[1, 0xc0], &regs).unwrap(), Some(true));
    assert_eq!(
        direction(&[0x63, 0xc0, 0x20, 0], &regs).unwrap(),
        Some(true)
    );
}

#[test]
#[ignore = "requires SAILSPAN_QEMU_OUT with 39 exported models and three fixtures"]
fn offline_inventories() -> Result<()> {
    let out = PathBuf::from(std::env::var("SAILSPAN_QEMU_OUT")?);
    for pair in names39(&out, &Path::new("../..").join(DOCS))?
        .iter()
        .map(String::as_str)
        .chain(FIXTURES)
    {
        let doc = load(out.join(format!("{pair}.json")))?;
        let counts = manifest(
            &Path::new("../..").join(DOCS),
            pair,
            &doc,
            FIXTURES.contains(&pair),
        )?;
        let refs = inventory(&doc, &counts).context(pair.to_owned())?;
        validate_sampling(&doc, &refs).context(pair.to_owned())?;
        if pair == "loop-rv32" && out.join("loop-rv32.leaves.json").is_file() {
            let mut swapped = refs.clone();
            let path = indexed(&doc, 0)?;
            let actual = load(out.join("loop-rv32-0.actual.json"))?;
            let report = load(out.join("loop-rv32-0.check.json"))?;
            let code = read(out.join("loop-rv32.bin"))?;
            let verify = |items| verify_path(&doc, items, path, &actual, &report, &code);
            verify(&refs)?;
            for field in ["factors", "edges"] {
                for (a, b) in [([1, 0], [2, 0]), ([2, 0], [1, 0])] {
                    swapped.get_mut(&a).unwrap()[field] = refs[&b][field].clone();
                }
            }
            assert!(verify(&swapped).is_err());
        }
        let (pc, hit, miss) = match pair {
            "firewall-jit" => (432, [9, 2], [10, 2]),
            "firewall-llvm-aot" => (62, [5, 2], [6, 2]),
            _ => continue,
        };
        let (a, b) = (&refs[&hit], &refs[&miss]);
        assert_eq!(a["site"]["pc"], pc);
        assert_eq!(a["leaf_id"], b["leaf_id"]);
        assert_eq!(a["factors"], b["factors"]);
        assert_ne!(a["case_id"], b["case_id"]);
        let hits = lookup_hits(&doc)?;
        assert_eq!((hits[&hit], hits[&miss]), (1, 0));
        let mut changed = doc.clone();
        for p in changed["paths"].as_array_mut().unwrap() {
            if let Some(i) = array(&p["refs"])?.iter().position(|r| *r == json!(hit)) {
                p["events"][i]["fields"]["hit"] = json!(0);
            }
        }
        let changed = inventory(&changed, &counts)?;
        assert_ne!(a["case_id"], changed[&hit]["case_id"]);
        assert_eq!(b["case_id"], changed[&miss]["case_id"]);
    }
    Ok(())
}

#[test]
fn equal_factors_require_distinct_native_positions() {
    let mut f = Fixture::new();
    f.doc["inventory"][1]["factors"] = f.doc["inventory"][0]["factors"].clone();
    let mut refs = inventory(&f.doc, &f.counts).unwrap();
    assert_ne!(refs[&[0, 0]]["case_id"], refs[&[1, 0]]["case_id"]);
    assert!(archive_ids(&json!({}), &mut refs).is_err());

    for (field, value) in [("case", 0), ("case", 2), ("leaf", 3)] {
        let mut doc = f.doc.clone();
        doc["inventory"][1][field] = json!(value);
        assert!(inventory(&doc, &f.counts).is_err());
    }
    let mut doc = f.doc.clone();
    doc["inventory"][1]["site"]["ordinal"] = json!(1);
    assert!(inventory(&doc, &f.counts).is_err());
    f.doc["inventory"][1]["canonical"] = json!([0, 0]);
    f.doc["inventory"][1]["prefix"] = json!([[0, 0]]);
    assert!(inventory(&f.doc, &f.counts).is_err());
}

#[test]
fn archive_schema_binds_cases_runs_and_exact_witnesses() -> Result<()> {
    let f = Fixture::new();
    for legacy in [false, true] {
        let mut saved = json!({});
        if !legacy {
            saved["case_schema"] = json!(CASE_SCHEMA);
        }
        let mut expected = f.refs.clone();
        for (i, node) in expected.values_mut().enumerate() {
            if legacy {
                node["case_id"] = json!(identity(json!([node["leaf_id"], node["factors"]]))?);
            }
            node["witnesses"] = json!([{"path":i,"event":0,"step":0,"timing":"before"}]);
        }
        saved["cases"] = json!(expected.values().collect::<Vec<_>>());
        saved["runs"] = json!(
            expected
                .values()
                .map(|n| json!({"case_id":n["case_id"]}))
                .collect::<Vec<_>>()
        );
        let format = archive_ids(&saved, &mut f.refs.clone())?;
        assert_eq!(matches!(format, trace::LogFormat::Unversioned), legacy);
        let audit = |index: &Json| -> Result<()> {
            let mut refs = f.refs.clone();
            archive_ids(index, &mut refs)?;
            for (r, node) in &mut refs {
                node["witnesses"] = expected[r]["witnesses"].clone();
            }
            let runs = refs
                .values()
                .map(|n| json!({"case_id":n["case_id"]}))
                .collect::<Vec<_>>();
            verify_archive("fixture", index, refs, &runs)
        };
        audit(&saved)?;
        for pointer in [
            "/cases/0/witnesses/0/step",
            "/cases/1/case_id",
            "/runs/0/case_id",
        ] {
            let mut bad = saved.clone();
            *bad.pointer_mut(pointer).unwrap() = json!(7);
            assert!(audit(&bad).is_err());
        }
        if legacy {
            saved["case_schema"] = json!(CASE_SCHEMA);
        } else {
            saved.as_object_mut().unwrap().remove("case_schema");
        }
        assert!(audit(&saved).is_err());
        saved["case_schema"] = json!("unknown");
        assert!(audit(&saved).is_err());
    }
    Ok(())
}

#[test]
fn shared_lookup_requires_consistent_binary_hit() -> Result<()> {
    let path = json!({"refs":[[9,2]],"events":[{"site":{"kind":"map_lookup"},"fields":{"hit":1}}]});
    let mut doc = json!({"paths":[path,path]});
    assert_eq!(lookup_hits(&doc)?[&[9, 2]], 1);
    for hit in [json!(0), json!(2), Json::Null] {
        doc["paths"][1]["events"][0]["fields"]["hit"] = hit;
        assert!(lookup_hits(&doc).is_err());
    }
    Ok(())
}

#[test]
fn shared_factor_exit_preserves_observation_prefix() -> Result<()> {
    let node = json!({"site":{"pc":112},"factors":[[[0,0,1]],[[96,0,0],[112,1,2],[120,0,1]]]});
    let mut segments = node["factors"].clone();
    assert!(factor_prefix(&node, array(&segments)?)?);
    segments[1] = json!([[96, 0, 0], [112, 1, 0], [120, 0, 0]]);
    assert!(!factor_prefix(&node, array(&segments)?)?);
    for pointer in ["/0/0/2", "/1/0/2", "/1/1/1"] {
        let mut bad = segments.clone();
        *bad.pointer_mut(pointer).unwrap() = json!(8);
        assert!(factor_prefix(&node, array(&bad)?).is_err());
    }
    Ok(())
}

#[test]
fn measured_lookup_must_match_expected_hit() -> Result<()> {
    let mut f = Fixture::new();
    let site = json!({"pc":0,"ordinal":1,"kind":"map_lookup"});
    let event = json!({"site":site,"fields":{"hit":1},"step":0});
    f.refs.insert(
        [9, 2],
        json!({"site":site,"prefix":[[9,2]],"edges":[],"factors":f.path["segments"]}),
    );
    f.path["refs"] = json!([[9, 2], [0, 0]]);
    f.refs.get_mut(&[0, 0]).unwrap()["prefix"] = f.path["refs"].clone();
    f.path["events"]
        .as_array_mut()
        .unwrap()
        .insert(0, event.clone());
    f.report["actual"].as_array_mut().unwrap().insert(0, event);
    f.verify()?;
    f.report["actual"][0]["fields"]["hit"] = json!(0);
    assert!(f.verify().is_err());
    Ok(())
}

#[test]
fn exb2_checks_aborted_runs_and_every_buffer_region() -> Result<()> {
    let (request, output) = exb2::vector("matmul").unwrap();
    let mut sample = json!({"action":2,"initial":{"packet":hex::encode(&request)},"final":{"packet":hex::encode(&output)}});
    let check = |s: &Json| check_body("matmul-llvm-aot", s);
    check(&sample)?;
    assert!(check_body("matmul-llvm-aot-short", &sample).is_err());
    sample["action"] = json!(0);
    assert!(check(&sample).is_err());
    sample["action"] = json!(2);
    for offset in [36, 40, 44, 48, 52, 64, 96, 103, 111, 8257] {
        let mut corrupt = output.clone();
        corrupt[offset] ^= 1;
        sample["final"]["packet"] = json!(hex::encode(corrupt));
        assert!(check(&sample).is_err(), "accepted changed byte {offset}");
    }
    sample["final"]["packet"] = json!(hex::encode(output));
    sample["initial"]["packet"] = json!("");
    assert!(check(&sample).is_err());
    Ok(())
}

#[test]
fn exb2_copy_matches_published_three_round_example() {
    let (request, output) = exb2::vector("copy").unwrap();
    assert_eq!(request.len(), 8258);
    assert_eq!(&request[..8], b"EXB2\x02\0\x40\0");
    assert_eq!(
        &request[64..72],
        &[0x44, 0x20, 0x82, 0x3c, 0xa5, 0xa5, 0xa5, 0xa5]
    );
    assert_eq!(
        hex::encode(&output[36..56]),
        "0000000003000000040000000000000059e8ef91"
    );
    assert_eq!(&output[68..72], &request[64..68]);
    assert_eq!(&output[72..], &request[72..]);
}

#[test]
fn exb2_published_tasks_have_distinct_headers_and_nonzero_round_counts() {
    for (i, p) in PROGRAMS.iter().enumerate() {
        let (req, expected) = exb2::vector(p).unwrap();
        assert_eq!(&req[8..12], &(i as u32).to_le_bytes());
        assert_ne!(&req[16..20], &[0; 4]);
        assert_eq!(&expected[40..44], &req[16..20]);
        assert_eq!(&req[36..40], &[255; 4]);
        assert_eq!(&expected[36..40], &[0; 4]);
        assert_ne!(req, expected);
    }
}

#[test]
fn exb2_missing_copy_round_or_illegal_write() {
    let event = |kind: &str, offset: usize| json!({"site":{"kind":kind},"fields":{"width":4,"offset":offset}});
    let mut events = (36..56)
        .step_by(4)
        .map(|i| event("packet_write", i))
        .collect::<Vec<_>>();
    for _ in 0..3 {
        events.push(event("packet_read", 12));
        for (kind, offset) in [("packet_read", 64), ("packet_write", 68)] {
            let mut e = event(kind, offset);
            e["fields"]["value"] = json!(0x3c822044);
            events.push(e);
        }
    }
    assert!(body_accesses("copy-jit", &events).is_ok());
    let mut merged = events.clone();
    merged.retain(|e| e["fields"]["offset"] != 12);
    assert!(body_accesses("copy-jit", &merged).is_err());
    assert!(body_accesses("copy-jit", &events[..events.len() - 1]).is_err());
    events.push(event("packet_write", 64));
    assert!(body_accesses("copy-jit", &events).is_err());
}

#[test]
fn exb2_rejects_wrong_layout_and_unfinished_contracts() {
    assert!(exb2::layout("noop-ebpf-short").is_err());
    let (binding, ctx, stack) = exb2::layout("noop-jit").unwrap();
    let mut doc = json!({"binding":binding,"ctx_base":ctx,"stack_top":stack,"packet_base":0x20000,
        "exb2":{"pending":0,"faults":0,"max_steps":8192,"packet_length":8258}});
    for key in ["ctx_base", "stack_top", "packet_base", "binding"] {
        let mut bad = doc.clone();
        bad[key] = json!(0);
        assert!(
            body_counts("noop-jit", &bad)
                .unwrap_err()
                .to_string()
                .contains("memory layout")
        );
    }
    for key in ["pending", "faults", "max_steps", "packet_length"] {
        let mut bad = doc.clone();
        bad["exb2"][key] = json!(1);
        assert!(
            body_counts("noop-jit", &bad)
                .unwrap_err()
                .to_string()
                .contains("inference contract")
        );
    }
    doc["binding"]["code_base"] = json!(1024);
    assert!(
        body_counts("noop-jit", &doc)
            .unwrap_err()
            .to_string()
            .contains("memory layout")
    );
}

#[test]
fn visit_cannot_borrow_a_later_loop_iteration() -> Result<()> {
    let segments = json!([
        [[0], [4]],
        [[8], [12], [16], [20]],
        [[22]],
        [[8], [12], [16], [20]]
    ]);
    let segments = array(&segments)?;
    let back = json!({"source":22,"target":8,"arm":"taken"});
    let first = json!({"site":{"pc":8},"edges":[],"factors": &segments[..2]});
    let second = json!({"site":{"pc":8},"edges":[back],"factors":segments});
    let history = [back];
    verify_visit(&first, 2, &[], segments)?;
    verify_visit(&second, 7, &history, segments)?;
    assert!(verify_visit(&second, 2, &[], segments).is_err());
    assert!(verify_visit(&first, 7, &history, segments).is_err());
    assert!(verify_visit(&second, 2, &history, segments).is_err());
    assert!(verify_visit(&first, 2, &history, segments).is_err());
    Ok(())
}

#[test]
fn sweep_cannot_substitute_an_equal_sized_mode_or_change_length() -> Result<()> {
    let docs = Path::new("../..").join(DOCS);
    let mut rows = BTreeSet::new();
    for row in
        csv::Reader::from_path(docs.join("trees.csv"))?.deserialize::<BTreeMap<String, String>>()
    {
        let r = row?;
        let len = r["packet_bytes"].parse::<u64>()?;
        let pair = pair_name(&r["program"], &r["mode"], len);
        rows.insert(format!("{pair},{len},{},1,1\n", r["mode"]));
    }
    let mut csv = String::from("pair,packet_length,mode,right_trees,right_ms\n");
    csv.extend(rows);
    let dir = tempfile::tempdir()?;
    let file = dir.path().join("stage1-results39.csv");
    fs::write(&file, &csv)?;
    names39(dir.path(), &docs)?;
    for bad in [
        "bsort-ebpf,0,ebpf",
        "bsort-llvm-aot-short,1,llvm-aot",
        "bsort-llvm-aot-short,0,ebpf",
    ] {
        let wrong = csv.replace("bsort-llvm-aot-short,0,llvm-aot", bad);
        assert_ne!(wrong, csv);
        fs::write(&file, wrong)?;
        assert!(names39(dir.path(), &docs).is_err());
    }
    Ok(())
}
