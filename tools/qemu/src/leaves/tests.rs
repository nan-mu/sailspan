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
    for pair in names39(&out)?.iter().map(String::as_str).chain(FIXTURES) {
        let doc = load(out.join(format!("{pair}.json")))?;
        let counts = manifest(
            &Path::new("../..").join(DOCS),
            pair,
            &doc,
            FIXTURES.contains(&pair),
        )?;
        let refs = inventory(&doc, &counts).context(pair.to_owned())?;
        validate_sampling(&doc, &refs).context(pair.to_owned())?;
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
    f.refs
        .insert([9, 2], json!({"site":site,"prefix":[[9,2]],"edges":[]}));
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
