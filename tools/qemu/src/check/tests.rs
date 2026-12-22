use super::*;

fn fixture() -> (Json, Json, Json) {
    let doc = json!({"mode":"ebpf","packet_base":4096,"stack_top":16384,"ctx_base":8192,
        "binding":{"map":{"handle":12,"values_base":24576}},
        "map":{"id":4,"entries":256,"kind":"hash","value_bytes":4}});
    let inputs = json!({"packet_length":4,"map_present_0":0,"map_key_0":7,
        "map_key_1":7,"map_value_1":42,"map_value_7":99});
    let row = json!({"pc":0,"before":[0,12,4096],"packet":"07000000","address":0,
        "helper":{"id":1,"handle":12,"ptr":4096,"key":7}});
    (doc, inputs, row)
}

#[test]
fn lookup_recomputes_first_present_slot_and_array_index() -> Result<()> {
    let (mut doc, inputs, row) = fixture();
    let mut maps = maps::Maps::default();
    for wrong in [0, 24576, 24585, 24632] {
        assert!(maps.lookup(&doc, &inputs, &row, wrong).is_err());
    }
    assert_eq!(maps.lookup(&doc, &inputs, &row, 24584)?, Some(0));
    for (path, value) in [
        ("/helper/id", 2),
        ("/helper/handle", 13),
        ("/helper/key", 8),
        ("/before/1", 13),
    ] {
        let mut forged = row.clone();
        *forged.pointer_mut(path).unwrap() = json!(value);
        assert!(maps.lookup(&doc, &inputs, &forged, 24584).is_err());
    }
    let mut short = row.clone();
    short["helper"]["ptr"] = json!(4097);
    short["before"][2] = json!(4097);
    short["packet"] = json!("0007000000");
    assert!(maps.lookup(&doc, &inputs, &short, 24584).is_err());
    doc["map"]["kind"] = json!("array");
    for wrong in [0, 24584, 24633] {
        assert!(maps.lookup(&doc, &inputs, &row, wrong).is_err());
    }
    maps.lookup(&doc, &inputs, &row, 24632)?;
    let mut miss = row;
    miss["helper"]["key"] = json!(256);
    miss["packet"] = json!("00010000");
    assert!(maps.lookup(&doc, &inputs, &miss, 24632).is_err());
    maps.lookup(&doc, &inputs, &miss, 0)?;
    maps.snapshot(&json!({"address":0}))?;
    assert!(
        maps.snapshot(&json!({"address":24632,"value":"63000000"}))
            .is_err()
    );
    let stale = transfer(&[0x61, 0x10, 0, 0, 0, 0, 0, 0], &json!([0, 24632]))?.unwrap();
    assert!(maps.transfer(&doc, &stale, &Json::Null).is_err());
    Ok(())
}

#[test]
fn map_store_uses_immediate_and_checks_final_snapshot() -> Result<()> {
    let (doc, inputs, row) = fixture();
    let code = [
        0x85, 0, 0, 0, 1, 0, 0, 0, 0x62, 0, 0, 0, 9, 0, 0, 0, 0x95, 0, 0, 0, 0, 0, 0, 0,
    ];
    let store = json!({"pc":8,"before":[24584],"address":24584,"value":"2a000000","packet":"07000000","ctx":""});
    let exit = json!({"pc":16,"before":[24584],"address":24584,"value":"09000000"});
    let mut actual =
        json!({"initial":{"address":0},"trace":[row,store,exit],"final":exit,"action":24584});
    let p = json!({"inputs":inputs});
    let observed = events(&doc, &p, &actual, &code)?;
    assert_eq!(observed[3]["fields"]["value"], 9);
    for (path, value) in [
        ("/final/value", json!("2a000000")),
        ("/final/address", json!(24585)),
        ("/trace/2/value", json!("08600000")),
    ] {
        let mut bad = actual.clone();
        *bad.pointer_mut(path).unwrap() = value;
        assert!(events(&doc, &p, &bad, &code).is_err());
    }
    actual["trace"][1]["before"][0] = json!(0);
    actual["trace"][1]["address"] = json!(0);
    actual["trace"][1].as_object_mut().unwrap().remove("value");
    assert!(events(&doc, &p, &actual, &code).is_err());
    Ok(())
}

#[test]
fn native_return_requires_ret_and_preserved_action() -> Result<()> {
    for code in [&[0x82, 0x80][..], &[0x67, 0x80, 0, 0][..]] {
        let doc = json!({"mode":"jit","image":digest(code),"packet_base":4096,"ctx_base":8192,"stack_top":16384});
        let mut p = json!({"inputs":{"packet_length":0},"segments":[[[0]]],
            "events":[{"site":{"pc":0,"ordinal":0,"kind":"finish"},"fields":{"action":8192}}]});
        for i in 8..16 {
            p["inputs"][format!("ctx_{i}")] = json!(0);
        }
        let regs = registers(&doc)?;
        let state = json!({"packet":"","ctx":"00100000001000000000000000000000"});
        let mut actual = json!({"image":doc["image"],"initial":state,"final":state,"action":8192,"return_pc":4294967294u64,
            "trace":[{"pc":0,"before":regs,"after":regs,"post":state}]});
        actual["trace"][0]["ctx"] = state["ctx"].clone();
        actual["trace"][0]["packet"] = state["packet"].clone();
        passed(&compare(&doc, &p, &actual, code)?)?;
        assert_eq!(
            compare(&doc, &p, &actual, &[1, 0])?["checks"]["returned"],
            false
        );
        actual["trace"][0]["after"][10] = json!(1);
        assert_eq!(
            compare(&doc, &p, &actual, code)?["checks"]["returned"],
            false
        );
    }
    Ok(())
}

#[test]
#[ignore = "set SAILSPAN_CHECK_ARCHIVES to the offline archive directory"]
fn replay_archives() -> Result<()> {
    fn replay(dir: &Path) -> Result<usize> {
        let mut count = 0;
        for entry in fs::read_dir(dir)? {
            let entry = entry?;
            if entry.file_type()?.is_dir() {
                count += replay(&entry.path())?;
                continue;
            }
            let name = entry.file_name();
            let Some(stem) = name.to_str().and_then(|s| s.strip_suffix(".actual.json")) else {
                continue;
            };
            let (pair, index) = stem.rsplit_once('-').context("archive name")?;
            let root = if dir.ends_with("early") {
                dir.parent().context("archive parent")?
            } else {
                dir
            };
            let doc = load(root.join(format!("{pair}.json")))?;
            let code = read(root.join(format!("{pair}.bin")))?;
            let report = compare(
                &doc,
                indexed(&doc, index.parse()?)?,
                &load(entry.path())?,
                &code,
            )
            .with_context(|| entry.path().display().to_string())?;
            passed(&report).with_context(|| stem.to_string())?;
            let archived = dir.join(format!("{stem}.check.json"));
            if archived.exists() {
                ensure!(load(archived)? == report, "changed report for {stem}");
            }
            count += 1;
        }
        Ok(count)
    }
    let count = replay(Path::new(&env::var("SAILSPAN_CHECK_ARCHIVES")?))?;
    ensure!(count > 0);
    println!("replayed {count} archives");
    Ok(())
}
