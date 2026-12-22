use super::*;
mod maps;
#[cfg(test)]
mod tests;

pub fn memory(doc: &Json, p: &Json) -> Result<(Vec<u8>, Vec<u8>)> {
    let inputs = &p["inputs"];
    let len = u32::try_from(num(&inputs["packet_length"])?)?;
    let base = u32::try_from(num(&doc["packet_base"])?)?;
    let byte = |k: String| -> Result<u8> { Ok(num(&inputs[k])?.try_into()?) };
    let packet = (0..len)
        .map(|i| byte(format!("packet_{i}")))
        .collect::<Result<Vec<_>>>()?;
    let mut ctx = base.to_le_bytes().to_vec();
    ctx.extend(base.checked_add(len).context("packet end")?.to_le_bytes());
    for i in 8..16 {
        ctx.push(byte(format!("ctx_{i}"))?)
    }
    Ok((packet, ctx))
}

pub fn registers(doc: &Json) -> Result<Vec<u64>> {
    let ebpf = doc["mode"] == "ebpf";
    let mut regs = vec![0; if ebpf { 11 } else { 32 }];
    regs[if ebpf { 1 } else { 10 }] = num(&doc["ctx_base"])?;
    regs[if ebpf { 10 } else { 2 }] = num(&doc["stack_top"])?;
    if !ebpf {
        regs[1] = 0xffff_ffff
    }
    Ok(regs)
}

struct Transfer {
    store: bool,
    addr: u64,
    width: usize,
    reg: usize,
    imm: Option<u64>,
}

impl Transfer {
    fn operand(&self, regs: &Json) -> Result<u64> {
        match self.imm {
            Some(v) => Ok(v),
            None => num(&regs[self.reg]),
        }
    }
}

pub fn instruction<'a>(doc: &Json, row: &Json, code: &'a [u8]) -> Result<&'a [u8]> {
    let offset = num(&row["pc"])?
        .checked_sub(code_base(doc)?)
        .context("pc before image")? as usize;
    let bytes = code.get(offset..).context("pc outside image")?;
    let size = if doc["mode"] == "ebpf" {
        8
    } else if bytes.first().context("missing opcode")? & 3 == 3 {
        4
    } else {
        2
    };
    bytes.get(..size).context("truncated instruction")
}

fn transfer(ins: &[u8], regs: &Json) -> Result<Option<Transfer>> {
    if ins.len() == 8 {
        let op = ins[0];
        if op & 0xe0 != 0x60 || !matches!(op & 7, 1..=3) {
            return Ok(None);
        }
        let dst = (ins[1] & 15) as usize;
        let src = (ins[1] >> 4) as usize;
        let store = op & 7 != 1;
        let base = num(&regs[if store { dst } else { src }])?;
        let off = i16::from_le_bytes([ins[2], ins[3]]);
        return Ok(Some(Transfer {
            store,
            addr: base.wrapping_add_signed(off.into()),
            width: [4, 2, 1, 8][(op >> 3 & 3) as usize],
            reg: if store { src } else { dst },
            imm: if op & 7 == 2 {
                Some(le(&ins[4..])? as i32 as u64)
            } else {
                None
            },
        }));
    }
    let w = le(ins)? as usize;
    if ins.len() == 2 {
        let op = w >> 13;
        if w & 3 != 0 || !matches!(op, 2 | 6) {
            return Ok(None);
        }
        let off = ((w >> 10) & 7) * 8 + ((w >> 6) & 1) * 4 + ((w >> 5) & 1) * 64;
        return Ok(Some(Transfer {
            store: op == 6,
            addr: num(&regs[8 + ((w >> 7) & 7)])? + off as u64,
            width: 4,
            reg: 8 + ((w >> 2) & 7),
            imm: None,
        }));
    }
    if !matches!(w & 127, 3 | 35) {
        return Ok(None);
    }
    let store = w & 32 != 0;
    let off = if store {
        (w >> 25) << 5 | ((w >> 7) & 31)
    } else {
        w >> 20
    };
    let base = num(&regs[(w >> 15) & 31])? as u32;
    Ok(Some(Transfer {
        store,
        addr: base.wrapping_add_signed(((off as i32) << 20) >> 20) as u64,
        width: 1 << ((w >> 12) & 3),
        reg: (w >> if store { 20 } else { 7 }) & 31,
        imm: None,
    }))
}

pub fn pcs(path: &Json) -> Result<Vec<u64>> {
    let mut pcs = Vec::new();
    for seg in array(&path["segments"])? {
        for f in array(seg)? {
            pcs.push(num(&f[0])?)
        }
    }
    Ok(pcs)
}

fn events(doc: &Json, p: &Json, actual: &Json, code: &[u8]) -> Result<Vec<Json>> {
    let trace = array(&actual["trace"])?;
    let ebpf = doc["mode"] == "ebpf";
    let mut events = vec![];
    let mut maps = maps::Maps::default();
    maps.snapshot(&actual["initial"])?;
    for (i, row) in trace.iter().enumerate() {
        let pc = num(&row["pc"])?;
        maps.snapshot(row)?;
        let ins = instruction(doc, row, code)?;
        let post = if ebpf {
            trace.get(i + 1).unwrap_or(&actual["final"])
        } else {
            &row["post"]
        };
        if ebpf {
            ensure!((ins[0] == 0x85) == row.get("helper").is_some());
        }
        let after = if ebpf { &post["before"] } else { &row["after"] };
        let event = |ordinal: u64, kind: &str, fields: Json, timing: &str| {
            json!({
                "site": {"pc": pc, "ordinal": ordinal, "kind": kind},
                "fields": fields, "step": i, "timing": timing
            })
        };
        if let Some(h) = row.get("helper") {
            let key = num(&h["key"])?;
            let returned = num(&after[if ebpf { 0 } else { 10 }])?;
            if ebpf {
                ensure!(le(&ins[4..])? == 1);
            }
            let packet_off = maps.lookup(doc, &p["inputs"], row, returned)?;
            ensure!(post["address"] == returned, "helper return address at {pc}");
            events.push(event(
                0,
                "helper_call",
                json!({"helper_id":h["id"]}),
                "before",
            ));
            if let Some(off) = packet_off {
                events.push(event(
                    1,
                    "packet_read",
                    json!({"offset":off,"width":4,"value":key}),
                    "before",
                ))
            }
            events.push(event(
                2,
                "map_lookup",
                json!({"map_id":doc["map"]["id"],"key":key,"hit":u8::from(returned!=0)}),
                "after",
            ));
        }
        let transfer = transfer(ins, &row["before"])?;
        if let Some(t) = &transfer {
            maps.transfer(doc, t, &row["before"])?;
        }
        if !ebpf && !doc["map"].is_null() {
            maps.snapshot(post)?;
        }
        let Some(
            t @ Transfer {
                store, addr, width, ..
            },
        ) = transfer
        else {
            continue;
        };
        for (role, key, base) in [
            ("map", "value", default_num(row, "address", 0)?),
            ("context", "ctx", num(&doc["ctx_base"])?),
            ("packet", "packet", num(&doc["packet_base"])?),
        ] {
            let Some(off) = addr.checked_sub(base) else {
                continue;
            };
            let len = if role == "map" {
                if base == 0 {
                    continue;
                }
                4
            } else {
                string(&row[key])?.len() / 2
            };
            if off >= len as u64 {
                continue;
            }
            let start = off as usize * 2;
            let data = string(&(if store { post } else { row })[key])?
                .get(start..start + width * 2)
                .context("truncated transfer")?;
            let value = le(&hex::decode(data)?)?;
            let regs = if store { &row["before"] } else { after };
            let operand = t.operand(regs)?;
            ensure!(
                value == operand & (u64::MAX >> (64 - width * 8)),
                "{role} transfer mismatch at {pc}"
            );
            let mut fields = json!({"offset":off,"width":width,"value":value});
            if role == "map" {
                fields["key"] = json!(maps.key()?);
                fields["map_id"] = doc["map"]["id"].clone()
            }
            let kind = format!("{role}_{}", if store { "write" } else { "read" });
            let mut e = event(0, &kind, fields, if store { "after" } else { "before" });
            e["address"] = json!(addr);
            events.push(e);
        }
    }
    if !doc["map"].is_null() {
        num(&actual["final"]["address"])?;
    }
    maps.snapshot(&actual["final"])?;
    let last = trace.last().context("empty trace")?;
    events.push(json!({
        "site": {"pc": last["pc"], "ordinal": 0, "kind": "finish"},
        "fields": {"action": actual["action"]}, "step": trace.len() - 1, "timing": "after"
    }));
    Ok(events)
}

// Replay the measured writes on a private snapshot. A transient change to
// any other byte must be detected even if a later step restores it.
fn continuity(actual: &Json, events: &[Json], ebpf: bool) -> Result<()> {
    let mut packet = string(&actual["initial"]["packet"])?.as_bytes().to_vec();
    let mut ctx = string(&actual["initial"]["ctx"])?.as_bytes().to_vec();
    let same = |s: &Json, pkt: &[u8], md: &[u8]| -> Result<bool> {
        Ok(string(&s["packet"])?.as_bytes() == pkt && string(&s["ctx"])?.as_bytes() == md)
    };
    let mut events = events.iter().peekable();
    for (i, row) in array(&actual["trace"])?.iter().enumerate() {
        ensure!(same(row, &packet, &ctx)?, "memory before step {i}");
        while events.peek().is_some_and(|e| e["step"] == i) {
            let e = events.next().unwrap();
            let bytes = match string(&e["site"]["kind"])? {
                "packet_write" => &mut packet,
                "context_write" => &mut ctx,
                _ => continue,
            };
            let f = &e["fields"];
            let off = usize::try_from(num(&f["offset"])?)? * 2;
            let width = usize::try_from(num(&f["width"])?)?;
            hex::encode_to_slice(
                &num(&f["value"])?.to_le_bytes()[..width],
                bytes
                    .get_mut(off..off + 2 * width)
                    .context("invalid write range")?,
            )?;
        }
        if !ebpf {
            ensure!(same(&row["post"], &packet, &ctx)?, "memory after step {i}");
        }
    }
    ensure!(
        events.next().is_none() && same(&actual["final"], &packet, &ctx)?,
        "memory after return"
    );
    Ok(())
}

pub fn compare(doc: &Json, p: &Json, actual: &Json, code: &[u8]) -> Result<Json> {
    let trace = array(&actual["trace"])?;
    let events = events(doc, p, actual, code)?;
    continuity(actual, &events, doc["mode"] == "ebpf")?;
    let observed = events
        .iter()
        .map(|e| json!({"site":e["site"],"fields":e["fields"]}))
        .collect::<Vec<_>>();
    let expected_pc = pcs(p)?;
    let actual_pc = trace
        .iter()
        .map(|r| num(&r["pc"]))
        .collect::<Result<Vec<_>>>()?;
    let (mut packet, mut ctx) = memory(doc, p)?;
    let snapshot = |pkt: &[u8], md: &[u8]| json!({"packet":hex::encode(pkt),"ctx":hex::encode(md)});
    let initial = snapshot(&packet, &ctx);
    let regs = registers(doc)?;
    for e in array(&p["events"])? {
        let dest = match string(&e["site"]["kind"])? {
            "packet_write" => &mut packet,
            "context_write" => &mut ctx,
            _ => continue,
        };
        let f = &e["fields"];
        let off = num(&f["offset"])? as usize;
        let width = num(&f["width"])? as usize;
        let value = num(&f["value"])?;
        ensure!((1..=8).contains(&width) && value <= u64::MAX >> (64 - width * 8));
        dest.get_mut(off..)
            .and_then(|s| s.get_mut(..width))
            .context("write outside buffer")?
            .copy_from_slice(&value.to_le_bytes()[..width]);
    }
    let end = snapshot(&packet, &ctx);
    let matches =
        |state: &Json, s: &Json| state["packet"] == s["packet"] && state["ctx"] == s["ctx"];
    let last = trace.last().context("empty trace")?;
    let ins = instruction(doc, last, code)?;
    let action = num(&actual["action"])?;
    let returned = if doc["mode"] == "ebpf" {
        le(ins)? == 0x95 && last["before"][0] == action
    } else {
        matches!(ins, [0x82, 0x80] | [0x67, 0x80, 0, 0])
            && last["before"][1] == 0xffff_ffffu64
            && actual["return_pc"] == 0xffff_fffeu64
            && last["after"][10] == action
            && last["before"][10] == action
    };
    let checks = json!({
        "image": actual["image"] == doc["image"] && doc["image"] == digest(code),
        "registers": trace[0]["before"] == json!(regs),
        "initial": matches(&actual["initial"], &initial),
        "final": matches(&actual["final"], &end),
        "returned": returned,
        "path": expected_pc == actual_pc,
        "events": p["events"] == Json::Array(observed)
    });
    Ok(json!({
        "checks": checks, "initial_registers": regs, "initial": initial, "final": end,
        "expected": p["events"], "actual": events, "expected_pc": expected_pc,
        "actual_pc": actual_pc, "image": doc["image"], "seed": doc["seed"]
    }))
}
pub fn passed(report: &Json) -> Result<()> {
    let checks = &report["checks"];
    ensure!(
        checks
            .as_object()
            .is_some_and(|obj| !obj.is_empty() && obj.values().all(|v| v == true)),
        "failed checks {checks}"
    );
    Ok(())
}
pub fn files(prefix: &Path, i: usize, write: bool) -> Result<Json> {
    let doc = load(prefix.with_extension("json"))?;
    let path = indexed(&doc, i)?;
    let stem = format!("{}-{i}", prefix.display());
    let result = compare(
        &doc,
        path,
        &load(format!("{stem}.actual.json"))?,
        &read(prefix.with_extension("bin"))?,
    )?;
    let file = PathBuf::from(format!("{stem}.check.json"));
    if write && !file.exists() {
        save(&file, &result)?
    }
    passed(&result).with_context(|| stem.clone())?;
    if file.exists() {
        ensure!(load(&file)? == result, "archived check differs for {stem}")
    }
    println!("{stem} verified {} events", array(&result["actual"])?.len());
    Ok(result)
}

#[test]
fn load_uses_pre_state_memory_and_next_dispatch_registers() -> Result<()> {
    // LDXB r0, [r1+8] followed by EXIT
    let code = [0x71, 0x10, 8, 0, 0, 0, 0, 0, 0x95, 0, 0, 0, 0, 0, 0, 0];
    let doc = json!({
        "image": digest(&code), "mode": "ebpf", "seed": 42,
        "packet_base": 4096, "ctx_base": 8192, "stack_top": 16384
    });
    let mut p = json!({
        "inputs": {"packet_length": 0},
        "segments": [[[0,0,0], [8,0,0]]],
        "events": [
            {"site": {"pc": 0, "ordinal": 0, "kind": "context_read"},
             "fields": {"offset": 8, "width": 1, "value": 3}},
            {"site": {"pc": 8, "ordinal": 0, "kind": "finish"}, "fields": {"action": 3}}
        ]
    });
    for i in 8..16 {
        p["inputs"][format!("ctx_{i}")] = json!(3);
    }
    let start = json!({"packet": "", "ctx": "00100000001000000303030303030303"});
    let mut row = start.clone();
    row["pc"] = json!(0);
    row["before"] = json!(registers(&doc)?);
    let mut exit = row.clone();
    exit["pc"] = json!(8);
    exit["before"][0] = json!(3);
    let mut actual = json!({
        "image": doc["image"], "initial": start, "final": start,
        "trace": [row, exit], "action": 3
    });
    let report = compare(&doc, &p, &actual, &code)?;
    passed(&report)?;
    let mut transient = actual.clone();
    transient["trace"][1]["ctx"] = json!("00100000001000000303030303030304");
    assert!(compare(&doc, &p, &transient, &code).is_err());
    let mut bad_exit = code;
    bad_exit[8] = 0xb7;
    assert_eq!(
        compare(&doc, &p, &actual, &bad_exit)?["checks"]["returned"],
        false
    );
    assert_eq!(report["actual"][0]["address"], 8200);
    assert_eq!(report["actual"][0]["timing"], "before");
    actual["trace"][1]["before"][0] = json!(4);
    assert!(compare(&doc, &p, &actual, &code).is_err());
    actual["trace"][1]["before"][0] = json!(3);
    p["segments"][0][1][0] = json!(16);
    assert!(passed(&compare(&doc, &p, &actual, &code)?).is_err());
    Ok(())
}
