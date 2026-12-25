//! Export a pair of concrete `qemu_paths --inputs` replays. No symbolic
//! coverage, host isolation or machine provenance is inferred here.
use anyhow::{Context, Result, bail, ensure};
use sailspan::whole_model::{Limits, MAX_PACKET_LENGTH, MapContract, MapKind, inputs};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::{collections::BTreeMap, fs, path::Path};

#[path = "../tools/cert-check/src/wire.rs"]
mod wire;

type Fields = BTreeMap<String, u64>;

#[derive(Deserialize)]
struct Replay {
    packet_base: u32,
    map: Option<MapContract>,
    // Refuse sampling directories and ambiguous terminals. Never select a
    // convenient first row from a larger set.
    paths: [History; 1],
}

#[derive(Deserialize)]
struct History {
    inputs: Fields,
    events: Vec<Observation>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Observation {
    site: Site,
    fields: Fields,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Site {
    pc: u64,
    ordinal: u32,
    kind: String,
}

#[derive(Clone, Copy, PartialEq, Serialize)]
struct Key {
    map_id: u64,
    key: u32,
}

#[derive(Clone, Serialize)]
struct Slot {
    key: Key,
    bytes: Vec<u8>,
}

#[derive(Clone, Serialize)]
struct Memory {
    packet: Vec<u8>,
    table: Vec<Slot>,
}

fn entry(input: &Fields, map: Option<&MapContract>) -> Result<(Memory, Vec<u8>)> {
    let len = usize::try_from(
        *input
            .get("packet_length")
            .context("missing packet length")?,
    )?;
    ensure!(len <= MAX_PACKET_LENGTH, "packet exceeds model capacity");
    if let Some(m) = map {
        ensure!(
            (1..=256).contains(&m.entries) && matches!(m.value_bytes, 4 | 8),
            "invalid map shape"
        );
    }
    let domain = inputs(&Limits {
        packet_capacity: len,
        map: map.cloned(),
        ..Limits::default()
    });
    ensure!(
        domain.len() == input.len(),
        "expected a complete XDP assignment"
    );
    for x in domain {
        let v = *input
            .get(&x.name)
            .with_context(|| format!("missing {}", x.name))?;
        ensure!(x.width == 64 || v < 1 << x.width, "out of range {}", x.name);
    }
    let packet = (0..len)
        .map(|i| input[&format!("packet_{i}")] as u8)
        .collect();
    let extra = (8..16).map(|i| input[&format!("ctx_{i}")] as u8).collect();
    let mut table = Vec::<Slot>::new();
    if let Some(m) = map {
        for i in 0..m.entries {
            let key = match m.kind {
                MapKind::Hash if input[&format!("map_present_{i}")] == 0 => continue,
                MapKind::Hash => input[&format!("map_key_{i}")] as u32,
                MapKind::Array => i as u32,
            };
            let key = Key { map_id: m.id, key };
            ensure!(
                !table.iter().any(|s| s.key == key),
                "duplicate live map key"
            );
            let bytes =
                input[&format!("map_value_{i}")].to_le_bytes()[..m.value_bytes as usize].to_vec();
            table.push(Slot { key, bytes });
        }
    }
    Ok((Memory { packet, table }, extra))
}

struct Barrier {
    label: Value,
    packet: Vec<u8>,
    table: Vec<Slot>,
}

// A helper request in the replay carries only helper_id. The same-PC
// ordinal-2 result supplies the business key, also on a miss.
fn lookup_key(o: &Observation) -> Result<Key> {
    Ok(Key {
        map_id: *o.fields.get("map_id").context("missing map_id")?,
        key: (*o.fields.get("key").context("missing key")?).try_into()?,
    })
}

fn project(
    replay: &Replay,
    initial: &Memory,
    extra: &[u8],
    isolated: bool,
) -> Result<(Vec<Value>, Vec<Barrier>)> {
    let base = replay.packet_base;
    ensure!(base != 0, "null packet base");
    let end = base
        .checked_add(initial.packet.len().try_into()?)
        .context("packet end overflow")?;
    let mut ctx = [base.to_le_bytes().as_slice(), &end.to_le_bytes(), extra].concat();
    let mut mem = initial.clone();
    let mut word = vec![];
    let mut trace = vec![];
    let mut live = None;
    let mut pending = None;
    let events = &replay.paths[0].events;
    ensure!(
        events.last().is_some_and(|o| o.site.kind == "finish"),
        "expected a finish replay"
    );
    for (id, o) in events.iter().enumerate() {
        let Site {
            pc,
            ordinal,
            ref kind,
        } = o.site;
        let field = |name: &str| {
            o.fields
                .get(name)
                .copied()
                .with_context(|| format!("missing {kind}.{name}"))
        };
        let mut via = None;
        let mut event = json!({"kind":kind});
        let packet = matches!(kind.as_str(), "packet_read" | "packet_write");
        let map = matches!(kind.as_str(), "map_read" | "map_write");
        let visible = match kind.as_str() {
            "context_read" => false,
            _ if packet => ordinal != 0,
            _ if map => !isolated,
            _ => true,
        };
        let before = visible.then(|| {
            (
                mem.packet.clone(),
                if isolated { mem.table.clone() } else { vec![] },
            )
        });
        if let Some((site, lookup, _)) = pending {
            ensure!(
                pc == site
                    && (id == lookup && kind == "map_lookup"
                        || id < lookup && kind == "packet_read" && ordinal == 1),
                "broken helper sequence"
            );
        }
        match kind.as_str() {
            "helper_call" => {
                ensure!(
                    ordinal == 0 && field("helper_id")? == 1 && o.fields.len() == 1,
                    "unsupported helper"
                );
                let idx = id
                    + 1
                    + usize::from(
                        events
                            .get(id + 1)
                            .is_some_and(|e| e.site.kind == "packet_read"),
                    );
                let result = events.get(idx).context("missing lookup")?;
                ensure!(
                    result.site.kind == "map_lookup",
                    "expected lookup after helper"
                );
                let key = lookup_key(result)?;
                ensure!(
                    replay.map.as_ref().is_some_and(|m| m.id == key.map_id),
                    "lookup outside the declared map"
                );
                event["helper"] = json!(1);
                event["key"] = json!(key);
                live = None;
                pending = Some((pc, idx, key));
            }
            "map_lookup" => {
                let (_, _, key) = pending.take().context("lookup without a helper")?;
                let hit = mem.table.iter().any(|s| s.key == key);
                ensure!(
                    ordinal == 2 && o.fields.len() == 3 && field("hit")? == u64::from(hit),
                    "invalid lookup result"
                );
                event["key"] = json!(key);
                event["hit"] = json!(hit);
                live = hit.then_some((key, id));
            }
            "finish" => {
                ensure!(
                    ordinal == 0 && o.fields.len() == 1 && id + 1 == events.len(),
                    "invalid finish"
                );
                event["action"] = json!(field("action")?);
            }
            "packet_read" | "packet_write" | "context_read" | "context_write" | "map_read"
            | "map_write" => {
                let offset = usize::try_from(field("offset")?)?;
                let width = usize::try_from(field("width")?)?;
                let value = field("value")?;
                ensure!(
                    matches!(width, 1 | 2 | 4 | 8) && (width == 8 || value < 1 << (8 * width)),
                    "invalid transfer"
                );
                ensure!(
                    o.fields.len() == if map { 5 } else { 3 },
                    "extra access fields"
                );
                let bytes = &value.to_le_bytes()[..width];
                event["offset"] = json!(offset);
                event["bytes"] = json!(bytes);
                let target = if map {
                    let (key, grant) = live.context("map access without live lookup")?;
                    ensure!(
                        key == lookup_key(o)? && (!isolated || ordinal == 0),
                        "invalid map access"
                    );
                    event["key"] = json!(key);
                    via = Some(grant);
                    &mut mem
                        .table
                        .iter_mut()
                        .find(|s| s.key == key)
                        .context("missing slot")?
                        .bytes
                } else if packet {
                    if let Some((_, _, key)) = pending {
                        ensure!(bytes == key.key.to_le_bytes(), "wrong helper key");
                    }
                    &mut mem.packet
                } else {
                    ensure!(
                        ordinal == 0 && (kind == "context_read" || offset >= 8),
                        "invalid context access"
                    );
                    &mut ctx
                };
                let slice = target
                    .get_mut(offset..)
                    .and_then(|s| s.get_mut(..width))
                    .context("access out of bounds")?;
                if kind.ends_with("_write") {
                    slice.copy_from_slice(bytes);
                } else {
                    ensure!(slice == bytes, "stale {kind} at PC {pc}");
                }
            }
            _ => bail!("unsupported replay event {kind}"),
        }
        if let Some((packet, table)) = before {
            trace.push(Barrier {
                label: json!({"ordinal":ordinal,"event":event}),
                packet,
                table,
            });
        }
        word.push(json!({"id":id,"pc":pc,"ordinal":ordinal,"via":via,"event":event}));
    }
    Ok((word, trace))
}

fn witness(l: &[Barrier], r: &[Barrier]) -> Option<Value> {
    if l.len() != r.len() {
        return Some(json!({"kind":"count","left":l.len(),"right":r.len()}));
    }
    for (index, (a, b)) in l.iter().zip(r).enumerate() {
        if a.label != b.label {
            return Some(json!({"kind":"barrier","index":index,"left":a.label,"right":b.label}));
        }
        let byte = |region: Value, x: &[u8], y: &[u8]| {
            let offset = x.iter().zip(y).position(|(i, j)| i != j)?;
            Some(
                json!({"kind":"byte","index":index,"region":region,"offset":offset,"left":x[offset],"right":y[offset]}),
            )
        };
        if let Some(w) = byte(json!("packet"), &a.packet, &b.packet) {
            return Some(w);
        }
        for (x, y) in a.table.iter().zip(&b.table) {
            if let Some(w) = byte(json!({"slot":x.key}), &x.bytes, &y.bytes) {
                return Some(w);
            }
        }
    }
    None
}

pub fn run(left: &Path, right: &Path, isolated: bool) -> Result<()> {
    let load = |path: &Path| -> Result<Replay> {
        serde_json::from_slice(&fs::read(path)?)
            .with_context(|| format!("expected a single replay in {}", path.display()))
    };
    let (l, r) = (load(left)?, load(right)?);
    let input = &l.paths[0].inputs;
    ensure!(
        input == &r.paths[0].inputs && l.map == r.map,
        "replays must share the complete input and map contract"
    );
    let (mem, extra) = entry(input, l.map.as_ref())?;
    let (lhs, lt) = project(&l, &mem, &extra, isolated).context("left replay")?;
    let (rhs, rt) = project(&r, &mem, &extra, isolated).context("right replay")?;
    let verdict = match witness(&lt, &rt) {
        Some(w) => json!({"kind":"different","from_right":false,"row":0,"evidence":[w]}),
        None => json!({"kind":"equivalent"}),
    };
    let certificate = json!({
        "assignment":{"packet_len":mem.packet.len(),"entry":mem,"ctx_extra":extra,
                      "left_base":l.packet_base,"right_base":r.packet_base},
        "lhs":[lhs],"rhs":[rhs],"verdict":verdict
    });
    let bytes = wire::encode(if isolated { "isolated" } else { "strict" }, certificate)?;
    println!("{}", String::from_utf8(bytes)?);
    Ok(())
}
