//! Each block consumes two contiguous slices. Keeping their expanded
//! byte actions in order preserves the last covering write of every read
//! under the stated isolation assumptions. No standalone byte is erased.
use super::*;
use crate::whole_model::MapContract;

fn byte(value: &E, i: u32) -> E {
    E::ZeroExtend(
        56,
        E::Extract(8 * i + 7, 8 * i, value.clone().into()).into(),
    )
}

fn access<'a>(path: &'a Path<'_>, i: usize, kind: &str, fields: usize) -> Option<&'a CaseProof> {
    let (site, c) = path.event(i);
    (site.kind == kind && site.ordinal == 0 && c.fields.len() == fields).then_some(c)
}

pub(super) fn packet(
    engine: &Engine<'_>,
    wide: &Path<'_>,
    w: usize,
    narrow: &Path<'_>,
    n: usize,
) -> Option<E> {
    if wide.event(w).0.kind != "packet_read" {
        return None;
    }
    transfer(engine, wide, w, narrow, n, 2, None)
}

// Both directions consume complete contiguous events. The legacy plan
// alphabet invokes this only for Packet16 reads. Ordered v2 and joint v6
// additionally license packet stores and accesses to validated map slots.
pub(super) fn transfer(
    engine: &Engine<'_>,
    wide: &Path<'_>,
    w: usize,
    narrow: &Path<'_>,
    n: usize,
    width: u8,
    map: Option<&MapContract>,
) -> Option<E> {
    let kind = wide.event(w).0.kind;
    let (fields, limit) = match kind {
        "packet_read" | "packet_write" => (3, engine.packet_length()),
        "map_read" | "map_write" => (5, bits64(map?.value_bytes.into(), 64)),
        _ => return None,
    };
    if !matches!(width, 2 | 4 | 8) || narrow.ids.len() - n < usize::from(width) {
        return None;
    }
    let word = &access(wide, w, kind, fields)?.fields;
    let off = word["offset"].clone();
    // Widen before addition so a high offset cannot wrap into the object.
    let end = E::Bvadd(
        E::ZeroExtend(1, off.clone().into()).into(),
        E::ZeroExtend(1, bits64(width.into(), 64).into()).into(),
    );
    let mut tests = vec![
        eq(word["width"].clone(), bits64(width.into(), 8)),
        E::Bvule(end.into(), E::ZeroExtend(1, limit.into()).into()),
    ];
    for i in 0..usize::from(width) {
        let one = &access(narrow, n + i, kind, fields)?.fields;
        if fields == 5 {
            for field in ["map_id", "key"] {
                tests.push(eq(word[field].clone(), one[field].clone()));
            }
        }
        tests.extend([
            eq(
                one["offset"].clone(),
                E::Bvadd(off.clone().into(), bits64(i as u64, 64).into()),
            ),
            eq(one["width"].clone(), bits64(1, 8)),
            eq(one["value"].clone(), byte(&word["value"], i as u32)),
        ]);
    }
    Some(combine(tests, true))
}

// Only an adjacent successful lookup can bind the increment. Native
// validation checks the helper's actual key cut, including a public key read.
fn binding(path: &Path<'_>, start: usize, tests: &mut Vec<E>) -> Option<E> {
    let hit = start.checked_sub(1)?;
    let (site, lookup) = path.event(hit);
    if site.kind != "map_lookup" || site.ordinal != 2 {
        return None;
    }
    let mut request = hit.checked_sub(1)?;
    let (prev, _) = path.event(request);
    if prev.pc == site.pc && prev.ordinal == 1 && prev.kind.ends_with("_read") {
        request = request.checked_sub(1)?;
    }
    let (call, args) = path.event(request);
    if call.kind != "helper_call" || call.pc != site.pc || call.ordinal != 0 {
        return None;
    }
    tests.extend([
        eq(args.fields["helper_id"].clone(), bits64(1, 64)),
        eq(lookup.fields["hit"].clone(), bits64(1, 8)),
        eq(
            args.fields["map_id"].clone(),
            lookup.fields["map_id"].clone(),
        ),
        eq(args.fields["key"].clone(), lookup.fields["key"].clone()),
    ]);
    Some(lookup.fields["key"].clone())
}

pub(super) fn counter(
    engine: &Engine<'_>,
    map: &MapContract,
    wide: &Path<'_>,
    w: usize,
    narrow: &Path<'_>,
    n: usize,
) -> Option<E> {
    if map.value_bytes != 4 || wide.ids.len() - w < 2 || narrow.ids.len() - n < 8 {
        return None;
    }
    let mut tests = vec![];
    let key = binding(wide, w, &mut tests)?;
    let other = binding(narrow, n, &mut tests)?;
    tests.push(eq(key.clone(), other));
    let old = E::Extract(
        31,
        0,
        access(wide, w, "map_read", 5)?.fields["value"]
            .clone()
            .into(),
    );
    let new = E::Bvadd(old.clone().into(), bits64(1, 32).into());
    // This specialization proves the first update against a live input slot.
    // An earlier store would require reconstructing its byte provenance.
    for (path, start, parts) in [(wide, w, 1), (narrow, n, 4)] {
        if (0..start).any(|i| path.event(i).0.kind == "map_write") {
            return None;
        }
        tests.push(eq(
            path.event(start - 1).1.fields["map_id"].clone(),
            bits64(map.id, 64),
        ));
        for (step, kind, value) in [(0, "map_read", &old), (1, "map_write", &new)] {
            for i in 0..parts {
                let f = &access(path, start + step * parts + i, kind, 5)?.fields;
                tests.extend([
                    eq(f["map_id"].clone(), bits64(map.id, 64)),
                    eq(f["key"].clone(), key.clone()),
                    eq(f["offset"].clone(), bits64(i as u64, 64)),
                    eq(f["width"].clone(), bits64(4 / parts as u64, 8)),
                    eq(
                        f["value"].clone(),
                        if parts == 1 {
                            E::ZeroExtend(32, value.clone().into())
                        } else {
                            byte(value, i as u32)
                        },
                    ),
                ]);
            }
        }
    }
    let slots = (0..map.entries)
        .map(|slot| {
            let (live, input) = engine.map_slot(slot, key.clone());
            and(live, eq(input, old.clone()))
        })
        .collect();
    tests.push(combine(slots, false));
    Some(combine(tests, true))
}
