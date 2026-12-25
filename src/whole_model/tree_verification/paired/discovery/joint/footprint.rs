use super::*;

#[derive(Debug, Serialize)]
pub struct ByteDifference {
    pub peer: usize,
    pub write: bool,
    pub address: u64,
    pub value: u8,
    /// Zero denotes entry for reads. Equal values written at different
    /// ranks must not turn a read from a later writer into an entry read.
    pub prior_writes: usize,
    pub counts: [usize; 2],
}

// Unknown guards cannot remove peers. The only negative filter here is
// invariant under adjacent exchanges, Keep, Packet16 and Counter32.
// Width-two reads contribute once at EACH address. Context is not packet.
pub(super) fn mismatch(
    engine: &mut Engine<'_>,
    sides: &[Side; 2],
    paths: [&[usize]; 2],
    sample: &evidence::Sample,
    peer: usize,
    room: &mut usize,
) -> Result<Option<ByteDifference>, String> {
    let mut counts = BTreeMap::<(bool, u64, usize, u8), [usize; 2]>::new();
    for s in 0..2 {
        let mut writes = BTreeMap::<u64, usize>::new();
        spend(room, paths[s].len())?;
        for &id in &paths[s][sides[s].prefix_len(paths[s])..] {
            let site = sides[s].events[id].0;
            let write = match site.kind {
                "packet_read" => false,
                "packet_write" => true,
                _ => continue,
            };
            let f = &sample.events[s][&id].fields;
            if !(1..=8).contains(&f["width"]) {
                return Err("invalid packet width".into());
            }
            for byte in 0..f["width"] {
                let Some(at) = f["offset"].checked_add(byte) else {
                    return Ok(None);
                };
                let value = (f["value"] >> (8 * byte)) as u8;
                let rank = writes.entry(at).or_default();
                counts.entry((write, at, *rank, value)).or_default()[s] += 1;
                if write {
                    *rank += 1;
                }
            }
        }
    }
    let Some(((write, address, prior_writes, value), counts)) =
        counts.into_iter().find(|(_, n)| n[0] != n[1])
    else {
        return Ok(None);
    };
    // Check that this input fixes the footprint; a particular completion
    // of the model is insufficient to exclude a possible alternative.
    let mut coordinates = vec![];
    for s in 0..2 {
        for &id in paths[s] {
            let (site, case) = &sides[s].events[id];
            if matches!(site.kind, "packet_read" | "packet_write") {
                let f = &sample.events[s][&id].fields;
                for (k, width) in [("offset", 64), ("width", 8), ("value", 64)] {
                    coordinates.push(eq(case.fields[k].clone(), bits64(f[k], width)));
                }
            }
        }
    }
    engine.exclude(
        not(combine(coordinates, true)),
        "non-unique packet footprint",
    )?;
    Ok(Some(ByteDifference {
        peer,
        write,
        address,
        value,
        prior_writes,
        counts,
    }))
}
