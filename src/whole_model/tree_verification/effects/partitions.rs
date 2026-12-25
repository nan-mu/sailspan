//! Enumerate the image of the *joint* write-location tuple. Each model
//! supplies only a candidate tuple. A final UNSAT query discharges coverage.
use super::*;

const MAX_PARTITIONS: usize = 64;

#[derive(Clone, Debug, Serialize, PartialEq, Eq, PartialOrd, Ord)]
pub struct Location {
    pub case: usize,
    pub offset: u64,
    pub width: u32,
}

#[derive(Debug, Serialize)]
pub struct Partition {
    pub terminal: usize,
    pub alternatives: Vec<Vec<Location>>,
}

pub(super) struct Piece {
    pub path: Path,
    pub writes: Option<std::vec::IntoIter<Location>>,
    pub packet: BTreeMap<u64, E>,
}

pub(super) fn split(
    engine: &mut Engine<'_>,
    side: &Side,
    ids: &[usize],
    guard: E,
    record: Option<&mut Vec<Partition>>,
    budget: &mut Budget,
) -> Result<Vec<Piece>, String> {
    let terminal = *ids.last().ok_or("empty history")?;
    let piece = |guard, writes| Piece {
        path: Path {
            terminal,
            guard,
            barriers: vec![],
        },
        writes,
        packet: BTreeMap::new(),
    };
    let Some(record) = record else {
        return Ok(vec![piece(guard, None)]);
    };
    let writes: Vec<_> = ids
        .iter()
        .copied()
        .filter(|&i| side.events[i].0.kind == "packet_write")
        .collect();
    if writes.is_empty() {
        return Ok(vec![piece(guard, None)]);
    }
    let mut remaining = guard.clone();
    let mut alternatives = BTreeMap::new();
    while engine.sat(&remaining)? {
        if alternatives.len() >= MAX_PARTITIONS {
            return Err("packet write partition budget exceeded (64 tuples per history)".into());
        }
        budget.charge(writes.len())?;
        let mut locations = Vec::with_capacity(writes.len());
        let mut terms = Vec::with_capacity(writes.len());
        {
            let mut model = engine.model();
            for &case in &writes {
                let fields = &side.events[case].1.fields;
                let offset = model.scalar(&fields["offset"])?;
                let width = model.scalar(&fields["width"])?;
                terms.push(and(
                    eq(fields["offset"].clone(), bits64(offset, 64)),
                    eq(fields["width"].clone(), bits64(width, 8)),
                ));
                locations.push(Location {
                    case,
                    offset,
                    width: width as u32,
                });
            }
        }
        let tuple = engine.bind(combine(terms, true));
        remaining = engine.bind(and(remaining, not(tuple.clone())));
        if alternatives
            .insert(locations, and(guard.clone(), tuple))
            .is_some()
        {
            return Err("repeated excluded packet write tuple".into());
        }
    }
    if alternatives.is_empty() {
        return Err("missing active packet write partition".into());
    }
    // The original history guard plus each recorded tuple reconstructs
    // the exact subdomain. Order by tuple, independently of model order.
    record.push(Partition {
        terminal,
        alternatives: alternatives.keys().cloned().collect(),
    });
    Ok(alternatives
        .into_iter()
        .map(|(writes, guard)| piece(guard, Some(writes.into_iter())))
        .collect())
}
