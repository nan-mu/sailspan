//! Observation projection for one private packet. The machine has already
//! executed each request and distinguished committed writes from faults.
use crate::equivalence::{Execution, Observation};
use std::{collections::BTreeMap, ops::Range};

pub(super) fn project(mut execution: Execution, capacity: usize) -> Result<Execution, String> {
    for (index, path) in execution.paths.iter_mut().enumerate() {
        path.observations = normalize(std::mem::take(&mut path.observations), capacity)
            .map_err(|e| format!("path {index}: {e}"))?;
    }
    Ok(execution)
}

// Accept exactly the concrete bit-vector forms emitted by the two adapters.
// A model sample of a symbolic address would not justify a path-wide order.
fn literal(term: &str, bits: usize) -> Option<u64> {
    let (digits, radix) = if let Some(hex) = term.strip_prefix("#x") {
        (hex, 16)
    } else {
        (term.strip_prefix("#b")?, 2)
    };
    let count = if radix == 16 { bits / 4 } else { bits };
    if digits.len() != count || digits.starts_with('+') {
        return None;
    }
    u64::from_str_radix(digits, radix).ok()
}

fn interval(event: &Observation, capacity: usize) -> Result<Range<usize>, String> {
    let field = |name: &str, bits| literal(event.fields.get(name)?, bits);
    let start = field("offset", 64)
        .and_then(|n| usize::try_from(n).ok())
        .ok_or_else(|| format!("packet_write at {:#x} requires a fixed offset", event.pc))?;
    let width = field("width", 8)
        .filter(|n| matches!(n, 1 | 2 | 4 | 8))
        .ok_or_else(|| {
            format!(
                "packet_write at {:#x} requires a fixed legal width",
                event.pc
            )
        })?;
    let end = start
        .checked_add(width as usize)
        .filter(|&end| end <= capacity)
        .ok_or_else(|| format!("packet_write at {:#x} exceeds packet capacity", event.pc))?;
    Ok(start..end)
}

fn normalize(events: Vec<Observation>, capacity: usize) -> Result<Vec<Observation>, String> {
    let mut result = Vec::with_capacity(events.len());
    let mut input = events.into_iter().peekable();
    while input.peek().is_some() {
        let mut last = BTreeMap::<usize, usize>::new();
        let mut run = Vec::new();
        while let Some(write) = input.next_if(|e| e.kind == "packet_write") {
            let bytes = interval(&write, capacity)?;
            // Layers strictly increase at each byte, so only its last writer matters.
            let layer = 1 + bytes
                .clone()
                .filter_map(|i| last.get(&i).copied())
                .max()
                .unwrap_or(0);
            run.push((layer, bytes.start, write));
            for i in bytes {
                last.insert(i, layer);
            }
        }
        // Overlapping writes have distinct layers. Width is positive, hence
        // no two writes can have the same (layer, offset).
        run.sort_unstable_by_key(|&(layer, offset, _)| (layer, offset));
        result.extend(run.into_iter().map(|(_, _, event)| event));
        if let Some(barrier) = input.next() {
            result.push(barrier);
        }
    }
    Ok(result)
}

#[cfg(test)]
mod tests;
