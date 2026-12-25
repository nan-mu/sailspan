//! Recover complete case chains. Only the two validated initial context
//! fields may be projected out, and their original references remain in the report.
use super::super::proof::PrivateCoverage;
use super::*;
use std::collections::BTreeMap;

#[derive(Clone, Debug, Serialize)]
pub struct Prefix {
    pub data: Vec<usize>,
    pub data_end: Vec<usize>,
}
pub(in crate::whole_model::tree_verification) struct Side {
    pub(in crate::whole_model::tree_verification) events: Vec<(Site, CaseProof)>,
    pub(in crate::whole_model::tree_verification) paths: Vec<Vec<usize>>,
    pub(super) prefixes: BTreeMap<usize, Prefix>,
    pub(super) native_cases: usize,
    pub(super) private_widths: Vec<u32>,
    pub(super) private_coverage: Option<PrivateCoverage>,
    /// Proved on the full enabled domain of each terminal.
    pub(super) fixed_actions: BTreeMap<usize, u64>,
}

impl Side {
    pub(super) fn extract<I: ObservationIndex>(
        engine: &mut Engine<'_>,
        index: &I,
        expand: bool,
    ) -> Result<Self, String> {
        if !expand
            && (!index.unclassified().is_empty()
                || index.trees().any(|(_, t)| !index.pending(t).is_empty()))
        {
            return Err("pending native directory".into());
        }
        Self::terminal(engine, index, expand)
    }

    // Terminal coverage proves each pending guard unreachable. The older
    // non-expanding paired modes additionally require an empty directory.
    pub(in crate::whole_model::tree_verification) fn terminal<I: ObservationIndex>(
        engine: &mut Engine<'_>,
        index: &I,
        expand: bool,
    ) -> Result<Self, String> {
        let batches = ProofIndex::terminal(engine, index, expand)?;
        let native_cases = batches.parents.len();
        let mut parents = Vec::new();
        let mut events = Vec::new();
        for proof in batches.entries {
            let base = parents.len();
            parents.extend(batches.parents.iter().map(|p| p.map(|i| base + i)));
            for t in proof.trees {
                if matches!(t.site.kind, "rodata_read" | "context_write") {
                    return Err(format!("unsupported provenance at {:?}", t.site));
                }
                for mut c in t.word.into_iter().flatten() {
                    c.id += base;
                    if t.site.kind == "context_read" {
                        context_slice(engine, index.xdp_layout(), &c)?;
                        // The checked (offset,width) already identifies the logical
                        // pointer and slice, even for individual JIT bytes.
                        c.fields.remove("value");
                    }
                    events.push((t.site, c));
                }
            }
        }
        events.sort_by_key(|(_, c)| c.id);
        if events
            .iter()
            .enumerate()
            .any(|(i, e)| e.0 != events[i % native_cases].0)
        {
            return Err("private expansion changed role identity".into());
        }
        let mut paths = Vec::new();
        for (id, (s, c)) in events.iter().enumerate() {
            if id != c.id {
                return Err("noncanonical case directory".into());
            }
            if s.kind != "finish" {
                continue;
            }
            let mut path = vec![id];
            let mut at = id;
            while let Some(parent) = parents[at] {
                path.push(parent);
                at = parent;
            }
            path.reverse();
            paths.push(path);
        }
        if paths.is_empty() {
            return Err("no terminal histories".into());
        }
        Ok(Self {
            events,
            paths,
            prefixes: BTreeMap::new(),
            native_cases,
            private_widths: batches.widths,
            private_coverage: batches.coverage,
            fixed_actions: BTreeMap::new(),
        })
    }
    pub(in crate::whole_model::tree_verification) fn guard(&self, path: &[usize]) -> E {
        self.events[*path.last().unwrap()].1.guard.clone()
    }

    pub(super) fn prefix_len(&self, path: &[usize]) -> usize {
        self.prefixes
            .get(path.last().unwrap())
            .map_or(0, |p| p.data.len() + p.data_end.len())
    }
}
fn context_slice(
    engine: &mut Engine<'_>,
    layout: Option<(u64, u64)>,
    c: &CaseProof,
) -> Result<(), String> {
    let (base, ctx) = layout.ok_or("missing XDP layout")?;
    let end = base
        .checked_add(engine.packet_capacity)
        .ok_or("packet range overflow")?;
    let limit = ctx.checked_add(16).ok_or("context range overflow")?;
    if base == 0
        || ctx == 0
        || end > u32::MAX.into()
        || limit > 1u64 << 32
        || (base < limit && ctx < end)
    {
        return Err("invalid XDP layout".into());
    }
    let mut choices = vec![];
    for field in [0u64, 4] {
        let address = if field == 0 {
            bits64(base, 64)
        } else {
            E::Bvadd(bits64(base, 64).into(), engine.packet_length().into())
        };
        for (byte, n) in [(0u32, 4u32), (0, 1), (1, 1), (2, 1), (3, 1)] {
            let slice = E::Extract(8 * (byte + n) - 1, 8 * byte, address.clone().into());
            choices.push(combine(
                vec![
                    eq(
                        c.fields["offset"].clone(),
                        bits64(field + u64::from(byte), 64),
                    ),
                    eq(c.fields["width"].clone(), bits64(n.into(), 8)),
                    eq(
                        c.fields["value"].clone(),
                        E::ZeroExtend(64 - 8 * n, slice.into()),
                    ),
                ],
                true,
            ));
        }
    }
    engine.exclude(
        and(c.guard.clone(), not(combine(choices, false))),
        "unproved initial context slice",
    )
}

// Side::extract has already validated every slice against the actual layout
// and input. Here certify a fixed segmentation for the whole terminal guard.
pub(super) fn certify(engine: &mut Engine<'_>, side: &mut Side) -> Result<(), String> {
    for path in &side.paths {
        let guard = side.guard(path);
        if !engine.sat(&guard)? {
            continue;
        }
        let context = |i: &usize| side.events[*i].0.kind == "context_read";
        let n = path.iter().take_while(|i| context(i)).count();
        if path[n..].iter().any(context) {
            return Err("context read outside the initial prefix".into());
        }
        if n == 0 {
            continue;
        }
        let terminal = *path.last().unwrap();
        let mut result = None;
        for first in [0u64, 4] {
            for (a, b) in [(1usize, 1usize), (1, 4), (4, 1), (4, 4)] {
                if a + b != n {
                    continue;
                }
                let mut conditions = vec![];
                for (base, ids) in [(first, &path[..a]), (4 - first, &path[a..n])] {
                    for (pos, &id) in ids.iter().enumerate() {
                        let (site, c) = &side.events[id];
                        if site.ordinal != 0 || c.fields.len() != 2 {
                            return Err("unsupported context role or extra fields".into());
                        }
                        conditions.push(eq(
                            c.fields["offset"].clone(),
                            bits64(base + pos as u64, 64),
                        ));
                        conditions.push(eq(
                            c.fields["width"].clone(),
                            bits64(4 / ids.len() as u64, 8),
                        ));
                    }
                }
                if !engine.sat(&and(guard.clone(), not(combine(conditions, true))))? {
                    let (x, y) = path[..n].split_at(a);
                    let (data, data_end) = if first == 0 { (x, y) } else { (y, x) };
                    result = Some(Prefix {
                        data: data.to_vec(),
                        data_end: data_end.to_vec(),
                    });
                }
            }
        }
        side.prefixes.insert(
            terminal,
            result.ok_or_else(|| {
                format!("terminal {terminal}: incomplete, repeated or unordered initial fields")
            })?,
        );
    }
    Ok(())
}
