//! Strict, whole-event checking for a supplied relation. An edge is a
//! requirement for every visit rank, not permission to choose one good rank.
use super::*;
use std::collections::BTreeSet;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Role {
    pub pc: u64,
    pub ordinal: usize,
    pub kind: String,
}

impl From<Site> for Role {
    fn from(site: Site) -> Self {
        Self {
            pc: site.pc,
            ordinal: site.ordinal,
            kind: site.kind.into(),
        }
    }
}

pub(super) struct Fixed(BTreeSet<[Site; 2]>);

impl Fixed {
    pub(super) fn resolve(edges: &[[Role; 2]], l: &Side, r: &Side) -> Result<Self, String> {
        let directory = |side: &Side| {
            side.events
                .iter()
                .map(|(s, _)| (Role::from(*s), *s))
                .collect::<BTreeMap<_, _>>()
        };
        let (left, right) = (directory(l), directory(r));
        let mut pairs = BTreeSet::new();
        for [a, b] in edges {
            if a.kind != b.kind || a.ordinal != b.ordinal {
                return Err("different observation roles in fixed relation".into());
            }
            let p = [
                *left.get(a).ok_or("foreign left role")?,
                *right.get(b).ok_or("foreign right role")?,
            ];
            if !pairs.insert(p) {
                return Err("duplicate fixed edge".into());
            }
        }
        for (index, size) in [left.len(), right.len()].into_iter().enumerate() {
            if pairs
                .iter()
                .map(|p| p[index])
                .collect::<BTreeSet<_>>()
                .len()
                != size
            {
                return Err("fixed relation omits a tree".into());
            }
        }
        Ok(Self(pairs))
    }

    pub(super) fn guard(
        &self,
        engine: &mut Engine<'_>,
        left: &Path<'_>,
        right: &Path<'_>,
        budget: &mut usize,
    ) -> Result<E, String> {
        if left.ids.len() != right.ids.len() {
            return Ok(E::Bool(false));
        }
        for i in 0..left.ids.len() {
            let (a, b) = (left.event(i).0, right.event(i).0);
            // Ordered Keep steps independently check each payload. Hence
            // every write has a single corresponding write at the same index.
            if !self.0.contains(&[a, b]) {
                return Ok(E::Bool(false));
            }
        }
        let (x, y) = (visits(left), visits(right));
        let mut tests = Vec::new();
        for [a, b] in &self.0 {
            tests.push(rank_guard(engine, left, right, x.get(a), y.get(b), budget)?);
        }
        Ok(combine(tests, true))
    }
}

pub(super) fn visits(path: &Path<'_>) -> BTreeMap<Site, Vec<usize>> {
    let mut ranks = BTreeMap::<Site, Vec<usize>>::new();
    for i in 0..path.ids.len() {
        ranks.entry(path.event(i).0).or_default().push(i);
    }
    ranks
}

// Both callers separately compare the payloads at every aligned position.
pub(super) fn rank_guard(
    engine: &mut Engine<'_>,
    left: &Path<'_>,
    right: &Path<'_>,
    xs: Option<&Vec<usize>>,
    ys: Option<&Vec<usize>>,
    budget: &mut usize,
) -> Result<E, String> {
    let mut tests = Vec::new();
    if xs.map(Vec::len) != ys.map(Vec::len) {
        return Ok(E::Bool(false));
    }
    for (&i, &j) in xs.into_iter().flatten().zip(ys.into_iter().flatten()) {
        if i == j {
            continue;
        }
        // Additional shared read edges may relate equal visits in
        // one uninterrupted run of ordinary reads. A write (even
        // of the same value), helper, or other role breaks the run.
        let span = i.min(j)..=i.max(j);
        let a = left.event(i).0;
        *budget = budget
            .checked_sub(i.abs_diff(j) + 1)
            .ok_or("fixed relation budget exceeded")?;
        if !matches!(a.kind, "packet_read" | "map_read")
            || a.ordinal != 0
            || !span.into_iter().all(|k| {
                let s = left.event(k).0;
                s.kind == a.kind && s.ordinal == 0
            })
        {
            return Ok(E::Bool(false));
        }
        tests.push(
            left.event(i)
                .1
                .same_payload(engine, &right.event(j).1, false)?,
        );
    }
    Ok(combine(tests, true))
}
