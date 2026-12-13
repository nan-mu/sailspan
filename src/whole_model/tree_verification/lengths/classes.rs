use super::{
    Class, E, Engine, Gap, Markers, ObservationIndex, Scope, and, bits64, combine, eq, not,
};
use std::collections::BTreeMap;

/// Keys are local to one inference. Preserve the entire disjunction of
/// cases in each class, even if their guards overlap after changing length.
pub(super) struct Classes<'a, I: ObservationIndex> {
    pub groups: Vec<Vec<I::Ref>>,
    cuts: BTreeMap<I::Ref, Markers<'a, I::Scope>>,
}

pub(super) type Rows<R> = BTreeMap<R, Label>;

/// Solver expressions only. The native definitions and observations
/// continue to live in the input forest.
pub(super) struct Label {
    pub guard: E,
    fields: Vec<(u32, E)>,
}

impl Label {
    pub fn same(&self, target: &Self) -> E {
        if self.fields.len() != target.fields.len() {
            return E::Bool(false);
        }
        let equal = self
            .fields
            .iter()
            .zip(&target.fields)
            .map(|((w, x), (v, y))| {
                if w == v {
                    eq(x.clone(), y.clone())
                } else {
                    E::Bool(false)
                }
            });
        combine(equal.collect(), true)
    }

    pub fn matching<R: Ord>(&self, group: &[R], rows: &Rows<R>) -> E {
        combine(
            group
                .iter()
                .map(|r| {
                    let to = &rows[r];
                    and(to.guard.clone(), self.same(to))
                })
                .collect(),
            false,
        )
    }

    pub fn witness<R>(&self, engine: &Engine<'_>, origin: R) -> Result<Gap<R>, String> {
        let mut model = engine.model();
        let fields = self
            .fields
            .iter()
            .map(|(w, t)| Ok((*w, model.scalar(t)?)))
            .collect::<Result<_, String>>()?;
        let source = engine.assignment(model.free_input()?)?;
        Ok(Gap {
            origin,
            fields,
            source,
        })
    }

    pub fn literals(fields: &[(u32, u64)]) -> Result<Self, String> {
        let fields = fields
            .iter()
            .map(|&(w, n)| {
                if !(1..=64).contains(&w) || (w < 64 && n >= 1 << w) {
                    return Err("invalid classification operand");
                }
                Ok((w, bits64(n, w)))
            })
            .collect::<Result<_, _>>()?;
        Ok(Self {
            guard: E::Bool(true),
            fields,
        })
    }
}

impl<'a, I: ObservationIndex> Classes<'a, I> {
    pub fn new<K: Ord>(
        index: &'a I,
        expected: usize,
        classify: impl Fn(&'a I, I::Ref) -> Class<'a, I::Scope, K>,
    ) -> Result<Self, String> {
        let mut groups = BTreeMap::<K, Vec<_>>::new();
        let mut cuts = BTreeMap::new();
        for r in index.references() {
            let event = index.occurrence(r).ok_or("missing case")?;
            if I::site(event).kind != "finish" {
                continue;
            }
            let (key, markers) = classify(index, r)?;
            if cuts.insert(r, markers).is_some() {
                return Err("repeated terminal reference".into());
            }
            groups.entry(key).or_default().push(r);
        }
        if cuts.is_empty() || cuts.len() != expected {
            return Err("incomplete terminal classification".into());
        }
        Ok(Self {
            groups: groups.into_values().collect(),
            cuts,
        })
    }

    /// Reuse the native domain, prefix guards and the verifier's normal
    /// binding rules. Read additional operands only at their own cuts.
    fn rows(
        &self,
        engine: &mut Engine<'_>,
        index: &'a I,
        check_cuts: bool,
    ) -> Result<(Rows<I::Ref>, bool), String> {
        let root = index.entry().ok_or("missing entry")?;
        let mut scope = Scope::new(root);
        let mut rows = BTreeMap::new();
        for (&r, markers) in &self.cuts {
            let event = index.occurrence(r).ok_or("missing terminal case")?;
            let guard = scope.import(engine, I::prefix(event))?.guard;
            let mut fields = Vec::new();
            for &(cut, value) in markers {
                let marker = scope.import(engine, cut)?;
                if check_cuts {
                    engine.exclude(
                        and(guard.clone(), not(marker.guard.clone())),
                        "classification cut does not cover the terminal case",
                    )?;
                }
                let term = marker.value(engine, value)?;
                fields.push((engine.width(&term)?, term));
            }
            rows.insert(r, Label { guard, fields });
        }
        Ok((rows, scope.private))
    }

    pub fn original(&self, engine: &mut Engine<'_>, index: &'a I) -> Result<Rows<I::Ref>, String> {
        let (rows, private) = self.rows(engine, index, true)?;
        // The underlying proof checks all event guards. Additional labels
        // cannot depend on a hidden private choice either.
        if private && self.cuts.values().any(|c| !c.is_empty()) {
            let other = self.rows(engine, index, false)?.0;
            for (r, label) in &rows {
                engine.exclude(
                    and(label.guard.clone(), not(label.same(&other[r]))),
                    "classification depends on private choices",
                )?;
            }
        }
        Ok(rows)
    }

    pub fn image(&self, engine: &mut Engine<'_>, index: &'a I) -> Result<Rows<I::Ref>, String> {
        self.rows(engine, index, false).map(|r| r.0)
    }
}
