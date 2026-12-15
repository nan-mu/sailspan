//! Borrow normalized equations by the same case-local event IDs used by replay.
//! An original callback declaration and equality can become one definition.
use super::*;
use std::slice;

/// An ordered, possibly truncated view of one native arm. Siblings only
/// share definitions when they share the corresponding native event.
#[derive(Clone)]
pub struct NativeDefinitions<'a> {
    pool: &'a [Event<B129>],
    path: slice::Iter<'a, usize>,
    remaining: usize,
}

impl<'a> NativeDefinitions<'a> {
    pub(super) fn new(pool: &'a [Event<B129>], path: &'a [usize], count: usize) -> Self {
        Self {
            pool,
            path: path.iter(),
            remaining: count,
        }
    }

    fn definition(&mut self, id: usize) -> Option<&'a Def> {
        if let Event::Smt(def, ..) = &self.pool[id] {
            self.remaining -= 1;
            Some(def)
        } else {
            None
        }
    }
}

impl<'a> Iterator for NativeDefinitions<'a> {
    type Item = &'a Def;

    fn next(&mut self) -> Option<Self::Item> {
        while let Some(&id) = self.path.next() {
            if let Some(def) = self.definition(id) {
                return Some(def);
            }
        }
        None
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.remaining, Some(self.remaining))
    }
}

impl DoubleEndedIterator for NativeDefinitions<'_> {
    fn next_back(&mut self) -> Option<Self::Item> {
        while let Some(&id) = self.path.next_back() {
            if let Some(def) = self.definition(id) {
                return Some(def);
            }
        }
        None
    }
}

impl ExactSizeIterator for NativeDefinitions<'_> {}
impl std::iter::FusedIterator for NativeDefinitions<'_> {}

impl NativeExit {
    pub fn definitions(&self) -> NativeDefinitions<'_> {
        NativeDefinitions::new(&self.pool, &self.events, self.definition_count)
    }

    /// The cutoff counts definitions, not registers, calls or fork markers.
    pub fn definition_prefix(&self, count: usize) -> Option<NativeDefinitions<'_>> {
        let mut defs = self.definitions();
        let discard = defs.len().checked_sub(count)?;
        if discard != 0 {
            defs.nth_back(discard - 1)?;
        }
        Some(defs)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::whole_model::{Limits, assembly::xdp, inference::with_xdp_sources};
    use std::ptr;

    // Before interning, the typed ABI visits all raw operations in order.
    // Recreate the previous independent per-arm sequence, including callbacks.
    fn legacy(exit: &NativeExit) -> Result<(Vec<String>, bool), String> {
        let raw = exit.origin.operations().collect::<Vec<_>>();
        let mut callbacks = trace::Callbacks::new(&raw);
        let mut expected = vec![];
        let mut normalized = false;
        for event in raw {
            if let Some(bound) = callbacks.normalize(event)?
                && let Event::Smt(d, ..) = bound.as_ref()
            {
                normalized |= matches!(event, Event::Smt(Def::Assert(_), ..))
                    && matches!(d, Def::DefineConst(..));
                expected.push(format!("{d:?}"));
            }
        }
        Ok((expected, normalized))
    }

    fn check_view(mut view: NativeDefinitions<'_>, expected: &[&Def]) {
        assert_eq!(view.len(), expected.len());
        assert!(
            view.clone()
                .map(ptr::from_ref)
                .eq(expected.iter().copied().map(ptr::from_ref))
        );
        assert!(
            view.clone().rev().map(ptr::from_ref).eq(expected
                .iter()
                .rev()
                .copied()
                .map(ptr::from_ref))
        );
        let mut by_id = expected.iter().copied();
        while by_id.len() != 0 {
            let (a, b) = if by_id.len().is_multiple_of(2) {
                (view.next(), by_id.next())
            } else {
                (view.next_back(), by_id.next_back())
            };
            assert!(ptr::eq(a.unwrap(), b.unwrap()));
            assert_eq!(view.len(), by_id.len());
        }
        assert!(view.next().is_none() && view.next_back().is_none());
    }

    #[test]
    fn normalized_paths_borrow_only_their_own_events_and_preserve_every_cut() {
        let code = xdp("r2=*(u32*)(r1+0)\nr3=*(u8*)(r2+0)\nr3+=1\n*(u8*)(r2+0)=r3\nr0=2\nexit");
        let limits = Limits {
            packet_capacity: 1,
            ..Limits::default()
        };
        with_xdp_sources(&code, &limits, None, |mut sources| {
            sources.compile_all();
            sources.program().require_prepared()?;
            let mut owners = HashMap::new();
            let mut shared = false;
            let mut normalized = false;
            let mut partial = false;
            for step in &sources.program().sources[&0].factors {
                for case in step.relation.as_ref().unwrap().cases.values() {
                    for exit in &case.exits {
                        let (expected, changed) = legacy(exit)?;
                        normalized |= changed;
                        assert!(exit.definitions().map(|d| format!("{d:?}")).eq(expected));
                        let mut defs = Vec::new();
                        for (&id, event) in exit.events.iter().zip(case.events(exit)) {
                            if let Event::Smt(d, ..) = event {
                                defs.push(d);
                                let key = (ptr::from_ref(case), id);
                                if let Some(other) = owners.insert(ptr::from_ref(d), key) {
                                    assert_eq!(key, other);
                                    shared = true;
                                }
                            }
                            for marker in exit.candidates.iter().filter(|c| c.event == id) {
                                assert_eq!(marker.prefix_definitions, defs.len());
                                partial |=
                                    !defs.is_empty() && defs.len() < exit.definitions().len();
                                check_view(
                                    exit.definition_prefix(marker.prefix_definitions).unwrap(),
                                    &defs,
                                );
                            }
                        }
                        check_view(exit.definitions(), &defs);
                        check_view(exit.definition_prefix(0).unwrap(), &[]);
                        assert!(exit.definition_prefix(usize::MAX).is_none());
                        assert!(exit.definition_prefix(defs.len() + 1).is_none());
                    }
                }
            }
            assert!(shared, "expected a shared normalized prefix");
            assert!(normalized, "missing a normalized callback definition");
            assert!(
                partial,
                "missing an observation preceding the final definition"
            );
            Ok(())
        })
        .unwrap();
    }
}
