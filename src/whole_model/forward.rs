//! The queue owns the producer's original work items. Interning a control
//! word never coalesces frames, constraints or prefixes of observations.
use super::control::Edge;
use std::collections::{HashMap, VecDeque};

pub(super) const PATH_LIMIT: &str = "path exploration budget exhausted";

/// Number of outcomes the next operation can produce while retaining each
/// previously admitted path. A single successor replaces its input at no
/// cost. Finished paths still count. A refused fork records all its guards
/// but does not revoke the right of an already queued sibling to continue.
pub(super) struct Budget {
    capacity: usize,
}

impl Budget {
    pub(super) fn capacity(&self) -> usize {
        self.capacity
    }

    pub(super) fn begin<'a, T>(
        &self,
        remaining: usize,
        fetch: Result<T, &'a str>,
    ) -> Result<T, &'a str> {
        if self.capacity == 0 {
            return Err(PATH_LIMIT);
        }
        if remaining == 0 {
            return Err("execution step budget exhausted at a reachable continuation");
        }
        fetch
    }

    /// Reserve an entire feasible partition, independent of the order in
    /// which Sail or the solver presented its cases. On refusal the caller
    /// retains terminal results and cuts every newly continuing branch.
    #[must_use]
    pub(super) fn admit(&mut self, outcomes: usize) -> bool {
        debug_assert_ne!(outcomes, 0);
        debug_assert_ne!(self.capacity, 0);
        let available = outcomes <= self.capacity;
        self.capacity = self.capacity.saturating_sub(outcomes) + 1;
        available
    }
}

pub(super) struct Frontier<T> {
    ready: VecDeque<T>,
    extensions: HashMap<(usize, Edge), usize>,
    pub budget: Budget,
}

impl<T> Frontier<T> {
    /// Zero is the empty word. A back edge extends the word even when the
    /// destination and the state are identical to a previous arrival.
    pub(super) fn extend(&mut self, previous: usize, edge: Edge) -> usize {
        let next = self.extensions.len() + 1;
        *self.extensions.entry((previous, edge)).or_insert(next)
    }

    pub(super) fn schedule(&mut self, item: T) {
        self.ready.push_back(item);
    }
}

/// The producer expands either a local source relation or one native
/// instruction at a time. Both charge each instruction inside that step.
pub(super) fn explore<T>(
    root: T,
    max_paths: usize,
    mut expand: impl FnMut(T, &mut Frontier<T>) -> Result<(), String>,
) -> Result<(), String> {
    let mut frontier = Frontier {
        ready: VecDeque::from([root]),
        extensions: HashMap::new(),
        budget: Budget {
            capacity: max_paths,
        },
    };
    while let Some(work) = frontier.ready.pop_front() {
        expand(work, &mut frontier)?;
    }
    Ok(())
}
