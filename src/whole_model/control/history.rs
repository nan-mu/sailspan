//! A control word records every direction, including repeated traversals
//! and the two arms of a conditional with the same target. A name can be
//! arbitrary. Its equality relation must coincide with the words it denotes.
use super::{Address, Edge};
use std::collections::HashMap;

#[derive(Default)]
pub(crate) struct Words {
    next: HashMap<(usize, Edge), usize>,
}

impl Words {
    // The empty word is internal. Producers can use unrelated external IDs.
    pub(crate) fn extend(&mut self, previous: usize, edge: Edge) -> usize {
        let fresh = self.next.len() + 1;
        *self.next.entry((previous, edge)).or_insert(fresh)
    }
}

/// Check both directions while walking the original producer's references.
/// Multiple instances can occupy the same logical history without sharing
/// their native frames or their observation cases.
#[derive(Default)]
pub(crate) struct Histories {
    pub words: Words,
    names: HashMap<(usize, Address), usize>,
    positions: HashMap<usize, (usize, Address)>,
}

impl Histories {
    pub fn record(&mut self, word: usize, pc: Address, name: usize) -> Result<(), String> {
        if let Some(other) = self.names.insert((word, pc), name)
            && other != name
        {
            return Err(format!(
                "one control history at {pc:#x} has names {other} and {name}"
            ));
        }
        if let Some(previous) = self.positions.insert(name, (word, pc))
            && previous != (word, pc)
        {
            return Err(format!(
                "history {name} joins distinct control paths at {pc:#x}"
            ));
        }
        Ok(())
    }

    pub fn at(&self, name: usize) -> Option<(usize, Address)> {
        self.positions.get(&name).copied()
    }
}
