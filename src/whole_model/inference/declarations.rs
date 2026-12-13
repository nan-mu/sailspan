//! The storage namespace of one loaded Sail model. Names in unrelated
//! symbol tables can have identical numeric IDs, even for different types.
use std::{collections::HashMap, fmt, sync::Arc};

use isla_lib::{
    ir::{IRTypeInfo, Name, Ty},
    zencode,
};

use super::{State, fresh_scope};

/// Process-local identity of one model load, independent of its IR digest.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ModelId(usize);

/// An owned copy of the original Isla tables, shared by all relations
/// derived from this load. Referenced types are resolved by name, without
/// expanding recursive shapes or guessing variable vector lengths.
pub struct Declarations {
    model: ModelId,
    roots: HashMap<Name, Ty<Name>>,
    types: IRTypeInfo,
    names: HashMap<Name, (String, String)>,
}

impl fmt::Debug for Declarations {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Declarations")
            .field("model", &self.model)
            .field("registers", &self.roots.len())
            .finish_non_exhaustive()
    }
}

impl Declarations {
    pub(super) fn load(state: &State<'_>) -> Result<Arc<Self>, String> {
        let types = &state.type_info;
        let mut names = HashMap::new();
        for &name in state
            .registers
            .keys()
            .chain(types.structs.keys())
            .chain(types.structs.values().flat_map(|s| s.keys()))
            .chain(types.enums.keys())
            .chain(types.enum_members.keys())
            .chain(types.unions.keys())
            .chain(types.union_ctors.iter())
        {
            let raw = state.symtab.to_str(name);
            let label = zencode::try_decode(raw)
                .map_err(|e| format!("invalid Sail storage name {raw}: {e}"))?;
            names.insert(name, (raw.to_owned(), label));
        }
        Ok(Arc::new(Self {
            model: ModelId(fresh_scope()?),
            roots: state.registers.clone(),
            types: types.clone(),
            names,
        }))
    }

    pub fn model(&self) -> ModelId {
        self.model
    }

    /// All register declarations, including model-internal storage.
    pub fn registers(&self) -> &HashMap<Name, Ty<Name>> {
        &self.roots
    }

    /// The original field, member and constructor tables for this namespace.
    pub fn type_info(&self) -> &IRTypeInfo {
        &self.types
    }

    pub fn register(&self, model: ModelId, name: Name) -> Option<&Ty<Name>> {
        if model != self.model {
            return None;
        }
        self.roots.get(&name)
    }

    /// Encoded name and display label. Neither is a substitute for identity.
    pub fn names(&self, model: ModelId, name: Name) -> Option<(&str, &str)> {
        if model != self.model {
            return None;
        }
        self.names.get(&name).map(|(raw, label)| (&**raw, &**label))
    }

    #[cfg(test)]
    pub(super) fn no_model() -> Arc<Self> {
        // The handwritten graph fixture has no loaded architecture.
        Arc::new(Self {
            model: ModelId(fresh_scope().unwrap()),
            roots: HashMap::new(),
            types: IRTypeInfo::new::<isla_lib::bitvector::b129::B129>(&[]),
            names: HashMap::new(),
        })
    }
}
