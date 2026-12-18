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
impl ModelId {
    pub(in crate::whole_model) fn allocate() -> Result<Self, String> {
        Ok(Self(fresh_scope()?))
    }
}

/// An owned copy of the original Isla tables, shared by all relations
/// derived from this load. Referenced types are resolved by name, without
/// expanding recursive shapes or guessing variable vector lengths.
pub struct Declarations {
    model: ModelId,
    roots: HashMap<Name, Ty<Name>>,
    environment: HashMap<Name, Ty<Name>>,
    access: Option<crate::whole_model::architecture::AccessTable>,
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
    pub(in crate::whole_model) fn load(
        model: ModelId,
        state: &State<'_>,
        declared: &HashMap<Name, Ty<Name>>,
        access: crate::whole_model::architecture::AccessTable,
    ) -> Result<Arc<Self>, String> {
        if access.model != model {
            return Err("access table belongs to another loaded model".into());
        }
        let mut environment = HashMap::new();
        {
            crate::whole_model::xdp::isla::schema(
                matches!(access.isa, crate::whole_model::Isa::Ebpf),
                |label, ty| {
                    let id = state
                        .symtab
                        .get(label)
                        .ok_or("missing environment register")?;
                    if declared.contains_key(&id)
                        || state.registers.get(&id).is_none_or(|v| !same_type(&ty, v))
                        || environment.insert(id, ty).is_some()
                    {
                        return Err(format!("invalid environment slot {label}"));
                    }
                    Ok(())
                },
            )?;
        }
        if state.registers.len() != declared.len() + environment.len()
            || declared
                .iter()
                .any(|(name, ty)| state.registers.get(name).is_none_or(|v| !same_type(ty, v)))
        {
            return Err("Sail declarations differ from loaded register identities or types".into());
        }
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
            model,
            roots: declared.clone(),
            environment,
            access: Some(access),
            types: types.clone(),
            names,
        }))
    }

    /// Only the table validated for this namespace can resolve a slot.
    pub fn access(&self, model: ModelId) -> Option<&crate::whole_model::architecture::AccessTable> {
        self.access.as_ref().filter(|_| model == self.model)
    }
    pub(in crate::whole_model) fn checked(
        &self,
    ) -> Result<&crate::whole_model::architecture::AccessTable, String> {
        self.access(self.model)
            .ok_or("no checked model access rules".into())
    }
    pub fn model(&self) -> ModelId {
        self.model
    }

    pub fn environment(&self) -> &HashMap<Name, Ty<Name>> {
        &self.environment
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
            environment: HashMap::new(),
            access: None,
            types: IRTypeInfo::new::<isla_lib::bitvector::b129::B129>(&[]),
            names: HashMap::new(),
        })
    }
}

fn same_type(a: &Ty<Name>, b: &Ty<Name>) -> bool {
    use Ty::*;
    match (a, b) {
        (I64, I64)
        | (I128, I128)
        | (AnyBits, AnyBits)
        | (Bool, Bool)
        | (Bit, Bit)
        | (Unit, Unit)
        | (String, String)
        | (Real, Real)
        | (RoundingMode, RoundingMode) => true,
        (Bits(a), Bits(b)) => a == b,
        (Enum(a), Enum(b)) | (Struct(a), Struct(b)) | (Union(a), Union(b)) => a == b,
        (Vector(a), Vector(b)) | (List(a), List(b)) | (Ref(a), Ref(b)) => same_type(a, b),
        (FixedVector(n, a), FixedVector(m, b)) => n == m && same_type(a, b),
        (Float(a), Float(b)) => {
            a.exponent_width() == b.exponent_width()
                && a.significand_width() == b.significand_width()
        }
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::whole_model::{Isa, with_architecture};
    #[test]
    fn labels_are_not_identity_and_malformed_inventories_do_not_load() -> Result<(), String> {
        for isa in [Isa::Ebpf, Isa::Rv32] {
            with_architecture(isa, |a| {
                let d = a.declarations();
                let shared = &a.loaded.shared_state;
                let rules = d.checked()?;
                let id = d.model();
                let mut owned = Declarations::load(id, shared, d.registers(), rules.clone())?;
                let value = Arc::get_mut(&mut owned).unwrap();
                for pair in value.names.values_mut() {
                    *pair = ("identical".into(), "identical".into());
                }
                assert_eq!(value.checked()?.fingerprint(), rules.fingerprint());
                assert_eq!(value.checked()?.gprs(), rules.gprs());
                let mut wrong = d.roots.clone();
                let two = rules.gpr(2).unwrap().root.unwrap();
                wrong.insert(two, Ty::Bits(3));
                assert!(Declarations::load(id, shared, &wrong, rules.clone()).is_err());
                wrong.remove(&two);
                assert!(Declarations::load(id, shared, &wrong, rules.clone()).is_err());
                assert!(
                    Declarations::load(ModelId::allocate()?, shared, d.registers(), rules.clone())
                        .is_err()
                );
                Ok(())
            })?;
        }
        Ok(())
    }
}
