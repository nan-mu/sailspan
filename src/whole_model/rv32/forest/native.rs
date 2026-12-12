//! In-process handles for consumers of the Isla relation. The serialized
//! view remains the self-contained SMT-LIB relation on each snapshot.
use super::*;
use isla_lib::smt::Sym;
use std::{
    collections::HashMap,
    sync::{
        Arc,
        atomic::{AtomicUsize, Ordering},
    },
};

/// Process-local identity. Namespace a native variable by the pair
/// (`symbol_scope(sym)`, `sym`), including when combining different forests.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ScopeId(usize);

impl ScopeId {
    pub(super) fn fresh() -> Result<Self, String> {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        NEXT.try_update(Ordering::Relaxed, Ordering::Relaxed, |n| n.checked_add(1))
            .map(Self)
            .map_err(|_| "RV32 scope identities exhausted".into())
    }
}

fn binding(def: &Def) -> Option<Sym> {
    match def {
        Def::DeclareConst(sym, _) | Def::DeclareFun(sym, ..) | Def::DefineConst(sym, _) => {
            Some(*sym)
        }
        _ => None,
    }
}

#[derive(Clone, Debug, Default)]
pub(super) struct Origins {
    original: Arc<BTreeMap<String, Value>>,
    symbols: HashMap<Sym, ScopeId>,
}

impl Origins {
    pub(super) fn entry(engine: &Engine, pins: &BTreeMap<String, u64>) -> Self {
        let original = crate::whole_model::inputs(engine.limits)
            .into_iter()
            .map(|input| {
                let value = match pins.get(&input.name) {
                    Some(&n) => bv(n, input.width),
                    None => Value::Symbolic(engine.inputs[&input.name]),
                };
                (input.name, value)
            })
            .collect();
        Self {
            original: Arc::new(original),
            symbols: HashMap::new(),
        }
    }

    pub(super) fn observe(&mut self, scope: ScopeId, def: &Def) {
        if let Some(sym) = binding(def) {
            self.symbols.insert(sym, scope);
        }
    }
}

#[derive(Debug)]
pub struct NativeScope {
    id: ScopeId,
    defs: Vec<Def>,
    prefix: usize,
    pub(super) origins: Origins,
    registers: BTreeMap<String, Value>,
}

impl NativeScope {
    /// Identity of this cutoff. Use `symbol_scope` for declaration identity.
    pub fn id(&self) -> ScopeId {
        self.id
    }

    /// Ordered Isla declarations, definitions and assertions, followed only
    /// by local definitions for derived observation fields, if needed.
    pub fn definitions(&self) -> &[Def] {
        &self.defs
    }

    /// The compact solver prefix alone, without projection definitions.
    pub fn prefix_definitions(&self) -> &[Def] {
        &self.defs[..self.prefix]
    }

    /// Pinned inputs are literal values of their logical bit width.
    pub fn inputs(&self) -> &BTreeMap<String, Value> {
        &self.origins.original
    }

    pub fn registers(&self) -> &BTreeMap<String, Value> {
        &self.registers
    }

    /// Siblings inherit the same identities through their last common
    /// declaration. A private declaration never inherits by number alone.
    pub fn symbol_scope(&self, sym: Sym) -> Option<ScopeId> {
        self.origins.symbols.get(&sym).copied()
    }

    pub(super) fn capture(
        solver: &Solver<B129>,
        source: &Origins,
        registers: BTreeMap<String, Value>,
    ) -> Result<Self, String> {
        let id = ScopeId::fresh()?;
        let mut origins = Origins {
            original: source.original.clone(),
            symbols: HashMap::new(),
        };
        let mut defs = Vec::new();
        for event in solver.trace().to_vec().into_iter().rev() {
            if let Event::Smt(def, ..) = event {
                if let Some(sym) = binding(def) {
                    origins
                        .symbols
                        .insert(sym, source.symbols.get(&sym).copied().unwrap_or(id));
                }
                defs.push(def.clone());
            }
        }
        Ok(Self {
            id,
            prefix: defs.len(),
            defs,
            origins,
            registers,
        })
    }

    // The public read projection can contain an expression (for example
    // address minus packet base). Give it a value in this view only. This
    // never allocates in the executor's solver or the successor checkpoint.
    fn project(&mut self, expression: Exp<Sym>) -> Result<Value, String> {
        let sym = (0..=u32::MAX)
            .map(Sym::from_u32)
            .find(|id| !self.origins.symbols.contains_key(id))
            .ok_or("no free RV32 projection symbol")?;
        self.origins.symbols.insert(sym, self.id);
        self.defs.push(Def::DefineConst(sym, expression));
        Ok(Value::Symbolic(sym))
    }

    pub(super) fn read(
        &mut self,
        shared: &State,
        frame: &Frame,
        read: &Access,
        key: Option<&Value>,
    ) -> Result<BTreeMap<String, Value>, String> {
        let get = |id| field(shared, frame, id);
        let base = match read.object {
            Object::Context => get("xdp_ctx_base")?,
            Object::Packet => get("xdp_packet_base")?,
            Object::ReadOnly => get("xdp_rodata_base")?,
            Object::Stack | Object::MapValue => return Err("unexpected unkeyed public load".into()),
        };
        let (address, value) = if let Some(key) = key {
            let Value::Struct(site) = get("xdp_helper_site")? else {
                return Err("missing RV32 helper snapshot".into());
            };
            let Some(Value::Vector(args)) = site.get(&name(shared, "args")?) else {
                return Err("missing RV32 helper arguments".into());
            };
            let address = args.get(1).ok_or("missing RV32 key pointer")?;
            let value = match as_u64(key) {
                Some(key) => bv(key, 64),
                None => self.project(Exp::ZeroExtend(32, Box::new(relation::value_smt(key)?)))?,
            };
            (address, value)
        } else {
            (
                get("rv32_request_address")?,
                get("rv32_request_data")?.clone(),
            )
        };
        let offset = match (as_u64(address), as_u64(base)) {
            (Some(addr), Some(base)) => bv(addr.wrapping_sub(base), 64),
            _ => self.project(Exp::Bvsub(
                Box::new(relation::value_smt(address)?),
                Box::new(relation::value_smt(base)?),
            ))?,
        };
        Ok(BTreeMap::from([
            ("value".into(), value),
            ("width".into(), bv(read.bytes.into(), 8)),
            ("offset".into(), offset),
        ]))
    }
}

impl Snapshot {
    pub fn native(&self) -> &NativeScope {
        &self.native
    }
}

impl Occurrence {
    /// Interpret these values with `self.prefix.native().definitions()`.
    pub fn native_fields(&self) -> &BTreeMap<String, Value> {
        &self.native_fields
    }
}

impl HelperKey {
    /// Map id and key, in the successful key-read scope.
    pub fn native_fields(&self) -> &BTreeMap<String, Value> {
        &self.native_fields
    }
}
