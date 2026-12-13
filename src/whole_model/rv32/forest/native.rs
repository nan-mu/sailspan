//! Borrow the events in Isla's persistent checkpoint. Only the declaration
//! identities introduced by this instruction need a separate index.
use super::*;
use isla_lib::smt::Sym;
use std::{
    collections::HashMap,
    fmt,
    sync::atomic::{AtomicUsize, Ordering},
};

/// A native symbol is identified by (symbol_scope(sym), sym). Siblings
/// inherit declaration identities only as far as their last common fork.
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

pub(super) fn binding(def: &Def) -> Option<Sym> {
    match def {
        Def::DeclareConst(sym, _) | Def::DeclareFun(sym, ..) | Def::DefineConst(sym, _) => {
            Some(*sym)
        }
        _ => None,
    }
}

struct Origins {
    parent: Option<Arc<Origins>>,
    local: HashMap<Sym, ScopeId>,
}

#[derive(Clone)]
pub struct NativeScope {
    pub(super) forest: ScopeId,
    checkpoint: Checkpoint<B129>,
    inputs: Arc<BTreeMap<String, Value>>,
    origins: Arc<Origins>,
    pub(super) len: usize,
    inherited: usize,
}

impl fmt::Debug for NativeScope {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("NativeScope")
            .field("events", &self.len)
            .field("inherited", &self.inherited)
            .finish_non_exhaustive()
    }
}

impl NativeScope {
    pub fn checkpoint(&self) -> &Checkpoint<B129> {
        &self.checkpoint
    }

    /// Chronological, including the shared prefix.
    pub fn events(&self) -> impl DoubleEndedIterator<Item = &Event<B129>> {
        self.checkpoint
            .trace()
            .iter()
            .flat_map(|t| t.to_vec().into_iter().rev())
    }

    /// Only this instruction, through this cutoff. Architectural GPR accesses
    /// are delimited by Sail's try_step callbacks during capture.
    pub fn local_events(&self) -> impl Iterator<Item = &Event<B129>> {
        self.events().skip(self.inherited)
    }

    pub fn definitions(&self) -> impl Iterator<Item = &Def> {
        self.events().filter_map(|event| match event {
            Event::Smt(def, ..) => Some(def),
            _ => None,
        })
    }

    pub fn inputs(&self) -> &BTreeMap<String, Value> {
        &self.inputs
    }

    pub fn symbol_scope(&self, sym: Sym) -> Option<ScopeId> {
        let mut at = &self.origins;
        loop {
            if let Some(&id) = at.local.get(&sym) {
                return Some(id);
            }
            at = at.parent.as_ref()?;
        }
    }

    /// A dispatch predicate narrows the completed step. No fresh symbol
    /// is declared, and the start of the instruction remains unchanged.
    pub(super) fn restricted(&self, solver: &mut Solver<B129>) -> Result<Self, String> {
        let mut scope = self.extend(solver, &HashMap::new())?;
        scope.inherited = self.inherited;
        Ok(scope)
    }

    pub(super) fn unchanged(mut self) -> Self {
        self.inherited = self.len;
        self
    }

    pub(super) fn entry(
        engine: &Engine,
        pins: &BTreeMap<String, u64>,
        checkpoint: Checkpoint<B129>,
    ) -> Result<Self, String> {
        let inputs = crate::whole_model::inputs(engine.limits)
            .into_iter()
            .map(|input| {
                let value = match pins.get(&input.name) {
                    Some(&n) => bv(n, input.width),
                    None => Value::Symbolic(engine.inputs[&input.name]),
                };
                (input.name, value)
            })
            .collect();
        Self::capture(checkpoint, Arc::new(inputs), None, &HashMap::new())
    }

    pub(super) fn replayed(
        &self,
        checkpoint: Checkpoint<B129>,
        declarations: &HashMap<Sym, ScopeId>,
    ) -> Result<Self, String> {
        Self::capture(checkpoint, self.inputs.clone(), Some(self), declarations)
    }

    pub(super) fn extend(
        &self,
        solver: &mut Solver<B129>,
        declarations: &HashMap<Sym, ScopeId>,
    ) -> Result<Self, String> {
        Self::capture(
            smt::checkpoint(solver),
            self.inputs.clone(),
            Some(self),
            declarations,
        )
    }

    fn capture(
        checkpoint: Checkpoint<B129>,
        inputs: Arc<BTreeMap<String, Value>>,
        parent: Option<&Self>,
        declarations: &HashMap<Sym, ScopeId>,
    ) -> Result<Self, String> {
        // Entry symbols and definitions local to a read projection have
        // no occurrence in the instruction's fork trace.
        let here = ScopeId::fresh()?;
        let inherited = parent.map_or(0, |p| p.len);
        let events = checkpoint
            .trace()
            .as_ref()
            .map_or_else(Vec::new, |t| t.to_vec());
        let len = events.len();
        let local = events[..len - inherited]
            .iter()
            .filter_map(|event| {
                let Event::Smt(def, ..) = event else {
                    return None;
                };
                let sym = binding(def)?;
                Some((sym, declarations.get(&sym).copied().unwrap_or(here)))
            })
            .collect();
        Ok(Self {
            forest: parent.map_or(here, |scope| scope.forest),
            checkpoint,
            inputs,
            origins: Arc::new(Origins {
                parent: parent.map(|p| p.origins.clone()),
                local,
            }),
            inherited,
            len,
        })
    }
}
