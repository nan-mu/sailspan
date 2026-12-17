//! Declaration identity at Isla cuts that retain different slices of a
//! single execution. The registry lives for one application, never a PC.
use super::*;
use isla_lib::smt::{Sym, smtlib::Def};
use std::collections::HashMap;

pub(in crate::whole_model) type Allocations = Vec<(*const Event<B129>, usize)>;
pub(in crate::whole_model) type Choices = Vec<(u32, u32)>;

#[derive(Default)]
pub(in crate::whole_model) struct Scopes {
    by_fork: BTreeMap<(Choices, Vec<*const Event<B129>>), usize>,
}

fn declared(event: &Event<B129>) -> Option<Sym> {
    match event {
        Event::Smt(
            Def::DeclareConst(id, _) | Def::DeclareFun(id, ..) | Def::DefineConst(id, _),
            ..,
        ) => Some(*id),
        _ => None,
    }
}

impl Scopes {
    /// Scan only the raw prefix through the selected marker. Names added
    /// while projecting an address from this marker are private to that cut.
    pub(in crate::whole_model) fn record(
        &mut self,
        input: &Checkpoint<B129>,
        raw: &[&Event<B129>],
        selected: &Checkpoint<B129>,
        output: &mut Allocations,
    ) -> Result<(), String> {
        let mut word = Choices::new();
        let mut by_name = HashMap::new();
        // A deferred environment decision branches by asserting complementary
        // guards on a common cut. It has no architectural Fork number.
        let mut guards = Vec::new();
        for event in raw.iter().rev() {
            if let Event::Fork(id, _, arm, _) = event {
                word.push((*id, *arm));
            }
            if matches!(event, Event::Smt(Def::Assert(_), ..)) {
                guards.push(std::ptr::from_ref(*event));
            }
            if let Some(sym) = declared(event) {
                let scope = match self.by_fork.entry((word.clone(), guards.clone())) {
                    std::collections::btree_map::Entry::Occupied(item) => *item.get(),
                    std::collections::btree_map::Entry::Vacant(item) => {
                        *item.insert(inference::fresh_scope()?)
                    }
                };
                by_name.insert(sym, scope);
            }
        }
        for event in fresh_domains::suffix(input, selected)? {
            if let Some(sym) = declared(event) {
                let scope = match by_name.get(&sym) {
                    Some(scope) => *scope,
                    None => inference::fresh_scope()?,
                };
                output.push((std::ptr::from_ref(event), scope));
            }
        }
        Ok(())
    }
}
