//! Use native symbols already declared in the common solver. A candidate
//! map changes only the length and some unshared packet bytes. It never
//! changes the assumptions on the original length or any branch guard.
use super::{BTreeMap, E, Engine, SourceLoc, bits64, combine, eq, or};
use crate::whole_model::tree_verification::lengths::{Extension, Target};

fn packet_index(name: &str) -> Option<usize> {
    name.strip_prefix("packet_")?.parse().ok()
}

impl Engine<'_> {
    /// While importing a separate scope, direct its native input bindings
    /// to constants for the chosen representative. All other inputs retain
    /// the same solver variables as the source. Restore even on a failed cut.
    pub(in crate::whole_model::tree_verification) fn at_representative<T>(
        &mut self,
        target: &Extension,
        import: impl FnOnce(&mut Self) -> Result<T, String>,
    ) -> Result<T, String> {
        let mut inputs = self.inputs.clone();
        let mut set = |key: &str, value: u64| {
            let (symbol, width) = inputs.get_mut(key).ok_or("invalid representative input")?;
            if self.fixed.get(key).is_some_and(|&n| n != value) {
                return Err("representative changes a contract pin");
            }
            *symbol = self
                .solver
                .define_const(bits64(value, *width), SourceLoc::unknown());
            Ok(())
        };
        set("packet_length", target.length as u64)?;
        for (&i, &byte) in &target.fill {
            set(&format!("packet_{i}"), u64::from(byte))?;
        }
        let old = std::mem::replace(&mut self.inputs, inputs);
        let result = import(self);
        self.inputs = old;
        result
    }

    /// Original fixes the full source instance. A target length fixes exactly
    /// the common prefix and every non-packet input. The remaining bytes
    /// are quantified by the ordinary satisfiability query, with pins intact.
    pub(in crate::whole_model::tree_verification) fn compatible(
        &mut self,
        source: &BTreeMap<String, u64>,
        target: Target,
    ) -> Result<E, String> {
        if !self.inputs.keys().eq(source.keys()) {
            return Err("incomplete or extraneous coverage inputs".into());
        }
        let original = source["packet_length"];
        let mut constraints = Vec::new();
        for (name, &(sym, width)) in &self.inputs {
            let mut n = source[name];
            if (width < 64 && n >= 1 << width) || self.fixed.get(name).is_some_and(|&v| n != v) {
                return Err(format!("invalid coverage value for {name}"));
            }
            match target {
                Target::Original => (),
                Target::At(to) => {
                    if name == "packet_length" {
                        n = to as u64;
                    } else if packet_index(name)
                        .is_some_and(|i| i as u64 >= original.min(to as u64))
                    {
                        continue;
                    }
                }
                Target::Any => {
                    if name == "packet_length" {
                        continue;
                    }
                    if let Some(i) = packet_index(name) {
                        if i as u64 >= original {
                            continue;
                        }
                        let outside =
                            E::Bvule(self.packet_length().into(), bits64(i as u64, 64).into());
                        constraints.push(or(outside, eq(E::Var(sym), bits64(n, width))));
                        continue;
                    }
                }
            }
            constraints.push(eq(E::Var(sym), bits64(n, width)));
        }
        Ok(self.bind(combine(constraints, true)))
    }
}
