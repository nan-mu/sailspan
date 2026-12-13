//! Conservative links between original static trees. A link never establishes
//! a match. No missing link licenses a swap or a different history.
use std::collections::{BTreeMap, HashMap};

use isla_lib::smt::{Sym, smtlib::Def};

use super::{Directory, Family, Report, proof::ProofIndex, solver::Engine};
use crate::whole_model::inference::Expression as E;

#[derive(Default)]
struct Components {
    parent: Vec<usize>,
}

impl Components {
    fn add(&mut self) -> usize {
        let node = self.parent.len();
        self.parent.push(node);
        node
    }

    fn root(&mut self, mut i: usize) -> usize {
        while self.parent[i] != i {
            self.parent[i] = self.parent[self.parent[i]];
            i = self.parent[i];
        }
        i
    }

    fn join(&mut self, a: usize, b: usize) {
        let (a, b) = (self.root(a), self.root(b));
        self.parent[a.max(b)] = a.min(b);
    }
}

// A deterministic constant contributes no free input. Every other term
// connects the support of all its arguments. Retain the same links for
// assertions even if the constrained name never appears in a payload.
#[derive(Default)]
struct Support {
    components: Components,
    symbols: HashMap<Sym, Option<usize>>,
}

impl Support {
    fn expression(&mut self, term: &E) -> Result<Option<usize>, String> {
        let mut first = None;
        for sym in term.variables() {
            let Some(vertex) = *self
                .symbols
                .get(&sym)
                .ok_or("missing imported dependency")?
            else {
                continue;
            };
            self.components.join(*first.get_or_insert(vertex), vertex);
        }
        Ok(first)
    }

    fn definitions(&mut self, engine: &Engine<'_>) -> Result<(), String> {
        for def in engine.definitions() {
            match def {
                Def::DeclareConst(sym, _) => {
                    self.symbols.insert(*sym, Some(self.components.add()));
                }
                Def::DefineConst(sym, term) => {
                    let deps = self.expression(term)?;
                    self.symbols.insert(*sym, deps);
                }
                Def::Assert(term) => {
                    self.expression(term)?;
                }
                Def::DefineEnum(..) => (),
                Def::DeclareFun(..) => return Err("unresolved native function dependency".into()),
            }
        }
        Ok(())
    }

    fn connect(&mut self, proof: &ProofIndex, base: usize) -> Result<(), String> {
        let sites: BTreeMap<_, _> = proof
            .trees
            .iter()
            .enumerate()
            .map(|(i, t)| (t.site, base + i))
            .collect();
        for (i, tree) in proof.trees.iter().enumerate() {
            for case in tree.word.iter().flatten() {
                for term in std::iter::once(&case.guard).chain(case.fields.values()) {
                    if let Some(vertex) = self.expression(term)? {
                        self.components.join(base + i, vertex);
                    }
                }
                // A read can affect a later operation through an internal
                // transfer or a branch even after its value became constant.
                // Include every such predecessor until independence is known.
                for (prior, _) in case.predecessors() {
                    if prior.kind.ends_with("_read")
                        || matches!(prior.kind, "helper_call" | "map_lookup")
                    {
                        self.components.join(base + i, sites[&prior]);
                    }
                }
            }
        }
        Ok(())
    }
}

#[derive(Default)]
struct Region {
    whole: Option<usize>,
    // Half-open intervals. Widen before computing the exclusive end.
    spans: Vec<(u128, u128, usize)>,
}

impl Region {
    fn connect(mut self, components: &mut Components) {
        if let Some(all) = self.whole {
            for (_, _, i) in self.spans {
                components.join(i, all);
            }
            return;
        }
        self.spans.sort_unstable();
        let mut reach = None;
        for (lo, hi, i) in self.spans {
            if let Some((end, j)) = reach
                && lo < end
            {
                components.join(i, j);
                if end >= hi {
                    continue;
                }
            }
            reach = Some((hi, i));
        }
    }
}

fn regions(
    components: &mut Components,
    regions: &mut BTreeMap<&'static str, Region>,
    proof: &ProofIndex,
    directory: &Directory,
    base: usize,
) {
    for (i, (row, tree)) in directory.trees.iter().zip(&proof.trees).enumerate() {
        let vertex = base + i;
        let group = regions.entry(row.resource).or_default();
        // A first location says nothing about later visits. A map request
        // can relate several accesses through lookup and lifetime, so keep
        // the whole environment protocol together, even across key changes.
        if row.resource != "map"
            && tree.word.len() == 1
            && let Some(at) = &row.first_location
            && let (Some(&off), Some(&width)) = (at.get("offset"), at.get("width"))
        {
            let start = u128::from(off);
            group.spans.push((start, start + u128::from(width), vertex));
        } else {
            components.join(vertex, *group.whole.get_or_insert(vertex));
        }
    }
}

/// Build the joint partition before checking any refinement. Left and right
/// vertex numbers have disjoint ranges. Every candidate is connected
/// already. Fixed equal positive-width accesses overlap, and every other
/// resource with an unknown position is joined in full. The comparison
/// checks coverage again when retrieving a candidate.
pub(super) fn partition(
    engine: &Engine<'_>,
    left: &ProofIndex,
    right: &ProofIndex,
    report: &mut Report,
) -> Result<(), String> {
    let n = left.trees.len();
    let mut graph = Support::default();
    for _ in 0..n + right.trees.len() {
        graph.components.add();
    }
    graph.definitions(engine)?;
    graph.connect(left, 0)?;
    graph.connect(right, n)?;
    let groups = &mut graph.components;
    let mut resources = BTreeMap::new();
    regions(groups, &mut resources, left, &report.left, 0);
    regions(groups, &mut resources, right, &report.right, n);
    for group in resources.into_values() {
        group.connect(groups);
    }
    let mut indices = BTreeMap::new();
    for (i, row) in report
        .left
        .trees
        .iter_mut()
        .chain(&mut report.right.trees)
        .enumerate()
    {
        let id = *indices.entry(groups.root(i)).or_insert_with(|| {
            let id = report.families.len();
            report.families.push(Family {
                left_trees: 0,
                right_trees: 0,
                cuts: vec![],
                separated_pairs: 0,
            });
            id
        });
        if i < n {
            report.families[id].left_trees += 1;
        } else {
            report.families[id].right_trees += 1;
        }
        row.family = Some(id);
    }
    Ok(())
}
