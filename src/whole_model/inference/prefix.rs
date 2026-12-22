use super::{
    Address, Edge, Forest, GlobalRelation, Inference, MigrationStep, ObservationCase,
    ObservationKey, ObservationRef, Pending,
};
use crate::whole_model::tree_verification::ObservationIndex;
use std::collections::BTreeMap;

pub struct InstructionPrefixTree<'a> {
    pub pc: Address,
    pub root: PrefixRoot<'a>,
    /// Forest-wide unresolved cuts, including those without a known target.
    /// Use [Forest::pending_for] to narrow the frontier to one role.
    pub forest_pending: &'a [Pending],
}

pub struct PrefixRoot<'a> {
    pub entry: Address,
    pub relation: &'a GlobalRelation,
    pub node: PrefixNode<'a>,
}

#[derive(Default)]
pub struct PrefixNode<'a> {
    pub branches: BTreeMap<Edge, PrefixBranch<'a>>,
    pub terminals: BTreeMap<ObservationKey, ObservationLeaf<'a>>,
}

#[derive(Default)]
pub struct PrefixBranch<'a> {
    /// Alternatives on this edge. Only a terminal case selects a complete path.
    pub migrations: Vec<&'a MigrationStep>,
    pub child: PrefixNode<'a>,
}

pub struct ObservationLeaf<'a> {
    pub key: ObservationKey,
    cases: Vec<ObservationRef>,
    forest: &'a Forest,
}

impl<'a> ObservationLeaf<'a> {
    pub fn cases(&self) -> &[ObservationRef] {
        &self.cases
    }

    /// Resolve the event, payload, relation at issue and exact ordered migrations.
    pub fn resolve(&self, reference: ObservationRef) -> Option<ObservationCase<'a>> {
        self.cases
            .contains(&reference)
            .then(|| self.forest.observation_case(reference))?
    }
}

impl Inference {
    /// Build one trie per observed instruction. The original indices stay intact.
    pub fn instruction_prefix_trees(
        &self,
    ) -> Result<BTreeMap<Address, InstructionPrefixTree<'_>>, String> {
        self.build_prefixes(None)
    }

    /// Start at `tree.root.node`, follow `branches[&edge].child` and inspect
    /// `terminals` at every node, including the root. Resolve each leaf's
    /// references with `leaf.resolve(r)`. Absence does not rule out pending work.
    ///
    /// ```
    /// use sailspan::whole_model::inference::Inference;
    /// fn inspect(result: &Inference, pc: u64) -> Result<(), String> {
    ///     if let Some(tree) = result.instruction_prefix_tree(pc)? {
    ///         let mut stack = vec![&tree.root.node];
    ///         while let Some(node) = stack.pop() {
    ///             for leaf in node.terminals.values() {
    ///                 for &r in leaf.cases() {
    ///                     let case = leaf.resolve(r).ok_or("missing case")?;
    ///                     println!("{} after {} edges", case.occurrence.event.kind, case.migrations.len());
    ///                 }
    ///             }
    ///             stack.extend(node.branches.values().map(|branch| &branch.child));
    ///         }
    ///     }
    ///     Ok(())
    /// }
    /// ```
    pub fn instruction_prefix_tree(
        &self,
        pc: Address,
    ) -> Result<Option<InstructionPrefixTree<'_>>, String> {
        Ok(self.build_prefixes(Some(pc))?.remove(&pc))
    }

    fn build_prefixes(
        &self,
        target: Option<Address>,
    ) -> Result<BTreeMap<Address, InstructionPrefixTree<'_>>, String> {
        self.validate()?;
        let forest = &self.forest;
        let relation = forest.entry.as_deref().ok_or("missing entry relation")?;
        let mut trees = BTreeMap::new();
        for (&key, index) in &self.trees {
            if target.is_some_and(|pc| pc != key.pc) {
                continue;
            }
            for reference in index.references() {
                let path = forest
                    .migration_history(reference)
                    .ok_or("missing observation path")?;
                let tree = trees
                    .entry(key.pc)
                    .or_insert_with(|| InstructionPrefixTree {
                        pc: key.pc,
                        root: PrefixRoot {
                            entry: self.graph.entry,
                            relation,
                            node: PrefixNode::default(),
                        },
                        forest_pending: &forest.pending,
                    });
                let mut node = &mut tree.root.node;
                for step in path {
                    let branch = node.branches.entry(step.edge).or_default();
                    if !branch
                        .migrations
                        .iter()
                        .any(|&existing| std::ptr::eq(existing, step))
                    {
                        branch.migrations.push(step);
                    }
                    node = &mut branch.child;
                }
                node.terminals
                    .entry(key)
                    .or_insert_with(|| ObservationLeaf {
                        key,
                        cases: Vec::new(),
                        forest,
                    })
                    .cases
                    .push(reference);
            }
        }
        Ok(trees)
    }
}
