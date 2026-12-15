//! Per-observation strongly live variables. The graph selects the
//! predecessor domain; it is not a visited set for the fixed point.
use super::*;
use crate::whole_model::{AccessTable, access::Direction};
use isla_lib::smt::{Sym, smtlib::Def};
use std::collections::VecDeque;

#[path = "demand/bytes.rs"]
mod bytes;
pub use bytes::{ByteBinding, ByteTerm, MapCell};
#[path = "demand/binding.rs"]
mod binding;
#[path = "demand/bits.rs"]
mod bits;
#[path = "demand/memory.rs"]
mod memory;
#[path = "demand/transfer.rs"]
mod transfer;
pub use binding::{AppliedDemand, DemandStep};
use bits::low;
pub use memory::BytePosition;
use transfer::Operation;

#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct Requirements {
    /// Each bit refers to the corresponding bit at this exact boundary.
    pub slots: BTreeMap<Slot, u128>,
    pub bytes: BTreeMap<BytePosition, u8>,
    pub provenance: bool,
    // Only exchanged between a native cut and its own parent. No bare
    // local name ever reaches a graph edge.
    carried: HashMap<Sym, u128>,
}
impl Requirements {
    fn insert(&mut self, slot: Slot, bits: u128) {
        let mask = bits & low(slot.width);
        if mask != 0 {
            *self.slots.entry(slot).or_default() |= mask;
        }
    }
    fn join(&mut self, other: &Self) -> bool {
        let mut changed = other.provenance && !self.provenance;
        self.provenance |= other.provenance;
        for (&slot, &n) in &other.slots {
            let old = self.slots.entry(slot).or_default();
            changed |= n & !*old != 0;
            *old |= n;
        }
        for (&byte, &n) in &other.bytes {
            let old = self.bytes.entry(byte).or_default();
            changed |= n & !*old != 0;
            *old |= n;
        }
        for (&name, &bits) in &other.carried {
            let old = self.carried.entry(name).or_default();
            changed |= bits & !*old != 0;
            *old |= bits;
        }
        changed
    }
}

/// Separate channels let a caller inspect data dependencies without
/// losing address computations or fault and branch predicates.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct Demand {
    pub value: Requirements,
    pub address: Requirements,
    pub condition: Requirements,
}
impl Demand {
    fn join(&mut self, other: &Self) -> bool {
        let v = self.value.join(&other.value);
        let a = self.address.join(&other.address);
        let c = self.condition.join(&other.condition);
        v || a || c
    }
}

#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct Selected {
    /// A constant observation or branch can have no free variables.
    pub observation: bool,
    pub condition: bool,
    pub outputs: BTreeMap<Slot, u128>,
    /// Bits of the request payload (little endian).
    pub read: u128,
    pub written: u128,
    /// Required local declarations, scoped to this alternative's own
    /// native definitions, including unprojected initialization terms.
    pub local_terms: BTreeMap<FactorChoice, HashMap<Sym, u128>>,
}

#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct NodeDemand {
    pub input: Demand,
    pub output: Demand,
    /// Exact linked instruction positions, never traversal ordinals.
    pub selected: BTreeMap<Address, Selected>,
    /// All directions of this node, including constant and same-target arms.
    pub directions: Vec<Edge>,
}

#[derive(Debug, PartialEq, Eq)]
pub struct DemandQuery {
    pub site: ObservationKey,
    pub owner: Address,
    pub nodes: BTreeMap<Address, NodeDemand>,
}

#[derive(Default, Debug, PartialEq, Eq)]
pub struct Demands {
    pub queries: BTreeMap<ObservationKey, DemandQuery>,
    by_node: BTreeMap<Address, Vec<ObservationKey>>,
}

impl Demands {
    pub fn at(&self, owner: Address) -> impl Iterator<Item = (&DemandQuery, &NodeDemand)> {
        self.by_node
            .get(&owner)
            .into_iter()
            .flatten()
            .map(move |k| {
                let q = &self.queries[k];
                (q, &q.nodes[&owner])
            })
    }
}

struct Column<'a> {
    pc: Address,
    alternatives: Vec<Operation<'a>>,
}

impl<'a> Column<'a> {
    fn new(step: &'a LocalStep, program: &LocalProgram, access: &'a AccessTable) -> Self {
        let pc = step.instruction.pc;
        let mut alternatives = Vec::new();
        if let Some(relation) = &step.relation {
            for (&case, c) in &relation.cases {
                for (exit, e) in c.exits.iter().enumerate() {
                    let choice = FactorChoice { pc, case, exit };
                    let position = program.positions.get(&choice).copied();
                    // A rejected object interpretation is not a successful
                    // write. Keep requests that precede a failing key read.
                    if e.memory.is_some()
                        && position.is_none()
                        && !e.candidates.iter().any(|c| c.kind == "helper_call")
                    {
                        continue;
                    }
                    alternatives.push(Operation::new(choice, c, e, access, position));
                }
            }
        }
        Self { pc, alternatives }
    }
}

struct Block<'a> {
    columns: Vec<Column<'a>>,
    directions: &'a [Edge],
    migration: bool,
}

impl Block<'_> {
    fn reverse(
        &self,
        site: ObservationKey,
        seeds: &BTreeMap<FactorChoice, usize>,
        revisited: bool,
        node: &mut NodeDemand,
    ) -> Demand {
        let mut later = BTreeMap::<Option<FactorChoice>, Demand>::new();
        let stop = if revisited {
            None
        } else {
            self.columns.iter().position(|c| c.pc == site.pc)
        };
        let n = stop.map_or(self.columns.len(), |n| n + 1);
        for (index, col) in self.columns[..n].iter().enumerate().rev() {
            let cut = Some(index) == stop;
            let mut previous = BTreeMap::<Option<FactorChoice>, Demand>::new();
            let mut selected = node.selected.remove(&col.pc).unwrap_or_default();
            selected.condition |= self.migration;
            selected.observation |= col.pc == site.pc;
            for op in &col.alternatives {
                let seed = seeds.get(&op.choice).map(|&k| &op.exit.candidates[k]);
                if cut && seed.is_none() && !op.exit.candidates.is_empty() {
                    // Avoid importing a different event's post-conditions
                    // as if they were a guard at this event.
                    continue;
                }
                let after = if index + 1 == n && !cut && op.exit.disposition == Some(0) {
                    node.output.clone()
                } else {
                    later.remove(&Some(op.choice)).unwrap_or_default()
                };
                let before = op.reverse(after, seed, cut, &mut selected);
                previous
                    .entry(op.exit.origin.parent)
                    .or_default()
                    .join(&before);
            }
            if selected != Selected::default() {
                node.selected.insert(col.pc, selected);
            }
            later = previous;
        }
        later.remove(&None).unwrap_or_default()
    }
}

struct Network<'a> {
    blocks: BTreeMap<Address, Block<'a>>,
    graph: &'a SourceGraph,
}

impl<'a> Network<'a> {
    fn new(graph: &'a SourceGraph, program: &'a LocalProgram, access: &'a AccessTable) -> Self {
        let column = |s| Column::new(s, program, access);
        let sources = program.sources.iter().map(|(&owner, s)| {
            (
                owner,
                Block {
                    columns: s.factors.iter().map(column).collect(),
                    directions: &s.exits,
                    migration: false,
                },
            )
        });
        let jumps = program.migrations.iter().map(|(&pc, m)| {
            (
                pc,
                Block {
                    columns: vec![column(m)],
                    directions: &graph.migrations[&pc].edges,
                    migration: true,
                },
            )
        });
        Self {
            blocks: sources.chain(jumps).collect(),
            graph,
        }
    }

    fn solve(&self, site: ObservationKey, roots: &[SiteAlternative], lifo: bool) -> DemandQuery {
        let owner = self.graph.owners.get(&site.pc).map_or(site.pc, |o| o.0);
        let seeds = roots
            .iter()
            .map(|a| (a.choice, a.candidate))
            .collect::<BTreeMap<_, _>>();
        let mut queued = if let Some(task) = self.graph.tasks.get(&owner) {
            task.ancestors.clone()
        } else {
            let mut visited = BTreeSet::new();
            let mut work = vec![owner];
            while let Some(pc) = work.pop() {
                if visited.insert(pc) {
                    work.extend(
                        self.graph
                            .predecessors
                            .get(&pc)
                            .into_iter()
                            .flatten()
                            .map(|e| e.source),
                    );
                }
            }
            visited
        };
        let mut todo = queued.iter().copied().collect::<VecDeque<_>>();
        let mut nodes = queued
            .iter()
            .map(|&n| {
                (
                    n,
                    NodeDemand {
                        directions: self.blocks[&n].directions.to_vec(),
                        ..Default::default()
                    },
                )
            })
            .collect::<BTreeMap<_, _>>();
        while let Some(n) = if lifo {
            todo.pop_back()
        } else {
            todo.pop_front()
        } {
            queued.remove(&n);
            let block = &self.blocks[&n];
            let mut output = Demand::default();
            let mut revisited = false;
            for edge in block.directions {
                if let Some(next) = edge.target.and_then(|pc| nodes.get(&pc)) {
                    // Live slots denote the same checked state location
                    // on either side of an edge. A jump's updates belong
                    // to the independent operation at the jump itself.
                    output.join(&next.input);
                    revisited |= n == owner;
                }
            }
            let node = nodes.get_mut(&n).unwrap();
            node.output.join(&output);
            let incoming = block.reverse(site, &seeds, revisited, node);
            if node.input.join(&incoming) {
                for edge in self.graph.predecessors.get(&n).into_iter().flatten() {
                    if nodes.contains_key(&edge.source) && queued.insert(edge.source) {
                        todo.push_back(edge.source);
                    }
                }
            }
        }
        DemandQuery { site, owner, nodes }
    }

    fn run(&self, sites: &BTreeMap<ObservationKey, Vec<SiteAlternative>>, lifo: bool) -> Demands {
        let mut result = Demands::default();
        for (&key, roots) in sites {
            let q = self.solve(key, roots, lifo);
            for &n in q.nodes.keys() {
                result.by_node.entry(n).or_default().push(key);
            }
            result.queries.insert(key, q);
        }
        result
    }
}

impl LocalProgram {
    pub(super) fn index_demands(&mut self, graph: &SourceGraph, eval: &Evaluator) {
        // require_prepared reports the exact missing relation before
        // any forward work. A partial table is not a set of empty tasks.
        if !self.registered {
            return;
        }
        let net = Network::new(
            graph,
            self,
            eval.declarations.checked().expect("checked architecture"),
        );
        self.demands = Arc::new(net.run(&self.sites, false));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::whole_model::{assembly::xdp, ebpf::xdp_binding};

    #[test]
    fn worklist_order_independence_and_forward_use_on_a_cyclic_graph() {
        let code = xdp("r0 = 2
            r6 = 1
            r7 = 3
            r8 = 0
            r4 = *(u8 *)(r1+8)
            r4 &= 3
        head:
            if r4 == 0 goto done
            r0 = r6
            r6 = r7
            r7 = r8
            r4 += -1
            goto head
        done:
            exit");
        let b = xdp_binding(&code).unwrap().0;
        with_sources(&code, None, &b, &Limits::default(), None, |s| {
            let plan = s.build_graph();
            let program = plan.program();
            let graph = plan.graph();
            let access = graph.decode.declarations.checked()?;
            let network = Network::new(graph, program, access);
            let reversed = network.run(&program.sites, true);
            assert_eq!(reversed, *graph.demands);
            let site = ObservationKey {
                pc: 96,
                ordinal: 0,
                kind: "finish",
            };
            let mut input = graph.demands.queries[&site].nodes[&48].input.value.clone();
            for gpr in [0, 6, 7, 8] {
                assert!(
                    input
                        .slots
                        .remove(&access.live_slot(gpr).unwrap())
                        .is_some()
                );
            }
            assert!(input.slots.is_empty());
            let r = plan.infer()?.finish();
            for occurrence in r.trees[&site].references() {
                let history = r.forest.demand_history(occurrence).unwrap();
                let marker = history.last().unwrap();
                assert!(marker.selected.observation);
                assert_eq!(marker.choice.pc, site.pc);
                assert_eq!(
                    marker.definitions().len(),
                    marker.cutoff.unwrap().prefix_definitions
                );
                let guard = history.iter().find(|s| s.choice.pc == 48).unwrap();
                assert!(!guard.binding.symbols.is_empty());
            }
            Ok(())
        })
        .unwrap();
    }
}
