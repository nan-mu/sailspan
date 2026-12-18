# Reusing alternatives through a graph of continuations

An arrival consists of a site, a tuple of all live values, and its own history.
At each visit a computation may be proposed by a previous arrival. A checker
can accept it, or the evaluator can use the original alternatives. The choice
can change at every visit, even on a cycle.

Run the kernel check from the repository root with Rocq 9.2.

```sh
proof/replay-graph/check.sh
```

The script builds the eight modules below and the three imported modules in
a private temporary directory. It checks the assumptions of the local named
results and runs the recursive kernel audit on all eleven modules.

## Statement and scope

An arm has a direction, a destination, a finite sequence of definitions,
guards and observations, and an output tuple. A false guard rules out that
alternative. A real fault or undefined result needs a separate feasible arm
ending in that outcome with its committed prefix. Multiple arms can be
enabled, and two distinct arms may reach the same site. Reaching a live site
with no enabled arm leaves a stalled obligation.

- [Local](Local.v) reuses the [scoped checker](../guarded-reuse/Alignment.v).
  The entry linkage consists of the ordered input slots. Local definitions
  must be fresh, with inputs and uses paired by that linkage. `checked_arm`
  preserves the whole result and the observation word at every internal cut.
  `complete_family` consumes one alternative per match. Permutation preserves
  duplications that matter to path admission.
- [Interfaces](Interfaces.v) defines a presentation of the global input
  relation and the predecessor's local output relation. `gate_sound` proves
  their extensional equality for every original input under the same binding.
  The binding may offer many internal tuples. `donor_support` keeps the
  receiving prefix paired with the very same live state.
- [Graph](Graph.v) verifies site, both interfaces and the whole arm family
  before selecting an offer. Bodies are always evaluated on the receiver's
  live values. `reuse_exact` and `query_exact` give permutation of complete
  rows, including each branch direction, effects in execution order,
  terminal payload, and unresolved frontier. Only enumeration order can
  change. Both sides use the same resource decision per visit.
- [Runs](Runs.v) defines finite executions directly by selecting original
  arms. `finite_sound`, `frontier_sound` and `frontier_exact` show that every
  result is supported and any missing execution continues from an exact
  pending visit. `closed_exact` proves both inclusions for a closed tree.
- [Depth](Depth.v) proves that closure requires progress on every branch
  with a common finite height. With unrestricted forks this condition is
  also sufficient. Every finite behavior appears at some depth.
- [Pool](Pool.v) gives a second formulation with a global path allowance.
  Dispatch may choose any occurrence of a live visit. A split into k possible
  results consumes k − 1 extra slots. A refused split retains terminal
  results, marks continuing arms pending, and still permits an admitted
  sibling to advance. `schedule_reuse` proves that fixing the dispatch
  choices allows the same pool and charge under different proposals.
  `pool_sound` checks all surviving prefixes. `pool_closed`, `pool_progress`
  and `pool_nonempty` give exact behaviors, termination and a nonempty result
  from an actual root when no obligations remain.
- [Observation](Observation.v) composes initialization, exploration and one
  joint observation projection. `expression_sound` and `expression_exact`
  relate the generated rows for each original assignment to independent
  executions of the given program. The hypotheses include exact enumeration
  of the internal initial choices at that assignment. A positive decision
  also needs inhabited initial states. `expression_finite` takes the union
  over depths for unrestricted branching.
- [Examples](Examples.v) includes a reordering of guarded arms with the same
  target, fresh output names, a fault before a refused fork continues, a
  self-loop, two initial choices, and loss of event correlation. With a
  global allowance of three, changing sibling priority changes the pending
  frontier. The full behavior represented by that frontier is preserved.

## Boundaries

The syntax check is sufficient. It can miss semantically equal programs,
and rechecking the local schema gives no complexity guarantee. Its use of
the original alternatives is a proof obligation for a concrete reuse
mechanism. The global and prior profiles need a faithful presentation by
that mechanism. Site checks refer to one program. They have no role in
pairing sites of different programs.

The semantics assumes total local operations, a complete live tuple
including any environment and permissions relevant later, and explicit
arms for all nondeterministic results. The depth model counts local steps.
The pool model permits any finite dispatch prefix and charges path slots.
Neither proves a concrete solver's feasibility decisions, the correspondence
of Sail instructions and Isla checkpoints to the local language, correctness
of Rust reference management, or equivalence of infinite traces.
