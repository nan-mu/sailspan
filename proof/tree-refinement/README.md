# Checking two observation forests

Run `proof/tree-refinement/check.sh` with Rocq 9.2 and Stdlib. It compiles
five files in a fresh directory and rechecks their dependencies with
`rocq check -silent -o`. It requires empty reports for axioms, type-in-type,
unsafe recursion and assumed positivity. No program, executor, solver or
forest generator runs during verification.

## Contract

`Model.v` takes two already generated forests. A forest supplies a kind per
logical observation slot, valid histories per original assignment, and
a partial value per assignment, history and slot. In a valid row, `None`
means absent and `Some v` means present with value `v`. Missing information
must stay unresolved. History labels are private to each forest. The
observer fixes the slot granularity, shared kinds and meaning of values.
Repeated contents can occupy distinct slots. No rule compares instruction
addresses, leaf numbers or event positions. Order matters only to the
extent encoded by the agreed observations.

For each input separately, `refines L R a b` requires equal kinds and
inclusion of the possible partial values of slot `a` in those of `b`.
`guarded` separates absence from every present value. This is directional.
`pointwise_iff_graph` uses a complete duplicate-free enumeration and
decidable equality on left slots to prove that exactly one neighbor at
**each end of the same relation** is equivalent to the entire relation
being the graph of a bijection. A unique perfect matching can leave extra
edges. See `Triangle` in `Examples.v`.

`joint` requires one valid target history for each valid source history
at the same input, simultaneously matching every edge. This includes
empty rows. Under an exact graph and equal kinds, `joint_iff_inclusion`
proves equivalence with inclusion of complete observable rows.
`common_witness` suffices when each source row has a nonempty set of
eligible target histories, every edge has a witness there and all eligible
histories agree on matched cells. `deterministic_target` specializes this
to input-wise agreement and availability on the source domain.

## Finite checks

- `Index.v` builds a binary trie of right slots by user-supplied family.
  `factor_coverage` checks both tags against a common function of kind.
  Finer pruning needs its own proof of `covers`. Candidate pairs occur
  exactly once. Their number is the sum of right bucket sizes over left
  slots, strictly below the product whenever some pair has different
  tags. Changing cross-family answers preserves the entire query table.
  This bounds pair tests only. Degree checks scan edge lists.
- `Matching.v` handles partial answers. With coverage and sound positive
  and negative answers, the true relation lies between the confirmed
  edges and all unrefuted candidates. `certified_iff` checks both extremes
  and proves this equivalent to pointwise uniqueness for **every**
  completion. Any open candidate blocks certification. `diagnose_spec`
  distinguishes missing, forced, multiple and pending neighbors locally.
  Local possibilities need not extend to global matchings.
- `Finite.v` takes exhaustive duplicate-free enumerations of inputs,
  histories and slots with decidable equality, plus equality decisions
  for kinds and values. `check_spec` characterizes success exactly by the
  family check, the graph property of full refinement and a common row
  witness. `check_sound` yields a bijection and forward row inclusion.
  `local_spec` and `synchronized_spec` also accept independent coverage
  proofs. A failed check supplies no program verdict.
- `Examples.v` contains executable checks and proofs for swapped returns
  on one-byte inputs, the correlated and anticorrelated row sets,
  strict inclusion, renamed slots, duplicates, unsound pruning, disjoint fragments,
  empty rows and open edges.

A claim about programs additionally needs a faithful, complete connection
from both generated forests to program behavior. Equality requires the
reverse inclusion under the same correspondence. Omissions, merged or
split writes and changes of observation scope require independent
justification. The proofs assume no such translation or normalization.
