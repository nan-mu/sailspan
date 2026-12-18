# Quantified paths and complete behaviors

Run `proof/quantifiers/check.sh` with Rocq 9.2 and Stdlib. The script compiles
these sources in a fresh directory, checks `Print Assumptions` on the main
results and runs recursive `rocqchk -o` over all seven libraries. It needs no
other Sailspan proofs, generated model files or solver.

## Semantics

A path takes one common input `x : X` (including any shared environment
strategy) and a private tuple `u : choices p`. Each branch chooses its own
tuple type. A local context starts at `unit`. Each binding appends a typed
value computed from the input, private tuple and earlier locals. A successful
run yields a list of logical events and a terminal value such as a return or
fault. The caller chooses the event and terminal types.

- [Paths.v](Paths.v) proves that the equations for all locals have exactly
  the sequentially evaluated solution. `joint_exact` derives word membership
  from one existential over the private tuple and all locals. Guard, ordered
  event equalities and terminal equality share those witnesses.
- [Renaming.v](Renaming.v) rewrites the term syntax throughout a path.
  A permutation of private coordinates preserves membership. More generally
  the map from new tuples to old tuples may be any surjection. Shared inputs
  and local slots have distinct constructors and are left untouched.
- [Residual.v](Residual.v) proves `rename_residual` for independent renamings
  on each branch and side. `residual_exact` identifies an unmatched word at
  a legal input. `mutual_inclusion` establishes the following equivalence
  with equality of behavior sets at each legal input, in both directions.

```text
forall legal x, source path i, source tuple u,
  guard_i(x,u) ->
    exists target path j, target tuple v, target locals l,
      equations_j(x,v,l) /\ guard_j(x,v,l) /\ word_j(x,v,l) = word_i(x,u)
```

Here the source evaluates its definitions in order. The target witnesses
can depend on all three source choices. Constructively, absence of a residual
gives double negation of target membership (`clear_exact`). With decidable
membership on each side, `both_residuals` eliminates that double negation.
Neither the positive inclusion theorem nor `residual_exact` requires finiteness.
The `negation_boundary` example uses an arbitrary proposition `P` as a private
type. Clearing both residuals is then equivalent to `~~P`, while equality of
the two behavior sets is equivalent to `P`.

## Decision boundary

[Boundary.v](Boundary.v) gives unfinished prefixes arbitrary continuations,
including divergence. `settled_exact` characterizes coverage and absence of
reachable unfinished branches by termination for every continuation, with
at least one complete execution. `comparison_exact` and `residual_meaning`
then transfer equality and differences to these executions. An unchecked
prefix can be represented by an always-enabled pending guard.

[Search.v](Search.v) implements a finite reference decision procedure.
It requires decidable whole-word equality, a list containing every legal
input, and exhaustive branch and private tuple lists for completed and pending
paths. Duplicates and extra illegal inputs are harmless. `outputs_exact`
derives the enumeration property from execution. `member_decidable` supplies
the decision used by `search_both`. Use `checked` to obtain a verdict with
its proof about arbitrary continuations. The underlying `decide` function
takes a raw input list. Its guarantees require the exhaustiveness proof
accepted by `checked`.

- `Equivalent` holds exactly for a nonempty, fully covered and settled
  contract with equal behavior sets.
- `Different` holds exactly under the same readiness conditions with unequal
  sets. The direction, input and unmatched word satisfy `different_witness`.
- `Unknown` holds exactly for an empty contract, missing coverage or
  reachable pending work on a legal input. This finite algorithm has no
  solver timeout or external replay step.

[Examples.v](Examples.v) exercises unequal private types, overlapping paths,
dependent definitions, empty domains and failed quantifier variants.
[Unbounded.v](Unbounded.v) gives one natural-number path with finitely many
words at each input and no uniform finite expansion into deterministic paths.

## Implementation obligations

Applying these results to the joint comparator at `c098fc4632c4` still
requires a translation proof. It must establish faithful machine extraction
and accounting for unfinished executions, input binding, private name
freshness, sort and scope preservation, and correctness of the primitive
operations. It must also justify the logical event projection and terminal
checks, SMT parsing and serialization, dependency slicing, selector
projection, solver answers, model decoding and fresh replay. These libraries
do not certify the Rust executable, an ISA or an SMT backend.
