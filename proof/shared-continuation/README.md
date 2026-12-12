# Sharing a continuation across two arrivals

Two histories can take different arms into one source. When the source,
global input relation and predecessor output relation agree, one continuation
subtree suffices for both. Each history keeps its own prefix relation.
For every finite suffix, the shared and separate queries give exactly the
same set of answers **for each history**. This includes the original input,
the observations on both sides of the cut and the final point.

## Reproduce

Use Rocq 9.2 with its standard library, Bash and ordinary shell utilities.
From the repository root run

```sh
proof/shared-continuation/check.sh
```

To verify only the committed sources in a clean directory, run

```sh
(
  set -eu
  work=$(mktemp -d)
  trap 'rm -rf "$work"' EXIT
  git archive HEAD proof/shared-continuation | tar -xf - -C "$work"
  "$work/proof/shared-continuation/check.sh"
)
```

The script copies the five source modules to a fresh directory, compiles
them, recursively checks their dependency closure with `rocq check -o` and
runs `Print Assumptions` on each lemma, theorem, corollary and example.
It requires an empty axiom list and a closed context for every declaration
checked. No other project sources, generated models or solver are needed.

## What has to agree

[Semantics.v](Semantics.v) defines a machine by its entry relation, a
possibly nondeterministic transition and an explicit terminal predicate.
A point contains a source and a state. A state contains a store, environment
and alias bindings. The same original assignment `x` is threaded through
every step. All information that can influence later behavior must be
available through `x` and the current point. For example, a pending external
response, a live object identity or an observation that affects a later
decision must survive in this interface. The model gives transitions no
other access to the past. Analysis fuel and cache identity play no role.

An edge records an arm and target. An arrival `h` records a finite stem and
one incoming edge. At that edge write `P_h(x,p,u,d,s)` for `arrives`.
Execution from entry reaches predecessor point `p` with ordered trace `u`,
then the edge emits `d` and reaches state `s` at its target. Each step
existentially hides its own local witness **after** constraining the entire
transition tuple. A value that matters later belongs in the state.

[Sharing.v](Sharing.v) computes two projections of this relation.

```text
G_h(x,s) = exists p u d. P_h(x,p,u,d,s)
L_h(i,d,s) = exists x p u. P_h(x,p,u,d,s) and current(p) = i
```

The semantic key is the target source and these two relations.
Equality is pointwise logical equivalence. In particular, `G` preserves the
joint assignment and state, and `L` preserves the predecessor input state,
ordered local output and successor state. The arrival reference stays
outside the key. Local witnesses can differ on the two sides.

## Why the result follows

The reference `run` prepends a single transition to a derivation.
Induction gives `run_app` and `split_execution`, which split and reconstruct
execution from entry at any chosen arrival. Independently, `expand` starts
with an identity row for each reachable pair and extends rows forward.
Each layer retains the original pair and exposes the most recent local
output. The empty suffix exposes the predecessor output. For a nonempty
suffix, `child_output_spec` characterizes that view by reachable steps.

* `subtree_equal` proves equality of both views for all finite suffixes by
  induction. The predecessor output is needed to compare the root's local
  view. Source and global input already determine future rows.
* `expand_spec` characterizes each row by `G_h(x,s)` and a run from the
  cut. `recover` joins that row to **one actual prefix tuple** on `(x,s)`.
  `shared_iff_separate` and `shared_iff_direct` prove both directions of
  equality with independent expansion and with reference execution.
* `recover_execution` reassembles the full trace `u ++ d ++ suffix` at
  fixed assignment, history and endpoint. `completed_exact` additionally
  requires the machine's terminal predicate. A revisit proves no termination.

## Executable instance

[Finite.v](Finite.v) uses finite lists of starts and choices per step.
`compatible_spec` proves the decision procedure exact given decidable
equality on sources, global pairs and local tuples. `build` deduplicates
global pairs while `attach` keeps all corresponding prefixes.

[Subtree.v](Subtree.v) takes a finite query tree. `Read` asks for the
current layer, `Follow` advances one edge and `Both` branches from the
same table. `unique_subtree_entries` proves that every requested layer
still has at most one table entry per global pair. `reuse` binds one
computed tree and renders it twice.
`evaluate` falls back to two trees when the keys differ. `evaluate_spec`
and `evaluate_iff_independent` prove exact set membership for each side,
including the requested suffix. List order, multiplicity and evaluation
cost are outside the claim. The general relational proof requires neither
finite branching nor a decidable equality test.

[Examples.v](Examples.v) checks a machine with two inputs and a
nondeterministic bit. The incoming arms emit the input bit and its complement.
Both bits occur on each arm, so the two local relations coincide. At fixed
input and state, the histories still have different observations.
`one_tree_two_views` computes a direct exit, a revisit and an exit after
the revisit in one request.

* In `product_is_spurious`, the left arm at input false can only emit
  false at the cut. Joining on the state alone borrows true from input
  true. The resulting complete trace is impossible. `state_must_match`
  shows the converse error of matching only the input.
* `local_output_matters` changes the incoming emission while preserving
  all global pairs. `environment_and_aliases_matter` shows how a later
  step can expose either omitted field.
* `loop_prefix_not_completion` and `exit_after_loops` cover every finite
  number of self-loops, including zero. Only the explicit exit completes.

This standalone model proves a rule for finite observations. It makes no
claim of termination, coverage of infinite runs or correspondence with any
particular execution engine.
