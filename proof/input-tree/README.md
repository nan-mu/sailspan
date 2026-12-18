# Executable shared input trees

Run `proof/input-tree/check.sh` with Rocq 9.2 and OCaml 5.2.1. An optional
argument names a new directory for the source hashes, generated
`Print Assumptions` commands and logs. The script builds this directory
and [the finite execution model](../abstraction/README.md) in a temporary
workspace. It checks declarations listed by Rocq, including examples,
then runs recursive `rocqchk -o` on all libraries.

## Building and querying

For a fixed input `x`, `build D x xs` takes a finite list of pairs of an
initial state and a frame history. `D` supplies decidable equality for
keys, states and frames. Each route in the trie follows the visited sites
and selected directions. The root stores initial states. Each other row
stores a frame and the index of its exact predecessor in the parent
bucket. This preserves correlations even when two histories reach the
same full state. Construction uses a temporary directory of distinct
prefixes. Decoding needs only the resulting trie and equality decisions.

[Build.v](Build.v) proves `recover_exact` for arbitrary samples.

```text
In (s,h) (recover D (build D x xs) k)
  <-> (exists tail, In (s,h ++ tail) xs) /\ route h = k
```

This is prefix closure. It forgets which sample ended at a prefix.
`shared`, `parent_exact`, `link_count` and `recover_unique` establish
unique branch labels, the exact parent row and one stored link per
distinct prefix. Reordering or duplicating samples can change internal
indices. The decoded buckets, routes, inputs, hits, references and
completions are preserved up to permutation.

Raw samples may be sparse or invalid. For semantic guarantees use
`T := compute D x roots edges fuel`. [Finite.v](Finite.v) derives
`tree_exact` from exact initial-state and single-step enumeration. It
keeps the same initial state `s` even for an empty history.

```text
In (s,h) (recover D T k) /\ finish_at s h = t
  <-> root C x s /\ run N x s h t /\ route h = k /\ length h <= fuel
```

| Operation | What the result witnesses |
| --- | --- |
| [`inputs D read T s k p`](Query.v) | Each triple contains the history, store and projected value at the live site `p`. The projection receives the original input stored in the tree. |
| [`references D C select T s`](Query.v) | One reference per selected occurrence route, including occurrences that have descendants. |
| [`hits D C select T s r`](Query.v) | All matching histories, poststates and observations at that reference. Later success is irrelevant. |
| [`completions D T s h t`](Extension.v) | All suffixes, stop categories and final stores with a run from `s` through exactly `h` to `t`, then from `t` to the stop within the total budget. |

An empty live frontier removes the length bound. With exact enumeration,
`progress_check` then characterizes progress by an empty `dead_ends`
list. `checked_extension` gives a computed completion for each live input
under both checks. `from_this_state` proves the corresponding extension
for a justified, closed search plan with progress.

[Compiled.v](Compiled.v) instantiates expansion with a finite choice list
and a reflecting guard test. `compiled_step` specifies hits directly by
native steps. `hit_binding` identifies the guarded clause, the live operand
tuple and one choice for all its effects. [Fresh.v](Fresh.v) proves exact
slot order and disjointness, including repeated physical reads.

[Examples.v](Examples.v) evaluates a nondeterministic program, multiple
roots, a sparse sample with converging paths, repeated sites, silent
steps and faults. It also checks counterexamples for incomplete choices,
missing guards, dead ends, mismatched starts, stopped cells and aliased
slots. The development concerns finite histories of the abstract model.
Enumeration can grow exponentially with fuel, and the reference builder
materializes prefixes before sharing them. No ISA or production extractor
correspondence is claimed.
