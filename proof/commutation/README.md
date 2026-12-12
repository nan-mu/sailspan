# Checking observation order in Rocq

Run `proof/commutation/check.sh` from the repository root with Rocq 9.2 and
Stdlib on the load path. The script builds in a fresh directory, checks
`Print Assumptions` for every theorem, lemma and example, then runs recursive
`rocqchk -silent -o`. [The recorded run](check.log) includes source digests.
The modules use only Stdlib. They can be checked independently of Sail and
the production verifier.

## What is compared

At **one common input**, give [decide](Verdict.v) a policy and two finite
enumerations. Each path is a list of whole [events](Events.v). A transfer
records a logical label, a read or write, its block of bytes and the other
input and output blocks of the operation. A barrier records a helper call,
environment interaction, fault or return. Equality includes every field.
Labels may repeat.

* `Pending reason` or `Complete []` gives `Unknown` with the side and reason.
* `Equivalent` requires matching every word on each side with a word on the
  other side. Path order and duplicate copies of a whole path are immaterial.
  Repetitions **inside** a word count.
* `Different side word` gives a word on that side with no match on the other.
  Under feasibility, `decide_negative` proves that some final state paired
  with that word distinguishes the two behavior sets.

An individual word can be checked with `compare_trace policy u v`. For each
head in u, [take](Traces.v) removes the first equal event in the remaining
v, crossing only independent events. A blocker or unmatched suffix rejects.
This takes at most quadratic many event comparisons in the two word lengths.
The sizes of the values and footprints also affect the cost of each test.

Three proved specifications characterize the **same** positive answers.

| Theorem | Criterion |
| --- | --- |
| `compare_swaps` | A finite sequence of independent adjacent transpositions connects the words. |
| `compare_views` | Filtering to each dependent pair gives identical lists, including self-pairs. |
| `compare_poset` | Counts agree for every whole event and the strict dependency orders agree on occurrences. |

In [Occurrences.v](Occurrences.v), occurrence (e,k) is the zero-based kth
copy of e. Its word index can change. A direct edge orders two present
dependent occurrences by their actual indices. Transitive closure orders
even independent endpoints when a chain connects them. The converse proof
uses the counts and preservation of direct edges to recover the next match.

For example, using the definitions in [Examples.v](Examples.v), the following
Rocq expressions compute a positive certificate and a negative witness.

```coq
Eval vm_compute in synthesize event_dec (independent private)
  [left;right;far] [far;left;right].             (* Some [1;0] *)
Eval vm_compute in diagnose event_dec (independent private)
  [left;overlap;right] [right;overlap;left].     (* Some (left,overlap) *)
```

[verify](Certificates.v) checks every move against the current word and
checks the entire resulting word. The index selects the left member of a
pair. An out-of-range move fails. [diagnose](Differences.v) returns a
dependent pair whose filtered lists disagree. A self-pair witnesses a
count mismatch. These certificates concern words. A difference between
two particular paths alone cannot distinguish two families.

## State and joint behavior

A [block](Memory.v) has an object instance (space, identity, generation),
a natural byte offset and a nonempty byte sequence. `separate_spec` proves
that the half-open interval test is equivalent to absence of a shared byte.
A transfer reads its recorded input bytes in the pre-state and commits its
writes in list order. The last covering block wins at each byte.

Only distinct successful transfers on explicitly licensed instances may
cross. The test covers every primary and auxiliary block. Reads may overlap.
A write intersecting any read or write of the other operation blocks the
swap, including equal-value stores. All barriers preserve their position
relative to every event. The empty policy gives literal trace equality.

[step_diamond](Replay.v) constructs the opposite execution order with the
same endpoint. The proof uses the read frame property and disjoint writes.
`compare_replay` lifts the result through arbitrary prefixes, continuations
and nondeterministic external steps. It holds for every initial and final
state, including the entire private memory, environment and termination
reason. Faults and returns stop replay.

[behavior](Behaviors.v) uses one path witness for both the observed word
modulo swaps and the final state. `family_sound` preserves this joint set
even if some listed paths cannot run. For nonempty families where every
word has a terminating replay, `decide_exact` proves the converse as well.
A family containing infeasible words can have unmatched words that contribute
no behavior, which explains the feasibility premise.

## Obligations at the machine boundary

The results are exact for this finite observation contract. The following
facts must come from a separate model or proof when using machine traces.

* Both sides must share an input, initial logical state, label interpretation,
  external relation and policy. The policy must license only exclusive
  instances where disjoint effects may be observed modulo reordering.
* Aliases must name the same backing bytes. Reallocation must refresh the
  generation. Establish address resolution, arithmetic, permissions, bounds,
  byte order and actual success before constructing transfers. Supply all
  dependencies, including private register values, indices, control guards,
  initialization and metadata. A failed or partially committed operation is
  a barrier. The external relation specifies its actual state change and
  must validate the recorded payload, including helper effects.
* `Complete` is a claim by the caller. Establish feasible paths and coverage
  of all executions separately for each legal input. Use `Pending` for
  unresolved inputs, unsupported behavior or exhausted resources. Infinite
  executions and symbolic address reasoning require additional proofs.
* The checker keeps private events and their exact values. Quotienting out
  implementation-specific private activity, merging stores or weakening
  observation order would require a separate refinement proof. This model
  establishes no correspondence with an ISA adapter or a Rust extractor.
