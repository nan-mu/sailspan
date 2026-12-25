# Discovering ordered tree relations

Use the same manifest as `compare`. The Rust entry point is
`tree_verification::paired::discovery::discover`. It consumes the two
completed observation indices and their shared input contract.

```sh
sailspan discover pair.json > discovery.json
sailspan replay-discover pair.json discovery.json
```

A `Conditional` report includes one complete relation in
`result.family.example`. Save that array as an edges file to run
[`fixed-joint`](paired.md) separately. The discovery process already runs
that check in a fresh solver and stores its result in `family.verification`.

## What the answer means

The target is the strict ordered relation defined by `fixed-joint`.
Every position, including the initial context and finish, requires its
left and right roles to be related. Every selected edge must also pass
the visit-rank checks in that same pair of complete histories. Extra
edges can identify equal visits within one uninterrupted run of ordinary
reads. The [same assumptions](paired.md) about complete enumeration,
visible writes, successful accesses and isolation apply. The checker
does not infer host isolation, authorize independent exchanges, group
narrow accesses or change the original tree counts.

* `Conditional` means there is at least one covering relation on the
  entire shared domain.
* `NoOrderedCover` means no such relation exists within this projection.
  This can happen even when every input taken separately has a match.
  It does not establish a program difference under other projections.
* `Review` has no solution family. Inspect `reason` for an incomplete
  directory, observable unresolved private choice, solver failure or a
  resource bound. Never count an unresolved tree as a difference.

The candidate array enumerates all cross-program pairs with the same
kind and ordinal. `directories` lists the two original sets of roles.
`unreachable` identifies roles with no feasible visit. Both sides absent
satisfies a visit test vacuously. The directory still includes those roles.
`visit_candidates` contains edge indices whose visit-word sets agree in
both directions at each input. This necessary test preserves useful local
information when a different role lacks a peer. It does not establish
joint feasibility or writer correspondence.

## Reading the complete family

An edge set is a solution exactly when `Family::accepts` returns true.
The serialized form is a Boolean formula over candidate indices.

1. For every row of `cover`, select at least one of its edges. Rows follow
   the left directory and then the right. An empty row prevents coverage.
2. For each round, satisfy every obligation. Each identifies an active
   source terminal and a direction. Choose any one complete peer alternative
   whose required indices are all selected and forbidden indices all absent.
   Terminal IDs are canonical case numbers within their respective indices.
3. Use the same selection throughout. Peer histories may vary.

`supported` is the union of edges that occur in some accepted selection.
Two independent alternatives with identical output on each side can
admit either permutation while rejecting their union. Use `example`
for a single reproducible selection. The checker prefers smaller edge
indices when both choices are possible. It never uses that preference
to exclude other solutions.

## Algorithm and replay

Let M be the vector of edge selectors and u a legal shared input. Bad(M,u)
holds if, in either direction, some enabled terminal has no enabled peer
with matching ordered payloads and all selected edge requirements. One
peer must satisfy the whole conjunction. The answer is

```text
Cover(M) ∧ ¬∃u. Bad(M,u)
```

The implementation uses [Tsukada and Unno, PLDI 2024, §2.2, Algorithm 1](https://www.riec.tohoku.ac.jp/~unno/papers/pldi2024.pdf#page=4)
to project the failures. Starting with A = Cover, query A ∧ Bad. For
a satisfying model, substitute its input u* while keeping every edge
selector free. Intersect A with ¬Bad(M,u*). This is the finite-domain
[value substitution described in CAV 2026 §3.4](https://link.springer.com/chapter/10.1007/978-3-032-32526-6_4).
It removes the current failed selection and cannot remove a global
solution. With n selectors there can be at most 2^n successful refinements.
The procedure checks exhaustion and then checks satisfiability of A
separately. Each supported edge e is tested using A ∧ e.

Replay uses the recorded total input assignments, including pins. It
checks each assignment against the original domain, proves the projected
formula equivalent to the success condition at that input for all
selectors, and removes the binding before the next query. It repeats the
final unrestricted exhaustion check and compares the rebuilt evidence and
artifacts. Different counterexample orders can encode the same family.

Search limits include 4,096 candidate edges, 1,024 projection rounds,
separate million-unit budgets for history and visit comparisons, and
two million units for the projected alternatives. The existing fixed
checker has a separate verification budget. Limits produce `Review`.

[Discovery.v](../../proof/stage2/Discovery.v) proves projection equivalence,
exact membership after exhaustion and strict progress on a finite catalogue.
These results assume the local predicates and legal input domain. They
do not verify the Rust importer, solver or completeness of the producer.

```sh
(cd proof/stage2 && rocq compile -q Discovery.v && rocq check -silent Discovery)
cargo test --locked --test tree_verification discovery::
cargo test --locked --test artifact_replay discover_native
```
