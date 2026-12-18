# Finite reads of private arrays

Run `proof/finite-reads/check.sh` with Rocq 9.2 and the Stdlib. It builds
all four modules in a temporary directory, recursively checks their compiled
proofs and dependencies with `rocq check -o`, and requires an empty axiom list.

## Exact elimination

In [Reconstruction.v](Reconstruction.v), fix one assignment `rho` to all
branch variables, including proposed read results. Each occurrence `r`
specifies an array identity, a symbolic index and a proposed value. Both
expressions use that same assignment. For the finite list of occurrences,
`finite_reads_iff` proves

```text
(∃ m, ∀ r in reads, m(owner r, index r rho) = result r rho)
  ↔
(∀ r,s in reads, owner r = owner s ∧ index r rho = index s rho
                  → result r rho = result s rho).
```

Array identities and addresses have decidable equality. A default value
witnesses a nonempty value type. Values need no equality test. The witness
`rebuild` starts with the constant default function and applies stores in
list order. `replay_realizes` allows any initial function, and
`replay_untouched` preserves its values off the listed keys.

[ReadOverWrite.v](ReadOverWrite.v) evaluates a list of symbolic writes per
select. `read_over_write` proves that the latest matching write wins.
`reduced_iff` checks the predicted result against that write on a hit and
applies base consistency only to misses. Thus two reads separated by a
matching store can legitimately differ.

## Observable behavior and polarity

[Observations.v](Observations.v) uses explicit equations binding the ordered
select results to their proposed values. The observer takes the public
input, scalar assignment and read results. It has no private memory argument.
`witness_observation` preserves the entire record, including the guard,
ordered event list and termination value. `branch_exact` preserves every
possible trace for each input. For each direction, `residual_exact` rewrites
both sides of

```text
∃ x t, (∃ rhoA mA, A(x,t,rhoA,mA)) ∧ ¬(∃ rhoB mB, B(x,t,rhoB,mB)).
```

The branches share the public input and trace. Each has its own private
assignment and arrays. `bidirectional_exact` combines both directions.

Dropping consistency enlarges the set of behaviors. `free_unsat_sound`
and `free_residual_unsat` justify an UNSAT shortcut at positive polarity.
[Counterexamples.v](Counterexamples.v) exhibits a spurious SAT assignment,
a genuine residual lost by relaxing the negated side, rejection caused by
merging array identities, and distinguishable whole arrays with identical
listed reads. Applying the theorem to a program requires accounting for
every observation of its private arrays.
