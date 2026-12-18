# Specializing a local transition at a program point

This development proves both inclusions for a compiler from finite, deterministic
instruction bodies to guarded directions. The compiler has no concrete input.
Every application binds the operands of the current visit. Locations may hold
registers, metadata or memory values. Multiple initial states and hidden
environment choices can be represented in the entry relation.

## Semantics

`Machine.v` gives an independent operational semantics. An instruction body
contains assignments, ordered observations and conditional transfers. A read
sees the state at the time of the operation. A terminal value can encode
another PC, a return or a fault. Expressions use total typed operations on
their explicit operands.

`Expressions.v` substitutes an expression for each read. A profile optionally
specializes some locations to constants. The required read set conservatively
unions the branches and removes a location from the suffix's requirements at
a write. Reads on the right-hand side still see the old value.

`LocalCompiler.v` computes one row per control direction. A row contains a
guard, ordered writes, ordered observation expressions and the destination.
All expressions refer to the same entry assignment. Writes are committed in
order over the actual input state. For a body `c`, profile `p` and state `s`,
`prepared_exact` proves

```text
fits p s (reads c)  ->
  interpret s s (prepare c p) = [execute c s]
```

The two states in `interpret` coincide at entry. During the induction the
first remains fixed and the second includes the writes already committed.
This distinction prevents a compiled second increment from reading the
first increment twice. The singleton list gives soundness, completeness and
unique direction selection, even if two directions would have equal results.

## What can be omitted and what must be retained

* `Support.v` proves that agreement on the required operands preserves the
  segment observations, destination, ordered write locations and final values
  of written locations. The sparse update preserves the actual other cells.
  Equal-value writes and repeated writes survive. Equality of the local reads
  alone cannot identify the whole successor state.
* `Prefixes.v` defines a separate occurrence semantics that stops at an event.
  Compiling the cut preserves the ordered prefix, exact state and event, or
  its absence. Specialization checks need only the prefix's read set.
  Conditions tested after the event cannot constrain this query.
* `GuardPartition.v` gives an executable test for a hole or overlap. Under
  independent private assignments, universal uniqueness forces each guard's
  truth to be independent of its own private assignment. Testing a single
  shared private choice can miss both a hole and an overlap. A partition
  certificate alone has no implication for the update expressions.
* `Hybrid.v` checks the profile on every visit and runs the original body if
  the check fails or a site has no profile. The resulting logs are equal for
  every finite budget, including faults, missing code and cutoffs. Completed
  behaviors agree under an arbitrary common projection. The two runs also
  agree on having a continuation at every finite depth. One cutoff alone
  cannot prove this last property.

## Examples and trust boundary

`Examples.v` includes a six-site loop with a 32-bit modular return. It retires
ten instructions and yields `(x + 3) mod 2^32` for every parameter. Ignoring
a stale zero precondition on the increment makes the same run hit its budget.
Other examples cover a request before failure, discarded parameters,
a wrong source slot, wraparound and a broken update with a perfect partition.

The compiler assumes explicit locations and total primitive operations.
It does not model Sail decoding, register alias resolution, the coverage of
an Isla trace, a concrete SMT translation or Rust. A real producer must
establish those correspondences, including the profile for hidden state
and the completeness of the observed effects. The model has no fresh
nondeterminism within a step. The independent private guard result is a
separate test of the quantifiers. It does not remove arbitrary private
choices from output values.

Run `proof/local-specialization/check.sh` with Rocq 9.2 and its standard
library. It compiles all eight modules in a fresh directory, checks the
assumptions of every named result and audits dependencies recursively.
