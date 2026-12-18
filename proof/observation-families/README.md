# Observation families and semantic cuts

Can a single store implement several stores? In this model it can, if the
contract observes the same reads, snapshots, faults and final state.
For example, [layout_equivalent](Programs.v) compares these finite programs
for distinct logical keys K and J.

| One store | Descending byte stores |
| --- | --- |
| Write the whole payload to K | Write a private bit to J |
| Snapshot K | Write K one byte at a time from high to low address |
| Write a private bit to J | Snapshot J |
| Snapshot J | Snapshot K |

The two programs encode the bit oppositely. For every permitted initial
state, each complete outcome of either program occurs on the other side.
The theorem requires a writable, healthy K and a payload entirely within K.
J may even have a local fault. [layout_witness](Examples.v) constructs a
common outcome. The ordinary Sailspan ordered-access contract can distinguish
these programs. This directory defines a separate mathematical contract.

## What is observed

[Families.v](Families.v) defines `run` by executing the original list of
operations in order under a step relation. A step may be disabled or
nondeterministic. It emits zero or one value. The raw trace retains the
emitting operation. `joint` observes the ordered values per family and
the entire terminal store, pointwise, all from **one** finite run. It
forgets silent steps, emitter identities and interleaving between families.
A contract that observes such information must retain it explicitly.

In [Bytes.v](Bytes.v), a logical key names one exclusive finite byte array
and a sticky failure bit. `Load` reports key, offset and byte. `Mark` reports
key, label and the entire current array. A failed access reports key,
starting offset and committed bytes, then freezes that key. Other keys
can continue. Successful stores are silent. `Conditional` tests whether
the first byte of another key exists and is nonzero. The test is internal
but contributes a control dependency. The fixed environment supplies
write permissions. `run_execute` proves the executable interpreter agrees
with the relational semantics.

## Proof structure

1. **Group before matching.** Use one universe containing the potential
   operations of both sides, across all choices. `grouping_iff` says an
   ownership assignment exists for given tags exactly when tags agree
   along every chain of shared mutable cells. This conservative rule
   includes read/read contact. Shared immutable inputs can live outside
   the store. [Partition.v](Partition.v) computes the partition of keys
   by merging each conditional's target and guard. `partition_covers`,
   `finest` and `covers_iff` establish the finest partition for these
   declared contacts. `classified` applies it to any path in the universe.
2. **Prove independence.** The step must preserve cells outside its writes.
   Agreement on reads must allow replay with the same output and new
   written values, including enabledness. `byte_footprints` proves both.
   `local_from_footprints` derives family locality. Under locality, `factor`
   proves a joint run exists iff each projected list realizes its own log
   and part of the terminal store. `assemble` constructs the run in the
   original order by induction. `distinct_keys` follows for operations
   without a cross-key guard.
3. **Match cuts inside each family.** [Segments.v](Segments.v) gives a
   directional `segment` rule with entry and exit state relations. `silent`
   uses a common specification for stretches with no emissions.
   `synchronize` matches a single transition and its output. `compose`
   joins adjacent proofs through a shared intermediate invariant.
   `family_refinement` lifts these per-family proofs to inclusion of joint
   outcomes. It fixes the same environment and initial store and requires
   one admissible target witness per admissible source witness **before**
   quantifying over families. This is a sufficient matching rule.
4. **Change count, order and position.** A whole store checks its entire
   range once and replaces a slice. Each byte store checks its own range.
   `width_change` proves all directions between a whole store, ascending
   stores and descending stores, for arbitrary payloads at natural-number
   offsets. It requires permission, no prior failure, an in-bounds range
   and no intervening operations. `width_at_cut` appends a snapshot.
   `move_tail` also permits a load of the newly written first byte before
   the remaining bytes are written. The load sees the same value in both
   runs, even when their arrays differ at that cut.

[Examples.v](Examples.v) checks the limits by computation and proof.

- Reading the second byte between stores sees the old byte. A snapshot
  sees a partial update unavailable on either side of the whole store.
- On a one-byte object, a two-byte store fails before writing. Its split
  version commits the first byte before failing on the second.
- Writing a guard can enable a store to a different key. Grouping only
  by the target fails and changing the order changes the outcome.
- Equal and opposite pairs of private bits have identical single-key
  marginals and different joint outcomes. The same problem occurs at
  successive cuts of one key, even when a reset equalizes final memory.

## Scope for a machine refinement

Applications must prove coverage and feasibility of the paths, termination
where required, and correspondence of actual steps and observations.
Resolve aliases, key identity, address arithmetic, layout, byte order,
permissions, lifetimes, concurrency and atomicity. Include all data,
address, control and fault dependencies, including hidden registers and
effects of helpers. A global halt, ordered external effects or a shared
stateful environment may force a common family or additional cuts.
State that persists across private choices must be carried by the same
witness or modeled in the store. No ISA, Sail extraction, verifier change
or machine-code claim is included.

## Reproduce

Use Rocq 9.2 with Stdlib. From the repository root, run the following
to check only committed sources.

```sh
(
  set -eu
  work=$(mktemp -d)
  trap 'rm -rf "$work"' EXIT
  git archive -o "$work/proof.tar" HEAD -- proof/observation-families
  tar -xf "$work/proof.tar" -C "$work"
  "$work/proof/observation-families/check.sh"
)
```

[check.sh](check.sh) builds in a fresh directory, checks `Print Assumptions`
for every named lemma, theorem and example, then runs recursive
`rocqchk -silent -o` on all modules and checks the kernel summary.
