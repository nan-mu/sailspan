# From Stage 1 observations to Stage 2 comparisons

[EndToEnd.v](EndToEnd.v) imports both proof libraries. Run either command
from the repository root with Rocq 9.2 and Stdlib on the path.

```sh
./proof/end-to-end/check.sh
cargo test --locked --test end_to_end_proofs -- --ignored
```

[check.sh](check.sh) builds both stages and their five supporting libraries
in a fresh directory. It checks the source audits and generates a separate
`Print Assumptions` audit of every named theorem, lemma, corollary and example.
Every response must be `Closed under the global context`. One
`rocq check -silent` invocation checks all libraries together.

## Proof dependencies

```text
SailArch.step ─► ExecPrefix ─► cuts_sound / cuts_complete ───────────┐
                                                                  │
RouteBRun ─► ForwardRun ─► Stage1Main.stage1_exact_equivalence     │
                │                   │                              │
                │            B_P ↔ O_P at guarded leaves           │
                │                   ▼                              ▼
                │          ExtractionBridge.exact_histories + faithful edges
                │                   │
                │          end_to_end_extraction_equivalence
                │                   ├─ Effects ─► strict equivalence / witness
                │                   ├─ MapEffects ─► isolated barrier bytes
                │                   ├─ Coverage + Shared ─► whole-event plans
                │                   └─ JointV6 + JointV6Supply ─► shared peer
                │
                └─ forward_frontier_coverage + SuffixInvariance
                               └─ frontier_exact + PrivateChunks ─► local coverage
```

For each legal input, `native P u` is exactly `SailStep.O_P` at the program's
input. Each native step records its choice, then emits its occurrences in
order, including any before a fault. A confirmed terminal must match a
guarded Stage 1 leaf. The proof derives terminal coverage from Stage 1.
`original_references` recovers indexed, non-repeated references at the
original cuts. The result concerns finite finish and fault histories.
It does not assert termination or that every possible directory lookup is live.

## Instantiation obligations

- **Inputs and extraction.** Supply the common legal domain and both input
  adapters. Each complete run starts at entry and empties work and pending.
  Check both directions of each local edge, including its path, label and
  index. `replay_faithful` supplies one constructive implementation.
  Decision lists must enumerate the active projections exactly.
  `rows_from_leaves_exact` derives them from decidable leaf guards.
- **Effects.** Supply a common entry memory and faithful event decoders.
  Only validated pure reads can disappear. Labels must preserve role and
  logical payload. The strict test adds a final barrier, compares the full
  outcome and proves equality at every address. A refutation gives an
  input history and an outcome or address mismatch against every peer.
- **Maps.** Supply a nonempty byte domain, stable slot resolution, injective
  outcome labels, and the external exclusive, single, stable grant.
  Both operation lists must pass lookup, access and read validation.
  The conclusion compares physical bytes at every retained barrier.
- **Joint plans.** Supply exact active directories, original case IDs,
  policy, edge and crossing tests, verified plans and a single selection.
  The residual obligation excludes a failing row at any input for every
  surviving selection. One peer carries the outcome, compatibility, byte
  sources, supply bounds and permutation without occurrence reuse.
- **Pending and private inputs.** The separate local theorem allows pending
  work after the worklist drains. A retained prefix needs a feasible terminal
  continuation and safe visit, write and order bounds for every such suffix.
  `changed_suffix_blocks` forces review on a changed local word or broken
  order. Require exact directory equality and realization, valid chunk size
  and an empty residual for every chunk on each side. The conclusion covers
  local words over all private valuations.

## Closed witnesses and trust boundary

Both concrete theorems construct `RouteBRun` executions from entry through
hash lookup, a silent solver split and finish. Their observation cuts have
depths 2 and 5. Moving both finish PCs preserves strict effects for every
input even though the recorded histories differ. Mutating the false arm
changes the action from 1 to 3 exactly when input bit 0 is false.
The all-false environment replays the counterexample.

The Rocq kernel checks the model and these witnesses. The external TCB
includes the pinned Sail and platform semantics, Sail/Jib to `SailArch`
correspondence, source/build/image provenance, loader and input binding,
Rust implementation and certificate production, Isla translation and Z3
answers. An actual artifact comparison still needs those correspondences
and the instantiation obligations above.
