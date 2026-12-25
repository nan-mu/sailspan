# From Stage 1 observations to Stage 2 comparisons

[EndToEnd.v](EndToEnd.v) connects the two proof stages.
[ClosedPrograms.v](ClosedPrograms.v) and [CrossIsaWitness.v](CrossIsaWitness.v)
instantiate the results with [the handwritten Route B ISA subset](../sail-model/README.md).
Run either command from the repository root with Rocq 9.2 and Stdlib on the path.

```sh
./proof/end-to-end/check.sh
cargo test --locked --test end_to_end_proofs -- --include-ignored
```

[check.sh](check.sh) builds both stages, their five supporting libraries and
`SailspanModel` in a fresh directory. It checks the source audits and generates a separate
`Print Assumptions` audit of every named theorem, lemma, corollary and example.
Every response must be `Closed under the global context`. One
`rocq check -silent` invocation checks all libraries together.

## Proof dependencies

```text
SailArch.step ─► ExecPrefix ─► cuts_sound / cuts_complete ───────────┐
                                                                  │
ClosedImage ─┐                                                    │
RouteBRun ───┴► ForwardRun ─► Stage1Main.stage1_exact_equivalence  │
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

## Closed programs

The root work item ranges over all legal architectural inputs. A program
cannot close while any such input would require a pending frontier.
[ClosedForest.v](../sail-model/ClosedForest.v) expands a fixed image from
entry with a direct reference dispatcher. Each image proves support through
its terminal step on the entire stated domain. `ebpf_complete` and
`rv32_complete` witness actual runs with no work or pending frontier left.
`ebpf_ready` and `rv32_ready` use the original `ready` definition and
`replay_faithful`. `both_ready_with_histories` exhibits active inputs and
histories. The packet fault also has a closed witness with its earlier
context read intact.

The smaller `RouteBOp` examples in [EndToEnd.v](EndToEnd.v) still exercise
a lookup, a silent solver split and finish. Their cuts have depths 2 and 5.
Lookup payload zero denotes a miss and payload one denotes a hit at slot
zero. Relocation preserves effects. The action mutation changes 1 to 3 on
the false arm.

## Cross-ISA packet comparison

[PacketCopy.v](../sail-model/PacketCopy.v) executes canonical instruction
words. The common input is any legal backing memory in the demo layout
with at least eight packet bytes. Each program reads the data pointer from
the context, reads the first little-endian packet word and returns that
word. `packet_raw_rows` identifies the exact rows produced from the guarded
leaves, including the two reads, source PCs, original words and all stores.
The RV32 word-copy history has event PCs 0, 4, 8 and 12.

| Comparison against eBPF's four-byte store at offset 4 | Exact strict-effect result |
| --- | --- |
| RV32 `sw a0,4(a1)` | `cross_isa_word_equiv` proves both directions for every input. |
| RV32 `sh a0,4(a1)` then `sh zero,6(a1)` | Equivalent exactly when bytes 2 and 3 of the first word are zero. |
| RV32 `sh a0,4(a1)` then `sh a0,6(a1)` | Equivalent exactly when bytes 2 and 3 equal bytes 0 and 1, respectively. |

`split_decision` proves the two exact conditions above. The separate
`consecutive_stores` refinement uses increasing little-endian addresses and
no intervening barrier. It gives no permission to merge separate accesses
in the whole-event comparison. `packet_projection_total` checks the decoder
on every native history. Only pure reads project to `Effects.Read`. The
finish barrier's unique payload equals the full binary `OutFinish` action.
The raw observation histories remain available for replay.

`cross_isa_split_diff` witnesses a byte mismatch at offset 6 or 7 against
every peer with the same action. `concrete_cross_isa_replay` gives two
nonempty cases with actions 1 and 2 and differences at byte 6.
`split_replay_matrix` runs seven inputs, including high-bit values and a
repeated halfword where the changed instruction happens to agree.

## Remaining trust boundary

The kernel checks these Rocq models and their reference replay forests.
The Route B translation is handwritten and covers a closed subset of each
ISA. It supplies no official Sail Coq export or full-ISA correspondence.
The pinned builds use the `*-bridge.sail` ABIs and Rust arrival binding.
The legacy `*-environment.sail` files serve as references for modeled
operations. See [the source map](../sail-model/README.md#source-map).

For a real artifact, establish machine/source and build provenance, loader
binding, decoder and Sail/Jib simulation, Rust and `isla-lib` execution,
Z3 answers and certificate production. The runtime extractor still owes
the `faithful` edge, index, legal-domain and terminal coverage proofs.
The concrete packet results instantiate strict effects. Isolated maps,
joint plans and private chunks retain the separate hypotheses above.
