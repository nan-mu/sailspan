# Checking complete observation histories

[Discover all ordered relations](discovery.md) with `sailspan discover pair.json`
when an explicit edges file is unavailable.

Use the same two-image manifest as `compare`. These checks leave the original
tree reports and rates unchanged.

```sh
sailspan groups pair.json > groups.json
sailspan replay-groups pair.json groups.json
sailspan groups pair.json --packet-bytes --isolated-map > bytes.json
sailspan replay-groups pair.json bytes.json --packet-bytes --isolated-map
sailspan fixed-joint pair.json edges.json > fixed.json
sailspan replay-fixed-joint pair.json edges.json fixed.json
```

Both commands return `Conditional` on success. Check `result.requires` against
the environment. `Review` covers unsupported inputs, missing coverage, a failed
search, exhaustion of the 250,000-unit search budget or an inconclusive solver.
It supplies no proof of a difference. Only `Conditional` reports can be replayed.

## Which relation is checked?

`fixed-joint` takes one relation for the whole input domain. Each edge in
`edges.json` is a pair of original observation roles, left first. For example,
two programs with only a finish observation might use this file.

```json
[
  [{"pc":8,"ordinal":0,"kind":"finish"},{"pc":120,"ordinal":0,"kind":"finish"}]
]
```

Cover every delivered role, including finish. Each pair of histories must
agree in order, role and payload with an edge for every position. Each
additional edge must relate equal sequences of visits, using the same rank
on both sides. This permits shared reads within one uninterrupted run of
ordinary reads of the same kind. A write, helper or other barrier ends the
run, even if that write restores the same value. Thus every matched byte
has the same last visible writer or both reads see the entry state.
This conservative check does not search for a relation or reorder events.

`groups` searches for a plan per pair of histories and input. A single wide
read can match a wide peer by identity and a second peer by splitting.
The checker first verifies the complete initial XDP data and data_end
fields against each native layout when present. It keeps their references
and consumes the remaining word in contiguous blocks.

| Block | Native occurrences | Predicate |
| --- | --- | --- |
| Keep | 1 and 1 | Same kind, ordinal and complete logical payload, including the final action |
| Packet16 | 1 and 2, either direction | Exclusive in-bounds two-byte packet read and two ascending byte reads, little endian |
| Counter32 | 2 and 8, either direction | A successful lookup immediately followed by a four-byte read and wrapping increment store, versus four reads then four writes |

The counter specialization checks the helper, map, live input slot, key,
offsets and value. It requires a four-byte map value and no earlier map
store. All grouped accesses must be ordinary, successful and isolated.
Intermediate stores must be invisible. These are conditions on the host.
The certificate retains each original occurrence. A byte's position in a
split block selects the corresponding byte in the wide event. Preserving
the order of all expanded byte actions preserves the last visible writer
under these conditions. Source and build provenance need separate evidence.

## Ordered byte groups

Either flag opts into `ordered-contiguous-groups-v2`. Select the same
flags during replay. The default v1 grouping keeps its original alphabet.
[Joint v6](matching-with-swaps.md#v6-transfers) checks these transfers
under independent exchanges. The ordered Rust entry point is
`paired::analyze_with` with `GroupOptions`.

* `--packet-bytes` permits an exclusive packet load or store of 2, 4 or
  8 bytes to match that many ascending single-byte transfers. Two-byte
  reads retain the `Packet16` name.
* `--isolated-map` uses the [map grant and source checks](effects.md)
  on each complete history. `MapBytes` replaces the counter specialization
  with matching read or write blocks at the same logical key. The same
  rule handles later updates, partial-width stores and arbitrary values.

Each wide event and every narrow event must be consumed once. The
checker compares every offset, width and little-endian value under
the same input, with no intervening event in a block. This is a stronger
order requirement than the isolated effects comparison. See
[PacketTransfers.v](../../proof/stage2/PacketTransfers.v) for the expansion
and [MapEffects.v](../../proof/stage2/MapEffects.v) for slot validity.

## Coverage and replay

The Rust APIs `tree_verification::paired::{analyze, analyze_with, analyze_fixed}` consume
completed observation indices. Every active finish defines an entire
history via its predecessor references. The producer must supply all legal
alternatives. Equality of a parent guard with the union of child guards
cannot detect an omitted overlapping alternative. The importer rejects
unresolved private dependencies and pending directories.

For each source history prove that its guard implies the disjunction of
complete compatible target histories. Repeat in the other direction on the
same relation. This uses the forward witness obligations of
[Antonopoulos et al., POPL 2023, Theorem 7.1](https://www.cs.yale.edu/homes/antonopoulos-timos/POPL-2023.pdf#page=16).
The finite product specializes the preimage construction of
[Chen et al., POPL 2019, Proposition 4.6](https://chentaolue.github.io/pub-papers/popl19.pdf#page=14).
A cell stores the disjunction of predicates reaching its two offsets.
Only consuming both words through finish accepts. Every local test uses
the original prefixes, so merging paths at the same cell retains the
lookup evidence. The two directions share each computed pair predicate.

`result.terminals` lists original case IDs in execution order on each
side. Index `result.cases` with those IDs to recover roles. Each entry
in `result.pairs` names the two terminal IDs. Its edges start at zero-based
offsets in the original chains. Each edge lies on some accepting path.
Edges can require different inputs. Replay reconstructs all predicates and
both coverage checks from the artifacts and compares the entire report.

[Paired.v](../../proof/stage2/Paired.v) proves the finite product recurrence
and two coverage directions for given local predicates. The Rust importer,
SMT encoding, and host isolation assumptions remain outside that theorem.

```sh
(cd proof/stage2 && rocq compile -q Paired.v && rocq check -silent Paired)
RUST_MIN_STACK=33554432 cargo test --locked --test tree_verification --test artifact_replay --test native_comparison
```
