# External effect equivalence

Use the same two-program job as `compare`. The commands are opt-in.

```sh
sailspan effects JOB.json > report.json
sailspan replay-effects JOB.json report.json
sailspan effects JOB.json --isolated-map --partition-writes > isolated.json
sailspan replay-effects JOB.json isolated.json --isolated-map --partition-writes
```

The report records three assumptions in `result.requires`.

- isolated single invocation with exclusive ordinary packet buffer
- pure in-bounds packet reads and validated immutable XDP data/data_end reads are unobservable
- complete modeled histories with no concurrent modification or hidden side effects

The checker proves packet bounds and validates each context slice against its
own entry layout. Immutable reads may repeat or follow packet operations.
Their computed values still affect guards, writes and barrier payloads.
`erased[0]` and `erased[1]` count reads and folded writes across active
left and right histories. Shared prefixes count once per history.

By default helper calls, map lookups, map reads and writes, nonzero-ordinal packet
accesses and finish are ordered barriers. Each pair must agree on the role,
ordinal, full logical payload and packet contents at every barrier. The last
write to each byte wins. Unwritten bytes come from the same entry packet.
For example, two adjacent byte stores can replace a little-endian halfword
store. Moving a store past a lookup can change the packet seen there.

- **Equivalent** means that for every legal input, each active history on
  either side has some matching active history on the other.
- **Different** gives a total input and an active source terminal with no
  matching peer. The witness illustrates the mismatch with the first active
  peer. Each barrier's sparse packet summary lists cumulative written bytes.
  Missing offsets use `inputs[witness.input_index].packet_N`.
- **Review** gives the failed premise. Examples include reachable faults or
  unfinished paths, unsupported provenance, unproved bounds or context slices,
  private-symbol dependence, an unresolved write location or width,
  solver uncertainty and comparison budget exhaustion.

## Isolated map values

`--isolated-map` is a separate host attestation for one invocation. The
caller guarantees exclusive storage, no hidden observer or concurrent
modification, stable membership, pure successful reads and a single live
lookup pointer. A shared map or an escaped pointer requires the strict
comparison. The checker cannot infer these host facts from matching outputs.
In Rust, pass `Options` independently to `analyze_with` and `replay_with`.
An incomplete `MapIsolation` grant yields `Review`. Replay never takes
authority from the saved report.

The model supports one array or hash map with 4- or 8-byte values. Each
lookup retains its request, optional public packet-key read and result.
The checker proves the helper, map ID, key and hit bit against the legal
input slots. A symbolic business key is allowed when membership determines
one live slot per input. The next helper revokes the previous pointer.
A miss stays visible and grants no access. An access following a miss,
an unbound key, unsupported helper, ordered map access, changing byte
offset or width, or out-of-bounds interval yields `Review`.

On each complete history ordinary reads must equal the selected entry bytes
with all earlier writes applied. Each store updates the corresponding
little-endian bytes in every prior view of the same key. Every retained
barrier observes all previously selected slots and the packet. Unselected
slots still have their entry values. A later overwrite cannot hide an earlier
visible difference. A `MapByte` witness identifies the barrier, map, key,
offset and two values. `map_refinement.histories` retains original case
chains, barrier positions, lookup grants and access intervals. Missing
`map_reads` or `folded_map_writes` counters mean zero.

## Finite packet write locations

`--partition-writes` enumerates the joint tuple of all packet store case
IDs, offsets and widths on each terminal guard. A model proposes a tuple.
The checker removes exactly that tuple and continues until the remainder
is unsatisfiable. Each piece retains the full original guard. Replay
reconstructs the sorted `packet_partitions` and selects the unique active
piece for a pinned witness. A 65th feasible tuple on one history, an
unproved bound, or an inconclusive query yields `Review`. This option
does not specialize a map access on a packet partition. Erasure counts
still count each active terminal history once.

## Replaying evidence

Replay rebuilds both inferences, checks the entire evidence envelope and
recomputes the report. For a difference it also pins the input and checks
every active peer concretely. Success prints `{"checked":true,"verdict":"Equivalent"}`
or the corresponding `Different` receipt. Review reports cannot be replayed.

The main CLI pins packet length. The Rust API accepts a range through
`InputContract`. The [pinned archive](validation.md) supports both domains.
Set `HOST` to the read-only archive root and `OUT` to a fresh directory.
The extra flag writes two separate reports so the strict evidence survives.
The negative control substitutes only the independently authenticated
left ELF and requires equal input domains.

```sh
set -e
export RUST_MIN_STACK=33554432
cargo build --locked --release --example stage2_archive
probe="${CARGO_TARGET_DIR:-target}/release/examples/stage2_archive"
for name in $("$probe" --list-range); do
    "$probe" --effects "$HOST" "$name" "$OUT/fixed" --also-isolated-map
    "$probe" --effects "$HOST" "$name" "$OUT/range" --also-isolated-map --range
done
for mode in ebpf jit llvm-aot; do
    "$probe" --effects "$HOST" "case_swap-$mode" "$OUT/negative" \
        --left case_mark-ebpf --range --also-isolated-map
done
"$probe" --effects "$HOST" firewall-jit "$OUT/range" --range --also-isolated-map --replay
SAILSPAN_STAGE2_HOST="$HOST" SAILSPAN_STAGE2_EFFECTS="$OUT" \
    cargo test --locked --release --example stage2_archive effects::tests::replay_ \
    -- --ignored --nocapture --test-threads=1
```

The last command rebuilds all 33 comparisons in a separate process,
checks both reports for each pair and rejects altered fixture and result
fields in memory. SHA-256 identifies the exact file. A digest alone gives
no evidence of semantic validity.

[Effects](../../proof/stage2/Effects.v), [MapEffects](../../proof/stage2/MapEffects.v),
[WritePartitions](../../proof/stage2/WritePartitions.v) and
[PacketTransfers](../../proof/stage2/PacketTransfers.v) prove the abstract
byte, authorization, barrier, grouping and coverage rules. The original
machine loading and Sail execution, complete forest extraction, SMT
translation and solver decisions remain trusted implementation steps.
