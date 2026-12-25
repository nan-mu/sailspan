# Matching the five network programs

These 15 pairs compare five XDP ELFs with their eBPF, RV32 JIT and RV32
LLVM AOT images from [`libbpf-mcu@917cceb7`](provenance.md). The network
reader supports `match` v2–v6. The ledgers below record **v2**.
The [historical archive](historical.csv) also contains 24 zero-length
EXB2 comparisons that reach only the short exit. The separate [v1 EXB2
body checks](validation.md#two-different-input-sets) fix one 8,258-byte
known-answer request per pair. Neither EXB2 experiment covers the
network length range.

Assume one non-preempted invocation, an exclusive packet, at most one map
of up to 256 slots and independent [`TrustedOuterExits` justification](validation.md#fixture-identity)
for authorized returns. Only the caller can grant [`--isolated-map`](effects.md#isolated-map-values).

The [fixed-length ledger](network-fixed.csv) uses length 1 for `just_drop`
and 82 for the others. The [range ledger](network-range.csv) uses symbolic
lengths **0 through 1,518 inclusive** in one contract per pair. Both
experiments keep packet bytes, independent context fields and initial map
contents symbolic. Paths, observations and corresponding roles are
recomputed separately. Each range comparison uses one fixed selection of
tree pairs for every allowed length and input.

| Domain | Left terminal chains | Right terminal chains | Plans | Adjacent swaps | Packet16 | Counter32 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Historical | 213 | 216 | 216 | 519 | 3 | 2 |
| Range | 228 | 231 | 234 | 525 | 4 | 2 |

In each `match` experiment, 11 pairs cover both original directories. The other
four have original JIT width differences. All 15 have conditional
whole-event plans and [shared terminal witnesses](matching-with-swaps.md)
for the surviving tree relation. This last check keeps the original
differences. It does not turn a group of byte accesses into one tree.

## Matching and external effects

Default `match` uses `Counter32` for the first split increment. Its
conditional result assumes a successful lookup, isolated storage and no
observable intermediate stores even without a flag. With an explicit
isolation grant, [v6](matching-with-swaps.md#v6-transfers) instead uses
separate `MapBytes` read and write groups.

The [effects matrix](effects.md#archived-results) asks a different
question about visible barriers. For **each** length domain strict
`effects` yields 13 `Equivalent` and two `Different` results,
`firewall-jit` (6 vs 12 barriers) and `just_tx-jit` (5 vs 11).
`effects --isolated-map` yields 15/15 `Equivalent` under the host
guarantees. Neither result extends to concurrent observers or [newer
JIT revisions](provenance.md#independent-jit-oracle).

## Which paths were reached?

| Program | Historical paths | Additional range evidence |
| --- | --- | --- |
| `just_drop` | One drop, no packet or context access | The same single terminal for the entire length range |
| `firewall` | Non-IPv4 pass, IPv4 lookup miss and pass, hit with increment and drop | Below 14 bytes, pass without the EtherType read. With 14–33 bytes and IPv4, pass before reading the key |
| `just_tx` | Rejected headers pass. Accepted JTX1 reaches array key 17, increments the counter, exchanges the MACs and transmits | Below 74 bytes, pass before inspecting the header. The IP length and packet bound now vary together |
| `case_mark` | Failed header and marker checks pass. Success writes 1 at offset 77, writes the marker and checksum bytes, exchanges the MACs and transmits | Below 82 bytes, pass without packet accesses. Length-dependent header checks admit additional terminal pairings |
| `case_swap` | Same checks and transmit route, writing 2 at offset 77 | The same added short route and length-dependent pairings |

The array's fixed key 17 is in range for its 256 entries. There is no
observed array-miss path. The firewall's hash lookup has both outcomes.
Its public four-byte key read at offset 26 belongs to the packet and
retains its own role at the helper PC.

Count terminal references independently on each side. For example, the
range `case_mark-llvm-aot` has 25 left chains, 26 right chains and 27
feasible terminal pairs. In this report left terminal 17 pairs with
right terminal 20 at a sample of length 95 and with 19 at length 1,518.
The proof uses the guards of all plans, beyond these two samples.

## Original differences and grouping

| JIT pair | Left agreed / delivered | Right agreed / delivered | Remaining original roles |
| --- | ---: | ---: | --- |
| `case_mark` | 56 / 58 | 56 / 64 | Two context words versus eight byte reads |
| `case_swap` | 56 / 58 | 56 / 64 | Two context words versus eight byte reads |
| `firewall` | 4 / 9 | 4 / 22 | Context, two-byte EtherType read versus two bytes, counter read and store versus eight byte accesses |
| `just_tx` | 47 / 51 | 47 / 63 | Context and counter read and store versus eight byte accesses |

These fractions are the same in the two experiments. The ledgers list
each unmatched role as `kind@pc.ordinal`. The `actions` columns count
distinct terminal IDs by sampled action in aborted/drop/pass/transmit
order. The `cases` columns count original references, in context read,
packet read, packet write, helper call, lookup, map read, map write and
finish order. Shared prefixes occur once in these counts. The `rejected`
column counts rejected candidate edges. Only the two original directories
supply tree denominators.

These five programs also pass a stronger check. For every retained plan,
the pairs of original case IDs in the ordinary steps and equal-width
initial fields are exactly the selected alignment links. Every other ID
is in a split group, and each side consumes its full original chain once.
The split groups account for all 13 unmatched left roles and 50 unmatched
right roles across the four JIT pairs. This is a check of these fixtures.
General many-to-many read relations need not have this property.

| Domain | Direct links | Split context fields | Packet16 | Counter32 | Left events in plans | Right events in plans |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Historical | 3,438 | 140 | 3 | 2 | 3,585 | 4,020 |
| Range | 3,508 | 150 | 4 | 2 | 3,666 | 4,132 |

One direct link consumes one event per side. Each split context field
consumes one left event and four right events. A packet split consumes
one and two. An increment consumes two and eight. The totals count plan
uses of events, including shared prefixes.

The XDP field slices are checked against the native layouts before the
rest of the word is consumed. Every firewall plan reaching offset 12
uses the split-read rule in JIT mode. Only the two counter-update paths
use the split increment. The conditional claims require exclusive packet
access, isolated map storage, successful accesses, and no hidden observer
of the intermediate writes or dependency preventing the exchanges.

## Runtime and source evidence

For the historical lengths, the original [Stage 1 leaf report](https://github.com/nan-mu/sailspan/blob/9ea20a3/tools/qemu/results/leaf-report.json)
binds the indices, models, 216 input assignments and measured check files.
The offline cross-check visits all 772 right-hand canonical references.
Counting shared prefixes again on each path gives 4,020 right-hand events
and 3,585 left-hand events. For every run, the right-hand sites,
references, ordered prefixes and fields agree with the archived records.
It checks physical context pointers before removing their address values,
and checks projected helper arguments against the corresponding lookup.
The left histories are evaluated on the very same inputs. No new QEMU
execution or runtime measurement of the symbolic range is implied.

The pinned [917cceb7 sources](https://github.com/nan-mu/libbpf-mcu/tree/917cceb77ec0016820a0b0092916873111004022/experiments)
match the five archived C files. Check the source, BPF object, mode image
and layout against the program index and the machine fixture fingerprint.
The historical probe takes its left packet base and logical map ID from
the ELF binding (ID 12 for these maps). The range probe uses the explicit
manifest bindings on both sides, checking the entry, map symbol and shape
and using the common logical ID 1. The two contracts remain distinct.

Matching machine observations does not verify the compiler. In both
`case` programs, C assigns zero at offsets 74–76 after checking that those
bytes are already zero. The transmit samples show 19 packet writes in
every mode, at 0–11, 40–41 and 77–81. There are no separate machine stores
for those three source assignments. The ledger keeps the machine events.

As a negative control, compare the `case_mark` ELF against each
`case_swap` image. Both actions are TX. The first visit to the write at
offset 77 has values 1 and 2. The left PC is 608, and the right PCs are
608, 1,248 and 296 respectively. The tree witness and the all-peer byte
refutation are replayed independently of the positive ledger. Altering
the visit rank or byte value invalidates replay.

## Reproduce

Use the pinned [archive inputs and grants](validation.md), a new `OUT`
directory and the Stage 1 leaf bundle's `live` directory as `LEAF_LIVE`.

```sh
set -e
export RUST_MIN_STACK=33554432
cargo build --locked --release --example stage2_archive
probe=target/release/examples/stage2_archive
mkdir -p "$OUT/fixed" "$OUT/range"
for name in $("$probe" --list-range); do
  "$probe" "$HOST" "$name" "$OUT/fixed" > "$OUT/fixed/$name.ack"
  "$probe" "$HOST" "$name" "$OUT/range" --range > "$OUT/range/$name.ack"
done
"$probe" --network "$HOST" "$OUT/fixed" > "$OUT/network-fixed.csv"
"$probe" --network "$HOST" "$OUT/range" --range > "$OUT/network-range.csv"
"$probe" --network-runs "$HOST" "$OUT/fixed" "$LEAF_LIVE" > "$OUT/paths.csv"
"$probe" "$HOST" firewall-jit "$OUT/range" --range --replay
SAILSPAN_STAGE2_HOST="$HOST" cargo test --release --locked --example stage2_archive real_marker -- --ignored
```

The ledger checks the fixture metadata. V3 adds packet
plan construction and exclusions. V4 can apply those tests within
packet intervals separated by barriers. V5 can also report local
targets for an unresolved tree cover. V6 supports [general transfers](matching-with-swaps.md#v6-transfers).
For isolated map runs pass `--isolated-map` after the domain option and
before `--replay` on the archive probe. Supply the same grant after
`LIVE` for `--network-runs`. Ledgers with general transfers
append separate `packet_bytes` and `map_bytes` group counts.
Each version changes the report hash.
Use replay for semantic validation. The local path CSV includes both
terminal IDs, packet intervals as `offset+width`, lookup outcome and the
original input digest. Report hashes identify particular solver witnesses.
No raw inputs, executable images or trace files are bundled here.
