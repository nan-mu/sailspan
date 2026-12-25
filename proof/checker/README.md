# Checking a certificate for one input

[CertCheck.v](CertCheck.v) decides a finite relation between **two nonempty
lists of complete event words at the same concrete input**. The producer
supplies the words and a claim. The caller chooses the observation policy.
A rejected certificate establishes no verdict about the programs.

## Trust boundary

| Claim | What replay establishes | What still needs evidence or trust |
| --- | --- | --- |
| Valid word | Entry layout slices, bounds, read bytes, lookup results and live grants, unique occurrence IDs and one final `finish` or `out_fault` | Actual execution, guard feasibility, stack initialization and correspondence to the pinned source, machine and model are separate obligations. |
| `Equivalent` | Each supplied terminal in either direction has a peer with the same ordered labels and memory at **every** barrier | Complete directories of active terminals for this input. A producer could omit a row. |
| `Different` | One supplied source terminal is distinguished from **every** opposite row, with checked values at a specified label or byte, or unequal barrier counts | Reachability of that source and exhaustion of the opposite alternatives at this input. A single real input can refute a universal claim once these obligations are discharged. |
| `JointV6` | One set of checked edges covers both directories. Each edge has equal projections and a legal grouping of the original occurrences with paired byte sources. | Exclusive ordinary packet access, safe invisible intermediate operations and no hidden dependencies. Isolated map operations additionally require the host grant below. |
| Every input or every feasible path | Outside this certificate | A proof of exhaustive extraction and domain coverage, such as checked UNSAT proofs for the remainder, or continued trust in the producer, its SMT encoding and solver. |

**The trusted base for all-input coverage still includes `src/`, `isla-lib`
and Z3.** CertCheck checks finite event words, replay, witnesses and supplied
plans at one concrete input. It does not prove that all inputs were visited,
that all feasible terminals were supplied, or that a residual formula is
UNSAT. The Rocq route relies on the kernel, these definitions and the
interpretation of the supplied data and host premises.
`cert_check_sound` proves acceptance implies `cert_spec`.
`cert_check_complete` proves the converse **for the supplied certificate**.
In addition, `witness_complete` proves that any two unequal well-shaped
traces have a count, label or byte witness. `different_complete` lifts
this to an accepted `Different` certificate for every unmatched terminal
in valid nonempty directories. Finding a JointV6 plan and enumerating
inputs remain outside these theorems.

The [Rust library](../../tools/cert-check/src/lib.rs) is a handwritten mirror.
Its use adds the implementation, Rust toolchain and runtime to the trusted
base. Its typed core builds with just `std`. JSON adds Serde, SHA-256, hex
encoding and the adapter. The differential test exercises the
[OCaml extraction](Extract.v) on the same data as Rust. Agreement is test
evidence. There is no machine-checked Rust refinement or binary provenance
proof here.

## Replay rules

* `assignment` contains `packet_len`, all entry packet bytes, a table of
  distinct present `(map_id, key)` slots of 4 or 8 bytes, both native
  32-bit packet bases and exactly eight shared `ctx_extra` bytes. Absence
  from the table means a miss. Each word starts with a fresh 16-byte XDP
  context. Bytes 0–7 hold the little-endian base and base plus length.
  Bytes 8–15 come from `ctx_extra`. Only these last eight bytes are writable.
  Context writes remain visible and supply later reads. Every read must
  match its current slice. Transfers use 1, 2, 4 or 8 increasing-address
  bytes, including high zeroes.
* Each occurrence has a word-local `id`, native `pc`, `ordinal`, optional
  `via` and a typed `event`. The lookup protocol is helper 1 at ordinal 0,
  an optional four-byte packet-key read at ordinal 1 and a result at
  ordinal 2, all at the same PC. A call revokes the preceding grant. Only
  the latest hit for the same key authorizes `via = lookup.id`, even when
  a key is looked up twice. Other helpers are outside this finite model.
* A word ends once, with `finish(action)` or `out_fault(code, offset, width)`
  at ordinal zero. Both are visible. A packet fault (4) must cross the
  packet end. A stack fault (10) carries the original unsigned relative
  offset. The checker validates the width and relies on the producer for
  the stack fault's cause. Unsupported status codes are rejected.
* Strict mode erases validated context reads and ordinary packet reads and
  folds ordinary packet stores. Other packet accesses, calls, lookups
  (including misses), map operations and terminals retain ordinal, complete
  logical payload and the packet **before** the event. Ordered stores
  still update later views. The two sides may have different PCs and IDs.
* `Mode::Isolated` is the caller's attestation of exclusive, non-aliased
  storage, stable membership, one live pointer, no concurrent mutation
  and no hidden observers for this invocation. Ordinary map reads and
  writes now fold into memory. Ordered map accesses are rejected.
  Each retained barrier observes the packet and the entire slot table.
* `Different` identifies a side and zero-based row. Supply one witness per
  opposite row in directory order. Values keep their original left/right
  orientation even for a right-hand source. A count pins both lengths,
  a barrier pins both labels, and a byte pins the barrier index, region,
  offset and both values.
* A JointV6 edge indexes a left and a right row. After the validated
  initial context-read prefix, each move exchanges positions `i` and `i+1`
  in the **current** word. Only ordinary operations in the same eligible
  region may move. Overlap is allowed only for two reads. A group lists
  the exact occurrence IDs it consumes on each side. It keeps an equal
  whole event or pairs one wide access with 2, 4 or 8 ascending single-byte
  accesses of the same direction. Both words must be exhausted. The
  checker compares each byte's preceding writer (occurrence ID and lane)
  before and after scheduling, then checks writer correspondence across
  the aligned bytes. Entry bytes have no writer. This licenses observation
  comparisons only.

| Rocq | Rust |
| --- | --- |
| `input_ok`, `transition`, `observe`, `replay`, `project` | [replay.rs](../../tools/cert-check/src/replay.rs) |
| `apart`, `execute`, `group_check`, `sources_ok`, `joint` | [joint.rs](../../tools/cert-check/src/joint.rs) |
| `witness_ok`, `refute`, `covers`, `compare`, `cert_check` | [lib.rs](../../tools/cert-check/src/lib.rs) |

External scalar fields and indices use binary `N` in Rocq. Conversion to
Peano list indices occurs only after a binary bounds check. The OCaml
adapter constructs binary values from unsigned bit patterns, including
`0xffffffffffffffff`. Bytes remain small naturals.

## Export one concrete pair

[sailspan export-cert](../../src/certificate.rs) consumes two replay
documents produced by [qemu_paths --inputs](../../examples/qemu_paths/main.rs)
using [replay_paths](../../src/whole_model/tree_verification.rs). Each
document must have exactly one complete finish history. The command checks
that the two complete assignments and map contracts agree, preserves every
event in order, and assigns zero-based occurrence IDs separately on each
side. A helper's same-PC lookup supplies its key. Map accesses name the
live lookup ID. The exporter computes a count, label or byte witness when
the projections differ.

This entry point covers fixed-length XDP replay with the modeled packet,
context and map operations. It rejects unknown events, missing input fields,
multiple histories, and partial words. The current replay source only emits
finish histories. Fault certificates and JointV6 plans are exercised through
the typed interface. Existing `compare` and `effects` reports are unchanged.

Run from the repository root. The compact [replays](fixtures/replays)
retain the image and layout hashes, packet base, map contract, complete
assignment and original events. The production command also accepts the
unabridged replay documents. Grant `--isolated-map` on both commands only
when the host satisfies the isolation conditions above.

```sh
replays=proof/checker/fixtures/replays
out=$(mktemp -d)
cargo build --locked --bin sailspan
target/debug/sailspan export-cert "$replays/firewall-ebpf.json" "$replays/firewall-jit.json" > "$out/firewall-jit.json"
target/debug/sailspan export-cert "$replays/firewall-ebpf.json" "$replays/firewall-jit.json" --isolated-map > "$out/firewall-jit-isolated.json"
target/debug/sailspan export-cert "$replays/case_mark-ebpf.json" "$replays/case_swap-jit.json" > "$out/offset77.json"
manifest=tools/cert-check/Cargo.toml
cargo run --locked --manifest-path "$manifest" -- \
  --sha256 e4f564fb320a3ee534f432432f4498346d11b4ae731edeed6799f0e9b9fb8570 "$out/firewall-jit.json"
cargo run --locked --manifest-path "$manifest" -- --isolated-map \
  --sha256 14dde264b18f8acbaeee936628f843fc2fb1642f24b8c3c44781d1e1f674d780 "$out/firewall-jit-isolated.json"
cargo run --locked --manifest-path "$manifest" -- \
  --sha256 e15b399da8d81e53a61826ac06b4ab91fa0784dc57bd9d2222424dcbc821f2dd "$out/offset77.json"
```

## Fixed-image evidence and synthetic tests

The fixtures below were regenerated from the pinned Stage 1 images with
the Sailspan model. The [measured QEMU report](../../tools/qemu/report.md)
is independent evidence for the firewall sites and hit values. Regenerating
these certificates did not launch a new QEMU measurement. The
[integration tests](../../tests/cert_checker/exports.rs) compare image
and layout hashes with the [manifest](../../docs/stage1-observations/inputs.csv),
check every exported role, PC, ordinal, offset and width against the
[site inventory](../../docs/stage1-observations/sites.csv), and reproduce
the pinned exports byte for byte.

| Certificate | Replayed words | Result |
| --- | --- | --- |
| [firewall-jit](fixtures/firewall-jit.json) | firewall eBPF (9 events) and JIT (22) | Strict `Different`, 6 versus 12 barriers |
| [firewall-jit-isolated](fixtures/firewall-jit-isolated.json) | Same input and words | Isolated `Equivalent` |
| [offset77](fixtures/offset77.json) | case_mark eBPF (58) and case_swap JIT (64) | Strict `Different`, packet byte 77 is 1 versus 2 |

To reproduce the assignments with the original host inputs, run
`cargo run --locked --example qemu_paths -- "$ROOT" PAIR 82 PATHS.json 42 --all-leaves`.
For the firewall select `paths[1].inputs` from `firewall-jit`. Key
180893055 hits slot 23. The JIT reads `61 a8 b6 da` at PCs 500, 508,
520, 532 and writes `62 a8 b6 da` at 568, 580, 592, 604. For the TX
pair select `paths[23].inputs` from `case_mark-ebpf`. The 82-byte packet
has an IPv4/UDP JTX1 header, port 8080, IP length 68, UDP length 48 and
zero bytes 74–77. Both sides transmit, swap bytes 0–11, clear 40–41 and
write 77–81. Save each selected input object as `INPUT.json`, then replay
each side with the same object.

```sh
cargo run --locked --example qemu_paths -- "$ROOT" "$PAIR" 82 "$PAIR.paths.json" --inputs INPUT.json
```

The closed examples in `CertCheck.v`, the `synthetic_*` constructors and
[binary probes](../../tests/cert_checker/binary.rs) are synthetic finite
tests. They carry no assertion of reachability on a particular machine.

## Wire format

Version `sailspan-cert-v2` requires `ctx_extra` and adds `context_write`
and `out_fault`. The checker rejects v1. Re-export from the full assignment
and replay to migrate. A v1 digest cannot be reused and there is no
implicit zero context.

The [wire encoder](../../tools/cert-check/src/wire.rs) hashes
`sailspan-cert-v2\n`, then `strict\n` or `isolated\n`, then the compact
typed certificate JSON with recursively sorted object keys. Array order
is preserved. The envelope carries the lowercase hexadecimal SHA-256.
An independently obtained `--sha256 HEX` pins that exact typed payload.
An embedded digest alone can be recomputed by the producer. Neither
digest establishes the origin or completeness of the words.

## Verify from the repository root

```sh
./proof/checker/check.sh
cargo test --locked --test cert_checker -- --include-ignored --nocapture
```

The script uses Rocq 9.2 and Stdlib in a temporary directory, runs
`rocq check -silent -o` and verifies the `Print Assumptions` output for
every lemma, theorem and example. The ignored tests also need `ocamlc`.
The root differential test runs the production exporter, passes the
resulting typed words to the extracted function and compares both policies
against Rust. The standalone suite consumes the pinned files directly.
To avoid building the parent package and its solver dependencies, use
the separate manifest and lockfile.

```sh
manifest=tools/cert-check/Cargo.toml
cargo build --locked --manifest-path "$manifest" --no-default-features --lib
cargo tree --locked --manifest-path "$manifest" --no-default-features -e normal
cargo test --locked --manifest-path "$manifest"
cargo test --locked --manifest-path "$manifest" --test cert_checker -- --ignored
```
