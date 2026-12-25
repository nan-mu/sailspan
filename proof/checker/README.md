# Checking a certificate for one input

[CertCheck.v](CertCheck.v) decides a finite relation between **two nonempty
lists of complete event words at the same concrete input**. The producer
supplies the words and a claim. The caller chooses the observation policy.
A rejected certificate establishes no verdict about the programs.

## Trust boundary

| Claim | What replay establishes | What still needs evidence or trust |
| --- | --- | --- |
| Valid word | Entry layout slices, bounds, read bytes, lookup results and live grants, unique occurrence IDs and one final `finish` | The event alphabet and memory model. Actual execution, guard feasibility and correspondence to the pinned source, machine and model are separate obligations. |
| `Equivalent` | Each supplied terminal in either direction has a peer with the same ordered labels and memory at **every** barrier | Complete directories of active terminals for this input. A producer could omit a row. |
| `Different` | One supplied source terminal is distinguished from **every** opposite row, with checked values at a specified label or byte, or unequal barrier counts | Reachability of that source and exhaustion of the opposite alternatives at this input. A single real input can refute a universal claim once these obligations are discharged. |
| `JointV6` | One set of checked edges covers both directories. Each edge has equal projections and a legal grouping of the original occurrences with paired byte sources. | Exclusive ordinary packet access, safe invisible intermediate operations and no hidden dependencies. Isolated map operations additionally require the host grant below. |
| Every input or every feasible path | Outside this certificate | A proof of exhaustive extraction and domain coverage, such as checked UNSAT proofs for the remainder, or continued trust in the producer, its SMT encoding and solver. |

For the finite rows, replay needs no `isla-lib`, Z3, plan search or discovery
heuristic. The Rocq route relies on the kernel, the definitions in this file
and the interpretation of the supplied data and host premises.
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
  distinct present `(map_id, key)` slots of 4 or 8 bytes and both native
  32-bit packet bases. Absence means a miss. XDP context bytes are the
  little-endian base followed by base plus length. Every read must match
  its slice. Transfers use 1, 2, 4 or 8 increasing-address bytes, including
  high zeroes. A later write replaces exactly its own interval.
* Each occurrence has a word-local `id`, native `pc`, `ordinal`, optional
  `via` and a typed `event`. The lookup protocol is helper 1 at ordinal 0,
  an optional four-byte packet-key read at ordinal 1 and a result at
  ordinal 2, all at the same PC. A call revokes the preceding grant. Only
  the latest hit for the same key authorizes `via = lookup.id`, even when
  a key is looked up twice. Other helpers are outside this finite model.
* Strict mode erases validated context and ordinary packet reads and
  folds ordinary packet stores. Other packet accesses, calls, lookups
  (including misses), map operations and finish retain ordinal, complete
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
  initial context prefix, each move exchanges positions `i` and `i+1`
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

## Verify from the repository root

```sh
./proof/checker/check.sh
cargo test --locked --test cert_checker
cargo test --locked --test cert_checker -- --ignored --nocapture
```

The script uses Rocq 9.2 and Stdlib in a temporary directory, runs
`rocq check -silent -o` and verifies the `Print Assumptions` output for
every lemma, theorem and example. The ignored tests also need `ocamlc`.
To avoid building the parent package and its solver dependencies, use
the separate manifest and lockfile.

```sh
manifest=tools/cert-check/Cargo.toml
cargo build --locked --manifest-path "$manifest" --no-default-features --lib
cargo tree --locked --manifest-path "$manifest" --no-default-features -e normal
cargo test --locked --manifest-path "$manifest"
cargo test --locked --manifest-path "$manifest" --test cert_checker -- --ignored
cargo run --locked --manifest-path "$manifest" -- \
  --sha256 c9e2ae42c23eea3e322de5475dfce3cb41beac3bbfd429ad488438de8d14cf58 \
  proof/checker/fixtures/offset77.json
cargo run --locked --manifest-path "$manifest" -- proof/checker/fixtures/firewall-jit.json
```

Both examples are strict `Different` certificates. [offset77.json](fixtures/offset77.json)
reduces the `case_mark` and `case_swap` transmit paths to the distinguishing
store (1 versus 2) and finish. [firewall-jit.json](fixtures/firewall-jit.json)
uses the hit path with 6 versus 12 barriers. The
[tests](../../tests/cert_checker.rs) construct these examples using the
[archived PCs and ordinals](../../docs/stage1-observations/sites.csv) and
chosen inputs. They are fixtures without a claim of new machine execution.

[export_json](../../tools/cert-check/src/json.rs) binds the version, policy
and typed certificate. The preimage is `sailspan-cert-v1\n`, then
`strict\n` or `isolated\n`, then compact `serde_json` serialization of
the certificate in struct field order. The envelope carries the lowercase
hex digest. Pass `--isolated-map` only with an independent host grant.
An independently obtained `--sha256 HEX` pins the exact typed payload.
An embedded digest alone can be recomputed by the producer. Neither
digest establishes the origin or completeness of the words.
