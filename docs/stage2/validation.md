# Replaying the pinned Stage 2 experiment

The two CSVs on this page record **v1 `match`**. The [network ledger](network.md)
separately covers five programs, 216 archived inputs and symbolic lengths
`0..1518` (v2 receipts, v2–v6 replay). The [effects matrix](effects.md#archived-results)
records a separate strict comparison and a caller-authorized isolated
comparison. Replaying a v1 report checks only its original conclusions.

The [matcher](matching-with-swaps.md) consumes the two completed inference
indices at a common input contract. This experiment uses the archived
`libbpf-mcu` revision [917cceb7](https://github.com/nan-mu/libbpf-mcu/commit/917cceb77ec0016820a0b0092916873111004022).
Its `just_tx` includes the lookup of key 17, the map increment and the MAC
swap. The [provenance record](provenance.md) distinguishes these machines
from the later `16cbb75` oracle run.

The system assumes one non-preempted invocation, an exclusive packet and
at most one array or hash map with up to 256 slots. RV32 outer returns
need independent authorization. The default `match` rule for `Counter32`
requires isolated storage, a successful lookup and invisible intermediate
writes. The separate [`--isolated-map` grant](effects.md#isolated-map-values)
must come from the caller at both analysis and replay.

## Two different input sets

* The **39 historical pairs** use the original packet lengths. Twelve
  comparisons use length 82, three use length 1 and 24 use length zero.
  The last group exercises early returns only.
* The **24 EXB2 body pairs** use the same eight sets of program images
  with **one known-answer request per pair**. Each request fixes all 8,258 packet
  bytes and the length. Both sides use the same remaining symbolic
  inputs. The step budget is 8,192. This experiment does not establish
  results for other request sizes, values or iteration counts.

Every pair compares an XDP ELF on the left with an archived eBPF, RV32
JIT or RV32 LLVM AOT image on the right. Each result is conditional on
the recorded grants, models, limits and the evidence assumptions.
A tree difference can coexist with successful action refinement. Tree
rates use each side's own original directory. Do not add the two input
sets together to count distinct trees.

## Fixture identity

Set `HOST` to the local historical `host-inputs` directory. No machine
images are bundled here. [fixtures.rs](../../examples/stage2_archive/fixtures.rs)
lists the packet length, fingerprint and authorized outer return offsets
for each archived pair. The fingerprint is the SHA-256 of four lowercase
hex digests concatenated as ASCII, in order of manifest, left object, right
image and right layout. The host supplies `TrustedOuterExits` evidence
that each authorized offset returns to the caller on every arrival.
The RV32 return grants were checked against
[the original QEMU checker](https://github.com/nan-mu/sailspan/blob/9ea20a3/examples/qemu_paths/authorized.rs).
Changing a machine or a layout invalidates the fixture.

For an EXB2 task the full manifest must agree with the pinned short
manifest on both bindings and artifacts, observation and path budget.
The full contract must specify 8,258 bytes. [requests.rs](../../examples/stage2_archive/requests.rs)
retains the request prefixes from the [known-answer generator](https://github.com/nan-mu/sailspan/blob/9ea20a3/tools/qemu/src/exb2.rs).
Restore trailing 0xcc bytes and check the whole request digest against
the [recorded experiment](https://github.com/nan-mu/sailspan/blob/9ea20a3/tools/qemu/results/exb2-report.json).
These runs recompute the two inference outputs. They do not combine
sampled histories from different input assignments.

## Reproduce

Use new output directories. A fresh run uses the current matcher and can
produce a newer receipt. For v1 replay, use the original report directory
and `--replay`. One invocation without that flag runs inference, writes a
report without replacing an existing file, reads it back and reruns the
matcher with independent solver state. The receipt goes to stdout only
after successful replay. The optional replay flag reconstructs the
indices and checks a saved report without replacing it.

```sh
cargo build --release --locked --example stage2_archive
export RUST_MIN_STACK=33554432
probe=target/release/examples/stage2_archive
mkdir -p "$OUT/short-set" "$OUT/bodies"
for name in $("$probe" --list); do
  "$probe" "$HOST" "$name" "$OUT/short-set" > "$OUT/short-set/$name.ack" || exit 1
done
for name in $("$probe" --list-bodies); do
  "$probe" "$HOST" "$name" "$OUT/bodies" --body > "$OUT/bodies/$name.ack" || exit 1
done
"$probe" --summary "$OUT/short-set"
"$probe" --summary-bodies "$OUT/bodies"
"$probe" "$HOST" firewall-jit "$OUT/short-set" --replay
"$probe" "$HOST" matmul-jit "$OUT/bodies" --body --replay
```

The summary checks receipt bindings, complete counts and report hashes.
Use replay for semantic validation. Report digests identify a specific
run. Solver choices can change valid counterexamples and plans.
The swaps column counts adjacent swaps in the retained plans, across both
words. The two group columns count occurrences of their block types
across these plans, not distinct machine instructions.
## Independent Stage 1 evidence

The optional cross-checks below consume the original extracted `bundle/live`
directories. The first command pins the [39-image leaf report](https://github.com/nan-mu/sailspan/blob/9ea20a3/tools/qemu/results/leaf-report.json)
and each referenced index. The second pins the [EXB2 report](https://github.com/nan-mu/sailspan/blob/9ea20a3/tools/qemu/results/exb2-report.json)
and every referenced model. Run the matching and summary commands first.

```sh
"$probe" --check-prefixes "$OUT/short-set" "$LEAF_LIVE"
"$probe" --check-models "$OUT/bodies" "$EXB2_LIVE"
```

The first cross-check compares 892 right-hand case references and their
ordered role prefixes against 240 terminal chains. The domain may include
many inputs, so a previous concrete sample need not match a new solver
assignment. The second compares the 2,931 right-hand occurrences of the
known-answer requests, including role, prefix and fields. Initial context
pointer values are checked before removing the physical address component.
This is an offline comparison with the previously validated Stage 1 records.
It does not run QEMU again or prove no paths were omitted during inference.

## Checking one extraction

[`tree_verification::extraction::check`](../../src/whole_model/tree_verification/extraction.rs)
checks one complete input against an independent deterministic step record.
The [native fixtures](../../tests/native_frontier/extraction.rs) supply raw
fields and branch directions from the assembly and ABI. A pending result
certifies only the recorded prefix.

[`ExtractionBridge.v`](../../proof/stage2/ExtractionBridge.v) proves that
each reference keeps its issuing path and that completed histories plus
continuations from the exact saved state cover the reference semantics.
With no pending cut, histories coincide and infinite runs are excluded.
The full-domain trusted computing base (TCB) still includes artifact
provenance, the loader, Rust, the Sail ISA and environment models,
`isla-lib`, the SMT encoding and Z3. Applying the theorem to Rust
requires proving entry and step correspondence in both directions, exact
guards, case ownership across reuse, and coverage of faults, stalls and cuts.

[`CertCheck`](../../proof/checker/README.md#trust-boundary) checks the
supplied finite event words for one concrete input. Reachability, the
completeness of those words and coverage of every legal input remain
separate obligations. The Rust/JSON implementation is also trusted.

```sh
cargo test --locked --test native_frontier
cargo test --locked --test stage2_proofs -- --ignored
```

## Results

| Archive | Pairs | Full tree coverage | Partial tree coverage | Conditional refinement | Adjacent swaps |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Historical lengths](historical.csv) | 39 | 27 | 12 | 39 | 519 |
| [EXB2 requests](exb2.csv) | 24 | 16 | 8 | 24 | 3,460 |

The historical run used 240 plans. Each of the 24 body checks used one.
The two sets contain 12 and 8 JIT pairs with differences in original
access widths. In the historical run, three firewall plans split the
two-byte packet read. The two map hit plans, one each for firewall and
just_tx, checked the complete four-byte update against the eight one-byte
accesses. The counts in the CSV files include the original roles on both
sides of every action refinement.

The first EXB2 experiment exhausted the ideal-search budget on all three
matrix multiplication comparisons. With the whole-event test first,
all three completed at the original budget. For matmul the JIT history has
209 observations against 203 on the left, including the split context
reads. The LLVM AOT pair used 460 adjacent swaps.
