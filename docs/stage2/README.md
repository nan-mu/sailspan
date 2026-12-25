# Stage 2 evidence and limits

All archived machine pairs use [`libbpf-mcu@917cceb7`](provenance.md).
Each comparison assumes **one non-preempted invocation**, an exclusive
packet and at most one array or hash map with **up to 256 slots**.
The caller justifies each authorized RV32 outer return through
[`TrustedOuterExits`](../../README.md#inspect-control-flow) for every
arrival at that offset. The caller must also supply [`--isolated-map`](effects.md#isolated-map-values)
independently at analysis and replay to use isolated map values. A saved
report cannot establish physical isolation.

## Which inputs were checked?

| Archive | Pairs | Input contract and result |
| --- | ---: | --- |
| [Historical lengths](validation.md) | 39 | v1. The 24 zero-length EXB2 pairs reach only the short exit. The other 15 are the five network programs at 1 or 82 bytes. |
| [EXB2 bodies](exb2.csv) | 24 | v1. Eight programs × three backends. Each pair has a conditional refinement for **one 8,258-byte known-answer request**, with every packet byte fixed. |
| [Network matching](network.md) | 15 per domain | Five programs × three backends. Separate fixed lengths and symbolic `0..1518` inclusive. The CSVs record v2. The network reader accepts v2–v6, each with its own rules. |
| [Network effects](effects.md#archived-results) | 33 | 15 fixed + 15 range + 3 marker controls. Each row records strict and isolated results separately. |

The same images occur in multiple experiments. A newer replay implementation
does not upgrade an older receipt or enlarge its input domain.

## `efbee4e` static rerun (2026-12-25)

A separate static/symbolic rerun rebuilt all 15 programs × 3 modes from
`libbpf-mcu@efbee4e` and analyzed them with `sailspan@2631ffb` (local report
archive: `.work/stage2-efbee4e-rerun-20261225/REPORT.md`, **no new QEMU run**).
The historical `917cceb7` archives remain untouched (225/225 `host-inputs`
hashes unchanged).

- **Provenance delta vs `917cceb7`:** 36/39 comparable machines are
  byte-identical; only `just_tx` changed across all 3 modes (`2363761` removed
  `rxcnt`, shifting RV32 outer returns from JIT `2120 → 1400` and AOT
  `400 → 350`). Two new programs (`map_array`, `map_hash`) were built and
  index-verified only.
- **Five network programs (v6):** both fixed and symbolic `0..1518` keep 11/4
  original trees (`Conditional`/`Partial`), 216 plans / 519 swaps (fixed) and
  234 plans / 525 swaps (`0..1518`). Strict `effects` improves from 13/15 to
  **14/15 `Equivalent`** because `just_tx-jit` no longer accesses `rxcnt`;
  `firewall-jit` remains the sole strict `Different` (6 vs 12 barriers).
  `--isolated-map` (and `--isolated-map --partition-writes`) yield **15/15
  `Equivalent`**.
- **Marker controls (3 pairs):** `case_mark` vs `case_swap` detect
  `packet[77]` 1 vs 2 under strict and isolated `effects` (both `0..1518` and
  fixed 82B); supplemental v6 `match` reports `Partial / Review` (`no_plan`).
- **EXB2 bodies (24 pairs, v6):** **each program still fixes one 8,258-byte
  known-answer request.** All 24 complete with 16/8 original trees, 24/24
  `Conditional` action refinement, 24 plans / 3,460 swaps, and 24/24 strict and
  isolated `Equivalent` (0 `Review`).
- **Replay & certificates:** 267/267 independent replays passed, 534/534
  in-memory mutations were rejected, and 60/60 single-input `sailspan
  export-cert` certificates passed standalone `sailspan-cert-check --sha256`.

## What the evidence supports

**A · Verified within the stated check.** The [Stage 1 proofs](../../proof/stage1/README.md)
establish abstract extraction properties under their premises. The
[offline check](validation.md#independent-stage-1-evidence) matches 892 case
references across 240 historical runs on 39 images. The three marker
controls distinguish `packet[77]` (1 versus 2) despite the same TX action.
[`CertCheck`](../../proof/checker/README.md) checks the supplied finite
event words for **one input** (`sailspan-cert-v2`, exportable from one
replay pair via `sailspan export-cert`). At Sailspan `33ec1fa`, the Rust
and extracted OCaml checkers agreed on all 330 decisions in the
[differential test](../../tests/cert_checker/extracted.rs).

**B · Conditional on the contract and the implementation.** Default
[`match`](matching-with-swaps.md#v6-transfers) can group a first split
increment as `Counter32` only under isolated storage, a successful lookup
and invisible intermediate writes. Strict [`effects`](effects.md) keeps
map accesses as barriers. In each network domain it finds 13 `Equivalent`
and two `Different` pairs, `firewall-jit` and `just_tx-jit`. With the
caller's isolation grant, `effects --isolated-map` finds 15/15 `Equivalent`.
Full-domain coverage and faithful projection still depend on the trusted
computing base (TCB), including Rust, the loader, artifact provenance,
the Sail models, `isla-lib`, the SMT encoding and Z3. The Rust/JSON
certificate implementation also remains trusted.

**C · Unsupported conclusions.** The [handwritten Sail models](../../proof/sail-model/README.md)
cover an ISA subset. At Sailspan `33ec1fa`, the
[closed-program and cross-ISA witnesses](../../proof/end-to-end/README.md#cross-isa-packet-comparison)
instantiate `EndToEnd.ready` on closed `ebpf_sail_arch` and `rv32_sail_arch`
packet-copy examples, not on the archived machine pairs or full ISA decoding.
The evidence supplies no official Sail export, automatic isolation inference
or general JIT correctness result. The
[independent oracle](provenance.md#independent-jit-oracle) still records 27
raw failures in `rbpf v0.4.1` and 523 unsupported cases out of 8,772
(`libbpf-mcu@efbee4e` reaches 8,249 pass / 0 fail / 523 unsupported only
with the probe-side RFC 9669 §4.1 MOD32 zero-extension replay).
