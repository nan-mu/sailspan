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

## What the evidence supports

**A · Verified within the stated check.** The [Stage 1 proofs](../../proof/stage1/README.md)
establish abstract extraction properties under their premises. The
[offline check](validation.md#independent-stage-1-evidence) matches 892 case
references across 240 historical runs on 39 images. The three marker
controls distinguish `packet[77]` (1 versus 2) despite the same TX action.
[`CertCheck`](../../proof/checker/README.md) checks the supplied finite
event words for **one input**. At Sailspan `9e7d3c9`, the Rust and
extracted OCaml checkers agreed on all 230 decisions in the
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
cover an ISA subset. At `9e7d3c9`, the [concrete end-to-end witnesses](../../proof/end-to-end/README.md#closed-witnesses-and-trust-boundary)
use `RouteBRun` examples. They establish neither a joint `EndToEnd.ready`
instance for the two Sail architectures nor a proof for the archived
machine pairs. The evidence supplies no official Sail export, automatic
isolation inference or general JIT correctness result. The [independent
oracle at `16cbb75`](provenance.md#independent-jit-oracle) reported
27 failures and 523 unsupported cases out of 8,772.
