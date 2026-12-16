# Sailspan

Sailspan traces the observable behavior of XDP machine programs back to their inputs. A result can explain which packet bytes, context fields, or map entries led to a read, a write, a helper call, or a return. It can also help investigate whether two machine artifacts handle the same logical inputs differently under a stated contract.

The project brings its own observation model to the [Sail and Isla toolchain](model/upstream/README.md). Sail defines the machine semantics; Isla supplies symbolic executions. Sailspan connects the resulting operations to XDP objects and records the conditions and histories that produced them.

<a name="run-the-t01-checks"></a>

## Run the linked eBPF example

From a checkout, use Rust and Cargo with Edition 2024 support and the native Z3 library available to the linker. The repository includes the eBPF model IR and the test builds its own ELF fixture, so this example does not require a board, an eBPF compiler, or a Sail rebuild. Cargo may need network access to fetch the locked dependencies.

```sh
cargo test --locked --test t01 -- --nocapture
```

[T01](tests/t01.rs) analyzes a linked eBPF XDP program with symbolic packet inputs and a 32-byte packet capacity. The test expects 17 terminating histories and eight map-lookup leaves, each with a hit and a miss case. It checks which write supplied selected read bytes and verifies the order and source positions of observations. See [the fixture](tests/common/mod.rs) and [the model build and ABI notes](model/upstream/README.md) to inspect the two inputs to the analysis.

## What you can ask

- **Why did this observation occur?** Inspect the conditions at a packet write, map lookup, or return, along with the relevant earlier reads and writes.
- **What did a translation change?** Compare supported eBPF and RV32IMC artifacts using the same logical inputs. The artifacts can have different physical addresses and entry ABIs.
- **Does the difference matter for the chosen contract?** Two artifacts can return the same XDP action and still deliver different packet bytes or perform different external operations. The [observation profile](docs/xdp-packet-delivery.md) states which differences are included.

The Rust inference API on `main` exposes execution forests and observation trees for linked eBPF XDP programs. The separate `verify` entry point handles supported eBPF and RV32IMC artifacts. The inference design below is broader than any one public entry point.

## How inference works

| Stage | Input | Result |
| --- | --- | --- |
| **1. Prepare** | A machine image, trusted entries, and a bound Sail model | Split instructions into straight-line regions and explicit transfers. Run Isla on each region's symbolic inputs, independently of any particular arrival. Record local relations and candidate observation sites. |
| **2. Trace demands back** | Candidate observations, branch conditions, and local relations | Find the earlier definitions needed for each observation or condition. This identifies dependencies, not feasible routes. |
| **3. Follow feasible arrivals** | The legal entry relation and prepared local relations | Apply each relation to the actual incoming symbolic state. Record feasible successors and observations; retain unresolved cases in a frontier. |
| **4. Query observations** | Confirmed occurrences and their predecessor references | Build observation trees by following references into the forest. This does not rerun Sail or solve for the paths again. |

For a branch with guard `g`, the two tests are the arrival constraints with `g` and with `¬g`. Consider `x < 3` for an unconstrained byte, with both arms reaching the same destination. Both histories remain feasible, with different conditions. `UNKNOWN` leaves an arm open; only an infeasibility result justifies excluding it.

## What the analysis stores

- **Typed state.** A value belongs to a typed register or a versioned memory object. Object identity, offset, width, and version distinguish reads and writes even when numeric addresses coincide.
- **Local inputs, outputs, and relation `(I, O, P)`.** `I` names the typed incoming values and versions supplied to the region; `O` names the resulting definitions and versions. `P` binds the two through scoped definitions, guards, and ordered operations with source identities. A region can be viewed as a relation `R_b ⊆ Σ × E* × Ω` between an input state, an ordered event word, and a machine outcome such as a continuation, return, or modeled fault.
- **Arrival relations and observations.** An arrival relates an original legal input to the state reached along a history. The execution forest stores these histories and their evidence; an observation tree indexes confirmed occurrences. Shared evidence does not erase the identities of the different arrivals. Unresolved analyses are recorded separately from machine outcomes.

## Evidence and limits

The ordinary comparison path checks the satisfiability of the common input contract, path coverage, and determinism of the chosen projection before ruling out a difference. A reported difference can be replayed on its shared input. Unsupported semantics, unfinished paths, or solver uncertainty can leave a result undecided. The tool does not certify Linux BPF load-time acceptance or replace testing on a target device.

In separate development experiments as of 2026-12-16, the drop-only example produced forests and observation trees for eBPF, RV32 LLVM AOT, and RV32 JIT with a fixed packet length of one byte. With a fixed length of 82 bytes, the firewall did so for eBPF and LLVM AOT, and the transmit example for eBPF. Packet contents stayed symbolic. These are single-program inference results outside `main`, not cross-architecture equivalence results.

## Report a reproducible finding

Start from T01 or another small, non-sensitive program. Include the artifact and model revisions, entry and input constraints, the observation or source position at issue, and what you expected. State whether the run returned a difference, a modeled fault, or an undecided result. A focused regression that preserves the original event and history identities is easier to review than a full experiment log.

[Model and ABI assumptions](model/upstream/README.md) · [Packet observation profiles](docs/xdp-packet-delivery.md) · [Load-time checker scope](model/checker.md)

## License

Copyright (c) 2026 nan-mu.

Original Sailspan material in `src/`, `tests/`, `examples/`, `docs/`, `proof/`, `README.md`, and the standalone model sources `model/checker.sail` and `model/xdp.sail` is available, at your option, under the [MIT License](LICENSE-MIT) or the [Apache License, Version 2.0](LICENSE-APACHE). SPDX expression for this material: `MIT OR Apache-2.0`.

Third-party material, `proof/diagnostics/grouped-tuples.patch`, `proof/diagnostics/rv32-elaboration.patch`, all generated model IR files, and the upstream model adaptations in `model/upstream/` are outside this grant. See [Third-party notices](THIRD_PARTY_NOTICES.md) for their origins and applicable notices.
