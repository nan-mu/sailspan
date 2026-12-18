# Third-party notices

The [Sailspan license grant](README.md#license) applies to original Sailspan material within the stated scope. It does not change the terms for upstream sources, derived model artifacts, patches containing upstream material, or external dependencies.

## RISC-V Sail model

- **Source:** [riscv/sail-riscv at `61a273bd1b25a4ffd70fa6ada5918ded0b101127`](https://github.com/riscv/sail-riscv/tree/61a273bd1b25a4ffd70fa6ada5918ded0b101127).
- **Local material:** `model/rv32-xdp.ir` and `model/rv32-xdp-probe.ir` are built from the adapted upstream model. The build applies `model/upstream/rv32-platform.patch` and adds the local adapter, memory backend, and XDP environment. `proof/diagnostics/rv32-elaboration.patch` applies to output generated from the RV32 model.
- **Upstream license:** BSD-2-Clause for the model, subject to the exceptions stated in its license. The complete upstream copyright notice, conditions, and disclaimer are preserved in [the original RISC-V Sail license](LICENSES/sail-riscv-LICENCE). This does not replace the terms for the upstream dependencies identified in that file.

## eBPF Sail model

- **Source:** [OpenSourceVerif/sail-ebpf at `767a79b954aeec91464303220a65f92008cbdb8f`](https://github.com/OpenSourceVerif/sail-ebpf/tree/767a79b954aeec91464303220a65f92008cbdb8f).
- **Local material:** `model/ebpf.ir`, `model/ebpf-xdp.ir`, and `model/ebpf-typed-xdp.ir` derive from this upstream model. The current build applies `model/upstream/ebpf-project.patch` and adds the local environment and adapter. The Rust inference code embeds `model/ebpf-typed-xdp.ir`.
- **License status:** The applicable copyright notice and terms for this pinned model revision and its derived artifacts have not been verified. These files and the upstream parts of the adaptations are outside the Sailspan dual-license grant. This notice does not provide redistribution permission for them.

## Sail tools, library, and generated material

The current model build notes identify Sail at [`3df54034910b31a1e00d948ee965b2e9603d68e0`](https://github.com/rems-project/sail/tree/3df54034910b31a1e00d948ee965b2e9603d68e0). `proof/diagnostics/grouped-tuples.patch` targets Sail compiler source. The [original Sail license](LICENSES/sail-LICENSE) specifies BSD-2-Clause for its main body and identifies exceptions. See also the pinned [upstream third-party file list](https://github.com/rems-project/sail/blob/3df54034910b31a1e00d948ee965b2e9603d68e0/THIRD_PARTY_FILES.md). The checked-in `model/checker.ir` and `model/xdp.ir` are generated through the Sail toolchain and are outside the new grant; their inclusion here does not change any terms for material carried in the output.

## Isla and other external dependencies

The Rust build uses [Isla at `e9b5d945394277656593a0d429466d7fa0a2b4b3`](https://github.com/rems-project/isla/tree/e9b5d945394277656593a0d429466d7fa0a2b4b3) as a Git dependency. Its [original license](LICENSES/isla-LICENSE) gives its BSD-2-Clause terms; see [Isla's third-party file list](https://github.com/rems-project/isla/blob/e9b5d945394277656593a0d429466d7fa0a2b4b3/THIRD_PARTY_FILES.md) for exceptions. Other dependencies recorded in `Cargo.lock` and external tools retain their own terms. The Sailspan license statement does not describe the licensing of a complete downstream package or binary.
