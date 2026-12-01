# Sailspan

Sailspan analyzes little-endian ELF64 eBPF relocatable objects. It partitions executable sections into ordinary instruction sequences (nodes) and individual control-flow instructions (boundaries). For each item it executes the Sail model through the Rust `isla-lib` library with fresh symbolic inputs. The resulting JSON contains the disassembly, partition, path predicates, model outcomes and state changes.

## Run the analysis

Install a Rust toolchain supporting edition 2024 and let chains (tested with Rust 1.100) and the Z3 native library. The tests also use the `z3` executable on PATH. On Debian, install `libz3-dev` and `z3`. On Apple Silicon with Homebrew, install `z3`. The Cargo lockfile pins the Rust dependencies, including Isla at `e9b5d945394277656593a0d429466d7fa0a2b4b3`.

```sh
cargo run --locked -- tests/fixtures/firewall_bpf.o model/ebpf.ir firewall.json
cargo test --locked
```

The three arguments are the object, compiled model and destination JSON. The command replaces the destination atomically after evaluation. Object or model setup errors produce a diagnostic and a nonzero exit. When an individual item cannot be analyzed, inspect the item error or path error in the report. A modeled failure such as a rejected store is itself an execution outcome. That path ends at the failing instruction.

## Read the report

The instruction table records section, slot, original file offset, bytes, disassembly and relocations. Each node and boundary owns Instruction IDs from this table. A dual-slot LDDW owns a single ID. Slots and the model PC are relative to their section. Boundary target and next fields use Instruction IDs. The next field describes the adjacent instruction in the file.

Single-slot instructions use model-provided `ext_decode`. Double-slot instructions use `decode_ldimm64` with both words. The `execute` entry point receives the decoded instruction and the current path state.

Each node and boundary result refers back to its static item by ID. A path records the executed Instruction IDs, model result, payload, and a local relation. Load `relation.smtlib` into a solver and assert `relation.predicate`. The inputs map identifies the terms for entry registers, byte memory and external bindings. Registers and memory on the output side name the resulting SMT terms. Access records identify the instruction, address, width and value, plus the success flag for a write. Declarations belong to that path. When composing separately analyzed items, rename their private symbols and equate the successor inputs with the predecessor outputs.

For this fixture the boundary at slot 17 has two destinations, slots 22 and 18. Substituting the output of slots 15–16 into that predicate makes the decision depend on the predecessor's entry `r0`. At slot 14 the model reports a helper request. Its destination denotes where execution may resume after the host services the request. A top-level exit carries the final `r0`. The same instruction with an internal caller yields the restored caller state and a stack-free request.

The analysis assumes little-endian execution. `core_encoded_operands` lists Instruction IDs evaluated with the object's encoded CO-RE operands. An LDDW relocation uses the symbolic input `binding.<symbol_index>.<name>`. The ELF symbol index distinguishes local symbols with the same spelling. A call path preserves the model request kind. Its `call` field records the callee Instruction ID when known, the continuation ID, and whether the immediate awaits link-time resolution. The output describes local execution, including possible model exceptions. The program does not execute helpers or enumerate whole-program paths.

## Rebuild the model

The checked-in Jib IR lets analysis and tests run from a clean checkout. To regenerate it, extract the model from the pinned upstream commit into a temporary directory. Run the two pinned Wolfi compiler packages against that unmodified model. This command uses Docker only for regeneration.

```sh
model_tmp=$(mktemp -d)
git clone --no-checkout https://github.com/OpenSourceVerif/sail-ebpf.git "$model_tmp/upstream"
git -C "$model_tmp/upstream" archive 767a79b954aeec91464303220a65f92008cbdb8f model | tar -x -C "$model_tmp"
docker run --rm -v "$model_tmp/model:/model" -w /model \
  cgr.dev/chainguard/wolfi-base@sha256:f451ed0bb366a673c00f8c785c525714aee443096c7e2376b7b98aa0b74c88d7 \
  /bin/sh -ec 'apk add --no-cache sail=0.20.3-r1 isla-sail=0.20.3-r1 &&
    isla-sail --all-modules --isla-preserve step_program --isla-preserve execute \
      --isla-preserve ext_decode --isla-preserve init_and_run_program \
      --isla-preserve begin_internal_call --isla-preserve finish_tail_call \
      -o ebpf ebpf.sail_project'
cp "$model_tmp/model/ebpf.ir" model/ebpf.ir
```

Compiler-generated local identifiers can change on regeneration. Run the semantic tests against the generated file. The included IR has SHA-256 `0b600ba1150c13b5090a8ce96b3094b18007cb12e2cb86965615582114918217`. [Upstream Sail model](https://github.com/OpenSourceVerif/sail-ebpf/tree/767a79b954aeec91464303220a65f92008cbdb8f/model)
