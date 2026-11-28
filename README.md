# Sailspan

Sailspan analyzes a little-endian ELF64 eBPF Object in two stages. Node
Generation records its Instruction Table and partitions it into Nodes and
Boundaries. Node Evaluation uses an independent Isla Trace for each ordinary
instruction, then connects register and memory versions within each Node.

## Run the firewall workflow

Prepare the original release object and the pinned Sail, Isla and ITL tools.
From the repository root, run the hand-written Ninja file.

```sh
ninja -v -f workflows/firewall/build.ninja
```

The two stages also run separately.

```sh
target/debug/node-generate .work/firewall/firewall_bpf.o .work/firewall/generation
target/debug/node-evaluate .work/firewall/firewall_bpf.o \
  .work/firewall/generation/disassembly.json .work/firewall/generation/nodes.json \
  .work/firewall/evaluation third_party/isla/target/debug/isla-footprint \
  .work/firewall/ebpf.ir evaluation/ebpf.toml evaluation/_build/default/compose.exe \
  .work/firewall/z3
```

The workflow consumes 22 logical instructions in 23 slots. It evaluates the 16
ordinary instructions in six Nodes. The six Boundaries retain their Candidate
Targets in the Node Artifact. The evaluator checks the input object digest and
instruction locations against the ELF and validates the recorded partition.

[Prepare the release object and tools](workflows/firewall/README.md) ·
[Evaluation model and evidence format](evaluation/README.md)

## Tests

`cargo test --locked` checks the ELF decoder, partition and both CLI artifact
contracts. With the firewall toolchain prepared, run
`cargo test --locked --test node_evaluation -- --ignored` to evaluate the real
object and check the Node relations against independent bitvector and memory
expectations.
