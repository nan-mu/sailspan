# Sailspan

Sailspan analyzes ordinary Nodes in a little-endian ELF64 eBPF Object. The
Instruction Table gives stable Instruction IDs, source slots and relocations.
The Node Artifact assigns those IDs to Nodes and Boundaries and records static
Candidate Targets.

```text
eBPF Object → node-generate → Instruction Table + Node Artifact
eBPF Object + both artifacts → node-prepare → ordered Node words
Node words + Sail IR + ISA configuration → node-execute → native ITL
Native ITL + Node provenance → isla-lang parser → Node Summary
```

Each Node uses one continuous Isla execution with its own symbolic register,
PC and byte-memory inputs. Sail decodes and executes its ordinary instructions.
The native tree carries register and memory effects, constraints and outcomes
along both retired and halted paths.

Prepare the pinned tools and run the real firewall object with
`ninja -v -f workflows/firewall/build.ninja`. [Firewall workflow](workflows/firewall/README.md)

The Node Summary is the standard ITL plus a small source index. Its contract,
address domain and relocation assumptions are documented with the executor.
[Machine artifacts](evaluation/README.md)
