# Node Evaluation

The Rust CLI validates the original object's SHA-256, streams its ELF sections
and instruction records against the supplied Instruction Table, and checks the
Node Artifact's digest, partition and references. An instruction's bytes come
from `section.file_offset + 8 * instruction.slot`, with length
`8 * instruction.slot_count`. The evaluator passes these bytes to Isla in
an independent invocation for each Instruction ID.

## Sail and ITL

The Sail adapter exposes the model's outcome as a Trace register. Single words
follow `ext_decode` and `execute`. Wide inputs supply both words to the model's
LDDW decoder. The small source patch extracts its existing two-word matcher
into a callable function in a temporary copy of `program.sail`. This avoids
the pinned exporter emitting its unsupported list constructor for a new
Sail list while keeping the model's checks for the opcode, source and
reserved fields.

The ITL composer parses event trees and symbolic instruction segments with
isla-lang's generated lexer, parser and AST, as in the earlier binding
experiment. Each Node gets its own symbolic register and memory inputs.
Per-instruction declarations use unique SMT names. Read events constrain the
local declaration to the current value at the same state location. Writes
advance that location's version and record their originating event. The
current eBPF model uses scalar GPRs and PC without field accessors. A field
accessor, an unhandled effect, a missing outcome or an incomplete tool run
fails the evaluation.

A byte array models the local memory state. Successful writes update its
bytes and each read selects from the current version, using little-endian
concatenation. Addresses remain symbolic, so SMT can account for aliasing.
The pinned Sail backend leaves store success symbolic. The trace tree carries
both outcomes, and a halted path keeps the attempted effect and predicate
without executing the remaining instruction. For n5 the retired path contains
the write and the halted path preserves the input array. Each emitted relation
is checked for satisfiability.

## Relocations and scope

- The four CO-RE records preserve their type IDs, offsets, kinds and paths.
  Their traces evaluate the encoded operands under the raw-object
  interpretation. The target BTF and runtime offsets remain unresolved.
- The `blacklist` relocation keeps both the concrete LDDW trace, whose encoded
  placeholder is zero, and a second model trace that makes only the two
  immediate halves symbolic. The latter defines the local effect of the
  unresolved effective operand and carries the exact ELF relocation record.
- The summary holds the Node and original Instruction IDs, typed path
  outcomes, input and output terms, constraints, memory effects,
  register-version bindings and relative evidence paths. Boundary execution
  and cross-Node state are outside the Node Summary.

Model and exporter: [Sail eBPF](https://github.com/OpenSourceVerif/sail-ebpf/tree/767a79b954aeec91464303220a65f92008cbdb8f) ·
[Sail 0.20.1](https://github.com/rems-project/sail/releases/tag/0.20.1) ·
[Isla exporter](https://github.com/rems-project/isla/tree/f7426103f710f7c7f9191651c55b7a0320b87ce1/isla-sail)

Runtime and parser: [Isla executor](https://github.com/rems-project/isla/tree/b8e614bda4a20e42c37d8b216853653133d04322) ·
[isla-lang](https://github.com/rems-project/isla-lang/tree/bda86c9f0bd28bbaa2481f50ddc986ede342805a) ·
[Islaris semantics and parser pin](https://github.com/rems-project/islaris/tree/c978e10f50db5c40f0fdf113f5f76a779782c6f9)

Independent reference: [eBPF instruction set](https://docs.kernel.org/bpf/standardization/instruction-set.html) ·
[BPF LLVM relocations](https://docs.kernel.org/bpf/llvm_reloc.html)
