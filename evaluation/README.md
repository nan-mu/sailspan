# Continuous Node Evaluation

`node-execute` takes a prepared Node, Sail IR, the ISA configuration, and an
output ITL path. The Rust driver initializes one Isla task with independent
symbolic eBPF registers and a symbolic 128-bit architectural PC. The Sail
adapter walks the supplied instruction vector using a concrete cursor. It
calls the model's existing decoder and `execute`, announces one instruction
per `Cycle`, and records the Sail execution result. A retired instruction
continues in the same frame. Each other outcome ends that path. The last
retired instruction completes the Node.

The two-word LDDW adapter calls the original Sail matcher factored out into
`decode_ldimm64_words` by a small patch applied during IR export. For an
unresolved `R_BPF_64_64` relocation, the default execution uses named 32-bit
symbols for the two immediate halves. The `--encoded` execution preserves the
same Node with the original placeholder bytes. The firewall workflow keeps
both n3 traces and the original `blacklist` relocation record. The four
CO-RE records use encoded operands and retain their source identity. Target
BTF, runtime offsets and map placement remain unresolved.

## Memory

The config selects little-endian ordinary accesses and disables Isla's data
address monomorphization. The callback shares a total, initially arbitrary
byte memory over 64-bit addresses. Byte addresses advance modulo 2^64. The
address domain models local effects and makes no assertion about Linux
pointer bounds or access authorization.

In native ITL, `(abstract-primop |sailspan_input_byte| value address)`
associates a symbolic byte with its address in entry memory. All observations
of equal addresses agree. Each read lane is constrained to its input byte or
the last enabled overlapping store byte. A store updates the indicated bytes
only under its `write-mem` success predicate. The failed write retains memory
and, in the pinned Sail backend, halts before the next instruction. The byte
overlay uses ordinary bitvector and Boolean constraints supported by the
upstream ITL grammar. [Callback research and source pins](UPSTREAM.md)

## Node Summary

The summary consumer uses isla-lang's native AST, lexer, parser and
pretty-printer. It compares parse–print–parse structure after erasing parser
locations, then checks path-scoped symbols, source opcodes and register
dependencies. Each load lane must carry the entry-byte address, alias
constraints and ordered write overlay specified by its memory events.
Each store must fork into complementary success and failure predicates
with the matching retirement or halt outcome. The original ITL remains the
persistent AST representation. The JSON index gives the Node ID, original
object digest and endianness, ELF section, starting slot, ordered instruction
IDs, slot widths, relocations and paths relative to the index.

Within a trace path, the ordinal of `instr` selects the corresponding
instruction in that index. The leaves can end early after a modeled halt.
The register input comes from the initial `assume-reg` bindings and each
later per-path `write-reg` supplies its corresponding exit value. Registers
without writes retain their entry values. The memory events, initial byte
observations, and SMT definitions and assertions encode the memory relation
and all local path conditions. The index and referenced ITL are sufficient
for readback without the original ELF or executor.

The raw writer may reorder named fields within memory requests across
runs. Each recorded tree retains the original output for that execution.
