# Upstream model controls

Build these independent machine images with LLVM:

```sh
llvm-mc -triple bpfel -filetype=obj bpf.s -o bpf.o
for name in mixed store split; do
    llvm-mc -triple riscv32 -mattr=+m,+c -filetype=obj "$name.S" -o "/tmp/$name.o"
    llvm-objcopy -O binary -j .text "/tmp/$name.o" "$name.bin"
done
```

The first two bytes of `mixed.bin` load 6 via a compressed instruction.
A 32-bit multiply begins at byte 2 and produces 36. The 32-bit branch
skips the following addition. The compressed add and return leave
37 as the action. The store programs obtain the logical packet address
from the context and write the single byte 55 or 56 at offset zero.

The split control writes a word starting at offset 15, crossing the
generic RAM profile's 16-byte atomicity granule. It reads the word
back and checks its exact value through the return action.

The eBPF rank loop starts at object offset 112. Its addition at 120 is
the cut in the CLI rank-control test. The loop exits with action 4.

Assemble `helper.S` with the same RV32 flags to generate `helper.bin`.
Pass `--defsym=DIRTY=1` for `helper_dirty.bin`, which consumes an
unrestored caller-saved register after the dispatcher. Pass
`--defsym=NESTED=1` for `helper_nested.bin`, which enters a real
internal callee and overwrites the stack key after the helper returns.

Assemble `boundary.S` for `return.bin`. The `FALLTHROUGH=1` and
`BRANCH=1` variants generate `fallthrough.bin` and `branch.bin`.
The CLI loads each at a position where the final local word ends
exactly at the host sentinel.
