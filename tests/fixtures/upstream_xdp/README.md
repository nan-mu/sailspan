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

The `configs/` manifests use the chip-independent `model/rv32-xdp.ir`.
Both portable map layouts replicate the actual AOT relocation shell:
jump from the relocated instruction to the zero-valued dispatcher
symbol, call with the current stack key, and resume at the ABI link.
The JIT control uses an absolute helper relocation and its native
stack frame. The separate slot-zero branch is ordinary native control flow.

```sh
llvm-mc -triple=riscv32 -mattr=+m,+c -filetype=obj zero-helper.S -o /tmp/zero-helper.o
llvm-objcopy -O binary --only-section=.text /tmp/zero-helper.o zero-helper.bin
llvm-objcopy -O binary --only-section=.text.jit_zero /tmp/zero-helper.o zero-helper-jit.bin
llvm-objcopy -O binary --only-section=.text.slot_zero /tmp/zero-helper.o branch-to-slot-zero.bin
clang -target bpfel -O2 -DMAP_TYPE=2 -DMAP_ENTRIES=4 -c ../whole_state/programs.c -o map-array.o
clang -target bpfel -O2 -DMAP_TYPE=1 -DMAP_ENTRIES=8 -c ../whole_state/programs.c -o map-hash.o
```

## Published noop loop

The two loop fixtures come from libbpf-mcu v0.1.3 `noop.7z`. Both
retain the published instruction bytes and run at their original byte
PCs in the local check. Extract the eBPF `xdp` section without
modifying the released object, then slice the two loop ranges:

```sh
llvm-objcopy -O binary --only-section=xdp objects/noop_bpf.o /tmp/noop-xdp.bin
dd if=/tmp/noop-xdp.bin of=noop-loop.ebpf.bin bs=1 skip=1368 count=160
dd if=images/jit.bin of=noop-loop.rv32.bin bs=1 skip=3024 count=340
cargo test --release --locked --offline --lib noop_ -- --nocapture
```

The test initializes each upstream ISA at the local loop header. It
seeds the loop counter, limit, and accumulator in the modeled
registers or JIT stack slots. The entry assumptions set packet length
8258 and header bytes 12–15 to zero. The remaining packet bytes and
the accumulator stay symbolic. Each modeled successor carries its
full frame and Isla checkpoint into subsequent steps.

The near-limit case checks the actual fork, followed by exit as the
only feasible successor of the carried backedge state. The general
case uses symbolic `i` and `n` with `i < n` and
`1 <= n <= 65536`. For each reachable backedge it uses that
successor's Z3 solver to check preservation of the limit and strict
decrease of `n - i`. The RV32 zero-increment control must have a
reachable backedge where the rank fails to decrease. This test
establishes local behavior for the seeded state family. The whole
program still requires establishing that family at the RV32 header
from the published entry.

## Current-storage controls

```sh
llvm-mc -triple bpfel -filetype=obj storage.bpf.s -o storage.bpf.o
llvm-mc -triple riscv32 -mattr=+m,+c -filetype=obj storage.rv32.S -o /tmp/storage-rv32.o
llvm-objcopy -O binary -j .text /tmp/storage-rv32.o storage-memory.bin
llvm-objcopy -O binary -j .text.map /tmp/storage-rv32.o storage-map.bin
cargo test --locked --test upstream_xdp upstream_storage
```

The first pair mixes fixed and symbolic packet addresses from `ctx.data`
and sends the reads through overlapping stack stores and a context round
trip. The second pair performs two array map lookups from the same rewritten
stack buffer, writes both values, and reloads through the first reference
after a narrow overwrite.
