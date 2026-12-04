# Whole-program state fixtures

Run `./tests/fixtures/whole_state/build.sh` with Clang, LLD and llvm-objcopy
on PATH. The checked-in little-endian eBPF ELF and RV32I image were built
with LLVM 23.1.1. The eBPF loader links the ELF relocation for `counters`.
The RV32 image is linked at zero and uses a dispatcher entry at 0x5000 and
a map handle at 0x7000. The test manifest binds these addresses to the same
logical map as the eBPF program's independently relocated handle.

For a present key zero, both alias programs look up the same entry twice,
write 0xa70321 through the first pointer and read through the second. The
eBPF action is PASS only if it reads that written value. The RV32 action is
unconditionally PASS after the read. Both return ABORTED on a miss. The
other entries independently check different keys, a helper call that leaves
the action unchanged, distinct actions on a hit or miss, a context write,
and a BPF subprogram returning through a callee stack frame.

The legacy ELF map definition in `programs.o` declares a two-entry array.
The same source compiled with `-DMAP_TYPE=1` produces `hash-programs.o`
with a two-entry hash map. The hash cases exercise that independent object.
