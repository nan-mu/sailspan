# Complete libbpf-mcu v0.1.3 release verification

The [pinned release](https://github.com/nan-mu/libbpf-mcu/releases/tag/v0.1.3) contains 13 archives with 143 files. Each package includes its original eBPF ELF, RV32 relocatable object, three images, three layouts, C source, index and report. Every archive matched its published size and SHA-256. Independently packing the ELF sections and applying the release relocations reproduced all 13 interpreter images from eBPF objects and all 13 LLVM AOT images from RV32 objects byte for byte. The formal comparisons used the released JIT bytes.

| Workload | eBPF ELF vs interpreter image | vs LLVM AOT | vs JIT |
| --- | --- | --- | --- |
| just_drop | equivalent | equivalent | equivalent |
| case_mark, case_swap | equivalent | different | equivalent |
| just_tx | equivalent | different | different |
| firewall | undecided | undecided | undecided |
| bsort, copy, fletcher32, log2, matmul, noop, prime, strcmp | undecided | undecided | undecided |

All four differences passed standalone replay. The first differing packet write in case_mark and case_swap starts at byte 81 versus 40. In just_tx the fifth observation writes byte 6 versus 4 for AOT and the third observation reads a map value at width 4 versus 1 for JIT.

The five network workloads cover packet lengths 0 through 1518. Firewall specifies a 256-entry hash map and the model supports four entries. Each of the eight EXB2 programs accepts an 8258-byte request at its functional entry. The 24 full EXB2 comparisons cover lengths 0 through 8258 and report the 4096-byte model capacity. Another 24 comparisons execute the empty-packet rejection path and all return equivalent. The full-domain totals are eight equivalent, four different, and 27 undecided.

The 63 formal reports contain 271 SMT queries. These reports supersede the earlier eight release comparisons in the parent directory for the current runtime model. The earlier files are historical audit evidence. [Reproduction instructions](../../../../../../tests/fixtures/xdp/v0.1.3/README.md)

- [Inventory](inventory.json) includes hashes for each archive and every extracted file.
- [Runtime](runtime.json) records the verifier executable and Jib hash.
- [Results](results.json) summarizes verdicts, queried obligations, query counts and replay status.
- [Compressed reports](reports) retain every formal query, counterexample, contract, binding, loader evidence and model hash.

### Independent review of the comparison path

The implementation review found two ways to compare a program under incorrect
assumptions. The ELF loader could accept a map contract inconsistent with the
compiled map declaration, and could overwrite a stale CO-RE displacement
without checking its local field and width. A separate review found that
reserved eBPF operands could take an ordinary runtime transition. Commit
`ada3bc2` adds declaration, relocation and encoding checks. The original
just_tx array bound to one slot now produces an obligation. Changing the
original case_swap displacement, access width or BTF field type also prevents
a certificate. The encoding regression exercises nine legal and reserved
instruction pairs. Scanning all thirteen released interpreter images found
no instructions rejected by the new encoding checks.

Concrete controls exercised the paths beyond the formal model capacities.
All eight EXB2 kernels completed both rounds on a valid full-sized request
in all three modes. Each AOT image differed from eBPF on the very first
packet store. On those requests JIT and eBPF packet-store sequences matched.
For firewall, all three modes passed independent hit and miss checks on a
full 256-entry hash map. These controls use separate eBPF and RV32 execution
engines and cover the selected inputs. [EXB2 traces](../exb2-concrete.json.gz)
and [firewall results](../firewall-controls.json).

A final independent reviewer also reproduced acceptance of an invalid
interpreter map descriptor with offset 3. Commit `37eb0ba` checks the
minimum offset, alignment and 32-bit extent. The same CLI control then
returned an unresolved binding. The reviewer independently rehashed the
13 archives and 143 files, inspected all 63 saved reports and checked all
eight full-sized EXB2 trace comparisons. No release artifact contained the
invalid descriptor. The review covered these paths and cases; unsupported
model semantics remain explicit in the results.
