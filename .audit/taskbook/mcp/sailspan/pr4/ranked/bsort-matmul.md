# EXB2 bsort and matmul

Both candidates use the complete length domain `0..8258` and unconstrained packet bytes on entry. The left input is the published ELF's `xdp` section. The right input is the published portable `ebpf.bin` loaded with `ebpf.json`, with entry and code base zero and no maps or fixups. An independent ELF section extraction and byte comparison matched the interpreter image for all 4040 bsort code bytes and all 4472 matmul code bytes. The ABI uses packet base `0x20000`, context base `0x2000` and stack top `0x4000`. The initial context loads expose the packet base and packet base plus length. The length check at byte PCs `0x28` and `0x40` admits packet accesses only for length 8258 on both rows. [SHA-256 digests and step identity controls](release-inputs.json).

The PCs below are linked byte addresses, eight times the instruction slot printed by `llvm-objdump -d`. All word arithmetic in the program is modulo 2³². The ranks use bounded unsigned 64-bit expressions and the listed index relations keep index arithmetic within both widths. Stack positions below are distances below `r10`; the certificate uses indices into the 1024-byte Sail stack vector.

## bsort

| Cut | Invariant and progress |
| --- | --- |
| `0x600` | `w0` is the round limit in `1..65536`. `w5` is the current round, strictly below the limit. The initial count `N₀` is the word at `r10-32` and satisfies `0 ≤ N₀ ≤ 128`. The input and output spill pointers are `base+64` and `base+64+4N₀` at `r10-24` and `r10-8`. The header reload at `0x600..0x658` rejects a count above `N₀`. A zero count bypasses the copy and sort. |
| `0x6a8` | The current count `n` at `r10-16` satisfies `1 ≤ n ≤ N₀`. The current round is spilled at `r10-160`. For copy index `i = w5−1`, `0 ≤ i < n` and `r3 = 4i`. The instructions at `0x750..0x778` either leave the copy loop or increase `i` by one. |
| `0xb38` | The pass-entry values satisfy `r3 = n` and `w4 = p < n`. The subtract at `0xb40` produces `m = n−p`. A one-element prefix skips comparison and can revisit the pass entry along paths starting at the comparison cut. |
| `0x958` | For pass `p` at `r10-176`, the active prefix length at `r10-120` is `m = n−p`. The adjacent comparison uses right index `j = w4−1` and byte offset `r6 = 4j`, with `1 ≤ j < m`. The two words at indices `j−1` and `j` are compared as unsigned 32-bit values at `0xab8`. A swap executes the eight byte stores at `0xac0..0xb28`. Both branches return to the same progress check. At `0x798..0x7f8` the next comparison increases `j` or moves to the next pass. The update at `0xbc0` increases the round before the branch to `0x600` at `0xbe0`. |

The first rank component is remaining rounds. The second orders round entry, copy and sort. The last two track the active prefix and remaining indices within it, with the copy index in the last component. Accesses to the source words end by offset `64+4N₀`. Output copy, compare, swap and the endpoint reads at `0x818..0x930` end by offset `64+4N₀+4n ≤ 1088`, exclusive. The packet header and status/result fields use offsets below 64. Stack accesses fall in `[r10−176,r10)`.

## matmul

| Cut | Invariant and progress |
| --- | --- |
| `0x610` | Dimension `n = w3` is in `1..26`. The round limit at `r10-32` is in `1..65536`. The range checks are at slots 106–107 and 122–123. Slots 149–166 check the input and output byte lengths `8n²` and `4n²`. The validation index `i = w4` satisfies `0 ≤ i < 2n²`, with `r8 = 4i` and limit `2n²` spilled at `r10-40`. The validate loop checks bytes 1, 2 and 3 of each 32-bit input word, and advances at slots 190–193. |
| `0x888` | The current round `w0` is below the spilled limit. The instructions at slots 274–284 require the dimension reloaded from the packet header to match `w3` before computation. The input base is `base+64`, the result base is `base+64+8n²`, and the element row stride is `4n`. The result-checksum endpoint byte offset at `r10-80` is `4n²−4`. |
| `0xac8` | The row `i` at `r10-168`, column `j` at `r10-120` and inner index `k = w6` each lie in `0..n−1`. `w9 = 4(in+k)` is the A byte offset and `w7 = 4n²+4(j+kn)` is the B byte offset measured from the input base. The row-product and row-byte spills are `in` and `4in`. The B column-start spill at `r10-136` is `4n²+4j`. The accumulator stays symbolic. Slots 384–388 advance `k` and the two input offsets. Slots 389–408 store the C word at offset `4(in+j)` from the result base. Slots 409–422 advance the column or row. Slots 469–471 advance the outer round. |
| `0xc28` | Dot-product completion keeps the row, column, base, and stride relations and uses zero for the last rank component. The accumulated word is free at this cut. |

Before round entry the rank starts with a separate validation phase and `2n²−i`. The computation ranks use remaining rounds and then `n−i`, `n−j` and `n−k` in row-major order. The full validation scan and both input matrices lie in `[64,64+8n²)`. The result stores and checksum endpoint reads lie in `[64+8n²,64+12n²)`, ending by offset 8176, exclusive. The `0x3fff` masks preserve the listed offsets. Stack accesses fall in `[r10−168,r10)`.

## Checked results

The archived CLI reports retain the release hashes, bindings, length contract, modeled PC and edge sets, and SMT-LIB obligations. Coverage counts include segments checked from the inductive cut states. Each image in a pair has the same checked counts.

| Release row | CLI verdict | Modeled PCs | Modeled edges | Rank obligations per image | Machine step bound |
| --- | --- | ---: | ---: | ---: | ---: |
| [bsort](bsort.report.json.gz) | `equivalent` | 462 | 482 | 11 | 353,354,794,479 |
| [matmul](matmul.report.json.gz) | `equivalent` | 516 | 535 | 9 | 24,822,362,100,266 |

Independent replay with Z3 5.1.0 returned `unsat` for all 40 rank obligations and `sat` for both contract queries. Every reported edge was also checked against the released instruction bytes. Omitting the pass-entry cut made the checker reject the repeated PC `0x7d8`. The earlier matmul certificate reached the result write at `0xcb0` with an SMT `unknown`. The cell-completion cut checks the indexed stores with a fresh accumulator, preserving the register and spill relations they need. Replacing the bsort output stride coefficient 4 with 5 failed entry preservation at `0x5f8 → 0x600`. Replacing the matmul input span coefficient 8 with 9 failed at `0x5e8 → 0x610`. Both mutations produced a satisfiable counterexample query on each image.

## Reproduction

Use [bsort.candidate.json](bsort.candidate.json) and [matmul.candidate.json](matmul.candidate.json) with their corresponding release pair manifests. Run `cargo run --release --example ranked_ebpf -- "$release/bsort-ebpf.pair.json" "$certs/bsort.candidate.json"` and repeat with `matmul`. To test the CLI verdict, copy the relevant pair manifest, resolve the paths to the published programs, layout and model, and set its `ranked_certificate` to the candidate. A successful ranked proof requires entry establishment, preservation and strict rank decrease on every transition between cuts, and modeled operations through exit for each loaded image. The candidate files record the proposed obligations.
