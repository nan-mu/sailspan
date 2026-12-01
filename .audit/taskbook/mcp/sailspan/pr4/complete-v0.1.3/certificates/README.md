# Certificates for four libbpf-mcu v0.1.3 differences

The four compressed certificates contain the inputs, ordered observations, original file offsets, and identities used by the checker. Both programs and all RV32 layouts were checked against the release inventory. The pair manifests used the original packet length domain of 0 through 1518. Both just_tx manifests bind the 256-entry array map with four-byte values. The generated Jib used by both sides had SHA-256 `f2ff71ef489636adae29a2e84936912fec166544c3bf435bca13c76ba5e14298`. Z3 reported version 5.1.0, 64 bit.

| Pair | Witness packet length | First differing observation (1-based) | eBPF file offset and access | RV32 file offset and access |
| --- | ---: | ---: | --- | --- |
| case_mark × LLVM AOT | 487 | 1 | 608, byte store to packet + 81, value 50 | 288, byte store to packet + 40, value 0 |
| case_swap × LLVM AOT | 487 | 1 | 608, byte store to packet + 81, value 50 | 288, byte store to packet + 40, value 0 |
| just_tx × LLVM AOT | 511 | 5 | 648, byte store to packet + 6, value 0 | 344, byte store to packet + 4, value 0 |
| just_tx × JIT | 1407 | 3 | 608, four-byte read from map entry + 0 | 1428, one-byte read from map entry + 0 |

The first two rows have an empty observation prefix. Both just_tx rows start with helper 1 and a successful lookup of key 17 in map 1. The AOT row also agrees on the four-byte read of zero and four-byte write of one before its first packet store. The JIT row reads zero on both sides, with different access widths.

Standalone replay also returned `different` for all four rows. For each row, normal verification returned `different`. Its fixed input domain check and dual path reachability check both returned `sat`. Its query for an earlier discrepancy or equality at the reported index returned `unsat`. The checker regenerated symbolic executions, checked the pinned input against Φ, found a feasible completed path on each side and rejected any reachable unfinished path. It checked that no feasible completed path diverges from the recorded trace, including instruction file offsets and all event fields. A separate SMT check excluded an earlier discrepancy or equality at the claimed index after the traces were established. This check uses the archived claim and trusted pair manifest and regenerates its own queries.

The raw instruction cross-check reads bytes at the claimed file offsets. For case_mark and case_swap, the eBPF context load leaves the packet base in r1 and the AOT packet base is x11. Decoding the byte stores gives displacements 81 and 40. For just_tx AOT, r6 and x10 hold the packet base at the stores, giving displacements 6 and 4. For just_tx JIT, the successful array lookup supplies the map-value pointer to r1 and x5 at the read. The eBPF word load and RV32 unsigned-byte load both use displacement zero. These instructions exercise the eBPF memory cases in `bpf_step`, the RV32 store dispatch or `rv_load`, and the packet or map branch of `access` in [xdp.sail](../../../../../../../model/xdp.sail). The lookup prefix uses `lookup`.

## Reproduce

Use the four `*.pair.json` files from the release matrix directory and the corresponding `artifacts` and `xdp.ir` files. The controls here used the parent worktree's `.work/matrix-v013-reviewed` directory. See the [release reproduction instructions](../../../../../../../tests/fixtures/xdp/v0.1.3/README.md) to restore the release inputs.

```sh
cargo build --locked
audit=.audit/taskbook/mcp/sailspan/pr4/complete-v0.1.3/certificates
mkdir -p .work/certificates
for row in case_mark-llvm-aot case_swap-llvm-aot just_tx-llvm-aot just_tx-jit; do
  pair="$MATRIX/$row.pair.json"
  output=".work/certificates/$row"
  target/debug/sailspan verify "$pair" > "$output.json"
  gzip -dc "$audit/$row.json.gz" > "$output.archived.json"
  target/debug/sailspan check-certificate "$pair" "$output.archived.json" > "$output.checked.json"
  target/debug/sailspan replay "$pair" "$output.archived.json" > "$output.replay.json"
  python3 scripts/check_release_access.py "$pair" "$output.archived.json"
done
cargo test --locked
```

The verification JSON includes the generated SMT-LIB and result for each query. The compact archive retains the claim and identities. Changing the left case_mark store value from 50 to 51 returned exit status 1 with `left replay observations differ from the witness`. The CLI integration test also rejects a changed instruction file offset.

## Limits

The certificate establishes an existential difference in ordered observations. It shares the Sail/Jib model, loader, Isla execution, and event projection with the verifier. The raw instruction control independently decodes access direction, width, and displacement for these release rows, using base-register provenance from the listings. The control does not independently execute the entire ABI or validate every Sail transition. Full independent model validation remains a separate taskbook obligation. The checker itself is independent of the four workloads and can consume EXB2 AOT witnesses when the model can execute the chosen legal input.
