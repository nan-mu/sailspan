# Instruction-table checks

The decoder must inspect every loaded start, including unreachable and
independently declared overlapping encodings. Failure at any position prevents delivery of a
partition, local program, forest or comparison. A concrete or symbolic
register value cannot authorize a register jump.

| Independent input | Required observation |
| --- | --- |
| eBPF fixed-ID helper, register comparison and LDDW | Fixed branch destinations, no separate continuation slot |
| Two skipped eBPF tail calls | Both are indirect in the model |
| Word with second-half C.JR | No implicit entry. Explicit stream exposes the indirect jump |
| Branch into an ADDI high half | Refused without an entry grant. With one, guards select 1104 and 2 and rejoin |
| New entry after return certification | Prior return proof no longer authorizes the return |
| Sequential JIT and compressed AOT | Correct boundaries, no implicit scan at a second halfword |
| Relocated producer and dispatcher pairs | Two native steps, no other entry into the lower instruction |
| Missing, duplicate, stale, odd-displacement or mismatched producer record | No internal grant |
| Final sequential, conditional or unconditional instruction | Check only actual successors |
| Compressed and ordinary jumps mixed with an illegal and a truncated instruction | All rejected offsets in order |
| Same-address arms | Two directions and no empty straight-line program |
| Changed entry, bytes or load address | Stale exit evidence rejected |
| Missing return premise in an untrusted job | Nonzero CLI exit, no report |

`control::tests` enumerates 33,614 five-position tables and entries. It
independently derives adjacent pairs from the cut criterion and checks
ownership, exits, arms and targets. The calculation covers the chosen finite
alphabet. General correctness still depends on the loaded start set,
the native Sail classifier and the external premises for outer returns.

```sh
cargo test --locked --release --lib control::tests
cargo test --locked --release --test instruction_table --test artifact_replay
cargo test --locked --release --test rv32_publication --test rv32_forest
cargo test --locked --release
cargo clippy --locked --all-targets -- -D warnings
```
