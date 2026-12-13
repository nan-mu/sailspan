# Instruction-table checks

The decoder must inspect every loaded start, including unreachable and
overlapping encodings. Failure at any position prevents delivery of a
partition, local program, forest or comparison. A concrete or symbolic
register value cannot authorize a register jump.

| Independent input | Required observation |
| --- | --- |
| eBPF fixed-ID helper, register comparison and LDDW | Fixed branch destinations, no separate continuation slot |
| Two skipped eBPF tail calls | Both are indirect in the model |
| Word with a second-half C.JR and a later certified return | Only the inner C.JR is an error |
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
cargo test --locked --release
cargo clippy --locked --all-targets -- -D warnings
```
