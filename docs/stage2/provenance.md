# Machine artifact provenance

The [Stage 1 inventory](../stage1-observations/README.md) and **all archived
Stage 2 machines** bind to [`libbpf-mcu@917cceb7`](https://github.com/nan-mu/libbpf-mcu/tree/917cceb77ec0016820a0b0092916873111004022/experiments).
This pin applies to the [v1 historical and EXB2 checks](validation.md),
the [network ledgers](network.md) and the [effects matrix](effects-matrix.csv).
None of these runs used machines built from `16cbb75`.
The recorded `just_tx` source hash is
`76f3ffe190865db78e9b528939d161122871d304306270d93b9c8b9545fa041b`.

That pinned `just_tx.c` contains the `rxcnt` ARRAY map, key `17`, a map lookup,
and the counter increment. The map read and write events in the historical
Sailspan artifacts therefore belong to that pinned source.

Commit [2363761](https://github.com/nan-mu/libbpf-mcu/commit/23637617238c45e6bedbab4188df19167fb40351)
removed `rxcnt` from `just_tx.c`. The source at that revision has SHA-256
`d4adb29d261cd1da074ff7c7c8d1e8b90f85368bf6ed14af4d09e9cd6ad579db`.
For a new build, record a separate artifact manifest and regenerate the
observations alongside that manifest.

The provenance contract is therefore `(source revision, source hash, object
hash, image hash, layout hash)`. A matching program name alone is insufficient.
An unexplained machine event remains a provenance mismatch until its
source, build input or artifact binding is established.

## Independent JIT oracle

The [independent differential oracle](https://github.com/nan-mu/libbpf-mcu/tree/efbee4e/jit/oracle)
compares the JIT with an interpreter. The raw run at `libbpf-mcu@16cbb75`
recorded **8,222 passes, 27 failures and 523 unsupported cases out of 8,772**.
All 27 disagreements (12 boundary probes and 15 random seeds) occur in the
high 32 bits after unsigned `MOD32` by zero, where pinned `rbpf v0.4.1`
leaves all 64 bits unchanged instead of zero-extending per RFC 9669 §4.1
([PR #12](https://github.com/nan-mu/libbpf-mcu/pull/12), merged at `efbee4e`;
[oracle notes, F2](https://github.com/nan-mu/libbpf-mcu/blob/efbee4e/jit/oracle/NOTES.md)).
Replaying the rBPF probe side with `MOD32` zero extension gives **8,249 passes,
0 failures and 523 unsupported cases out of 8,772** while retaining raw
differences in each case `detail`. Raw pinned `rbpf v0.4.1` alone does not
validate that rule, and unsupported cases supply no agreement evidence.
Evaluating the newer revision with Sailspan requires rebuilding and pinning
the machines, then rerunning the comparisons on those inputs. A separate
static/symbolic rerun on `libbpf-mcu@efbee4e` (`sailspan@2631ffb`, no new QEMU
measurements) is summarized in [Stage 2 README](README.md#efbee4e-static-rerun-2026-12-25)
and archived locally under `.work/stage2-efbee4e-rerun-20261225/`.
