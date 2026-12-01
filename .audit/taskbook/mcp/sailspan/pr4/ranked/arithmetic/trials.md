# Candidate trials

All commands ran from the root of the a05026d worktree. The release inputs came from `/Volumes/SSD/.t3/worktrees/sailspan/agent-pr4-xdp-equivalen-670f7377e73d6f02/.work/revision-integrated`. The release manifests kept their full packet domain and their original analysis budgets of 2048 steps and 16384 path expansions.

| Workload and candidate | CLI command | Evidence |
| --- | --- | --- |
| log2 [two cuts](log2.two-cut.candidate.json) | `target/release/sailspan verify .work/arithmetic/log2.pair.json > .work/arithmetic/log2.initial.json` | Interrupted while exploring indexed reads and subsequent computation. No completed proof report. |
| log2 two cuts, diagnostic run | `SAILSPAN_ARITHMETIC_TRACE=1 target/release/sailspan verify .work/arithmetic/log2.pair.json > .work/arithmetic/log2.trace.json 2> .work/arithmetic/log2.trace.log` | Interrupted after the walk reached slot 256 at byte PC `0x800`. [Final logged PCs](log2.two-cut.trace-tail.txt). |
| log2 [five cuts](log2.staged.candidate.json) | `SAILSPAN_ARITHMETIC_TRACE=1 target/release/sailspan verify .work/arithmetic/log2.staged.pair.json > .work/arithmetic/log2.staged.trace.json 2> .work/arithmetic/log2.staged.trace.log` | `equivalent` with both sides established and no open obligations. [Report](log2.report.json.gz). |
| log2 [bit-stage cuts](log2.bit-stages.candidate.json) | `target/release/sailspan verify .work/arithmetic/log2.bit-stages.pair.json > .work/arithmetic/log2.bit-stages.json` | Interrupted after the five-cut result finished. No completed proof report for this candidate. |
| prime [three cuts](prime.candidate.json) | `target/release/sailspan verify .work/arithmetic/prime.pair.json > .work/arithmetic/prime.initial.json` | `undecided`. The ELF proof was established. The interpreter returned solver unknown at byte PC `0x9d0`. [Trial summary](prime.three-cut-trials.json). |
| prime three cuts, diagnostic run | `SAILSPAN_ARITHMETIC_TRACE=1 target/release/sailspan verify .work/arithmetic/prime.pair.json > .work/arithmetic/prime.trace.json 2> .work/arithmetic/prime.trace.log` | `undecided`. The ELF proof was established. The interpreter returned solver unknown at byte PC `0x808`. [Trial summary](prime.three-cut-trials.json). |
| prime [five cuts](prime.staged.candidate.json) | `target/release/sailspan verify .work/arithmetic/prime.staged.pair.json > .work/arithmetic/prime.staged.json` | `equivalent` with both sides established and no open obligations. [Report](prime.report.json.gz). |
| prime zero-rank control | `target/release/sailspan verify .work/arithmetic/prime.zero-rank.pair.json > .work/arithmetic/prime.zero-rank.report.json` | Changing the first rank bound from 65536 to zero made the entry-to-`0x650` induction query satisfiable on both sides. The CLI returned `undecided`. [Report](prime.zero-rank.report.json.gz). |

The diagnostic builds added an `eprintln!` before each walk step, gated on `SAILSPAN_ARITHMETIC_TRACE`. The checked transitions, solver calls and certificate assertions were identical. The temporary logging was removed from the source and the normal CLI was rebuilt before running the bit-stage variant and the zero-rank control.

The prime five-cut candidate limits the divisor counter to 91 and stops the divisor segment before checksum and output instructions, so the solver can discharge the progress obligations without carrying the division and remainder constraints through each output path.

## Guarded packet array cross-check

The same five-cut certificates also finished on sibling commit `cab1167`. This version uses guarded SMT arrays at the cuts. Verdicts, coverage, machine step bounds and replay outcomes matched the original checker. [Cross-check summary](cab1167-recheck.json).

```sh
mkdir -p .work/arithmetic/cab1167
git archive cab1167 Cargo.toml Cargo.lock src model | tar -x -C .work/arithmetic/cab1167
cargo build --offline --release --manifest-path .work/arithmetic/cab1167/Cargo.toml --target-dir target
cp target/release/sailspan .work/arithmetic/sailspan-cab1167
.work/arithmetic/sailspan-cab1167 verify .work/arithmetic/log2.staged.pair.json > .work/arithmetic/log2.staged.cab1167.json
.work/arithmetic/sailspan-cab1167 verify .work/arithmetic/prime.staged.pair.json > .work/arithmetic/prime.staged.cab1167.json
python3 .audit/taskbook/mcp/sailspan/pr4/ranked/arithmetic/recheck-queries.py .work/arithmetic/log2.staged.cab1167.json > .work/arithmetic/log2.staged.cab1167.recheck.txt
python3 .audit/taskbook/mcp/sailspan/pr4/ranked/arithmetic/recheck-queries.py .work/arithmetic/prime.staged.cab1167.json > .work/arithmetic/prime.staged.cab1167.recheck.txt
```
