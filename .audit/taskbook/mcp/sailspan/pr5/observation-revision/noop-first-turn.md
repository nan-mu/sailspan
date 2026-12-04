# Released noop JIT first loop turn

Astra independently showed that both `n = 1` and `n > 1` are satisfiable
at the actual initial arrival at PC 3024. The follow-up retained the
complete running RV32 frame and Isla checkpoint at that PC. It continued
through the first turn of the original release loop. The input contract
remained 0–8258 with 8,267 named logical inputs.

| Actual control transfer | Feasibility | Guard differs from the first-arrival domain restricted by | Guard difference | Counter or limit mismatch |
| --- | --- | --- | --- | --- |
| Backedge to PC 3024 | SAT | `n > 1` | UNSAT | UNSAT |
| Exit to PC 3364 | SAT | `n = 1` | UNSAT | UNSAT |

Both branch checkpoints show the real counter has advanced from 0 to 1
and the limit is unchanged. `n` is read from the original logical packet
inputs. The counter is read from the actual RV32 spill bytes. Isla checked
the genuine Sail branch guards before emitting the two continuations.
Seven exported queries were replayed with `z3 -smt2 -in`.
[SMT queries](noop-first-turn.queries.json.gz)

The experiment uses the [same isolated retained-solver harness](../isla-live-solver.md)
as the original entry test. Its worklist takes each real successor unchanged.
The harness recorded first arrival after 813 instruction expansions and both
first-turn outcomes after 896. On the one-turn exit it continued through PC 3696
and hit the 650-second total budget with PC 3700 next. Target-side completion,
induction across further turns, and the cross-ISA observation relation remain
open. The experiment supplies local evidence only.
