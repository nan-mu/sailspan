# noop loop branch feasibility in Isla

The local test runs the unmodified v0.1.3 `noop` eBPF and RV32 JIT
loop bytes with the respective upstream Jib models. Each model
decodes and executes the actual branch. Isla checks its generated
guards in Z3 with the accumulated path constraints. The harness
checks the successor PCs and keeps the entire frame and checkpoint
for the next iteration.

| Control | eBPF PC 1520 | RV32 PC 3352 |
| --- | --- | --- |
| Counter 65534 and symbolic limit 65535–65536 | Exit 1528 and backedge 1368 feasible | Exit 3364 and backedge 3024 feasible |
| Next iteration on the original backedge state | Exit 1528 only | Exit 3364 only |
| Free counter and limit with 1 ≤ n ≤ 65536 and i < n | Backedge rank violation UNSAT | Backedge rank violation UNSAT |
| RV32 counter increment changed to zero | | Backedge feasible, exit absent and rank violation SAT |

The RV32 conditional branch targets the exit. Its fallthrough
executes the instructions that jump back. The test classifies loop
edges by their actual target PC. In the general test, the
counterexample query runs in a solver restored directly from the
actual backedge checkpoint. It uses the successor counter from
the eBPF architectural register or from the four bytes of the
actual RV32 spill slot. The native limit is read from x19. The
positive backedge checkpoint is satisfiable and its rank violation
is unsatisfiable.

Running the test does not require invoking a standalone SMT process.
The fixture instructions, packet-header constraints, and reproduction
command are documented in [the fixture README](../../../../../tests/fixtures/upstream_xdp/README.md).
The test starts at an initialized local header with a seeded counter,
limit, and accumulator. Coverage from the published RV32 entry
and preservation of its full running state at the header remain
open for the whole-program certificate.
