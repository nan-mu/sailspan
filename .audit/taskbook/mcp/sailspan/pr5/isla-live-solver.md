# Isla continuation and noop first-arrival proof

The experiment starts at Sailspan d9a6d52 and uses the pinned Isla
revision e9b5d945394277656593a0d429466d7fa0a2b4b3. A scratch patch
retains the Z3 solver only for an exact matching checkpoint on the
same lineage. The sibling of a symbolic fork restores the original
guard and checkpoint in its own context. A shared-context control
failed on duplicate Z3 enumeration sort declarations.

| Same 224 instruction expansions | Fresh solver (s) | Retained solver (s) |
| --- | ---: | ---: |
| Run 1 | 38.99 | 13.00 |
| Run 2 | 39.06 | 15.33 |
| Run 3 | 39.71 | 13.09 |
| Median | 39.06 | 13.09 |

The timed model-call total fell by 66.5 percent. The timers exclude
setup, printing, the fingerprint run and final retained-context
disposal. A separate differential pass compared the ordered
successor and observation stream, the modeled register values and
the exported SMT declarations and predicates. These matched at all
224 expansions, including the three forks and one terminal path.

The original release entry was traversed with all 8,267 named
inputs unconstrained except by the original 0–8258 packet-length
domain. The first traversal timed out at 220 seconds after completing
PC 2784. The bounded retry finished in 312.67 wall seconds with 1,073
instruction expansions, 12 terminated paths, one SAT first arrival
at RV32 PC 3024, and zero pending paths. The first arrival was saved
after 813 expansions.

| Query over the actual entry relation | Z3 |
| --- | --- |
| Original contract feasibility | SAT |
| XOR of eBPF PC 1368 and RV32 PC 3024 first-arrival conditions | UNSAT |
| Both entries feasible on one shared logical input | SAT |
| Limit, counter, accumulator or logical packet content disagrees | UNSAT |
| Control with the native x19 limit replaced by zero | SAT mismatch |
| Control with the native first arrival removed | SAT coverage gap |

A separate Z3 process reproduced the four positive query polarities.
The comparison binds shared logical inputs by name and uses both
actual Sail path predicates. The eBPF side is the previously
recorded entry-reachable relation. This establishes entry coverage
and the listed data relationship. Preserving and relating the full
native private state across the induction cut, and proving the
remaining JIT transfers and observations, remain whole-program
obligations. The experimental executor stays outside the normal
verifier.
