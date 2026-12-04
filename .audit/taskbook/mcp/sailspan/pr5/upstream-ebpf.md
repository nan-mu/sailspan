# Published EXB2 ELF and interpreter proofs

All eight released EXB2 ELF and packed interpreter pairs passed the normal
verifier with the upstream eBPF model on both sides, over packet lengths
0–8258 and arbitrary legal input bytes. The exact linked machine words
establish step identity. Each side separately executes the upstream Jib
to check its entry, cut invariants, strict rank decrease, and all
reachable outcomes. [Machine and model identities, edges, and bounds](upstream-ebpf.json)

The cut reconstruction quantifies the packet data, context, stack, and
logical registers. It puts the same generalized register values in the
upstream GPRs and reconstructs the architectural slot PC from the linked
byte PC. The event slots and the instruction diagnostic word are fresh
at each arbitrary cut. Every other register must retain its concrete
initialized value at the entry edges and back edges. Each segment also
rejects Isla memory events outside the modeled Sail object state.

The PR4 ranked candidates remain candidates for these checks. The new
noop candidate uses the limit minus the counter as a descending rank.
The normal CLI accepted the rank in a short independent machine fixture
and rejected its constant-rank mutation with a satisfiable back-edge
obligation. The mutated manifest returned `undecided`.

For reproduction, prepare the original release inputs with
[`prepare_matrix`](../../../../../scripts/release_matrix.py) in upstream
mode and run `sailspan verify` for each `*-ebpf.pair.json` manifest.
The runner selects the upstream noop ranked candidate. The remaining
seven candidates, program bytes, bindings, and contracts come from the
original release intake. Fresh Z3 processes confirmed 324 UNSAT induction
queries and eight SAT contract queries.

The five original network ELF/interpreter pairs and eight EXB2 interpreter
short controls also passed the strict per-row proof replay. Combined, the
21 eBPF comparisons used 410 independently rechecked queries.

These results cover eBPF ELF/interpreter lockstep. Native JIT translation
and release-platform obligations remain open.
