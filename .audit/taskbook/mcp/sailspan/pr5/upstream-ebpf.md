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

For reproduction, prepare the original release inputs using
[`prepare_matrix`](../../../../../scripts/release_matrix.py), set both model
paths in each of the eight `*-ebpf.pair.json` manifests to the rebuilt
[`ebpf-xdp.ir`](../../../../../model/ebpf-xdp.ir), and use
[`noop-upstream-ranked.json`](../../../../../tests/fixtures/xdp/v0.1.3/noop-upstream-ranked.json)
in place of the noop single-loop hint. The remaining seven certificates,
the program bytes, bindings, and contracts come from the original
release inventory. Re-run `sailspan verify` for each pair. Fresh Z3 processes
confirmed 324 UNSAT induction queries and eight SAT contract queries.

These results cover eBPF ELF/interpreter lockstep. Native JIT translation
and release-platform obligations remain open.
