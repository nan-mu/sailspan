# Access summary against both upstream Jib models

The normal `verify` entry checks the original `xdp_access` function from
each upstream Jib for mapless JIT pairs with boundary candidates. The
checker executes each function in its own Isla state. It checks return
values, byte-vector updates, the two ordered observation slots, and
feasible successor coverage. The 48 cases cover packet, context and
stack reads and writes of widths 1, 2, 4 and 8. The native stack cases
include its private saves and spill slots.

The release `noop-jit` manifest retained the full 0–8258 packet contract.
The verifier emitted 70 access checks for each model. Fresh Z3 processes
returned UNSAT for all 140. The proof uses the two generated model
identities in the enclosing report. A regression changes the observable
write kind in the original native Jib and the checker finds a
countermodel. A separate build changed the same write kind in the
shared Sail source before rebuilding the RV32 IR. The normal verifier
then reported a countermodel for its one-byte ordered write check.

The access result concerns the shared XDP object operation. The RV32
alignment, split request and commit checks, local translation rules and
composition into a whole-program verdict remain separate obligations.
The released noop JIT pair remains `undecided`.
