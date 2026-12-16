# Sailspan

Sailspan uses Sail and Isla to analyze the observable behavior of XDP machine programs. It tracks how input packets, context, and map state affect the operations a program performs and the action it returns.

## Use cases

- Trace a packet-processing decision back to the input fields and earlier writes that caused it.
- Compare supported eBPF and RV32IMC artifacts, for example to check whether an ahead-of-time or just-in-time translation changes behavior. The two artifacts may use different registers and addresses; they are compared on the same logical inputs under a specified ABI and observation profile. Equal return actions alone do not establish equivalent behavior.

The Rust inference API builds execution forests and observation trees for linked eBPF XDP programs. The separate `verify` entry point accepts supported eBPF and RV32IMC artifacts. Its results apply to the selected observations under the supplied Sail models and input contract. A resolved difference can be replayed; missing semantics, solver uncertainty, or unfinished paths can leave the comparison undecided. This is not a substitute for the Linux BPF verifier or for testing on a target device.

## Algorithm

1. **Build the source graph.** Decode the image into straight-line regions and explicit control transfers. Keep the identity of each branch arm, even when two arms lead to the same target.
2. **Prepare local relations.** Run the corresponding Sail code through Isla with symbolic inputs for each region. Preserve the original guards, ordered definitions, state updates, and operation sites. These relations do not depend on a particular arrival at the region.
3. **Expand feasible histories.** Bind each prepared relation to the state on the current arrival and check the resulting constraints. Keep feasible successors and their histories distinct. Record an unresolved frontier when feasibility or further execution cannot be established; do not treat it as a return or as an infeasible path.
4. **Query observations.** Build observation trees from confirmed occurrences and their predecessors in the execution forest. The trees reference the stored execution evidence rather than running Sail or solving the paths again.

## Mathematical objects

- **Inputs and state.** `U` is the domain of legal logical inputs, and `Σ` is the space of symbolic machine states. Storage locations carry a type, a width, and a version; a memory location also identifies its object and offset. Distinct object or write histories are not identified by numeric addresses alone.
- **Local relation.** For region `b`, `R_b ⊆ Σ × E* × Ω` relates an entry state to an ordered sequence of operations from `E` and an outcome in `Ω`: a continuation with a target and successor state, a normal return, or a modeled fault. The local `(I, O, P)` record identifies input operands, output definitions, and the scoped expressions and guards that connect them.
- **Histories and observations.** Each history `h` carries an arrival relation `A_h ⊆ U × Σ`, preserving the correlation between the original input and the current state. An observation reference identifies a particular occurrence and its prefix. The forest retains predecessor links; a tree selects observation references and traces those links. Unresolved frontiers are analysis results, not outcomes in `Ω`.

<a name="run-the-t01-checks"></a>
[Model and ABI assumptions](model/upstream/README.md) · [Packet observation profiles](docs/xdp-packet-delivery.md) · [eBPF inference API example](tests/t01.rs)
