# Sailspan

Sailspan is a research tool for reasoning about the observable behavior of XDP machine programs. It uses Sail models, Isla symbolic execution, and SMT solving to connect program inputs to the operations that occur and the state in which they occur.

## Use cases

- **Explain a packet-processing decision.** Find the packet fields and earlier writes that lead to a selected observation, such as a map lookup, a packet write, or an XDP return action.
- **Inspect an AOT or JIT translation.** Compare supported eBPF and RV32IMC machine artifacts on the same logical inputs. Each artifact has its own entry ABI and physical addresses. The shared input contract and observation profile specify what the comparison means.
- **Investigate a difference.** Use a concrete input and the ordered observations on both sides to locate a divergence. Equal return actions alone do not imply that the program writes the same packet or has the same external effects.

The Rust inference API on `main` builds execution forests and observation trees for linked eBPF XDP programs. The separate `verify` entry point accepts supported eBPF and RV32IMC artifacts for contract-based comparison. The four stages below describe the inference design, not a claim that every stage or architecture is supported by every public entry point.

## Inference algorithm

| Stage | Input | Output |
| --- | --- | --- |
| **1. Prepare the source graph and local relations** | A loaded image, instruction identities, and a bound Sail model. | Straight-line source regions and explicit transfers, guarded local relations, and candidate observation sites. Isla runs the model on local symbolic inputs, without a particular arrival from the program entry. A candidate site is not evidence that an observation has occurred. |
| **2. Propagate demands backwards** | Candidate observations, branch conditions, and existing local relations on the source graph. | The input and intermediate definitions needed for each observation or condition, traced through predecessor regions. A demand can follow a value to its last write. This stage does not decide which routes are feasible. |
| **3. Expand feasible histories** | The legal entry relation and the prepared local relations. | An execution forest of guarded arrivals, successors, and observations. Bind each local relation to the actual incoming symbolic state. Keep distinct feasible arms, and retain unresolved constraints and state in an analysis frontier. |
| **4. Build observation trees** | Confirmed observation occurrences and their predecessor references in the forest. | Trees for selected observations, with leaves referring to occurrences and their histories. Constructing a tree does not rerun Sail or ask the solver to rediscover those histories. |

A conditional transfer with guard `g` is checked in both directions: the current arrival constraints together with `g`, and the same constraints together with `¬g`. For example, if a byte ranges from 0 to 255 and both arms of `x < 3` go to `L`, the two feasible histories at `L` still carry different conditions. A solver result of `UNKNOWN` for an arm leaves that arm unresolved. It is neither a confirmed successor nor a proof that the arm is impossible.

## Mathematical objects

- **Logical inputs and state.** `U` is the legal input domain, and `Σ` is the space of symbolic machine states. An entry binding relates a logical input to an initial machine state. A storage value is tied to a typed location and a version. A memory location identifies its object, byte offset, and access width; a numeric address is not enough to recover that identity or its write history.
- **Local input, output, and relation `(I, O, P)`.** `I` is the set of typed input operands, including incoming values or storage versions required by a region. `O` identifies the resulting definitions and storage versions. `P` preserves the ordered, scoped definitions, applicability guards, and origins of the operations that connect them. Equivalently, the region can be described as `R_b ⊆ Σ × E* × Ω`: an entry state, an ordered sequence of operations from `E`, and an outcome in `Ω` such as a continuation with its target and successor state, a normal return, or a modeled fault. A solver or resource frontier is not a machine outcome in `Ω`.
- **Arrival relation and history.** An arrival relation `A_h ⊆ U × Σ` keeps the original logical input correlated with the state reached along history `h`. Applying a local relation binds that state's values and versions without losing the correlation. Even when histories share evidence, they retain distinct predecessor identities.
- **Occurrence, forest, and tree.** An occurrence identifies an observation at a particular position in a particular execution history, together with the conditions at that position. The forest stores histories and their evidence. An observation tree selects occurrence references and follows their predecessors; it does not replace the forest or identify occurrences solely by program counter or value.

## What comparison establishes

A comparison is relative to the loaded models, a satisfiable common input contract, and a chosen observation profile. A profile may compare ordered observations or the terminal packet, action, and specified external effects. In the ordinary path comparison, the verifier checks coverage of legal inputs and determinism of the chosen projection before ruling out a difference. A reported difference can be replayed on a shared input. Reachable unsupported operations, incomplete coverage, or solver uncertainty can leave the comparison undecided. This is separate from Linux BPF load-time acceptance or behavior on an unmodeled device.

## Results and progress · 2026-12-16

- **Public regression on `main`.** The [linked eBPF regression](tests/t01.rs) checks a single XDP program with symbolic packet inputs and a 32-byte capacity. It expects 17 terminating histories and eight map-lookup leaves, each with a hit case and a miss case. It also checks the order and provenance of selected observations.
- **Development experiments.** Under a one-byte packet contract, the drop-only example produced forests and observation trees for eBPF, RV32 LLVM AOT, and RV32 JIT. Under an 82-byte packet contract, the firewall example produced them for eBPF and RV32 LLVM AOT, and the transmit example for eBPF. In each case the packet bytes remained symbolic. The remaining native cases are not reported as completed here. These runs are separate from `main` and are single-program inference results, not proofs of cross-architecture equivalence.

<a name="run-the-t01-checks"></a>
[Model and ABI assumptions](model/upstream/README.md) · [Packet observation profiles](docs/xdp-packet-delivery.md) · [eBPF load-time checker scope](model/checker.md)
