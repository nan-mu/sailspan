# Sailspan

Sailspan infers symbolic observation trees for a linked, single-function
XDP program. The upstream Sail model executes through Isla. Each tree
references actual occurrences in the shared forest, including observations
made before a fault or an unfinished path.

## Run the T01 checks

Use Rust 1.100 with the Z3 native library. Install `libz3-dev` and `z3` on
Debian or `z3` with Homebrew on macOS. The checked-in
[upstream XDP model](model/upstream/README.md) and Cargo lockfile pin the
Sail input and Isla revision. No model rebuild or eBPF compiler is needed.

```sh
cargo test --locked -- --nocapture
```

All seven checks share [T01](tests/common/mod.rs), a little-endian eBPF
ELF built in memory. It has 36 instructions in 37 slots, a bounded loop,
a store targeting either the packet or the private stack, and a lookup
in a single-entry hash map. The [six unit checks](src/whole_model/inference/t01.rs)
cover partitioning, the reverse graph, symbolic histories, queries over
an independently constructed forest, native I/O and operand mapping.
The [integration check](tests/t01.rs) calls
`sailspan::whole_model::inference::analyze_xdp` through the public API.
With packet lengths from 0 through 32 bytes, expect 17 exit histories
and eight lookup requests, each with hit and miss outcomes.

These checks concern execution under the eBPF XDP model. Linux verifier
acceptance, comparisons across architectures and Rocq proofs are separate.

## Verify a program pair

Set `pair` to the path of your JSON pair manifest. The verifier needs the `z3` executable on PATH. Paths in the manifest are relative to the manifest file. The two sides can use different instruction sets, entry points, addresses and model revisions.

```sh
cargo run --locked -- verify "$pair" > difference.json
cargo run --locked -- replay "$pair" difference.json > replay.json
cargo run --locked -- check-certificate "$pair" difference.json > checked.json
```

The [upstream XDP models](model/upstream/README.md) execute the eBPF ELF
and the chip-independent RV32IMC image. For a portable RV32 image,
`code_base: 0` binds the image slot. With a verified helper relocation,
`lookup_target: 0` binds the dispatcher symbol separately.

Read `result.verdict`. The ordinary path comparison establishes equivalence through contract satisfiability, complete terminating-path coverage, determinism and an unsatisfiable query for different ordered observations. A mapless eBPF pair can also supply a `loop_invariant` hint. This proof checks exact loaded transition identity, the original contract’s satisfiability, and each side’s termination and operation coverage under the reviewed Sail model. Each return to the cut must preserve the invariant and strictly increase the bounded counter. The report records the instantiated invariant, checks, visited PCs and edges in `termination`. A `different` result includes the shared input, both concrete event lists with original file byte offsets, and the zero-based index of the first difference. The verifier reruns both machine programs at that input. The standalone replay command checks the artifact hashes, bindings, contract and budgets before checking the witness again. Each query records the SMT-LIB script and Z3 response. `undecided` includes reachable missing semantics or other remaining obligations. `invalid_contract` identifies an empty or inconsistent input domain. Successful report generation exits zero for all four verdicts.

The `load_time` field separately records the eBPF abstract checker's transitions and verdict for its Linux v6.12 XDP fragment. Runtime comparisons describe the supplied machine code under the bound initial state. The optional `checker` path selects a checker IR for an individual side. [Checker semantics and scope](model/checker.md)

Each side supplies `program`, `model` and `binding`. eBPF accepts a little-endian relocatable ELF and a function or section name. A published map-indexed eBPF image instead uses its interpreter layout and decimal byte entry offset. The load-time checker applies to ELF inputs. RV32 accepts a little-endian image and a byte entry offset (a decimal or hexadecimal string). Supply `layout` for a portable release image so the loader resolves its code regions, data, map symbols and helper fixups. Each result identifies the original image, runtime model, checker and supplied layout by SHA-256.

For nested loops, `ranked_certificate` names a JSON file with cutpoints keyed by linked eBPF byte PC. Each cut supplies an invariant and a tuple of bounded unsigned integers. The checker verifies the invariant at entry to each cut and strict lexicographic decrease between cuts. Any reachable cycle outside the proposed cuts leaves an obligation. Each side exports its segment coverage and SMT queries.

The common contract includes:

* `max_packet_length` (required) and `min_packet_length` (default zero), both inclusive in bytes. The current model can represent up to 8258 packet bytes. Larger target bounds leave a model obligation.
* `fixed_bytes` optionally maps packet offsets to concrete bytes. Each such byte must exist in the packet. All other bytes and the length range over their legal values.
* At the manifest root, `witness_inputs` optionally names a JSON file mapping logical input names to candidate values. Unlisted inputs remain free within the contract. The verifier checks candidate admissibility and searches that subdomain for a difference. If it finds none, the verdict is `undecided`.
* `map` optionally declares a logical map identity, kind, entry count and value width. Initial values and hash key presence are shared symbolic inputs. A helper lookup takes its key from the current state. Repeated accesses see earlier writes. The contract assumes exclusive access during the invocation.
* `parameters` optionally maps logical scalar argument names to bit widths. Each side maps every name to an ISA register through `binding.parameter_registers`. Values are zero-extended into the bound registers. `fixed_inputs` can fix input components, for example `arg_mode`, a context byte such as `ctx_8`, or `map_value_0`.

The default entry binding places the packet at 0x1000, the context at 0x2000 and the stack top at 0x4000. The runtime initializes unbound registers and stack bytes to zero, binds the context and stack registers according to the ISA, and supplies a top-level RV32 return address. The proof applies to this entry ABI. The context's first two little-endian words describe data and data_end. Offsets 8 through 15 are symbolic context bytes. Packet and context writes retain their order, logical byte offset, width and value. Helper and map operations retain logical identities across distinct physical bases. Each access is one event at its architectural width.

`max_steps` bounds executed instructions per path and `max_paths` bounds the total number of instruction states expanded per side. Reaching either budget with a feasible continuation yields an obligation. Cycles execute as long as the budgets permit.

The checked-in models implement a documented instruction and helper subset. [Sail model entries, observations and limits](model/README.md)

### Packet delivery comparisons

For the upstream packet-only profile, add `"observation": "packet_delivery"`
to the pair manifest. The verifier compares the terminating packet and action
from the actual Sail state. It records the raw ordered trace separately for
a difference witness and authenticates both views during replay and certificate
checking. The [profile and packet memory rules](docs/xdp-packet-delivery.md)
describe the precise scope and the paths that retain proof obligations.

### Representative packet lengths

Run `sailspan coverage MANIFEST.json` with your coverage manifest.
The manifest names one machine object and its model, binding, and optional
layout using the same fields as a paired side. The full `contract` remains in
force. Each sample sets a `length`, with optional `fixed_bytes` and
`fixed_inputs`. Use `fixed_bytes` to require the indicated byte to be present
in the live packet. Unlisted inputs remain symbolic.

A class is one completed derivation through the machine's Node and Boundary
relations. It retains the path condition and ordered observation locations.
The checker executes the machine once with symbolic length and intersects the
exported relations with each sample. Different feasible derivations remain
separate even if their actions match. The report includes the sample
predicates, legal-sample results, reachable class IDs, completed region
sequences and observations, and a legal input for each omitted class. The
exported queries check each claim and the absence of a completed-class gap in
the full contract. A reachable unfinished execution or solver failure leaves
the result `undecided`. This entry currently enumerates completed paths
within the step and expansion budgets. Inductive loop families still require
a coverage proof.

## Inspect one program

```sh
cargo run --locked -- infer "$object" --length 64
```

The argument fixes the logical packet length. Packet contents stay symbolic.
The command uses the linked XDP entry and the pinned upstream Sail model.
It lists actual observation sites, leaves and cases, including prefixes of
unresolved histories. Faults and remaining analysis obligations are separate.
This inventory makes no equivalence claim. The library entry
`whole_model::inference::analyze_xdp` also returns the underlying native
relations and observation histories.

## Checking a Sail summary

`sailspan summarize PAIR.json` writes a candidate for the two entry
instructions on each side of an eBPF pair. Save it and use the same manifest
to check the machine words against the generated Sail model. The same
summary can be read against another packet domain when the images, models,
layouts, bindings and rules match. Each check records the actual manifest and
input contract and satisfiability query in its result, along with the
generated instance source, its SHA-256, checker binary identity, theorem
assumptions and recursive library context.

```sh
sailspan summarize "$pair" > summary.json
sailspan verify "$pair" --check-summary summary.json "$support" "$ebpf_sources"
```

Set `support` to the directory containing the two unpacked support source trees and `ebpf_sources` to the
directory containing the generated `ebpf_xdp_types.v` and `ebpf_xdp.v`. The
checker rebuilds the pinned support sources, model, and per-side propositions
in a fresh directory using Rocq 9.2. It then runs the recursive compiled-library
check. The [model build instructions](docs/sail-rocq-bridge.md) identify the
source and toolchain versions.

For a two-instruction image consisting of `mov32 r0, imm; exit`,
the constant-return rule checks both adapter event records after each
step. From the actual entry it proves, for every additional execution budget,
that the first terminal event occurs on the second fetch and that the packet,
length, context, map arrays, stack and read-only data are unchanged. The pair
theorems compare the complete traces and, for a shared initial packet and
length, the final packet. For a prefix at entry zero
consisting of `add64 r0,1; jne r0,5,-2`, the loop rule checks the upstream
instruction executor at the two cutpoints. Starting from word `x`, after
`k` backedges the next header contains `(x+k) mod 2^64`. The first
fallthrough requires every earlier comparison to branch and the current
incremented value to equal five. For every entry word the exact number of
backedges is `(4-x) mod 2^64`. Its successor has slot PC 2 and preserves
the entry packet. Each candidate records the applicable entry register
conditions, linked instruction offsets, model, rule, and input identities.

The checker returns `equivalent` with `certification.kind = whole_program_rocq`
when both whole-image theorems prove the same observable constant return.
A loop-prefix result reports its checked local components with an `undecided`
verdict. Model identity, image loading and the common-input encoding are part
of the trusted boundary. Altering a saved claim invalidates its receipt.
