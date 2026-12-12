# Sailspan

Sailspan analyzes little-endian ELF64 eBPF relocatable objects. It partitions executable sections into ordinary instruction sequences (nodes) and individual control-flow instructions (boundaries). For each item it executes the Sail model through the Rust `isla-lib` library with fresh symbolic inputs. The resulting JSON contains the disassembly, partition, path predicates, model outcomes and state changes.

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

## Compare existing XDP forests on a finite domain

The opt-in [Rust API](src/whole_model/inference/finite.rs) compares two
`analyze_xdp` forests without loading either machine again. For example,
given forests `a` and `b` inferred with `packet_capacity: 1` and packet
length pinned to one, compare all 256 packets with context bytes 8–15
explicitly fixed to zero.

```rust
use sailspan::whole_model::inference::finite::{Contract, Projection, verify};

let domain = Contract::one_byte([0; 8], Projection::Exit);
let verdict = verify(&a, &b, &domain);
```

`Exit` compares actions. `Ordered` also compares every visible read and
write in execution order. To reuse a projection, call
`Evidence::from_forest` on each side and compare the results with
`left.compare(&right)`. Each history retains the original input and local
observation references. A difference carries both histories at one input.

This finite prototype trusts the supplied inference results. Its claim
covers exactly the listed assignments, all with the same length and no
unbound packet suffix, parameters, maps or helpers. It requires one
complete, deterministic history per assignment. Pending paths, faults,
incompatible bindings and ambiguous tree matches leave equivalence
unknown. The existing pair verifier and T01 checks are independent.

The optional [source-based test](tests/finite_xdp.rs) needs a BPF-capable
Clang and PREVAIL. Set `CLANG` and `PREVAIL` to their executable paths if
they are outside PATH.

```sh
cargo test --locked --test finite_xdp -- --ignored --nocapture
```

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

## Run the analysis

Set `object` to the path of your ELF file.

```sh
cargo run --locked -- "$object" model/ebpf.ir report.json
```

The three arguments are the object, compiled model and destination JSON. The command replaces the destination atomically after evaluation. Object or model setup errors produce a diagnostic and a nonzero exit. When an individual item cannot be analyzed, inspect the item error or path error in the report. A modeled failure such as a rejected store is itself an execution outcome. That path ends at the failing instruction.

## Symbolic memory and virtual registers

```sh
cargo run --locked --example virtual_memory
```

The example consumes a supplied stack, map entry, context and packet. It
prints the accessed cell versions and evaluates two reads from the same
converted packet after alternating fixed and symbolic writes. The standalone
entry uses Isla's SMT expressions and needs the Z3 library.

The upstream eBPF and RV32 `verify` paths use the same location check inside
the shared Sail memory and map-lookup code. The current Sail vectors in each
Isla frame hold the register slots for packet and stack bytes, writable
context bytes, and map value entries. A fixed load reads the current slot
and a fixed store replaces that slot. An unresolved store updates slots
under index equality and a later unresolved load selects from their current
values. A proven local upper bound can limit the number of slots involved.
Ranked entry and cutpoints keep the free packet array and use the same
location check for successful reads and writes to that array. The full-width
index and its guards stay in the current path's checkpoint.
Sail continues to supply context pointer fields, access checks, faults,
helper-call snapshots and byte masks for partial map-value writes.

For a logical object instance `o` and byte offset `p`, let `M(o,p)` be its
current cell (byte, initialization bit, and input-model metadata). The converted
state `V` assigns each `(o,p)` either a current virtual register or an entry in
that object's backing array. The relation `R(M,V)` requires the same object
instances and liveness, and `M(o,p) = V(o,p)` at every offset. References retain
their input bindings and conditions. Numeric addresses may be reused across
object lifetimes.

An access carries a guarded binding to an object and an object-relative byte
offset. The input model supplies the eligible bindings, byte order, ordered
access checks, fault labels, write commit condition, and cell metadata effects.
For a conditional binding, each alternative is represented under its own
condition. Disjoint alternatives can update the same state under their guards.
For overlapping nondeterministic alternatives, continue from separate copies
of the predecessor state. Access checks can use the object's current liveness
and the initialization of the addressed cells. Failure-specific effects, if
any, are applied under the returned failure condition.

For a successful read, the result assembles the current bytes in the supplied
byte order. A committed write replaces only the addressed cells. A fixed write
updates virtual registers. A symbolic read sees those overrides in the current
array image, and a symbolic write extends that image before discarding the old
overrides. Both routes preserve the same byte-level last-writer relation under
the original guards. This is the per-byte aliasing and ordered update scheme of
[K2 §4.2](https://k2.cs.rutgers.edu/wp-content/uploads/sites/85/2021/09/k2.pdf)
expressed with array selects and stores. As in K2 Appendix C.1, known locations
get a specialized route with an exact general case. Map bindings keep the
lookup's key value from the time of lookup, following K2 Appendix B.1. Object
identity is independent of value updates and is renewed by allocation, as in
the [CompCert memory model](https://compcert.org/doc/html/compcert.common.Memory.html).

## Read the report

The instruction table records section, slot, original file offset, bytes, disassembly and relocations. Each node and boundary owns Instruction IDs from this table. A dual-slot LDDW owns a single ID. Slots and the model PC are relative to their section. Boundary target and next fields use Instruction IDs. The next field describes the adjacent instruction in the file.

Single-slot instructions use model-provided `ext_decode`. Double-slot instructions use `decode_ldimm64` with both words. The `execute` entry point receives the decoded instruction and the current path state.

Each node and boundary result refers back to its static item by ID. A path records the executed Instruction IDs, model result, payload, and a local relation. Load `relation.smtlib` into a solver and assert `relation.predicate`. The inputs map identifies the terms for entry registers, byte memory and external bindings. Registers and memory on the output side name the resulting SMT terms. Access records identify the instruction, address, width and value, plus the success flag for a write. Declarations belong to that path. When composing separately analyzed items, rename their private symbols and equate the successor inputs with the predecessor outputs.

A top-level exit carries the final `r0`. The same instruction with an internal caller yields the restored caller state and a stack-free request.

The analysis assumes little-endian execution. `core_encoded_operands` lists Instruction IDs evaluated with the object's encoded CO-RE operands. An LDDW relocation uses the symbolic input `binding.<symbol_index>.<name>`. The ELF symbol index distinguishes local symbols with the same spelling. A call path preserves the model request kind. Its `call` field records the callee Instruction ID when known, the continuation ID, and whether the immediate awaits link-time resolution. The output describes local execution, including possible model exceptions. This local analysis command does not execute helpers or enumerate whole-program paths.

## Rebuild the model

The local analysis command uses the checked-in `model/ebpf.ir`. The T01 checks use [the XDP adapter build](model/upstream/README.md) in `model/ebpf-typed-xdp.ir`. To regenerate it, extract the model from the pinned upstream commit into a temporary directory. Run the two pinned Wolfi compiler packages against that unmodified model. This command uses Docker only for regeneration.

```sh
model_tmp=$(mktemp -d)
git clone --no-checkout https://github.com/OpenSourceVerif/sail-ebpf.git "$model_tmp/upstream"
git -C "$model_tmp/upstream" archive 767a79b954aeec91464303220a65f92008cbdb8f model | tar -x -C "$model_tmp"
docker run --rm -v "$model_tmp/model:/model" -w /model \
  cgr.dev/chainguard/wolfi-base@sha256:f451ed0bb366a673c00f8c785c525714aee443096c7e2376b7b98aa0b74c88d7 \
  /bin/sh -ec 'apk add --no-cache sail=0.20.3-r1 isla-sail=0.20.3-r1 &&
    isla-sail --all-modules --isla-preserve step_program --isla-preserve execute \
      --isla-preserve ext_decode --isla-preserve init_and_run_program \
      --isla-preserve begin_internal_call --isla-preserve finish_tail_call \
      -o ebpf ebpf.sail_project'
cp "$model_tmp/model/ebpf.ir" model/ebpf.ir
```

Compiler-generated local identifiers can change on regeneration. The included IR has SHA-256 `0b600ba1150c13b5090a8ce96b3094b18007cb12e2cb86965615582114918217`. [Upstream Sail model](https://github.com/OpenSourceVerif/sail-ebpf/tree/767a79b954aeec91464303220a65f92008cbdb8f/model)

### Checking a Sail summary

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
