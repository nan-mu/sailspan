# Sailspan

Sailspan extracts guarded XDP observations from eBPF and RV32IMC machine
code with [Sail and Isla](model/README.md). Each program produces its own
forest. A single verifier checks a proposed correspondence between the two
sets of static observation trees. A failed correspondence can coexist with
identical concrete traces.

## Build and test

Use a Rust 2024 toolchain, Z3 with its development library, and LLVM with
the BPF and RISC-V targets. The tests assemble their inputs locally with
`llvm-mc`. Both Sail models are included. Docker is needed for model
regeneration only.

```sh
cargo build --release --locked
cargo test --locked
cargo test --locked --lib t01 -- --nocapture
cargo test --locked --test t01 -- --nocapture
cargo test --locked --test native_comparison --test artifact_replay
```

## Run

A standalone XDP ELF can be analyzed at a fixed packet length directly.

```sh
target/release/sailspan infer program.o --length 64
```

A JSON job takes program paths relative to the job file. An ELF supplies
its own entry and any single map declaration. For a flat RV32 image, supply
an entry offset and a valid placement. A linked image can also supply a
`layout` path beside `program`. Interpreter streams require a layout and an
eBPF binding. These bindings must agree with the portable image.

```json
{
  "packet_length": 1,
  "left": { "program": "program.o" },
  "right": {
    "program": "program.bin",
    "binding": {
      "isa": "rv32",
      "entry": "0",
      "code_base": 32768,
      "packet_base": 131072,
      "ctx_base": 196608,
      "stack_top": 262144
    }
  }
}
```

```sh
target/release/sailspan compare pair.json > report.json
target/release/sailspan replay pair.json report.json
```

Use `infer single.json` with only the left program for a tree inventory.
The Rust API exposes the underlying guards and histories. Use
`whole_model::inference::analyze_xdp`, `analyze_portable` or `rv32::infer`
once per image. Pass the results and the common `InputContract` to
`whole_model::tree_verification::verify`. This function borrows the two
indexes, their original Isla definitions and typed values. It has no
machine input and launches no Sail tasks. The CLI replay command reconstructs
both indexes from the files before checking the reported claims.

Each witness has an `input_index` into `result.inputs`. This table holds
complete logical assignments, including pinned and unused bytes, in order
of first use. Several failed candidates may refer to the same input. Each
claim still identifies its own sites and is checked again under its own
binding. The Rust `replay` function takes one borrowed assignment per
witness. Reports from the earlier inline-input format require a fresh
comparison with this version.

The job fixes a length in bytes. Packet bytes, extra context bytes and map
inputs remain symbolic unless pinned by `fixed_inputs`, for example
`"fixed_inputs": {"packet_0": 7}`. The Rust contract can also span lengths.
Both producers use the same frontier. `max_steps` bounds the number of
instructions on one path. `max_paths` bounds admitted paths, counting
finished paths too. One ordinary successor replaces its predecessor.
A split into k outcomes requires k − 1 extra slots. When a split cannot
fit, the producer preserves any terminal results and all new continuing
guards as unresolved prefixes, including observations already made by
the step. Previously admitted siblings may continue. The number of
unresolved records can therefore exceed the path limit.

A zero allowance leaves a reachable entry unresolved. With one path,
two steps suffice for a constant assignment followed by a return. These
limits control inference and do not model a machine timeout.

A repeated instruction or source can reuse a previously completed
expansion inside one inference. Both producers check the live state,
the incoming conditions and the preceding source output. These are
sufficient checks and can miss semantically equivalent entries. For a
direct branch, all feasible successors must be reusable together.
Each successor receives the current history, a fresh image of the local
declarations and its own guards. The path and step budgets still apply.
The cache never certifies termination. A new private choice, a missing
arm or an inconsistent renaming requires ordinary evaluation.

## Inspect control flow

The Rust API exposes `rv32::source_graph` independently of forward execution.
It retains the original constructor from Sail's `ext_decode` or
`ext_decode_compressed` for each complete linked fetch. A compressed target
inside a longer encoding can begin its own source. The predecessor graph
preserves parallel taken and fallthrough edges even when the target is equal.
Register jumps have open edges. A reverse task lists ancestors along known
links and cannot justify pruning those jumps.

Use `rv32::local_graph` to also run Sail's `xdp_step` on fresh formal
operands before forward exploration. `graph.relations[&pc]` lists the
directions of an eligible instruction. `graph.deferred` records why an
instruction needs a live step, for example to capture an observation or
resolve an indirect transfer.

Forward inference decodes all positions and prepares the formal operand
interface before traversal. It requests a local relation at the first
admitted fetch of each PC. Compilation always uses the original symbolic
operands. A previous branch or register value cannot narrow the result.
The returned graph records the requested positions in `relations` and
`deferred`. A position in neither directory was never requested and may
still be reachable. Use `local_graph` for the exhaustive static directory.
Indirect destinations and overlapping compressed instructions use the
same rule. The scheduling choice does not remove any observation sites.

Both eBPF and RV32 implement `whole_model::local_relation::LocalRelation`.
Each direction has its own operand names, native Isla definitions in binding
order and typed outputs. To check a family of guards, `check_partition`
binds a single value to each input location across directions. It checks
that no assignment enables zero or multiple directions. This is a guard
check under a common machine profile. The machine's register accesses and
updates still require a faithful Sail model and a correct binding.

An RV32 transition with `local_exit = Some(i)` used direction `i` of
its source PC. An uncached visit substitutes the current operands,
checks the guard in the incoming checkpoint and commits the native updates.
Untouched registers and the environment pass through. Specialized reads
such as the PC and validity flags must agree with the prepared profile.
If they change, the engine runs the live Sail step. A live step may still
produce an unresolved prefix. Precomputation alone never makes a path
reachable.

When a native step yields a symbolic target, inference checks for a feasible
fetch address in the step's Isla checkpoint. Each selected successor inherits
the constraint that its destination equals that address. Before specializing
the RV32 frame, the solver must also prove agreement with the architectural
PC. The remaining guard excludes every selected address. Any reachable
remainder outside the image, inconclusive query or budget cutoff keeps an
unresolved prefix. The solver enumerates destinations without enumerating
packet values.

Both producers index observations by their own instruction coordinates and
static role. The shared tree constructor groups cases on the original control
history and retains all predecessor instances. The verifier reads only the
completed indices, Isla definitions and native values.

An empty tree with pending references is a possible future observation.
It contributes no confirmed leaf, guard or payload. Starting at each cutoff,
inference follows instruction positions through structural successors. A
missing rule or open destination retains all known roles and records the
local prefix ID in `unclassified`. Such an upper bound can include
unreachable roles. A verifier may drop pending-only rows only after ruling
out all unresolved guards in the common domain. Reachable cutoffs keep
the result and its denominator uncertified.

## Interpret a report

A tree identifies one static observation position in its own program.
A loop can visit that position repeatedly. Mutually exclusive sites remain
distinct. The verifier first checks that each reachable prefix has an
exhaustive, mutually exclusive continuation and that private choices cannot
change which case or payload occurs at a fixed input. It compares guarded
words for candidate sites of the same family and kind. Each word includes
absence and every visit under the same assignment.

- `Equivalent` requires a nonempty legal domain, complete supported trees,
  mutual uniqueness and a proof for each change of order.
- `Different` refutes the stated tree criterion. The witnesses identify
  absent kinds, individual candidate failures or conflicting inversions.
  Different candidates may need different assignments. Inspect the selected
  sites, occurrences and first divergence before inferring a program effect.
- `Unknown` retains obligations such as ambiguity, an unsupported helper,
  unresolved execution, reachable fault, solver uncertainty or an unproved
  change of order.

Before matching, the verifier links sites from both forests into
`families`. Each row names a logical `resource` and a local report
`family` index. Links cover shared input and guard dependencies, possible
overlap, helper interactions and candidate matches. A read also links to
later sites on its paths. Repeated accesses and uncertain coordinates can
join an entire resource. These conservative components can contain
unrelated operations. Membership alone proves neither a match nor that
events can commute.

For memory and helper sites the verifier proposes logical coordinates
from one reachable first
visit. It then proves them constant across all first-visit cases. Two
different proven locations rule out a match. A variable or unreachable
location keeps all peers of the same kind. Matching still checks the full
ordered word including absence, subsequent visits and payloads.

Each row records its \`first_location\` and how many same-kind peers were
omitted by this proof in \`excluded_by_location\`. A row with no viable
match includes concrete refutations for every same-kind peer, including
those rejected by location. One first-visit assignment can refute an
entire group. Only demonstrated independence can authorize a change in
order.

A fully paired family reports common prefix lengths in `cuts`. At each
cut, both sides have seen the same visits to the paired trees under
the same input. Count visits to each site separately. For each rank,
take the minimum and maximum number of earlier family events across
both forests and all cases. A cut after `n` events is safe when no range
has `min < n <= max`. Shorter executions stop at their actual length.
For example, `ABABA` and `ABBAA` admit lengths 0, 1, 2, 4 and 5.
The second visits to A and B still need an order check.

Two trees confined to disjoint sets of segments cannot cross. The field
`separated_pairs` counts these omitted tree pairs once each. The
verifier checks every remaining pair of matched trees, including pairs
from different families. An incomplete family has no certified cuts.

Each directory uses its own number of static trees as denominator.
Percentages are unavailable if coverage is uncertified or the directory is
empty. One proven difference may coexist with undecided trees.

The verifier allows distinct, total initial XDP pointer projections in
either order. On an exclusive packet it also checks individual reversed
accesses for bounds and independence. Shared access widths, values, keys,
offsets and ordering conflicts remain observable, including writes before
DROP. Matching has no requirement on physical PCs, leaf numbers, ISA step
counts, stack traffic or register allocation.

The guarantees are conditional on the two producers faithfully implementing
their declared model and all relevant execution alternatives. The verifier
covers a bounded deterministic class. Its verdict is neither a proof about
all XDP deployments nor a general decision procedure for infinite traces.
See [the model contract](model/README.md) for its limits.

## Research option for repeated packet writes

The default verifier leaves two identical candidate writes ambiguous. A
separate study asks whether order on one exact interval can distinguish
them. Build with `cargo build --locked --release --features write-order-study`
and set `"criterion":"write-order-study"` in a paired job to opt in.
The feature alone leaves the ordinary criterion active. Compare and replay
must use the same criterion. The report names the selected predicate.

Assume every successful write to the same packet interval retains its
relative position among those writes, including writes of identical
values. Any occurrence bijection preserving that order and the interval
also maps each earlier write on the interval to exactly one such earlier
write on the other side. The two counts must agree. For example, for a
write to byte 0, a preceding write to byte 1 contributes zero. The first
and second write to byte 0 have counts zero and one even if they occur
at unrelated program locations. The count is a property of a visit.
It cannot turn two sites into one.

After checking whole guarded words, the study tests all proven packet
write edges tied at either endpoint. For each visit it counts earlier
writes using one guarded term per prior visit on the active chain. A
satisfying discrepancy must also appear when scanning the concrete model
in order. A retained `PrecedingWrites` witness records both counts and
the selected visit. An unresolved comparison blocks uniqueness. The
remaining static matching, overlap and synchronization checks still
apply. Distinct but overlapping intervals can both have count zero.
Two identical reads can remain ambiguous. This is a conditional research
result about static trees, with no change to the observation inventory.
