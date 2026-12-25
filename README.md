# Sailspan

Sailspan traces the observable behavior of XDP machine programs back to their inputs. A result can explain which packet bytes, context fields, or map entries led to a read, a write, a helper call, or a return. It can also help investigate whether two machine artifacts handle the same logical inputs differently under a stated contract.

The project brings its own observation model to the [Sail and Isla toolchain](model/upstream/README.md). Sail defines the machine semantics; Isla supplies symbolic executions. Sailspan connects the resulting operations to XDP objects and records the conditions and histories that produced them.

<a name="run-the-t01-checks"></a>

## Run the linked eBPF example

From a checkout, use Rust and Cargo with Edition 2024 support and the native Z3 library available to the linker. Install LLVM with the BPF and RISC-V targets. The repository includes the eBPF model IR and the test builds its own ELF fixture using LLVM, so this example does not require a board, an eBPF compiler, or a Sail rebuild. Cargo may need network access to fetch the locked dependencies.

```sh
cargo test --locked --test t01 -- --nocapture
```

[T01](tests/t01.rs) analyzes a linked eBPF XDP program with symbolic packet inputs and a 32-byte packet capacity. The test expects 17 terminating histories and eight map-lookup leaves, each with a hit and a miss case. It checks which write supplied selected read bytes and verifies the order and source positions of observations. See [the fixture](tests/common/mod.rs) and [the model build and ABI notes](model/upstream/README.md) to inspect the two inputs to the analysis.

## What you can ask

- **Why did this observation occur?** Inspect the conditions at a packet write, map lookup, or return, along with the relevant earlier reads and writes.
- **What did a translation change?** Compare supported eBPF and RV32IMC artifacts using the same logical inputs. The artifacts can have different physical addresses and entry ABIs.
- **Does the difference matter for the chosen contract?** Two artifacts can return the same XDP action and still deliver different packet bytes or perform different external operations. The [model contract](model/README.md) states which differences are included.

Sailspan extracts guarded XDP observations from eBPF and RV32IMC machine
code with [Sail and Isla](model/README.md). Each program produces its own
forest. A single verifier checks a proposed correspondence between the two
sets of static observation trees. A failed correspondence can coexist with
identical concrete traces.

## How inference works

| Stage | Input | Result |
| --- | --- | --- |
| **1. Prepare** | A machine image, trusted entries, and a bound Sail model | Split instructions into straight-line regions and explicit transfers. Run Isla on each region's symbolic inputs, independently of any particular arrival. Record local relations and candidate observation sites. |
| **2. Trace demands back** | Candidate observations, branch conditions, and local relations | Find the earlier definitions needed for each observation or condition. This identifies dependencies, not feasible routes. |
| **3. Follow feasible arrivals** | The legal entry relation and prepared local relations | Apply each relation to the actual incoming symbolic state. Record feasible successors and observations; retain unresolved cases in a frontier. |
| **4. Query observations** | Confirmed occurrences and their predecessor references | Build observation trees by following references into the forest. This does not rerun Sail or solve for the paths again. |

For a branch with guard `g`, the two tests are the arrival constraints with `g` and with `¬g`. Consider `x < 3` for an unconstrained byte, with both arms reaching the same destination. Both histories remain feasible, with different conditions. `UNKNOWN` leaves an arm open; only an infeasibility result justifies excluding it.

## What the analysis stores

- **Typed state.** A value belongs to a typed register or a versioned memory object. Object identity, offset, width, and version distinguish reads and writes even when numeric addresses coincide.
- **Local inputs, outputs, and relation `(I, O, P)`.** `I` names the typed incoming values and versions supplied to the region; `O` names the resulting definitions and versions. `P` binds the two through scoped definitions, guards, and ordered operations with source identities. A region can be viewed as a relation `R_b ⊆ Σ × E* × Ω` between an input state, an ordered event word, and a machine outcome such as a continuation, return, or modeled fault.
- **Arrival relations and observations.** An arrival relates an original legal input to the state reached along a history. The execution forest stores these histories and their evidence; an observation tree indexes confirmed occurrences. Shared evidence does not erase the identities of the different arrivals. Unresolved analyses are recorded separately from machine outcomes.

## Evidence and limits

The [Stage 1 proofs](proof/stage1/README.md) establish conditional soundness and completeness for the exploration model. The [observation audit](docs/stage1-observations/README.md) records the sites found for 39 machine images at fixed packet lengths. Eight programs exercised only the short-packet exit. These checks do not establish cross-program equivalence.

The [independent extraction check](docs/stage2/validation.md#checking-one-extraction) compares a forest with a native step record on one input and lists the premises for exact history coverage.

The [Stage 2 evidence ledger](docs/stage2/README.md) keeps the historical
[`libbpf-mcu@917cceb7`](docs/stage2/provenance.md) archive intact and records
a separate static/symbolic rerun on `libbpf-mcu@efbee4e` with
`sailspan@2631ffb` (no new QEMU run). Both assume one non-preempted invocation,
an exclusive packet, at most one map of up to 256 slots and independent
`TrustedOuterExits` grants for outer returns.

| Experiment | Scope and result |
| --- | --- |
| [EXB2 bodies (`917cceb7` archive)](docs/stage2/validation.md) | v1, 24 pairs. Each fixes a single 8,258-byte known-answer request. |
| [Five network programs (`917cceb7` archive)](docs/stage2/network.md) | 15 pairs per domain, fixed lengths and symbolic `0..1518`. v2 receipts (reader supports v2–v6). Strict `effects` finds 13/15 `Equivalent` (`firewall-jit` and `just_tx-jit` `Different`); explicit `--isolated-map` yields 15/15 `Equivalent`. |
| [`libbpf-mcu@efbee4e` rerun (`2631ffb`)](docs/stage2/README.md#efbee4e-static-rerun-2026-12-25) | 15 programs × 3 modes built (36/39 comparable machines byte-identical to `917cceb7`; `just_tx` removed `rxcnt` in `2363761`). Network v6: fixed 216 plans / 519 swaps, `0..1518` 234 plans / 525 swaps; strict `effects` **14/15 `Equivalent`** (only `firewall-jit` remains `Different`, 6 vs 12 barriers), `--isolated-map` **15/15 `Equivalent`**. EXB2 v6 (**single fixed 8,258B request per program**): 24/24 `Conditional` refinement, 16/8 original tree, 24 plans / 3,460 swaps, 24/24 strict & isolated `Equivalent`. Marker controls: 3/3 `Different` at `packet[77]` (1 vs 2; supplemental `match` `Partial / Review`). 267/267 replays, 534/534 tamper rejections, 60/60 `export-cert` → `sailspan-cert-check` certificates. |

[`CertCheck`](proof/checker/README.md) checks supplied finite event words
at one input (with single-input replay export via `sailspan export-cert`).
Full-domain claims still trust Rust, the loader, artifact provenance,
Sail, `isla-lib`, SMT encoding and Z3. The [independent JIT
oracle](docs/stage2/provenance.md#independent-jit-oracle) at `16cbb75`
had 27 raw failures and 523 unsupported cases out of 8,772; `libbpf-mcu`
PR #12 (`efbee4e`) attributed those 27 cases to `rbpf v0.4.1` omitting
RFC 9669 §4.1 MOD32 zero extension (8,249 pass / 0 fail / 523 unsupported
with the probe-side replay).

## Build and test

Use a Rust 2024 toolchain, Z3 with its development library, and LLVM with
the BPF and RISC-V targets. The tests assemble their inputs locally with
`llvm-mc`. Both Sail models are included. Docker is needed for model
regeneration only.

The [verification script](scripts/verify_all.sh) runs locked Cargo tests
for both Sailspan and the standalone certificate checker. It builds in
a temporary directory unless you set `CARGO_TARGET_DIR`. [CI](.github/workflows/verify.yml)
runs the default checks and checks whitespace in the proposed changes.

```sh
./scripts/verify_all.sh
./scripts/verify_all.sh --with-rocq --with-ignored
```

`--with-rocq` adds Stage 1, Stage 2, Sail model, end-to-end and checker
proofs plus the Rust/OCaml differential test. Activate Rocq 9.2 with
Stdlib and `ocamlc` on `PATH`. `--with-ignored` adds two exhaustive Rust
oracles. For [read-only archive replay](docs/stage2/effects.md#replaying-evidence)
also set `SAILSPAN_STAGE2_HOST` to the historical inputs and
`SAILSPAN_STAGE2_EFFECTS` to the directory containing `fixed`, `range`
and `negative`. Guest-dependent QEMU tests are separate.

For individual builds and tests, run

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
an entry offset, an encoding format and a valid placement. A portable
RV32 image requires a `layout` path beside `program` and a matching release
declaration. Interpreter streams require a layout and an
eBPF binding. These bindings must agree with the portable image.

The CLI accepts no return proofs. An RV32 image with a register-indirect
return therefore requires the Rust API and an independently verified
entry convention. Both CLI analysis commands fail with a nonzero status
on an invalid instruction table. No forest or comparison is emitted.

```json
{
  "packet_length": 1,
  "left": { "program": "program.o" },
  "right": {
    "program": "program.bin",
    "binding": {
      "isa": "rv32",
      "rv32": { "mode": "raw", "format": "rv32imc-le" },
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

Use [paired history checks](docs/stage2/paired.md) to verify a supplied
tree relation or search for contiguous wide and narrow access groups.
Use [match and replay-match](docs/stage2/matching-with-swaps.md) to
discover tree correspondences under independent swaps, check whole
histories with access refinements and find common terminal witnesses.
Use [effects and replay-effects](docs/stage2/effects.md) to compare packet
contents at every external operation and finish while allowing pure reads
to change under an exclusive packet contract.
See [`--isolated-map`](docs/stage2/effects.md#isolated-map-values) for the
map isolation grant, [`--partition-writes`](docs/stage2/effects.md#finite-packet-write-locations)
for finite packet store locations and [`MapBytes`](docs/stage2/paired.md#ordered-byte-groups)
for ordered map transfers.
The [network validation](docs/stage2/network.md) separates the archived
measurements from the symbolic length range and lists the unmatched roles.

Use `infer single.json` with only the left program for a tree inventory.
Both forms of `infer` return one row per observed instruction PC in `trees`.
Read `row.sites` for the roles of that instruction and their individual
leaf and case counts. Single-role rows also retain `row.site`.
Every CLI `row.pending` lists the same forest-wide indices in
`0..forest.pending.len()`. Use `Forest::pending_for(site)` to filter by role.
Consumers
that previously iterated `trees[*].site` should iterate `trees[*].sites[*].site`.

For example, a lookup using a packet key has call, key-read and membership
roles in the same instruction tree. A private stack key has no public read.
Returning the pointer does not read the map value. A later load or store
has its own PC.

`Inference::instruction_prefix_trees()` builds the trees used by the CLI.
Use `inference.instruction_prefix_tree(pc)?` for one observed instruction.
Each `InstructionPrefixTree` starts at the program entry and borrows the
original `GlobalRelation`. Start at `tree.root.node` and follow each
`Edge` through `branch.child`. Inspect `node.terminals` at every node,
including the root. Each `ObservationLeaf` groups one role's cases for that
path. Pass an `ObservationRef` from `leaf.cases()` to `leaf.resolve(r)`
for the event, its relation and the exact migration sequence.
`tree.forest_pending` lists all unresolved cuts.

Use `forest.instruction_trees()` for the grouped index and
`forest.history(reference)` for event order. `Inference.trees` and
`forest.input_trees()` keep the per-site index used by comparison and replay.

The Rust API exposes the underlying guards and histories. Use
`whole_model::inference::infer(machine, layout, binding, limits, pins)`
once per image. The binding selects the Sail model. A self-describing eBPF
ELF can also supply its own binding via `analyze_xdp`. Both return the same
`Inference`. Pass the two results and the common `InputContract` to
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
Each invocation owns its frontier. `max_steps` bounds the number of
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
expansion inside one inference. The engine checks the live state,
the incoming conditions and the preceding source output. These are
sufficient checks and can miss semantically equivalent entries. For a
direct branch, all feasible successors must be reusable together.
Each successor receives the current history, a fresh image of the local
declarations and its own guards. The path and step budgets still apply.
The cache never certifies termination. A new private choice, a missing
arm or an inconsistent renaming requires ordinary evaluation.

After a shared step, its consumers can also share each eligible descendant.
The index retains the latest expansion at each discovered location and
keeps competing expansions available to queued arrivals and to later
visitors of a retained parent. This uses more memory for wide forests.
Each consumer must still pass the relation checks at every step. A repeated
definition can use a new local scope when the ordered expression and its
free bindings agree. A new independent declaration cannot.

## Prepare an architecture

Use `whole_model::with_architecture(isa, |model| ...)` to initialize one
Sail model before supplying a program. The callback can inspect
`model.declarations()` immediately and invoke `model.with_sources(...)`
for multiple images of that ISA. Each image has independent inputs,
instruction bodies, frame and solver. The usual single-image APIs perform
the same preparation automatically.

The loader compares the entire register inventory and nested type references
with the declarations of the same Jib load. A position belongs to that load's
`ModelId`. For a declaration table `d`, `d.access(d.model())` returns
the checked GPR rules, model digest, upstream revision, tool versions and
a reproducible mapping fingerprint. Reloads have different identities even
when their fingerprints agree.

The adapter specifies the numbered access operations and legal number
ranges. `rX` selects the declaration using distinct symbolic values.
The checker also calls `wX` and compares the physical destination and
all other register entries under both modes of the model's observation
flag. eBPF R10 accepts transport but rejects instruction writes. The
execution bank and its slots synchronize at load and successful save.
RV32 x0 always reads zero. Initialization imports the other slots and
observed writes mirror the new values and update validity and link state.
The XDP ABI separately names the environment ports. A register number
or a raw address alone grants no object provenance.

Reproduce the cross-checks with `cargo test --locked --test architecture
--test declarations` and `cargo test --locked --lib architecture::`.
These checks depend on the pinned IR, Isla interpreter and SMT solver.
They cover the stated accessors and test two copy instructions per model.
They do not establish correctness of every opcode or every execution mode.

## Inspect control flow

Use `inference::source_graph(machine, layout, binding, limits)` for a
structural graph without running program instructions. Both models supply
the original Sail constructor, control shape and possible observation roles
through `xdp_decode`. The same Rust code splits either program into segments
and migrations. A decoded candidate alone establishes no reachable event.

Use `inference::with_sources` to inspect the decoded program before
exploration. Inside its callback, `sources.nodes()` exposes straight-line
segments, directed edges, predecessors and independent migrations.
`sources.build_graph()` prepares all static relations, registers observations
and computes one backward query per site. Call `plan.infer()` to explore
feasible arrivals, then
`forward.finish()` to index all observation trees from that forest.
The final query needs no machine or Sail executor.

Call `sources.compile_all()` to inspect every local relation, including
unreachable positions, before the demand queries. The call is idempotent.
`sources.into_parts()` also prepares every relation and returns owned nodes
and a local program. Use `nodes.into_graph()` to build the
graph without executing the program. `graph.source_at(pc)` returns the owning
segment and instruction index. Conditional arms remain distinct even
when their target addresses agree. eBPF uses logical instruction starts,
excluding the second slot of an LDDW.

For RV32, `riscv-isa` 0.3.1 walks each code region in its declared format.
The Sail execution model remains RV32IMC. A raw image declares either
`rv32im-le` or `rv32imc-le`. Portable inputs take these fields under
`binding.rv32` from the same release index.

| mode | format | extra fields |
| --- | --- | --- |
| `jit` | `rv32im-le` | `image_sha256`, `layout_sha256`, `internal_jumps` |
| `llvm-aot` | `rv32imc-le` | `image_sha256`, `layout_sha256` |

Both lowercase digests identify the exact files before relocation, including
whitespace in the layout. Each JIT record has the shape
`{"kind":"auipc-jalr","at":260,"target":2072,"rd":0}`. The two offsets
are image-relative bytes. Obtain these records from the producer. The
digest check ties them to the named release files. Authenticating that
source is the caller's responsibility. An omitted list grants no internal
transfers. The loader checks the linked AUIPC t1 / JALR x0 pair, its exact
displacement before low-bit clearing, its destination and every entrance
to the lower instruction. Both instructions retain their individual steps.
Dispatcher relocations use their own ABI records.

Ordinary control targets must already be starts. Where the producer
independently supplies another stream, implement `TrustedRv32Entries` and
call `binding.bind_rv32_entries(machine, layout, limits, verifier)` first.
Each additional image offset needs a basis. The loader checks the same
format, code extent and control constraints, retaining the normal stream.
Changing these grants invalidates outer return proofs. Both grants are
in-memory only. `graph.decode.additional_entries` uses linked PCs.

The decoder checks the entire table, including unreachable candidates.
It collects all invalid encodings, failed fetches, unresolved bindings
and indirect transfers before rejecting the input. An eBPF tail-call
pseudo-jump selects code through runtime arguments. An RV32 register jump
needs an independently verified binding even if the preceding bytes look
like the upper part of a long jump. Every actual successor, including a
conditional fallthrough, must be a legal start or an authorized ABI call.

A trusted caller can implement `TrustedOuterExits` and call
`binding.bind_outer_exits(machine, layout, limits, verifier)` before
analysis. Each reported offset is relative to the code base and requires
an independent justification for every possible arrival. For example,
a leaf routine whose only instructions are `c.li a0, 2` and `c.jr ra`
preserves the caller link on its only path. A prior write of 4 to ra
invalidates that argument. The verifier owns this proof obligation.
Sailspan checks the loaded image, ABI, model, configuration, limits and
native return form. Neither a return opcode nor a concrete sentinel
observed during execution supplies a proof. The grant stays in memory
and the accepted premises appear in `graph.decode.outer_exits`.

A single Isla task compiles each straight-line segment. Independent
transfers use their own tasks. `program.require_prepared()` reports missing
relations with their instruction offsets before forward inference. Formal
operands come from the original model profile. Earlier path conditions
cannot narrow a compiled template.

The block collector retains the success or error of each result and its
original checkpoint. It releases the terminal executor frame after the
call. Per-instruction states come from the native events at the cuts.

Each `NativeExit` implements `whole_model::local_relation::LocalRelation`.
Its inputs name positions in the Isla state, its definitions retain their
binding order, and its outputs describe native updates. To check a family
of guards, `check_partition` binds a single value to each input location
across directions. This checks guard coverage and mutual exclusion under
the supplied machine profile.

At an arrival the engine substitutes the current operands, checks guards
and commits native updates. For a closed family of template results the
arrival binds the union of their reaching inputs. A possible storage object
that no selected case reads can therefore remain in the global frame without
becoming an operand of this local relation. Open prefixes keep a conservative
interface. Registers and environment components outside
the update pass through unchanged. A specialized template applies only
when its machine preconditions hold. Incompatible bindings leave
an unresolved prefix. `Instance.steps` counts retired operations.
`Instance.factors` identifies applied template directions.

Before restoring a checkpoint for an alternative, the engine can discard
a closed, contradictory prefix. A fresh solver sees only constant Boolean
and bit-vector definitions from this application of this native case.
Each such definition has the same value in every extension of the
entry binding, by induction over definition order. If an assertion on
these definitions is unsatisfiable, adding the remaining guards cannot
admit the arm. This check stops before the first retained marker, array
operation or unsupported event. An open expression alone cannot exclude
anything. Solver uncertainty goes through the ordinary path.

## Inspect direct and transitive inputs

`source.observations` follows native instruction and marker order. Use a
site's entries in `program.sites` to recover the alternative incoming edges.
Each `FactorChoice` selects one `DirectDemand`. The `at` field names the
operation's own native prefix. `at.free` opens definitions inside this
instruction, while `at.inputs` identifies input cells, bit ranges and bytes.
Both `definitions(exit)` and `storage(exit)` require the original alternative.
A successful helper dereference has a separate `KeyRead::Read` point.
A failed request, an excluded object and missing evidence remain distinct.

The arguments of a lookup include its handle and the address used at the
request. The key comes from the later read. The membership condition and
returned pointer belong to the result. Memory actions retain their actual
request, including the read version or the versions on either side of a
commit. A context pointer field can instead be derived directly from the
packet binding. The exit action uses the low 32 result bits.

`plan.graph().demands.queries` gives the backward closure. It tracks values,
addresses and conditions separately. A selected constant assignment still
has a position even if its expression has no free variable. A possible
alias adds dependencies. Only a definite overwrite in the same object
can remove an earlier byte. The worklist revisits predecessors when new
input facts arrive. Every control direction stays in the graph.

`forest.demand_history(reference)` resolves the selected steps for that
actual occurrence. Inspect `step.input.demanded_bytes(site, position)`
under `step.input.global`. A symbolic interval can have multiple possible
sources. Keyed storage exposes the candidate key and membership alongside
the value. The original access and path conditions determine which one
applies. Use `forest.locate_access(instance, index)` for individual requests,
including private loads and stores.

This coverage argument requires complete native marker and access records,
sound location bounds and correct boundary bindings. The transfer keeps
all variables of an unsupported bit operation. The full original relation
is still executed, even when the demand for one result is empty.
These are implementation invariants with regression tests. Proving the
correspondence for all model operations remains separate work.

Each program indexes observations by its own instruction coordinates and
static role. The shared tree constructor groups cases on the original control
history and retains all predecessor instances. The verifier reads only the
completed indices, Isla definitions and native values.

Each delivered tree contains at least one confirmed occurrence. The first
occurrence creates its tree and first leaf together. A straight-line prefix
with no branches has one control history. An execution with no confirmed
observation has no trees.

Static operations and their demand queries remain available in the plan.
A lookup with no confirmed occurrence returns `None`. Use
`forest.pending_for(site)` for unresolved prefixes that can still reach a
position and `forest.unclassified()` for open destinations or missing
rules. A later visit can remain pending after an earlier occurrence.
Neither frontier creates a leaf.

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

## Report a reproducible finding

Start from T01 or another small, non-sensitive program. Include the artifact and model revisions, entry and input constraints, the observation or source position at issue, and what you expected. State whether the run returned a difference, a modeled fault, or an undecided result. A focused regression that preserves the original event and history identities is easier to review than a full experiment log.

[Model and ABI assumptions](model/upstream/README.md) · [Machine and input contract](model/README.md)

## License

Copyright (c) 2026 nan-mu.

Original Sailspan material in `src/`, `tests/`, `examples/`, `docs/`, `proof/`, `README.md`, and the standalone model sources `model/checker.sail` and `model/xdp.sail` is available, at your option, under the [MIT License](LICENSE-MIT) or the [Apache License, Version 2.0](LICENSE-APACHE). SPDX expression for this material: `MIT OR Apache-2.0`.

Third-party material, `proof/diagnostics/grouped-tuples.patch`, `proof/diagnostics/rv32-elaboration.patch`, all generated model IR files, and the upstream model adaptations in `model/upstream/` are outside this grant. See [Third-party notices](THIRD_PARTY_NOTICES.md) for their origins and applicable notices.
