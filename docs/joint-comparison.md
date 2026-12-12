# Comparing complete behaviors

Use the [pair manifest](../README.md#verify-a-program-pair) with the pinned
`model/ebpf-typed-xdp.ir` for each eBPF side and `model/rv32-xdp.ir` for
each RV32 side. RV32 takes raw bytes or an XPost image and layout as in the
[trace example](rv32-trace.md). Install the Z3 executable as well as
the library. Run the ELF example with `cargo test --locked --test joint`.

```sh
cargo run --release --locked -- compare pair.json --expressions > joint.json
```

Omitting `--expressions` leaves out the potentially large path families. The
report always includes the contract, binary and model hashes, budgets, verdict
and the SMT queries issued by the comparator. Input or file format errors may
stop the command before comparison.

Under the default `ordered_trace` policy a word is the ordered sequence of logical observations through return or
a supported runtime fault. An operation includes its kind and every projected
field. Diagnostic machine positions do not participate in cross-program
equality. Private computation can take different routes and numbers of steps.
This contract preserves distinct observable accesses, including their width
and order. It requires the same packet base for context pointer values.

For each enabled source path and choice of its private symbols, seek an input
and a complete word for which *no* opposite path has a matching private
assignment. The comparison asks Z3 for this residual in both directions.
One opposite assignment must satisfy its guard and all fields of the word
together. It may depend on the source assignment. Input coverage alone cannot
rule out a second unfinished branch at a covered input.

* `Equivalent` requires a satisfiable input domain, no reachable or unchecked
  obligations, completed path coverage on both sides, and unsatisfiable
  residuals for every path. This conclusion is conditional on faithful machine
  models, extraction, input binding, projection and solver answers.
* `Different` identifies the unmatched side, a shared input, the unmatched word,
  an example opposite word and their first differing event (zero-based). The
  comparator runs both machines again at the input and checks membership of
  both examples and absence of any opposite match. The first difference is
  specific to these examples.
* `Unknown` records remaining obligations such as a budget limit, solver
  timeout, unsupported model or inconclusive replay. This entry point accepts
  full-domain exploration for the selected policy. External certificates and
  witness hints require their own validation.

The result concerns executions in the supplied XDP environment. Native
hardware, compiler correctness and correspondence between the implementation
and an abstract proof require independent justification.

## Independent writes to a private packet

```sh
cargo run --locked -j2 -- compare pair.json --independent-packet-writes --expressions
```

Use this flag only when the observation contract permits swapping adjacent
successful writes to disjoint byte ranges of the same private packet. The
caller must rule out additional external order dependencies, including
concurrent observers, shared buffers and devices that can see individual
stores. The comparison operates on events after execution. It grants no
permission to reorder ISA instructions or to change which requests fault.

The flag applies only to `ordered_trace` (also the manifest default). The
other observation modes yield `Unknown` with this flag. Omitting it preserves
the original comparison. Library callers opt in through
`compare_pair_with_options` and `CompareOptions::independent_packet_writes`.
An opted-in report records `"independent_packet_writes": true`. With
`--expressions`, `native_events` holds the original words and `expressions`
holds the projected paths. Counterexample indices refer to projected words.

The projection sorts each maximal run of `packet_write` events separately.
Every other observed event is a barrier, including reads, context and map
writes, helper calls and results, faults and returns. The pinned adapters
emit a successful packet write only for the invocation's single packet.
Each such event must have a literal unsigned 64-bit offset and a literal
8-bit width of 1, 2, 4 or 8 bytes. The half-open interval
`[offset, offset + width)` must fit in the packet capacity without wrap.
The machine enforces the live length on each path. An unproved interval,
even on a lone write, gives `Unknown`. Payloads may remain symbolic.

### Why the normal form is exact

For each run start with zero at every byte. Give a write one plus the
maximum current layer over all its bytes, then set those bytes to that
layer. Sort the run by increasing `(layer, offset)`. Each occurrence keeps
its full label, payload and diagnostic PC. For example, writes to bytes
`1, 1, 0` get layers `1, 2, 1` and appear at offsets `0, 1, 1` in the
result. Both writes to byte 1 survive, even with identical values.

* Swapping adjacent disjoint writes preserves their layers. Each reads and
  updates separate entries in the byte table, leaving the same table for
  the suffix. Thus every sequence of allowed swaps preserves the normal form.
* Layers increase strictly at each touched byte. Overlapping occurrences
  retain their relative order, and equal-layer writes have distinct offsets
  because widths are positive. Sorting by adjacent inversions therefore
  exchanges only disjoint pairs. Each word reaches its normal form by legal
  swaps. If two normal forms have equal logical labels, reverse the second
  sequence of swaps to connect the words. Barriers remain fixed throughout.

The argument holds for each valuation of the payloads. The sort keys are
fixed on each path, so the same projection feeds both inclusion directions
and fresh replay. The comparator still checks every field jointly, with
PCs used for diagnostics and replay as before.

The [exhaustive test](../src/whole_model/verify/joint/packet_writes/tests.rs)
enumerates all 19,608 words of length zero through five over six write labels
and one read. It finds connected components by swapping adjacent labels with
disjoint hand-assigned byte masks and checks that the projection gives one
reachable representative per component.

## Different instruction sets

The RV32 adapter consumes completed Sail requests in execution order. It
checks the projected kinds against the requests, including a separate
helper key dereference. A private stack transfer has no public memory
event. A failing transfer contributes its terminal fault and no successful
access. Unresolved steps produce obligations and cannot certify coverage.

Both sides share the same logical packet bytes and length, optional context
bytes, argument values and initial map. Physical register assignments,
context addresses and stack layouts can differ. Map identity and business
keys come from the bound environment. RV32 memory data is extracted from
the low bytes of the 64-bit XDP carrier at the actual request width. This
keeps a single four-byte load distinct from four separate one-byte loads.
The ordered contract in this command compares returns and runtime faults
as well as the prefix of actual events. Faulting attempt registers are
diagnostics and are outside this contract.

The machine tests include an eBPF branch matched to a branchless RV32
computation of the same function of a symbolic context byte, a mixed-width
return, a discarded context load, and a packet store that faults precisely
on the empty packet. Run them with the following command.

```sh
cargo test --release --locked --test joint -- --nocapture
```

## Packet and in-place observations

Set `observation` in the manifest to `packet_delivery` or `in_place_response`
to select a [terminal packet projection](xdp-packet-delivery.md). The first
exposes the packet on PASS and TX. The second exposes it on every return.
Both keep ordered helper requests, lookup results, shared map and context
writes, the action or fault, visible bytes, final context tail and logical map
slots. Neither contract observes every individual read or packet store. A
split shared write remains observable even if final bytes agree. Both assume
one closed invocation and the supplied deterministic map contract.

For successful extraction, one union of possibly changed byte offsets is
fixed across all paths of both machines. At any other offset both final bytes
are the shared input, masked by the visible length. The length itself is
compared. A concrete counterexample restores every byte. A fresh execution
that changes an additional byte makes the result unknown. With
`--expressions` the report also retains the original event words.

Both packet projections compare the fault kind and committed state by
default. Use `--fault-access` to include the failed access offset and width.
Ordered traces always include both fields. The effective choice is recorded
in `fault_policy`. The models do not distinguish the direction of a faulting
access at the same interval. The comparison does not certify that stronger
policy. Unclassified actions, missing terminal data and uncovered paths
leave obligations.
