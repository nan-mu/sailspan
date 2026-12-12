# Comparing complete behaviors

Use the [pair manifest](../README.md#verify-a-program-pair) with the pinned
`model/ebpf-typed-xdp.ir` on both sides. RV32 inputs leave this research
comparison undecided. The [RV32 inference API](../README.md#infer-rv32imc-observation-trees)
exposes its native evidence separately. Install the Z3 executable as well as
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
