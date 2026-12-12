# Finite execution and extraction in Rocq

Run `proof/abstraction/check.sh` from the repository root with Rocq 9.2
and OCaml 5.2.1. It compiles each module in a fresh directory, checks
the printed assumptions and runs recursive `rocqchk -o` on every library.
Only the standard library is required.

## Main result

For any fixed input `x`, [Locals.v](Locals.v) proves `finite_exact`

```text
denotes C (interpret fetch commit default (compile P)) x os answer d
  <-> behavior C (native fetch commit P) x os answer d
```

The left side joins guarded clauses over numbered operands. The right
side executes operations on physical sources. Both require a legal input
and an allowed initial store. The comparison fixes the entire ordered
observation list, stop category and final store together. A stop can be a
return, fault or explicitly modeled undefined outcome. A live state with
no successor has no implicit outcome.

The theorem quantifies over finite histories of arbitrary length. Guards
can overlap and several witnesses can yield the same output. No assumption
of termination, determinism, finite input domain or correct extraction is
needed for this compiler. The compiler changes operand representation
and binding. It reuses the given semantics of operators, primitive effects,
physical reads and store updates. Each step makes at most one observation
and its site may include a phase within an instruction. This lets a call,
a dereference and a reply have separate prefixes.

## Proof map

| Module | Result and conditions |
| --- | --- |
| [Execution](Execution.v) | `forward_exact` relates forward extension to small-step execution, including all prefixes. `soundness` and `completeness` lift the respective one-step inclusions independently. |
| [Locals](Locals.v) | `mapping_exact` recovers the ordered sources, including duplicates. `binding_exact` preserves the joint operands for any default. `local_exact` derives both one-step inclusions. Each guard, direction, effect and destination use one choice. |
| [Segments](Segments.v) | `partition` and `maximal` prove unique ownership for ordinary decoded instructions. `chunk_unique` characterizes the split of a finite prefix. `segmented_exact` preserves execution including a truncated last segment. The layout supplies targets, jumps and fallthroughs. |
| [Control](Control.v) | `first_in_graph` factors a finite first arrival into a structural walk and sequential guard and update checks. The graph forgets feasibility. Leading jumps, repeated jumps and back edges are allowed. |
| [Forest](Forest.v) | `sharing_exact` recovers all and only original histories from a shared prefix table. Each join matches input, site, registers, memory and world. `compiled_query_exact` and `leaf_bijection` identify occurrence prefixes for a fixed query. Payload alternatives remain a relation at one reference. |
| [Projection](Projection.v) | `projection_criterion` characterizes safe forgetting by equality of the complete result sets on each fiber. `joint_io` keeps a common execution witness. `last_writer` and `interval_sources` use an explicit per-step byte frame law, including preservation outside committed writes. |
| [Observation](Observation.v) | `extracted_observations` allows an independently guarded candidate list. Each enabled item must match the native operation, each actual event must be covered and at most one item may fire per atomic step. |
| [Frontier](Frontier.v) | `missing_iff` locates a missing real history at its blocked step. `closed_behavior` and `query_boundary` require enumeration of each real step, sound exclusions and local exactness on checked tickets. Deferred work, unknown, timeout and missing semantics remain distinct. |
| [Explore](Explore.v) | `expand_exact` implements local expansion given a finite choice list and a reflecting guard test. `explore_exact` and `finite_behavior` prove list membership, given exact initial states and expansion. An empty live frontier suffices for complete finite outcomes. |
| [Witnesses](Witnesses.v) | `Computation.computed_exact` and `realized_behavior` discharge the finite and observation premises for a two-step nondeterministic program. `one_step` computes two live prefixes and zero outcomes. `two_steps` computes one return, one fault and an empty frontier. |

## Limits and counterexamples

* The input contract must supply all allowed initializations. An empty
  domain or missing initialization can make both behavior sets empty.
  Nonvacuity requires a legal input and an initialization witness.
* Any influence on the future must be represented in the input or state.
  `Choice.splice_is_spurious` shows why the world matters even with equal
  control history, registers and memory. `Marginals.insufficient` rules
  out rebuilding joint behavior from output ranges alone.
* `Choice.success_only_loses_a_request` exhibits a query that would lose
  a real observation if filtered by later success. `SearchExamples`
  shows a checked branch alongside an unresolved one and a pure jump loop
  with pending work at every bound. Fuel counts atomic steps per path.
  `extends_to_stop` additionally requires progress of the native model.
* These proofs cover a mathematical language and its compiler. Applying
  them to a machine image still requires a decoder and phase correspondence,
  a simulation of the ISA and environment, correct observation and memory
  bindings, and a refinement proof for the actual extractor and solver.
  They establish no cross-architecture verdict or infinite-trace equality.
