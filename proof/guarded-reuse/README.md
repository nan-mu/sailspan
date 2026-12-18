# Reusing a guarded computation at multiple arrivals

A proof about one program and multiple incoming histories. An instruction here is
a mathematical definition, a path test, or a logical observation. Its index is
internal to a candidate reuse within the same program. It gives no rule for
pairing machine instructions, basic blocks or events across programs.

## Reproduce

Use Rocq 9.2 and its standard library. From the repository root run

```sh
proof/guarded-reuse/check.sh
```

The script copies the five local modules and the environment definitions in
[Extension.v](../fresh-domains/Extension.v) to a fresh directory. It compiles
them, checks the assumptions of each named proof in the local modules and
recursively checks their libraries with the kernel.

## Statement and evidence

- [Cut.v](Cut.v) uses two independent name spaces. A link identifies values
  available at the same point in two computations. The list can start with
  the shared input and the entire live state. A new definition must use
  linked arguments and bind a fresh name on each side. Operation tags
  have total deterministic interpretations. Tests can fail after earlier
  observations have occurred. `run_exact` preserves the whole word and
  relates the two final environments, including the case of a failed test.
  `observed_prefix` proves word equality at every intermediate cutoff.
- [Alignment.v](Alignment.v) gives an executable sufficient test. Its two
  directions are exact for the syntactic certificate. Semantic equivalence
  of different expressions can remain undetected. Every free use needs an
  explicit link. Numeric name equality is insufficient.
- [Repeat.v](Repeat.v) applies this test with an identity link on the old
  support. If the initial computation succeeds, any finite list of certified
  copies also succeeds. `repeated_word` counts a new occurrence of every
  observation on each visit. `no_new_filter` and `under_any_contract` prove
  that the copied conditions do not further constrain the input. Removing
  redundant tests from a satisfiability check does not authorize removing
  repeated observations or inferring termination.
- [Origin.v](Origin.v) separates reusable output from history-specific
  evidence. For a logical byte the lookup returns the position of its latest
  write and its value. `latest_exact` characterizes that position.
  `source_on_each_visit` proves that a write in the replayed suffix must be
  offset by the receiving history length. Without such a write the lookup
  must use the receiving history, even when both histories supply the same
  byte.
- [Examples.v](Examples.v) includes byte overflow, an early write before
  a failing guard, incompatible free variables, capture, unequal inputs,
  independent choices and equal-valued writes with different origins.

## Assumptions at the model boundary

A producer must establish the same source, the same joint relation between
original input and live state, and equality of the required preceding local
outputs. These obligations include permissions, aliases, live counters and
the environment. Equality of an observed return or of independent projections
cannot supply them. The support must contain every argument, and each operation
tag must have the same interpretation in the two instances.

The byte-source proof takes an exact write function at a fixed valuation.
Applying it to symbolic addresses requires proving that every valuation
resolves addresses and writes correctly. Theorems cover finite deterministic
computations. A new choice needs its own quantifier and a proof covering all
outcomes. A failed guard blocks one alternative. It never certifies a machine
fault, complete reachability, or absence of other alternatives.

This model is independent of native memory, solver naming and the production
implementation. A concrete proof still needs source extraction, accurate
prefixes, state correspondence and faithful rebinding of live and private
names.
