# Which observation targets remain after an early stop?

Run `proof/site-directory/check.sh` with Rocq 9.2 from this branch.
The script compiles the required parts of [the independent machine and
scheduler](../guarded-frontier/README.md) and all seven modules below
in a temporary directory. It prints assumptions and runs recursive kernel
checking.

A machine configuration carries all state needed for a single execution.
An emitted word is the ordered list of site identifiers for that
configuration. Identifiers stand for local static observation roles,
including distinct positions within one instruction. The directory is
a set of these identifiers. Only this index discards duplicate identifiers.
The original histories and every occurrence survive.

## Results

- [Closure](Closure.v) proves exact finite reachability by saturating
  a set of addresses. The bound follows from strict cardinality growth
  until closure. [Roles](Roles.v) separates a known terminal from an
  unknown successor. An open row keeps every declared role and a
  separate warning. [Table](Table.v) discharges the finite bound and
  role membership obligations for a finite table, including gaps and
  duplicate rows.
- [Prefixes](Prefixes.v) proves that every open job starts after a real
  prefix from the same initial configuration, even when it has no
  terminating continuation.
- [Directory](Directory.v) indexes confirmed occurrences in complete
  histories and prefixes together with structurally possible future
  roles. Each identifier occurs once. A pending-only identifier survives
  a restriction exactly when one of its contributing jobs survives.
- [Composition](Composition.v) connects these results to the original
  execution relation and the global work queue. `every_confirmed` gives
  a real finite execution or prefix for each confirmed occurrence.
  `every_site_accounted` covers every site on every terminating history,
  at arbitrary budgets. A missing site must be outside the declared
  vocabulary and carry an open-graph warning. `no_lost_declared_site`
  rules out omissions within the vocabulary. `closed_roles` gives both
  directions once there are no pending jobs.
- [Examples](Examples.v) includes a cutoff just before return, two
  pending paths to the same role, repeated visits, an unreachable role
  in the structural bound, and a real observation outside a vocabulary.

## Assumptions and limits

The machine theorem uses the CPU and target consistency check and the
exact local expansion from the preceding work. Coverage of future roles
requires that a classified row includes all active concrete successors
and all roles emitted there. An unclassified row has neither assumption.
A static alternative alone supplies no evidence of an occurrence.

The proof is finite and concerns site coverage. It leaves the correctness
of instruction decoding, payloads, symbolic guard projection, and the
concrete Rust and Sail implementations to separate arguments. The Rust
traversal uses a visited set. Here the executable reference computes the
same mathematical graph property by cardinality-bounded saturation.
