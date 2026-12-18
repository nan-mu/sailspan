# Satisfiable extensions and live variables

Run `proof/fresh-domains/check.sh` with Rocq 9.2. It compiles the modules in
a fresh directory, checks every named theorem and example for closure, and
runs the recursive kernel check with reports for assumptions and unsafe
definitions.

## Two different proof obligations

[Extension](Extension.v) fixes an old set of names and an arbitrary
valuation. A new name is bound either to a total function of earlier
values or to a choice in an inhabited domain. A choice carries a witness
and an arbitrary predicate for the remaining values. `build_correct`
constructs an extension of **each** old valuation. `extension_iff` proves
that the satisfiability of a predicate on the old names is preserved in
both directions. The theorem gives no permission to drop subsequent
filters or to treat a previously unchecked input as satisfiable.

[Slice](Slice.v) starts with an entire list of roots, such as all
guards, event fields, outputs and live state components at a cutoff.
`slice` computes their transitive support in reverse dependency order.
`repair` extends any valuation of the retained bindings to one of the
original bindings while preserving all input and root values, including
their correlations. `restrict` gives the opposite direction.
`projection_exact` consequently preserves every predicate on those same
inputs and roots. The statement requires complete roots. A later filter
on a hidden choice breaks the conclusion.

## Decision and observation

[Check](Check.v) supplies an executable test of freshness and dependency
order. `output_exact` preserves observations of the entire tuple in a
single valuation. `no_match_exact` and `residual_exact` also apply under a
negated target test for two independent binding systems. To compare
programs at a fixed common input, constrain the old-input predicates of
both sides to that input. The theorems themselves make no identification
of private choices.

[Domains](Domains.v) checks finite nonempty disjunctions of equations for
one selector and interprets each as an inhabited choice. `independent_groups`
checks that their names are distinct and fresh before using the extension
theorem. Multiple restrictions on one selector may have empty intersection.
The conservative check rejects them even when they happen to agree.

[Examples](Examples.v) demonstrate old names, conflicting groups, missing
roots and a spurious row obtained by projecting a joint choice separately.

## Boundary

The value type and pure total operations are parameters. The application
must prove that its typed expressions implement such operations, that the
saved predecessor really has a satisfying valuation, that names and
declaration boundaries are tracked faithfully, and that every later
constraint and observable uses only retained roots. In particular,
constructing a satisfiable extension alone gives no claim about a new
branch condition. These files do not certify an instruction decoder,
symbolic execution engine or SMT solver.
