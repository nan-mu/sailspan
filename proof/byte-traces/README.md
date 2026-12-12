# Finite packet traces

Run `proof/byte-traces/check.sh` with Rocq 9.2 and Stdlib. It builds in a fresh
directory, checks proof assumptions and runs recursive `rocqchk -silent -o`.

`packet_iff` characterizes adjacent swaps of disjoint half-open intervals.
Each object byte sees the original list filtered to **whole** covering events.
Width is the length of a nonempty payload. Even overlapping reads stay ordered.
`behavior_iff` adds every barrier to every view. `check u v` decides this
relation and `difference u v` returns a differing byte on rejection.
See [Examples.v](Examples.v) for executable cases.

`run` checks bounds and read values on finite packet arrays. `frame` and
`square` prove locality and commutation for successful accesses.
`refinement_iff` compares completed paths at a common input with a shared
external relation. Returns and faults halt. The checker alone does not
establish feasibility, coverage or ISA correspondence. Resolve aliases and
lifetimes, validate boundary effects and prove `square_law` for any additional
state or dependencies. `additional_dependency` shows how a private guard
can invalidate a swap.
