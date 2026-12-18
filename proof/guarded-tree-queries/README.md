# Queries for one pair of static observation trees

Run `proof/guarded-tree-queries/check.sh` with Rocq 9.2. It copies the
modules and three dependencies from [hash membership](../hash-membership)
to a temporary directory, compiles them, checks every named lemma,
theorem and example in this directory, and runs the recursive kernel
checker. The audit fails on an unexpected assumption or unsafe definition.

## Statement

Choose one static tree from each program. At a fixed legal logical input
`x` the two reference executions have finite observable words `L(x)`
and `R(x)` at those sites. A word lists visits to its own site. The
position of an event in the program's entire trace has no role in this
index. The sites can occur at different addresses and have unrelated
path partitions.

Each solver assignment `a` carries `input(a)` and local choices for the
two symbolic prefixes. Independent local variables can have different
values. An entered observation retains its own payload as a whole.
At a rank, each side supplies a list of active payloads. That list
represents an optional event in the reference word. An empty list
means absence. Multiple equal active payloads are harmless.

`Candidate.obligations` requires the following facts.

* Every legal input extends to an assignment satisfying the definitions.
* One bound covers both words at all legal inputs.
* At each legal assignment and each rank, active values are exactly
  those in the corresponding optional event of each reference word.
* A definite payload comparison is accurate when both values are active.
  A comparison can also lack evidence.

These are producer and representation obligations. In particular, the
optional event formulation requires determinacy of the projected word.
The two reference words are specified independently of the formulas.

## Procedure and results

`Domain.request` has four kinds. The entry query establishes a nonempty
legal domain. At each visit the mismatch is a difference in presence,
or a pair of present values that are provably unequal. The wide query
may omit the distinctness requirement on live hash keys. An exclusion
there implies exclusion on the legal domain. A wide witness leads to a
fresh exact query. An inconclusive answer stops this strategy. Only the
exact domain can supply a witness. The check for missing payload evidence
also uses the exact domain.

`Domain.ownership_exact` uses the finite owner theorem. The witness
function is existential inside the positive domain formula. The program
and the residual cannot read it. `Domain.pinned_replay` checks that a
witness of a restricted query has the required input.

`Candidate.compare_clear` proves equality of the selected words on
all legal inputs and exhibits a nonempty domain. `compare_witness`
proves that a returned assignment is legal and its rank is different.
Every earlier rank agreed for every legal input. The rank need not be
the first chronological divergence of entire executions.
`empty_is_undecided` and `Scan.scan_pending` describe two reasons
an exclusion cannot be certified.

`decided_on_supported_domains` requires a nonempty domain, decidable
answers on the indicated finite family of queries and no blocked
co-enabled comparison at a legal assignment. It permits early exits,
though the sufficient assumptions also cover unvisited ranks.
`Finite.finite_decision` instantiates the procedure with a constructive
enumerator. Its assignment list must cover every assignment, and every
encoded table must have a valid layout. It uses a computable test for
duplicate active keys.

`Context.inspect_sound` independently checks a partial read-comparison
rule on already checked layout coordinates. Equal values at different
offsets or widths still denote different reads. Data and end pointers
are compared by role only when the resolved addresses justify the roles.
An unsupported same-shape fragment can block the comparison.

## Boundary

The finite enumerator is a mathematical instance. Production uses
symbolic queries. Completeness of the original program extraction,
validity of the layout, precise activation of every visit, solver answers
and correspondence to the Rust implementation require separate evidence.
The result here concerns a selected pair. Candidate coverage, unique
correspondence across a whole family, order between different sites,
and joint execution witnesses must still be established.

[Executable examples](Examples.v) cover equal keys in inactive slots,
an illegal wide witness, an empty contract, missing evidence, a later
visit present on only one side, duplicate equal cases and the effects of
timeouts, a short rank bound or an incomplete assignment list.
