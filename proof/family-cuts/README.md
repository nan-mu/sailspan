# Families of observations and synchronization cuts

These results extend the [visit-order theorem](../tree-order/README.md).
Run `proof/family-cuts/check.sh` with Rocq 9.2 and Stdlib. It builds these
six modules and their prerequisites in a temporary directory, checks the
assumptions of every local theorem, lemma and example, then runs a recursive
kernel check.

## What is synchronized

First fix a common input and a bijection of static observation trees. A tree
number denotes one pair in that bijection. A visit is a tree number and the
number of previous visits to that tree. Labels contain the individual
observations. A family projection retains every visit to the selected trees
in its original order. Both programs can reach its boundaries after different
numbers of instructions or visits to other trees.

For example, project to trees 0 and 1. The two words `01010` and `01100`
have the same visits, including every repetition. Their common prefix sets
occur at lengths 0, 1, 2, 4 and 5. The second visit to 0 trades position
with the second visit to 1. Both visits belong to the interval between 2
and 4. They still need permission to commute. An overlapping write and
read would fail this test.

[Closure.v](Closure.v) constructs families by joining the endpoints of
each supplied link in the disjoint union of the two static directories.
Possible correspondences, shared conditions and physical conflicts can all
supply links. `component_exact` characterizes the finest partition respecting
them. `unique_left` and `unique_right` show that keeping candidates within a
family preserves both uniqueness obligations when the candidate relation
covers every true refinement and every candidate is linked. A link imposes
no equality of payloads.

[Cuts.v](Cuts.v) proves the exact criterion for a fixed pair of words.
A cut at depth n is common iff every visit has position below n on both
sides or on neither. Positions start at zero. For shorter words, taking
the first n visits returns the entire word. `inversions_stay_inside` and
`local_exact` show that restricting the order test to pairs in the same
interval neither invents nor removes any required exchange.

[Families.v](Families.v) proves that filtering a word preserves each retained
tree's visit numbers and projects positions by counting just the retained
prefix. `by_family` reconstructs the whole order check from the checks
inside families and a separate obligation on every change between families.
`family_replay` transports this result to the shared memory and external
environment semantics.

## One certificate covering an input domain

[Windows.v](Windows.v) takes a list of possible positions for both sides
of one visit, over the supplied prefix cases. The smallest and largest
positions give a closed interval. All actual positions must be covered.
Infeasible extra cases can remove a useful cut. Dropping a feasible case
can falsely certify one.

[Spans.v](Spans.v) proves that a cut after position n survives precisely
when every interval beginning at or before n ends at or before n.
The maximal end can be maintained in a single left-to-right scan.
`uniform_replay` quantifies over an arbitrary domain and uses these same
bounds for every input. Its conclusion preserves the whole replay relation,
including the external state, for each common input.

[Examples.v](Examples.v) exercises the bounds and their limits. In particular
a whole write and two smaller writes may belong together while disagreeing
on their visits. Independently taking a different execution for each family
can fabricate a joint result. Matching only the two endpoint sets of a
segment also fails to justify the order inside it.

## Requirements on a producer

A concrete use must establish coverage of the joint histories, the link and
position bounds, the correspondence of trees, the number and full label of
every visit, and the independence rule for all reversals. The cuts refer to
sets of already determined observations. They provide no replacement for
the machine state or an outstanding request at a physical checkpoint.
These results do not derive a dependency graph from instructions, choose
an execution of a nondeterministic machine, or verify a Rust implementation.
