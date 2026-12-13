# Representative lengths

This directory defines and checks an independent mathematical model. Every
theorem concerns a chosen class relation. Restricting the set of tested
packet lengths requires an additional argument about the desired result.

## The question

A legal input `x` includes its length and environment. Let `R x k` mean
that one of its histories has class `k`. A list `D` covers `R` exactly when

```text
for every x, k with R x k
    there exists y with len y in D, keep x y, and R y k
```

The same `y` must realize the entire class. A class can be a tuple
of outcomes from several comparisons. Separate witnesses for each
coordinate would be weaker. Distinct source histories can use different
witnesses. Legality is encoded in `R`, which is empty on illegal inputs.

Two programs can execute a straight-line return at all lengths. One
returns zero and the other returns the low bit of the length. The list
`[2]` covers their two individual control classifications over lengths
1 and 2. The returns still differ at length 1. To lift agreement, prove
that every difference can be transported to a representative.
`transfer_by_class` gives one sufficient condition.

## Results and hypotheses

| Module | Checked result |
|---|---|
| [Coverage](Coverage.v) | `residual_exact` needs pointwise decidability of representative existence. `upper_to_lower` and `lower_against_upper` handle partial summaries. A coarser class preserves a positive certificate. |
| [Packets](Packets.v) | `finite_fills_exact` characterizes replacement of finitely many padded bytes outside the common prefix, preserving every non-packet field. The target relation must respect equality of arrays on the entire fixed capacity. It includes pins and all other legality constraints. |
| [Search](Search.v) | `replay_sound` and `search_sound` require sound exclusions for the two queries. A proposed function is checked against the complete class at each source point. A negative answer requires excluding all target completions. Timeouts and false source models leave the result unresolved. |
| [Finite](Finite.v) | Each successful addition removes an outstanding point. `enough_fuel` assumes responsive queries, a proposal that works on the selected point, and a finite list containing all enabled source points. `finite_exact` instantiates the search by exhaustive finite lists. |
| [Extrema](Extrema.v) | `hull_exact` finds the least and greatest lengths able to represent a concrete example by threshold queries. It assumes an initial feasible point, range bounds and exact existential answers. The support can have holes. |
| [Packing](Packing.v) | `packing_bound` requires a hit in each disjoint interval. `pick_maximum` proves optimal cardinality for **intervals** sorted by right endpoint. Overlapping hulls may hide disjoint actual supports. A positive cover of matching size proves minimality. |
| [Family](Family.v) | `family_iff` gives a single set of lengths for independent programs. `family_minimum` lets each necessary interval be justified by a different program. No two programs have to follow the same branches. |
| [Header](Header.v) and [Joint](Joint.v) | `check_common` is an executable characterization for the small model below. `distinct_minimum` counts distinct lengths, even when entries repeat. |
| [Examples](Examples.v) | Executable checks and counterexamples for fresh bytes, solver errors, lost correlations, support holes, non-transitive compatibility and invalid transfer to untested lengths. |

## An exact finite example

Lengths range from 0 to 1518. One classifier distinguishes lengths below
14, from 14 through 33, and at least 34. Two other classifiers have
respective gates 74 and 82. A gate produces one short outcome below its
threshold. Otherwise it records both `I > 1500` and `14 + I <= len`, where
`I` is a 16-bit natural number and addition does not wrap. When both
lengths are at least 18 the representative preserves `I`.

The list must meet both intervals `[0,13]` and `[14,33]`. It must also
contain 74, 82 and 1518. For a threshold `t`, taking `I = t + 1 - 14`
at length `t` forces exactly that length. The field 1504 at length
1518 forces the upper endpoint. These five conditions also suffice.
`[13,14,74,82,1518]` is one minimum solution. This example does not
specify the semantics of any binary or the correctness of an ISA
adapter. A concrete application needs independent class extraction,
coverage and input-binding arguments.

## Reproduction

Run `proof/length-coverage/check.sh` with Rocq 9.2 and the standard
library installed. It compiles in a clean temporary directory, checks
the assumptions of each named theorem, lemma and example and runs the
recursive kernel audit. No executable or solver bridge is assumed.
