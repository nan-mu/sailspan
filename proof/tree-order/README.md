# Repeated visits and permitted exchanges

Run `proof/tree-order/check.sh` with Rocq 9.2 and Stdlib. The check builds
the dependencies and these modules in a temporary directory, checks the
assumptions of every named result, and recursively checks the libraries.

## Decision problem

Fix an input and a correspondence of static observation trees. Name a site
by the index of its correspondence pair. In each execution, number visits
to each site separately, starting at zero. A token (i,k) denotes the kth
visit to site i. The two programs may visit sites in different orders.

For example, site words 01010 and 01100 agree on the number of visits to
each site. The second 0 moves across exactly the second 1. Checking only
the first visits misses the change. Checking every pair of concrete paths
is unnecessary when the input determines a single joint word on each side.

## Results

[Visits.v](Visits.v) constructs the visit tokens from a finite word.
`prior_exact` shows that visit (j,r) precedes a visit p exactly when r is
less than the number of j visits in the strict prefix of p. If the two
counts at p are m and n, exactly the ranks in [min(m,n),max(m,n)) change
relative order. One orientation of each pair of distinct static sites
suffices. Visits to the same site preserve their own order.

`prior_exact_swaps` proves that with equal per-site visit counts and a
symmetric irreflexive independence relation, licensing every such crossing
is necessary and sufficient for the two token words to be connected by
independent adjacent swaps. The proof reuses the dependency order theorem
in [Occurrences.v](../commutation/Occurrences.v).

[Bridge.v](Bridge.v) interprets each token as a full event. `rank_to_trace`
and `rank_to_replay` lift equal per-visit payloads and the crossing check to
the byte-memory semantics. The same initial and final states include the
external environment. `joint_words` quantifies over an arbitrary legal
input domain. The visit words, their counts and their payloads can all
depend on that input.

The transfer lemmas cover pure reads and disjoint writes, including a
write crossing a disjoint read. They require exclusive instances, known
intervals and an accurate account of all inputs and effects. External
barriers do not move. `decode_exact` and `layout_change` characterize
the two complete XDP pointer words in mathematical addresses. The
`entry_diamond` theorem concerns the resulting logical context reads.
[OrderExamples.v](OrderExamples.v) includes rejected partial addresses,
stale values, overlapping writes, an intervening read and a split write.

## Scope

The names, legal input, fixed correspondence, complete joint word, payload
equalities and mapping to ordinary memory transfers must be justified by
the producer and verifier. The arithmetic in the context decoder requires
a separate non-overflow check for machine addresses. In particular, an
address alone does not establish exclusivity. A failed licensing condition
can mean missing evidence. This proof does not conclude program inequivalence
from such a failure, prove machine extraction, or certify a specific
implementation or solver.
