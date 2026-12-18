# Observation rates

This is a research proposal. It makes no claim of maintainer endorsement
or of correspondence to an implementation.

Choose a byte length `L`, a finite list of settings (each identifies one
assignment of all other parameters), a legality test and a shared catalogue
of logical keys before comparing. `inputs_exact` and `inputs_unique` cover
every legal pair of an L-byte object and a setting exactly once. Enumeration
cost grows as 256^L. Length zero has one empty object.

Each side supplies a nonempty finite collection of complete outcome rows per
input. A cell is a natural value or `None` for non-occurrence, including beyond
the end of a row. Multiple possible rows preserve joint choices. The model
assumes these collections are exhaustive. It does not model paths, an ISA,
a compiler or a solver.

`summarize` checks catalogue coverage against both models. It rejects an empty
domain or a missing reachable key and gives no fractions for zero reachable
keys. Each distinct key reached on either side gets one vote. Reachability
uses the full models independently of comparison evidence.

`item_known` and `joint_known` select which inputs may be checked for each
comparison. A difference carries an input, direction and result present on
only one side. Otherwise equality requires bidirectional set agreement at
every input, with missing evidence yielding `Pending`. Order and multiplicity
do not matter. The report gives exact equal, different and pending counts
over the same denominator, plus a joint verdict. An item witness takes
precedence over a direct joint check.

`partition`, `rates_exact` and `overall_sound` connect the report to the model.
Full equality projects to every key. A verified item difference refutes it.
With complete coverage, a full score suffices if each side can realize every
combination of its projected values **at the same input**. This holds for
deterministic outcomes. `full_score_not_sufficient` shows why the condition
matters.

| Example | Equal | Different | Pending | Joint result |
| --- | --- | --- | --- | --- |
| PASS with [7,9] vs [7,8] | 2/3 | 1/3 | 0/3 | Second byte differs |
| Even returns 2, odd writes 7 and returns 3 vs always returning 2 | 0/2 | 2/2 | 0/2 | Input 1 differs |
| {(0,0),(1,1)} vs {(0,1),(1,0)} | 2/2 | 0/2 | 0/2 | (0,0) only on the left |

The parity example agrees on 128 of 256 inputs under uniform counting.
Item rates measure neither input probabilities nor path frequencies.

## Reproduce

With Rocq 9.2 and its standard library, run from the repository root.

```sh
dir=$(mktemp -d)
git archive HEAD proof/observation-rates | tar -x -C "$dir"
"$dir/proof/observation-rates/check.sh"
```

The script compiles in a fresh directory, computes the examples and runs
`rocq check -o` recursively. It checks the audit summary for assumptions.
