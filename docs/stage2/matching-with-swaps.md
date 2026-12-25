# Matching observations under independent swaps

Run the checks on one shared input contract. Use the same two-image
manifest as [the ordered checker](paired.md).

```sh
sailspan match pair.json > report.json
sailspan replay-match pair.json report.json
```

The Rust entry points are `tree_verification::paired::joint::{analyze,replay}`.
They consume completed inference indices. The CLI also checks the images,
layout, bindings, models and limits. Inspect all three conclusions.
The [archive experiment](validation.md) describes the fixed inputs and
the separate checks for the full EXB2 requests.

| Report field | Question |
| --- | --- |
| `result.tree_decision` | Which original observation roles have a peer across the entire input domain, allowing independent swaps? |
| `result.refinement.verdict` | Can every complete history be matched in both directions while consuming every original event exactly once, possibly using a width refinement? |
| `result.shared.verdict` | Can one fixed tree relation use the same peer history for the tree checks and a complete event plan, for every input and source history in both directions? |

One packet read may have two indistinguishable read peers. The tree
relation can cover all three roles, while the second check still requires
a plan for the extra read. Conversely a two-byte read can agree with two
one-byte reads under the split rule while the original tree widths differ.
The first two checks can use different peers. The third checks their
intersection for the covered roles. It never changes an original tree vote.
All conclusions depend on the recorded assumptions.

The [network experiment](network.md) has examples of one-to-many terminal
alignments, split accesses and a confirmed difference at a packet write.

## Reading tree evidence

* `Conditional` means one fixed relation covers both complete role
  directories. `Partial` means every vote is settled and at least one
  role lacks a corresponding tree. This includes the zero-match case.
* `JointConflict` rejects joint coverage even after dropping the unproved
  independence conditions. Inspect `relation.conflict` for inputs, active
  histories and the remaining necessary constraints. A conflict between
  two forced pairs need not identify which individual tree is wrong.
* `Review` leaves obligations open. A reachable fault, unresolved prefix,
  unsupported private dependency or solver failure cannot prove a difference.
  When a narrower contract rules out all pending prefixes, the matcher
  checks their original guards before omitting any frontier-only role.
  A limit can leave one check unavailable while the other has evidence.
  For native stops, inspect `blocked[side]`. Each entry identifies a
  pending reference or a faulting instance, its location, one enabling
  input and the observed prefix when known. A null history means the
  producer did not identify a unique issuing instance. An empty list
  records a known prefix with zero observations. The raw fields at a
  request can contain only a helper ID if execution stopped before
  reading the key. These examples confer no votes or rates.
* Each directory counts each delivered role once, including roles that are
  unreachable under a narrowed contract. `rates` gives fractions in [0,1]
  only after both directories are settled and nonempty. A failed search
  for a width refinement does not change a tree vote. The legacy `compare`
  retains its unique-peer rule and suppresses percentages on unresolved reports.

The identity of a role is (pc, ordinal, kind) within its program. All chain
references point into `result.cases[side]`. With private expansion, divide
the index by `native_cases[side]` to get the private assignment number.
The remainder is the original case number. Decode it with
`private_widths[side]` in first declaration order, low bits first. Each
side has its own scoped names. Multiple active alternatives on a single
input are allowed. The caller must supply complete, genuine histories.
A union of guards alone cannot detect an omitted overlapping branch.

### How to inspect a proposed correspondence

1. `relation.rejected` indexes concrete inputs in `samples`. Each
   counterexample names a source terminal and the first different visit
   rank against **every** enabled peer terminal. Absence is a possible
   difference. For a missing kind or ordinal use the two directories.
2. A definite overlapping inversion against a mutually forced edge can
   refute an optional pairing on a uniquely realized history pair.
   `order_tests` names the original cases. Only a confirmed surviving
   anchor licenses attribution. Reads lacking a supporting write or helper
   are recorded in `unsupported` and cannot create difference votes.
3. For the remaining endpoints, `cover` and `rounds` describe the solution
   family in the [discovery format](discovery.md). Each alternative can
   also have `conflicts`, pairs of indices that must not both be selected.
   `Relation::accepts` checks membership for a nonempty selection. This
   family covers the surviving endpoints, which may be a proper subset of
   the original directories. `supported` is the union of possible edges.
   `example` is one jointly valid choice. Never use the union as a witness.
4. For that choice, `alignments` gives the feasible terminal pairs. Each
   link is [edge index, left case, right case]. Each inversion names two
   link indices. A synchronized cut [i,j] keeps **every** link on the same
   side of the two original prefix lengths. Overlapping alternatives are
   checked as whole histories in both directions.

## Independence and grouping

The joint search applies [Zielonka's dependence projections, §2](https://www.numdam.org/item/ITA_1987__21_2_99_0.pdf#page=4)
to occurrences identified by selected edge and visit rank. A reversed
pair of links requires independence under the **same input** on both
sides. Shared endpoints may represent repeated ordinary reads. They
cannot consume an effect twice. The model projection of [Tsukada and
Unno, PLDI 2024, Algorithm 1](https://www.riec.tohoku.ac.jp/~unno/papers/pldi2024.pdf#page=5)
keeps these binary exclusions together with the single-edge tests.
Every input uses the same edge selection. All edges share one peer
history per source history. Reverse coverage uses the same selection.

Only licensed ordinary packet accesses may move in the body. Both sides
must grant packet exclusivity. Check positive widths, successful access
and bounds with widened endpoints. Two reads may overlap. Any write
requires disjoint intervals. A helper, public key read, map action, fault
or finish is a barrier. Even an omitted role can block an inversion.
Initial XDP data and data_end slices have their own layout check. See
`result.requires` for assumptions on invisible intermediates, hidden
dependencies and external access. This compares observation words. It
does not license rescheduling machine instructions.

For equal-length suffixes the second check first runs the quadratic
[whole-event test](../../proof/commutation/Traces.v). It takes the first
equal remaining letter only when all crossed events are independent.
If that fails or the lengths differ, it uses the ideal recurrence described by [Ang and Mathur,
POPL 2024, pp. 9–10](https://umangmathur.org/papers/patterntrack-popl24.pdf#page=9).
At a concrete uncovered input, advance through pairs of downward-closed
sets. A candidate must be independent of each unconsumed predecessor.
Preserve the order of equal letters. Commit a complete [block](paired.md)
at a time. Map operations never move, so a split increment still requires
the adjacent successful lookup and a live initial slot. Moving each member
of a block individually prevents a high byte from crossing its writer.

Each plan names two original terminal chains, steps and consecutive
adjacent swaps by original case ID. Samples retain byte sources, with
the entry value distinguished from a previous write of the same value.
The checker maps writer bytes across each concrete plan. It then proves
the full symbolic conjunction of guards, swaps, block effects and finish
and searches for uncovered inputs in both directions. Another input can
use a different plan for the same terminal pair.

### What can refute all plans?

For each original packet byte record the direction, address, number of
earlier writes covering that address, and byte value. Count repetitions of
each tuple. This is a necessary projection of any legal plan. Disjoint
writes leave the other byte's count unchanged. Reads never advance it.
Splitting a little-endian read preserves both byte values and their write
ranks. Map increments and the initial context consume no packet bytes.
Matching projections still require a verified whole-event plan.

If all active peers fail this test on one input, `refinement.no_plan`
identifies the source terminal, sample and one unequal count per peer.
The solver rechecks the coordinates and values, the source guard and the
absence of any omitted peer under that assignment. The positive plan
checker retains its `Review` verdict. Only the additional evidence rules
out every plan for that source under the stated rules. Budget exhaustion,
missing permissions or unsuccessful search alone provide no refutation.

## Requiring the same peer

Consider four possible histories on each side. Each column is one static
read role. Each digit names the packet offset, and all histories return
the same action. The exclusive packet is unchanged.

```text
left    right
10000   10000
01000   01000
00110   00100
11000   11000
```

The two central 1s in the third left row come from columns 3 and 4. Those
columns can both correspond to right column 3. The last left column can
correspond to both remaining zero columns. Both original directories are
covered. A whole plan for the third left row needs the fourth right row
because only that row has two reads at offset 1. This would require right
columns 1 and 2 to correspond to left columns that always agree. The first
right row separates them, so reverse coverage would fail.

Let `F` be the current family of nonempty selections from `relation`.
For a fixed input and source terminal, each peer has a tree predicate
`J(M)` and a disjunction `P` of already verified plan guards for that
terminal **pair**. Search for an input and a selection in F where the source
is active and no peer satisfies `J(M) && P`. Repeat in both directions.
This use of a source history against all possible peers follows the
quantifier order of [Correnson et al., OOPSLA 2024, Algorithm 3](https://arxiv.org/pdf/2501.07918#page=15).
Here the histories are already supplied and the tree selection must stay
fixed across inputs.

1. At a gap, project the row onto the original edge selectors. Keep the
   full disjunction of active alternatives except peers with proved byte
   discrepancies. Recheck this projection for **all** selector settings
   at the sampled input. Conjoin this necessary clause with F.
2. Search for missing plans on eligible pairs, retaining the original
   indices, adjacent swaps, block checks and byte sources. Extend only the
   corresponding pair's P. A discharged row stays covered as F shrinks
   and the checked guards grow.
3. If a row remains unresolved, continue with other rows. Project the
   sufficient test using only checked plans into `shared.certified`.
   Membership proves a selection. Nonmembership leaves it open unless a
   necessary clause has already excluded it.

`Conditional` gives the resulting family, one jointly valid selection and
its alignments. `NoSharedRelation` rules out a common peer within the
original accepted tree family. `Review` can still contain a verified
selection. `ResultSet::accepts_shared` returns `Some(true)`, `Some(false)`
or `None` for proved, excluded or undecided selections. Indices refer to
`relation.candidates`. Supplemental plans index samples in `shared.rounds`.
Sharing a terminal pair preserves the many-to-many rule for equal reads.
It does not force all links to coincide with the plan's occurrence pairing.

The shared check requires both individual certificates and a nonempty
selection. Its absence carries no positive conclusion. Replay recomputes
the projections, guards, unpinned coverage checks and examples, and compares
the entire result. Legacy `joint-observations-v1` reports retain their
original scope. Use `joint::replay_at` to inspect additional complete input
assignments on the same indices without restricting the coverage check.

## Scope and checks

The joint entry point can enumerate a private tuple of Boolean and
bit-vector declarations up to eight bits per side and 65,536 expanded
cases per side. The unpinned import first checks entry coverage, stops
and the full prefix graph. Each assignment is then checked against the
original guarded fields on the same canonical references. Other modes
retain their original independence requirement. The underlying finite
enumerations can still exceed the history, inversion, sample or search
budgets. The joint checker screens at most 65,536 role pairs and admits
up to 4,096 surviving selectors. A limit never authorizes a positive or
negative certificate.

```sh
RUST_MIN_STACK=33554432 cargo test --locked --test tree_verification joint::
cargo test --locked --test artifact_replay joint_replay
cargo test --locked --test stage2_proofs -- --ignored
```

The last command uses Rocq 9.2 and Stdlib. [Joint.v](../../proof/stage2/Joint.v)
checks projection, synchronized cuts and preservation of the original
writer. [Choices.v](../../proof/stage2/Choices.v) covers finite assignments.
[Refinement.v](../../proof/stage2/Refinement.v) connects legal event
extraction, adjacent swaps and block effects. [Coverage.v](../../proof/stage2/Coverage.v)
lifts a checked plan to both directions of history coverage.
[Tickets.v](../../proof/stage2/Tickets.v) covers endpoint support and
counting. [Shared.v](../../proof/stage2/Shared.v) proves the byte and writer
rank filter under the overlap condition, the necessary and sufficient
selection bounds, and exactness on exhaustion. The theorems assume the indicated
local predicates and decoded histories. Native extraction, Rust and SMT
correspondence, physical isolation and source provenance remain separate
obligations.
