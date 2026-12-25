# Matching observations under independent swaps

Run the checks on one shared input contract. Use the same two-image
manifest as [the ordered checker](paired.md).

```sh
sailspan match pair.json > report.json
sailspan replay-match pair.json report.json
sailspan match pair.json --isolated-map > isolated.json
sailspan replay-match pair.json isolated.json --isolated-map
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

### Reading a local result

When the original cover is unresolved, `result.local` can describe a
smaller target set. The primary `relation`, `tree_decision` and `shared`
stay unchanged. In particular `result.local.shared` cannot satisfy a
query to `ResultSet::accepts_shared`. No percentage is published for
this diagnostic.

Consider a lookup with a two-byte packet read before it and two single
reads after it. The other program uses the opposite widths at each
point. Both packet regions can be consumed with a split. Each original
read also has a peer of the same width and value, but only across the
lookup. Requiring all those edges prevents even the matching helpers
and exits from appearing in a simultaneous cover.

V5 first runs the full search and its relaxed conflict check. Recovery
requires a `Review` with no selected example, global conflict or order
veto. A veto can depend on an anchor that would disappear when reducing
the targets. The local check never manufactures a new forced edge.

1. At each packet or map read, count earlier helper requests and lookups
   separately. The support rule requires their roles to have selected
   edges. These events cannot share an endpoint or cross the read. Each
   preceding request therefore has its own preceding request on the
   other side, in both directions, and similarly for lookups.
2. Compare the list of counts **and** original fields, including the empty
   list, against each peer on the same input. A different peer for one
   component cannot complete the list. For each failed edge, `local.cuts`
   gives the source terminal, per-visit counts and the first mismatch
   against each active peer. The full assignment and fields are in
   `local.relation.samples`. Replay checks the terminal guards, including
   omitted alternatives, and the alleged payload mismatches.
3. Treat these failures as missing support under the current order rules.
   `local.deferred` names the endpoints that lost all candidates.
   `local.targets` lists the remaining endpoints. Rebuild the selectors,
   frame checks, cover and projections on that set. The local family has
   its own indices and rounds. If both ingredients are available, rerun
   the shared check on those selectors and the original complete plans.
   An unsuccessful local search supplies no global refutation.

If only the optional diagnostic exhausted a budget, replay recomputes
it without local hints. It can retain `local_failure` only after hitting
the same resource bound. A solver error or an invalid supplied local
certificate fails replay.

The [helper-cut tests](../../tests/tree_verification/joint/segments/cuts.rs)
cover repeated visits, reversed peer coverage, missing visits, a payload
matching the wrong history, preservation of a full conflict and a veto,
and forged local evidence.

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
the index by `native_cases[side]` to get the batch number. When present,
`private_coverage[side].representatives` maps batches to assignment masks.
Otherwise the batch number is the mask. Decode the mask using
`private_widths[side]` in first declaration order, low bits first. The
remainder of the division is the original case number. Each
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

Ordinary packet accesses may move when both sides grant packet exclusivity.
Check positive widths, successful access and bounds with widened endpoints.
Two reads may overlap. Any write requires disjoint intervals. Helpers,
public key reads, lookups, faults and finish are barriers. Packet and map
accesses cannot cross each other. Even an omitted role can block an inversion.
Initial XDP data and data_end slices have their own layout check. See
`result.requires` for assumptions on invisible intermediates, hidden
dependencies and external access. This compares observation words. It
does not license rescheduling machine instructions.

### V6 transfers

`joint-observations-v6` matches one ordinary 2-, 4- or 8-byte load or
store with that many distinct, ascending one-byte operations of the same
direction. Packet groups use `PacketBytes`, except for two-byte reads
which retain the `Packet16` label.
Each member must reach its position by licensed adjacent exchanges.
Offsets, little-endian values and bounds are checked on the same input.
Splitting stores requires invisible intermediate writes. A wide event
cannot donate individual bytes to several groups.

By default map actions remain ordered and only the first-update
`Counter32` specialization can split. Even without a flag, this rule
assumes isolated map storage, a successful lookup and no visible
intermediate writes. [Strict `effects`](effects.md#archived-results)
keeps the individual accesses as barriers.

With `--isolated-map`, separate `MapBytes` reads and writes replace
`Counter32`. The [isolation grant](effects.md#isolated-map-values)
applies to one invocation with exclusive, non-aliased storage, stable
membership, one live lookup pointer and no concurrent changes or observers.
Supply it independently to `joint::analyze_with` and `joint::replay_with`
using `joint::Options { maps: Some(MapIsolation::EXCLUSIVE) }`.
Each original history must validate the lookup and all prior writes to
the same key. A later update can use any in-bounds byte offset in a
4- or 8-byte slot. Only ordinary accesses within one uninterrupted live
slot may exchange, under the same read/write rule as packets.

Both the first plan cover and supplemental shared plans reserve singles
by direction, object, byte address, value and prior write count. Each
split writer byte maps to the original case and byte that supply a later
read. The tree votes still refer to the original observation roles.
For example, an intact read supplied by split stores may have an
unresolved original writer even when the action plan fully checks out.

For a suffix of ordinary, exclusive, in-bounds packet operations and a
finish, v3 can first propose a split plan from write ranks. Pair the
common multiplicities of like wide reads. Reserve physical single reads
for the excess on either side before matching any remaining singles. Use
the same whole label for both sides of every write. The labels include
each byte's value and number of preceding writes.

Each byte gives a chain of writes. Place each read between its previous
and next write on every byte it covers. Order the resulting blocks by
[removing vertices with no remaining predecessors](https://arxiv.org/pdf/1112.0784#page=2).
Only then take original occurrences in queue order for each label.
This choice avoids consuming the only single read needed by a later
split. It also retains the order of indistinguishable copies.
The proposal is checked with the same symbolic guards, adjacent swaps
and sources as a plan from the general search. A cycle or a failed
proposal supplies no negative evidence.

The [reservation regression](../../tests/tree_verification/joint/shared.rs)
starts both histories with a one-byte read at offset 1. The left then
reads bytes 0–1 together and byte 2 separately. The right reads byte 0
separately and bytes 1–2 together. Pairing the two leading reads would
leave both wide reads without a supplier. Append eight visits to each
of five unrelated addresses. The v2 search exhausts its ideal budget
on this input. With the same budget, the ranked proposal reserves the
leading singles for two opposite splits and replays successfully.

### Packet intervals at barriers

The same example can occur on either side of a map lookup and increment.
Even an identical lookup at the end of both words used to disable the
packet proposal. With a split increment the next packet access also has
different indices in the two words.

V4 uses the [dependence order](https://www.numdam.org/item/ITA_1987__21_2_99_0.pdf#page=5)
to cut both words at immovable observations. Inside each run of ordinary
packet accesses it first tries whole events and then the reservation
algorithm. A pure whole-event run can thus precede a split run. A request,
its optional packet-key read and the lookup stay in their original
positions. At each such cut the existing block rules must offer a single
continuation. A split counter can advance the two positions by two and
eight respectively. The proposal retains absolute case indices throughout.

Local scheduling counts only writes within the interval. The combined
checker replays the swaps on the full histories and reconstructs the
actual source of every byte, including writes before the cut. The
counter rule still checks the entire prefix for a previous map write.
A failed proposal goes back to the general search. The same procedure
applies when the shared check needs a peer outside the first plan cover.

When there is no verified proposal, equal-length suffixes use the quadratic
[whole-event test](../../proof/commutation/Traces.v). It takes the first
equal remaining letter only when all crossed events are independent.
If that fails or the lengths differ, it uses the ideal recurrence described by [Ang and Mathur,
POPL 2024, pp. 9–10](https://umangmathur.org/papers/patterntrack-popl24.pdf#page=9).
At a concrete uncovered input, advance through pairs of downward-closed
sets. A candidate must be independent of each unconsumed predecessor.
Preserve the order of equal letters. Commit a complete [block](paired.md)
at a time. The legacy counter requires the adjacent successful lookup
and a live initial slot. Moving each member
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

For example, consider two reads per side. The subscripts name the
consecutive bytes of each original read.

```text
Left     read[0,1]   read[2]
Right    read[0]     read[1,2]
```

Each byte occurs once per side. For the first left read, the right side
has neither a matching whole read nor a standalone read of byte 1. Taking
byte 1 out of the second right read would break that event. Adding one
standalone read of byte 1 to **each** side permits two opposite splits.

The v3 check uses the necessary direction of [Hall's distinct
representatives condition, Theorem 1](https://deltadbu.github.io/UCAS_algorithm_course/Lectures/Hall1935.pdf#page=2).
For a fixed address, value and prior write count, consider every two-byte
read label containing that byte. A label records the address, value and
prior write count of **both** bytes. For each label with more left than
right reads, subtract the right count from the left count. Sum these
deficits before comparing with the number of physical one-byte reads
on the right. A strict excess rules out this peer. Repeat in the opposite
direction. This is an upper bound on available peers. It deliberately
ignores restrictions such as extra fields that could prevent a split.
Equality alone grants no plan. This test applies to consumption of
events, leaving shared read links and the original tree votes intact.

Enough single reads can still leave an order conflict. Take two original
two-byte reads at the same offset on opposite sides. The low and high
byte counts of preceding writes must be comparable componentwise.
At each block boundary both words have the same pair of counts, and
neither count decreases. Vectors `(0,1)` and `(1,0)` cannot both occur.
The pair `(0,1)` and `(1,1)` passes this test. Only a strict crossing
provides a refutation.

V4 can also refute a plan when a byte would have to cross a barrier.
Number each packet access by the number of **runs** of non-packet
observations preceding it, after the initial layout slices. Start at
zero. Packet reads used for a helper key are counted as packet events
here, even though they cannot move. Each legal block expands on both
sides to nonempty words of the same class. Adjacent exchanges can move
only events of the same class. Consequently the number attached to a packet access
survives expansion and exchange.

If the global tests agree, the checker can apply the same tests in one
interval. For interval `t`, project the reads of `t` and the stores of
all intervals up to and including `t`. Those earlier writes preserve
the original writer ranks. Earlier reads cannot supply a later group.
For example, both sides write byte 1, read it once and update a map.
After the update the left reads bytes 0–1 together and byte 2 alone,
while the right reads byte 0 alone and bytes 1–2 together. Global
supply suffices. Interval 1 has no standalone read of byte 1 on either
side, and the prior write count at that byte is still one. The
[regressions](../../tests/tree_verification/joint/segments.rs) cover
both directions, corrupted evidence and supplemental plans.

V6 applies these tests to loads and stores at every supported width.
Map evidence includes the logical `map_id` and `key` in `map`. The
interval number counts runs outside the selected storage class, while
write ranks span the full history of that slot. Deficits across widths
compete for the same singles. A crossing can use any two overlapping
addresses. For a mixed pair, `crossing.writes` gives the directions.
At equal prior write counts the read must precede the next write. A
single wide read cannot see only one half of a wide store.

If every active peer fails at least one test on one input, `refinement.no_plan`
identifies the source terminal, sample and one exclusion per peer.
An optional `segment` selects this interval projection. An explicit zero
means the initial packet interval. An absent field means the complete word.
When the ranked byte totals agree, inspect `crossing` for the original
case IDs and incomparable count vectors, or `shortage` for the direction
of demand, wide labels, original case IDs and the required and available
counts. The direction can differ from the source of the coverage check.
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
the entire result. `joint-observations-v1` has no shared verdict.
`joint-observations-v2` checks shared witnesses and byte ranks.
`joint-observations-v3` adds the available-read and crossing checks
and the packet-only plan proposal. `joint-observations-v4` adds the
interval exclusions and construction at immovable observations.
`joint-observations-v5` adds the separate local diagnostic. V6 adds the
transfer rules above. Replay preserves the v1–v5 alphabets, proposal
order and exclusions. A saved report cannot supply an isolation grant.
Use `joint::replay_at` or `joint::replay_at_with` to inspect additional complete input
assignments on the same indices without restricting the coverage check.

## Scope and checks

The joint entry point enumerates private tuples of up to eight bits
per side. For nine to sixteen bits, `private_coverage` records the
representatives and residual checks for each high-bit slice. The limit
is 65,536 expanded cases per side. The unpinned import first checks entry coverage, stops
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
cargo test --release --locked --lib trace::ranked::tests -- --include-ignored
cargo test --release --locked --test tree_verification joint::segments::oracle:: -- --ignored
```

The [finite oracle](../../src/whole_model/tree_verification/paired/discovery/joint/trace/ranked/tests.rs)
enumerates adjacent exchanges before grouping consecutive transfers. It checks
the concrete projections and materialized plans, including the original
occurrence order, independently of the SMT wrapper. The v5 alphabet has three
addresses, single-byte reads and writes, and two overlapping two-byte
reads. All operations on a given byte use the same value. Each pair has
equal expanded byte totals and contains at least one wide read.

| Maximum accesses per side | Pairs | Legal plan | Byte or write rank | Insufficient reads | Opposite write orders |
| --- | ---: | ---: | ---: | ---: | ---: |
| 4 | 81,522 | 35,610 | 38,572 | 7,340 | 0 |
| 5 | 3,047,414 | 917,438 | 1,939,020 | 190,952 | 4 |

The v6 oracle adds a fourth address and wide loads and stores up to
four bytes. Of 1,016,702 pairs of words of length at most four, 262,270
admit a plan. Ranked byte counts exclude 595,424, physical supply
excludes 157,716 and crossings exclude 1,292. The [symbolic tests](../../tests/tree_verification/joint/transfers.rs)
also exercise eight-byte transfers, repeated lookups and modified receipts.

The [interval oracle](../../tests/tree_verification/joint/segments/oracle.rs)
places a single table increment at every position in words of up to three
packet accesses. It fixes each packet byte to zero and the array value to
the largest 32-bit unsigned integer. One side updates a word and the other
updates four bytes. The reference enumerates exchanges and adjacent groups
on the original words, treating the complete table action as indivisible.
The test runs the symbolic matcher and replays every result for the 52,337
ordered pairs with equal expanded byte totals.

The rows are cumulative. These exhaustive checks do not establish
completeness beyond this finite alphabet and length bound.

The proof test uses Rocq 9.2 and Stdlib. [Joint.v](../../proof/stage2/Joint.v)
checks projection, synchronized cuts and preservation of the original
writer. [Choices.v](../../proof/stage2/Choices.v) covers finite assignments.
[Refinement.v](../../proof/stage2/Refinement.v) connects legal event
extraction, adjacent swaps and block effects. [Coverage.v](../../proof/stage2/Coverage.v)
lifts a checked plan to both directions of history coverage.
[Tickets.v](../../proof/stage2/Tickets.v) covers endpoint support and
counting. [ReadSupply.v](../../proof/stage2/ReadSupply.v) proves the
capacity inequality for any set of two-byte labels and either direction.
It also checks that selecting all positive deficits gives the tightest
such bound and that the residual singles balance for widths one and two.
[ReadOrder.v](../../proof/stage2/ReadOrder.v) checks comparability of
two-byte write ranks and the local precedence constraints on each byte.
For single-byte writes and reads of at most two adjacent bytes,
`nested_iff_acyclic` relates this condition to the graph on writes.
Each two-byte read orders the preceding writes of one byte before the
following writes of its neighbor. Any walk that turns back to its
previous address can be shortened when the rank vectors are comparable.
Conversely, incomparable vectors induce a two-edge cycle. This argument
covers that projected graph only. Wider writes, barriers and the Rust
construction still rely on checking the proposed plan.
[Segments.v](../../proof/stage2/Segments.v) checks that filtering a
common plan to one interval, retaining earlier stores, gives a common
projected plan with valid swap certificates. It also proves that
adjacent-swap certificates compose under concatenation. Licensing of
the combined plan still requires the complete input and original prefix.
[HelperCuts.v](../../proof/stage2/HelperCuts.v) proves equality of the
two prefix counts from support, non-reuse and order preservation. It
lifts that argument to sequences of visits with their payloads and to
exclusion of all peers for one supported read.
[Shared.v](../../proof/stage2/Shared.v) proves the byte and writer
rank filter under the overlap condition, the necessary and sufficient
selection bounds, and exactness on exhaustion.
[JointV6.v](../../proof/stage2/JointV6.v) checks original occurrence
conservation, transfer expansion, dependence order, live map sources,
writer-byte mapping and shared terminal coverage.
[JointV6Supply.v](../../proof/stage2/JointV6Supply.v) proves the interval,
capacity and crossing conditions used to exclude peers, including mixed
loads and stores. The theorems assume the indicated
local predicates and decoded histories. Native extraction, Rust and SMT
correspondence, physical isolation and source provenance remain separate
obligations.
