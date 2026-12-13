# Fixed-width hash membership

Run `proof/hash-membership/check.sh` with Rocq 9.2 and the standard
library. The script compiles a fresh copy, checks every named proof for
closure and invokes the recursive kernel checker with the axiom and
unsafe-definition report enabled.

## Representation and result

A layout is a list of cells with distinct unsigned eight-bit positions.
Each cell has a presence bit, an unsigned 32-bit business key and a value.
The values are mathematical integers. Only live cells must have distinct
keys. A lookup observes absence or the value of the cell with the requested
key. Contents of holes and relative order of cells are irrelevant.

| Result | Hypotheses and scope |
| --- | --- |
| [`select_bit_correct` and `masked_correct`](Bits.v) | The high bit of the OR of a 32-bit difference and its modular negation detects nonzero. XOR supplies that difference. An eight-bit mask contributes the position exactly on a hit. |
| [`tagged_exact` and `known_holes_exact`](Table.v) | The live-key condition is equivalent to distinct 33-bit tags. Filtering out any subset of holes preserves this test. |
| [`scan_exact`](Scan.v) | On a legal layout with a 32-bit query, folding bitwise OR over all contributions yields a hit bit and the unique position, or a clear bit and zero. |
| [`pointer_hit`, `pointer_null` and `read_exact`](Layout.v) | A positive base with space for 256 eight-byte slots in the 32-bit domain gives an injective layout, disjoint footprints and the correct read. |
| [`lookup_update_lookup`](Updates.v) | Two layouts representing the same logical map agree on the first read and any subsequent query after applying the same value transformation at the found address. The transformation has no effect on a miss. |
| [`owner_exact` and `contract_extension`](Owner.v) | An alternative encoding uses an existential function assigning every active key to its position. The property being checked must be independent of that witness. |

[Executable examples](Examples.v) check the high bit, maximum key, slots
zero and 255, stale entries, different bases and positions, and an update
through the lookup result. They also show failures from duplicate live
keys, truncated positions, a null base and a misplaced private witness.
For example, hits in slots 1 and 2 can yield position 3 under OR.

## Scope

These are proofs about finite membership and value semantics. `models`
relates a concrete layout to a logical partial map by live bindings for
every legal key. Neither raw pointer equality nor a shared enumeration of
positions is needed. The two-query theorem assumes the same transformation
on the chosen value, stable keys, and no intervening changes. It does not
authorize omitting observable reads, write widths, failures or intermediate
observations.

A machine-level application must establish the concrete representation,
complete scan, actual access permissions, object lifetime, encoding of
loads and stores, and the correspondence of the solver and instruction
semantics. Both the domain tag and owner encodings are theorems about
logical inputs. A solver introducing a private witness must justify its
scope wherever a guard is negated.
