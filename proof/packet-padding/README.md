# Packet padding and representative lengths

A length study may use one array of capacity `N` for all packets whose
length is at most `N`. A logical packet contains just the live bytes and
the rest of the environment. Does a classification on the arrays define
a classification on logical packets?

## Precise criterion

For a legal array input `x` let `pi x` retain the environment and the first
`len x` bytes. A completion `z x` keeps those bytes, keeps the pinned values
at every other position, and uses one default for the rest. For an outcome
relation `R x k`, independence means that every pair of legal inputs with
equal `pi` has equal outcome sets.

* For arbitrary relations it suffices and is necessary to check
  `R x k <-> R (z x) k` at each legal input and each joint outcome.
* If every legal input has some outcome and the selected completion has
  at most one, the forward implication alone is equivalent to independence.
  For an original outcome `a` and any other completion with outcome `b`,
  both must occur at the same normalized input. Uniqueness gives `a = b`.
* Even one missing outcome at `z x` is a witness against independence.
  The converse use of an empty residual needs decidability of membership
  at the normalized input. The executable test `counter` implements the
  residual for finite rows with decidable outcomes. Several rows may
  encode the same outcome. A row number can be part of a class only when
  that identity is intended to matter.

The reduction requires legal completions. [Layout.v](Layout.v) permits
arbitrary constraints on the logical input, plus fixed pins on individual
cells even beyond the end of the packet. A new constraint correlating
padding with a hidden choice needs a new completion argument.

## Checked implications

| Module | Principal results |
| --- | --- |
| [Layout](Layout.v) | `erase_iff`, `legal_normalize` and `compatibility` identify logical inputs and common prefixes, preserving lengths, fields and pins. |
| [Independence](Independence.v) | `two_inclusions`, `one_inclusion`, `gap_concrete` and `deterministic_check` prove the criteria above. |
| [Descent](Descent.v) | `completion_exists` and `every_completion` give existential and universal interpretations for legal inputs. `representatives`, `support_at`, `cover_iff`, `gap_iff` and `minimum_iff` preserve exact supports, coverage, counterexamples and the minimum number of distinct lengths. |
| [Access](Access.v) | An inductive machine handles computed addresses, mutable cells, reports, choices, returns and faults. `transport` preserves the complete ordered word, stop and final logical packet. `checked_coverage` applies the descent theorem to any joint classification of those results. |
| [AtLength](AtLength.v) | For the same program built from parameters and length, `slice` equates the fixed-capacity semantics with the corresponding length slice. `all_lengths` recovers the whole range by taking the union of the slices. |
| [Examples](Examples.v) | A branch can change even when the return does not. Partial and nondeterministic relations defeat the one-sided check. A separate example distinguishes capacity changes from padding changes. A fault preserves earlier reads, writes and reports. |

The machine in `Access` has finite computations. Packet access is the
only interface to the backing array. The start function sees parameters
and length and has no independent capacity argument. A general machine
that observes allocation metadata, constructs a physical pointer or
reads an unchecked cell needs its own refinement proof. The final
logical packet and the full report word can be selected together.

The results use [Coverage.v](../length-coverage/Coverage.v) and
[Packets.v](../length-coverage/Packets.v). They do not establish the
correctness of any ISA, producer, Rust implementation or solver. Separate
coverage on two programs cannot establish equivalence at untested lengths.

## Check

Run `proof/packet-padding/check.sh` with Rocq 9.2 and the standard library.
It builds the two dependencies and six modules in a temporary directory,
checks the assumptions of every named lemma, theorem, corollary and
example in this directory, then runs the recursive kernel audit.
