# Preceding writes to the same logical interval

Run `proof/write-prefix-order/check.sh` with Rocq 9.2. The script builds
in a temporary directory and checks each named result and the recursive
kernel audit.

## Question

Two different sites can both write zero to the same byte. Each executes
once on every input. Comparing presence and value admits both the direct
and crossed pairings. Interchanging those two writes reverses the order
of conflicting events. Counting *all* earlier writes would also constrain
a write to a disjoint byte, whose order may legitimately change.

This study assumes a contract preserving the order of writes to the
same interval, including same-value writes. It proposes a necessary
condition for correspondence under that contract. It does not change
the project's comparison policy.

## Results

- `Order.v` works over the successful writes of a finite execution. A
  logical key includes the object and the exact nonempty interval.
  Every write has its own identity. Its timestamp orders occurrences
  on this side only. A key and the number of earlier writes to the
  same key uniquely identify an occurrence in a well-formed history.
  For a key-preserving occurrence bijection, preserving these counts is
  equivalent to preserving the order on each key. The theorem neither
  compares clocks across machines nor identifies a site by this count.
- `Sites.v` compares one whole word per static site over all legal
  inputs. Each stamp retains the key, count and original payload.
  `sample_forces` uses one nonempty sample to exclude other sites.
  Passing one sample cannot certify the full word. Two-sided uniqueness
  follows when sites are live, entries have unique owners and one fixed
  site map induces a lawful occurrence pairing at every input. The
  occurrence pairing can vary with the input. This implication puts
  no uniqueness requirement in the hypothesis. In the opposite
  direction the procedure still has to check the joint histories.
- `Guarded.v` checks the count obtained by summing enabled matches,
  once per earlier visit. The rank rows may be permuted. Each row must
  represent exactly its actual write, under the same assignment.
  The modular arithmetic result requires a strict bound on row count.
- `Examples.v` covers an independent exchange, indistinguishable raw
  writes, an inactive site, one-sample overfitting, partial overlap,
  disabled alternatives, repeated cases and a wrapping counter.

## Scope

The directory records each site's word in execution order. The producer
must establish this representation and all guard, key, payload and
predecessor facts. The uniqueness argument uses ownership, coverage
and liveness. It needs no hypothesis about the physical order of the
directory. A history projects to one word per site and input. Arbitrary
pairs of nondeterministic executions cannot refute an edge.

Two writes with distinct but overlapping intervals can each have count
zero. Interchanging them can change the final bytes. Reads between writes,
partial overlaps, external effects, termination and shared witnesses
remain independent checks. No machine model, solver or Rust artifact is
assumed verified.
