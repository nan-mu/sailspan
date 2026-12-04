# XDP packet delivery equivalence

For an ingress program with exclusive access to an input packet, the packet
handed off by `XDP_PASS` is built from the terminating buffer.
`XDP_TX` likewise hands off the terminating frame for transmission on the
receiving interface. Use this observation only where the caller uses these
actions this way. The profile covers ingress XDP with an exclusive buffer
and no helper, map or context-write effects. It also covers ordinary ABORTED
and DROP returns on paths with no writes. The Linux live-frame description
documents the handoff semantics. [Linux BPF run documentation](https://docs.kernel.org/bpf/bpf_prog_run.html)

Select this profile with `"observation": "packet_delivery"` in a paired
manifest. Existing ordered-trace manifests remain valid for historical
comparisons. For replay and certificate checking the profile is part of the
report identity.

## Observation and equivalence

Let Φ be the original input domain and let Σ be the actual final state of
each completed upstream-Sail execution. Let `PΣ[i]` denote byte `i` of the
final packet vector and `LΣ` the final packet length.

- For PASS and TX, `O(Σ) = (action, LΣ, PΣ[0:LΣ])`.
- For a matched ABORTED or DROP profile path without packet writes, `O(Σ)`
  consists of the action.
- Other paths carry a proof obligation. The profile excludes observable
  helper invocations, map accesses, writable context changes and abnormal
  termination. It also leaves open a discard after writes, or an action
  whose visibility or value the profile cannot establish.

The projection checks that actual length and all eight writable context
bytes equal the original ones on each classified path. A fixed capacity and an
unchanged length bound the valid slice through Φ. Masking bytes outside the
slice gives equality of two fixed-width SMT tuples exactly when the actions,
lengths and live packet bytes agree. Physical base addresses and PCs serve
binding and diagnostics.

The path comparison checks nonemptiness of Φ, coverage by complete paths,
absence of reachable proof obligations and determinism of the projection.
It establishes equivalence when no shared input has distinct projected
outputs. A difference requires a resolved shared input and actual paths with
different projected outputs, followed by a fresh execution. The raw ordered
observations are stored separately for that witness and checked again by
`replay` and `check-certificate`.

### Identical upstream eBPF executions

An exact identity proof can compare the full behavior before any projection.
It requires the reviewed upstream eBPF IR, identical linked instruction
operands, entry and read-only data, and identical physical bindings for the
shared logical inputs. The verifier runs each supplied ranked certificate
against the corresponding real machine code and checks termination and
packet-only operation coverage on both sides. The same initial state and
step relation then yield the same set of complete state and observation
histories for each input, even at returns whose packet visibility still
requires an external contract. Equal histories agree under any common
observation function. This rule is recorded as
`observation_proof: "identical_terminating_steps"`. The packet profile
uses this rule only for exact eBPF identity.

## Packet memory rules

The following are consequences of the projection of the **actual** final
frame. Rust encodes equality of the final vector slice and does not implement
the ISA, reconstruct stores from their events, or swap any operations during
execution. The lane semantics follow the successful packet branch of the
[shared Sail access function](../model/upstream/xdp-environment.sail).
Both ISA adapters delegate endianness and partial commit to their actual
upstream execution. A reported fault or unclassified effect prevents this
profile from treating the prefix as successful.

Consider two writes A and B in a packet-only region, with the same incoming
logical state and successful accesses in both orders. Assume no observation
escapes between them and the actual address and byte values for each write
are equal in both executions. That last premise is necessary when an
earlier write affects a later load, pointer, branch or value. Each Sail store
assigns its addressed lanes and leaves every other byte unchanged. For an
arbitrary byte index there are four cases.

| Index membership | Post-state byte after A then B | Post-state byte after B then A |
| --- | --- | --- |
| Outside both writes | Initial byte | Initial byte |
| In A only | A lane | A lane |
| In B only | B lane | B lane |
| In both writes | B lane | A lane |

Thus disjoint ranges commute, including conditionally disjoint symbolic
ranges after the path condition entails disjointness. Overlap commutes
exactly when the common lanes agree, given the same addresses and data
premise. Same-address stores of different widths leave all lanes that only
one write covers intact. A sequence of writes can be merged when at every
live index the merged effect equals the last successful write that covers
that index, or the original byte if none covers it. A restoration is
invisible at delivery when the actual final byte equals the incoming byte.
A consumed read is retained in the value relation through the actual Sail
step. These statements exclude overflow and failed or partly committed
requests unless the actual committed lane sets and observations have been
established.

The pointwise argument is preserved by a continuation that sees related
states and produces related effects. For a local rewrite, equal packet
bytes alone do not establish that premise. Registers, context, internal
stack and other live state must also correspond where the continuation can
use them. The whole-program comparator traverses the real continuation on
each side, including reads, address arithmetic, branches and their
failures, before projecting the final outcome.

The procedure classifies packet-only successful paths. Registers, temporary
stack operations and immutable reads are internal to those executions.
Context writes, maps, helpers, and fault prefixes need individual rules
before this profile can cover them. In particular, neither a reported
map-read width nor a packet prefix at a failure has an automatic verdict
under this profile.
