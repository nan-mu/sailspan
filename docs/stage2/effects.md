# External effect equivalence

Use the same two-program job as `compare`. The commands are opt-in.

```sh
sailspan effects JOB.json > report.json
sailspan replay-effects JOB.json report.json
```

The report records three assumptions in `result.requires`.

- isolated single invocation with exclusive ordinary packet buffer
- pure in-bounds packet reads and validated immutable XDP data/data_end reads are unobservable
- complete modeled histories with no concurrent modification or hidden side effects

The checker proves packet bounds and validates each context slice against its
own entry layout. Immutable reads may repeat or follow packet operations.
Their computed values still affect guards, writes and barrier payloads.
`erased[0]` and `erased[1]` count reads and folded writes across active
left and right histories. Shared prefixes count once per history.

Helper calls, map lookups, map reads and writes, nonzero-ordinal packet
accesses and finish are ordered barriers. Each pair must agree on the role,
ordinal, full logical payload and packet contents at every barrier. The last
write to each byte wins. Unwritten bytes come from the same entry packet.
For example, two adjacent byte stores can replace a little-endian halfword
store. Moving a store past a lookup can change the packet seen there.

- **Equivalent** means that for every legal input, each active history on
  either side has some matching active history on the other.
- **Different** gives a total input and an active source terminal with no
  matching peer. The witness illustrates the mismatch with the first active
  peer. Each barrier's sparse packet summary lists cumulative written bytes.
  Missing offsets use `inputs[witness.input_index].packet_N`.
- **Review** gives the failed premise. Examples include reachable faults or
  unfinished paths, unsupported provenance, unproved bounds or context slices,
  private-symbol dependence, a write location or width that varies within one
  history, solver uncertainty and comparison budget exhaustion.

Replay rebuilds both inferences, checks the entire evidence envelope and
recomputes the report. For a difference it also pins the input and checks
every active peer concretely. Success prints `{"checked":true,"verdict":"Equivalent"}`
or the corresponding `Different` receipt. Review reports cannot be replayed.

The CLI pins packet length. The Rust API accepts a length range through
`InputContract`. The [Rocq proof](../../proof/stage2/Effects.v) covers the
abstract read, byte and coverage rules. Native history extraction and SMT
queries remain part of the trusted implementation.
