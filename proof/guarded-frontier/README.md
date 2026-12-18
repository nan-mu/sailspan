# Guarded destinations and a shared exploration budget

Run `proof/guarded-frontier/check.sh` with Rocq 9.2. The script compiles
eight modules in a temporary directory, checks every named result with
`Print Assumptions`, and audits the dependencies recursively with
`rocq check -o`.

## Statement

Fix a complete machine configuration, including the original input and
any environment or earlier choice that still affects execution. In
[Machine.v](Machine.v), `Exec n w a` is the original execution relation.
It records every configuration in order in the history `w` and the
terminal result `a`. A fault can be a terminal result. A blocked live node
has no successful step. The transition relation receives two independent
arguments for the target address and the CPU fetch address.

The executable procedure `schedule` produces confirmed histories and
open jobs. An open job carries a prefix and the exact configuration at
which it needs to continue. For any work limit, split allowance and
depth, `machine_sound` and `machine_accounted` give

```text
Known(w,a) in output => Exec(n,w,a)
Exec(n,w,a) => Known(w,a) in output
            or exists Open(j) in output, t.
                 w = j.prefix ++ t and Exec(j.current,t,a)
```

A closed singleton-root analysis is nonempty and exact in both directions
(`machine_exact`). This includes all finite results of a nondeterministic
step. Two paths yielding the same answer still have separate histories
when their intermediate configurations differ. Histories cannot
distinguish choices with literally identical configurations throughout.

The two local obligations are explicit in the theorem types.

1. At every active configuration whose target is enabled, the CPU fetch
   address equals the target. Replacing the two addresses by the same
   constant is then sound at that configuration.
2. Given an enabled target on its own guard, the finite list of children
   enumerates exactly the original one-step relation specialized to this
   constant. An uncovered target or a failed address check blocks the
   job. No property of continuations beyond such a job is required.

`resolved_complete` proves that the output actually closes with sufficient
resources. Its premise `resolved` uses the original step relation. Every
reachable live state must have an enabled target and at least one
successor, and every successor must meet the smaller depth bound. The
additional bounds count visits and splits of the finite expansion. In the
other direction [Progress.v](Progress.v) proves that closure implies a
uniform finite depth bound for the expanded tree, excluding stuck leaves
and silent cycles. An analysis can still be open when all its known
results happen to equal all possible final values.

## How the local checks compose

- [Runs.v](Runs.v) proves that packing adjacent aligned destinations into
  inclusive intervals and checking alignment by a low-bit mask recognizes
  precisely the original directory. Addresses are naturals. Instantiating
  the result on machine words requires checked arithmetic without wrap.
- [Dispatch.v](Dispatch.v) partitions a relation on the full space of inputs
  and private choices by the equality of the destination to each selected
  address. A failed agreement check or an unresolved remainder stays
  pending. An emptiness proof must cover off-directory targets too. A
  solver can decline to give a model. Completeness of selection needs
  both a fresh feasible model for every nonempty remainder and recognition
  of an empty remainder. The last slot is reserved for a remainder unless
  closure is proved.
- [Picker.v](Picker.v) instantiates these conditions for a finite directory
  with a correct per-address feasibility test, assuming all feasible
  targets are linked. The exact slot threshold for this selector is the
  number of distinct feasible addresses. It never enumerates input values.
- [Frontier.v](Frontier.v) proves queue coverage for arbitrary history
  semantics satisfying only terminal and nonempty-branch equations.
  Each queued job already owns a slot. A fork into k outcomes needs k−1
  spare slots. Refusal records each immediately terminal child and cuts
  every live child, leaving earlier siblings in the queue. A root needs
  one initial slot. A zero-slot launch belongs outside this convention.
- [Resources.v](Resources.v) gives independent sufficient bounds on queue
  work and spare slots. They need not be minimal. A fork yielding only
  terminal children can close even on refusal.
- [Checks.v](Checks.v) executes a two-destination instance from an
  independent relational specification. Other examples separate a hole
  from an interval, expose an incorrect CPU substitution and a false
  closure, and distinguish work exhaustion, depth exhaustion, refusal,
  blockage and looping.

## Scope

The abstract configuration is a point in the semantic space. Real
symbolic checkpoints can represent many points. Connecting those
checkpoints, their joint guards, effects, decoding, and the concrete
solver to the local obligations remains a separate refinement problem.
The results do not establish correctness of a particular ISA, solver,
host implementation or infinite observation stream.
