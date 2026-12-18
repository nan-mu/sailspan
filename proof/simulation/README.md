# Comparing complete behaviors across unequal loops

Run `./proof/simulation/check.sh` with Rocq 9.2 and its standard library.
The script rebuilds the modules in a fresh directory, checks the printed
assumptions and runs recursive `rocq check -o`. To repeat from a commit
without using any other source files, run the following at repository root.

```sh
d=$(mktemp -d)
git archive HEAD proof/simulation | tar -x -C "$d"
"$d/proof/simulation/check.sh"
```

## Statement

[Behavior.v](Behavior.v) defines machines with independent state spaces
and shared input, event, value and fault types. Only an original transition
can emit an event. At a state without successors the readout specifies
return, fault or stuck. An infinite execution either emits infinitely many
events or has a finite event prefix followed by infinite silence.
There is no fairness assumption, time bound or observable step count.

[Simulation.v](Simulation.v) proves `behavior_inclusion`. For every allowed
input and every behavior exhibited from some source entry, some target
entry on that same input exhibits the same behavior. Its hypotheses are
local to the entry and transition relations.

* Every source entry has a related target entry.
* At related states, unfold all source choices. Match a terminal readout
  after finite target silence. For an internal step, continue the inductive
  expansion or take a positive number of target internal steps and restore
  the relation. The optional `ranked_simulation` rule permits zero target
  steps when a well-founded rank decreases.
* For an emission, `replay` permits finite further source expansion before
  choosing a target path. Each additional emission extends the set of
  reachable target states by exactly that event, in order. Every branch
  must restore the relation or match a terminal readout. This is a
  behavior-set argument and the matching choices can use finite lookahead.

The two inductive expansions rule out infinite postponement.
`lift_spin` constructs an infinite target silent execution step by step.
`behavior_equivalence` takes two simulations with independent relations.
Neither theorem requires initial states to exist for arbitrary machines.

## Instances and limits

* [Batch.v](Batch.v) and [Witnesses.v](Witnesses.v) prove that the scalar
  and two-at-a-time summation loops agree on all inputs. For input `2*r`
  they take exactly `2*r` and `r` internal iterations before reporting.
  `exact_protocol` characterizes both behavior sets. Each report can lead
  to a return, a fault, infinite silence or another round on the reported
  value plus one. `four_behaviors` includes an infinite sequence of reports.
* [Choice.v](Choice.v) proves equivalence when one machine selects each
  bit before announcing a round and the other selects it afterwards.
  Both realize every bit stream. `immediate_impossible` rules out every
  relation requiring immediate matching after each event.
* [Counterexample.v](Counterexample.v) gives two senders with the same
  successful trace. Only one can postpone sending forever. Dropping
  progress admits both directions despite strict behavior inclusion.

All instances are standalone mathematical machines. Applying these results
to an ISA requires its own transition model, observation map and local proofs.
