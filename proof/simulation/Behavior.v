(* Only original transitions produce behavior. None is internal. The readout
   is consulted exactly at states with no outgoing transition. *)
Inductive outcome (V F : Type) :=
| Returned (value : V)
| Faulted (reason : F)
| Stuck.
Arguments Returned {V F}.
Arguments Faulted {V F}.
Arguments Stuck {V F}.

Record machine (I S E V F : Type) := {
  entry : I -> S -> Prop;
  step : S -> option E -> S -> Prop;
  readout : S -> outcome V F
}.
Arguments entry {I S E V F}.
Arguments step {I S E V F}.
Arguments readout {I S E V F}.

(* A behavior can have finitely or infinitely many events. In the finite
   case its last observation distinguishes quiescence from silent divergence. *)
CoInductive behavior (E V F : Type) :=
| Ended (o : outcome V F)
| Diverged
| Event (e : E) (tail : behavior E V F).
Arguments Ended {E V F}.
Arguments Diverged {E V F}.
Arguments Event {E V F}.

(* One observation exposes the head of a cofixed behavior. *)
Lemma unfold_behavior {E V F} (b : behavior E V F) :
  b = match b with Ended o => Ended o | Diverged => Diverged | Event e t => Event e t end.
Proof. destruct b; reflexivity. Qed.

Section Execution.
Context {I S E V F : Type} (M : machine I S E V F).

Definition terminal s o :=
  readout M s = o /\ forall a t, ~ step M s a t.

Inductive silent : S -> S -> Prop :=
| stay s : silent s s
| more s u t : step M s None u -> silent u t -> silent s t.

Definition positive s t := exists u, step M s None u /\ silent u t.
Definition emits s e t := exists u, silent s u /\ step M u (Some e) t.
Definition finishes s o := exists u, silent s u /\ terminal u o.

CoInductive spins : S -> Prop :=
| spin s t : step M s None t -> spins t -> spins s.

(* Each recursive observation consumes a real emission after finitely many
   silent steps. An infinite silent suffix has its own productive witness. *)
CoInductive executes : S -> behavior E V F -> Prop :=
| finish s o : finishes s o -> executes s (Ended o)
| diverge s : spins s -> executes s Diverged
| produce s e t b : emits s e t -> executes t b -> executes s (Event e b).

(* Peel exactly one original transition, even in a silent infinite run. *)
Lemma expose s b : executes s b ->
  (exists o, terminal s o /\ b = Ended o) \/
  (exists t, step M s None t /\ executes t b) \/
  (exists e t tail, step M s (Some e) t /\ executes t tail /\ b = Event e tail).
Proof.
  intros H. destruct H as [s o [u [P Q]]|s H|s e t b [u [P Q]] G].
  - destruct P as [s|s v u H P].
    + left. now exists o.
    + right. left. exists v. split; [exact H|apply finish; now exists u].
  - destruct H as [s t H G]. right. left. exists t. split; [exact H|now apply diverge].
  - destruct P as [s|s v u H P].
    + right. right. exists e, t, b. auto.
    + right. left. exists v. split; [exact H|]. apply produce with (t := t); [now exists u|exact G].
Qed.

Definition exhibits i b := exists s, entry M i s /\ executes s b.

Lemma silent_trans s u t : silent s u -> silent u t -> silent s t.
Proof.
  intros H G. induction H; [exact G|eapply more; eauto].
Qed.

Lemma silent_emits s u e t : silent s u -> emits u e t -> emits s e t.
Proof.
  intros H (v & G & K). exists v. split; [eapply silent_trans; eauto|exact K].
Qed.

Lemma silent_spins s t : silent s t -> spins t -> spins s.
Proof.
  intros H G. induction H; [exact G|eapply spin; eauto].
Qed.

Lemma silent_executes s t b : silent s t -> executes t b -> executes s b.
Proof.
  intros H G. destruct G as [t o (u & P & Q)|t P|t e v b P Q].
  - apply finish. exists u. split; [eapply silent_trans; eauto|exact Q].
  - apply diverge. eapply silent_spins; eauto.
  - eapply produce; [eapply silent_emits; eauto|exact Q].
Qed.
End Execution.

Arguments stay {I S E V F M}.
Arguments more {I S E V F M s u t}.
Arguments spin {I S E V F M s t}.
Arguments finish {I S E V F M s o}.
Arguments diverge {I S E V F M s}.
Arguments produce {I S E V F M s e t b}.

Section Comparison.
Context {I L R E V F : Type} (A : machine I L E V F) (B : machine I R E V F).
Variable allowed : I -> Prop.

Definition included :=
  forall i, allowed i -> forall b, exhibits A i b -> exhibits B i b.

Definition equivalent :=
  forall i, allowed i -> forall b, exhibits A i b <-> exhibits B i b.
End Comparison.
