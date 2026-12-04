From Stdlib Require Import Arith Lia.

(* A cutpoint transition can summarize more than one machine step.
   A terminal observation includes its full contract-relevant successor. *)
Inductive edge (S O : Type) := next (s : S) | done_ (observation : O).
Arguments next {S O}.
Arguments done_ {S O}.
Inductive reaches {S O : Type} (step : S -> edge S O -> Prop) : S -> O -> Prop :=
| finish s o : step s (done_ o) -> reaches step s o
| continue_ s t o : step s (next t) -> reaches step t o -> reaches step s o.

Section Simulation.
Context {L R O : Type}.
Variables (left : L -> edge L O -> Prop) (right : R -> edge R O -> Prop).
Variable invariant : L -> R -> Prop.
Variable rank : L -> R -> nat.
(* These obligations are universal over the source's choices. A matching
   run on the other side may depend on the choice just made. *)
Record simulation := {
  stop_matches : forall l r o, invariant l r ->
    left l (done_ o) -> reaches right r o;
  advance_matches : forall l r t, invariant l r -> left l (next t) ->
    invariant t r \/
    (exists u, right r (next u) /\ invariant t u) \/
    (exists u, right r (next u) /\ invariant l u /\ rank l u < rank l r)
}.
Variable rules : simulation.

Theorem product_inclusion l r o :
  invariant l r -> reaches left l o -> reaches right r o.
Proof.
  intros Hinv Hrun. revert r Hinv.
  induction Hrun as [s o Hstop|s t o Hstep Htail IH].
  - intros r Hr. now apply (stop_matches rules s r o).
  - assert (H : forall n r, rank s r = n -> invariant s r -> reaches right r o).
    { induction n as [n smaller] using lt_wf_ind. intros r Hrank Hr.
      destruct (advance_matches rules s r t Hr Hstep) as [Hl|[(u & Hu & Hi)|(u & Hu & Hi & Hlt)]].
      - now apply IH.
      - econstructor 2; [exact Hu|now apply IH].
      - econstructor 2; [exact Hu|]. eapply smaller; [rewrite <- Hrank; exact Hlt|reflexivity|exact Hi]. }
    intros r Hr. now apply (H (rank s r)).
Qed.
End Simulation.

(* Applying inclusion with the sides exchanged preserves all terminating
   outcomes. Totality/termination is a separate obligation for each side. *)
Theorem product_outcomes {L R O} (left : L -> edge L O -> Prop) (right : R -> edge R O -> Prop)
  invL rankL invR rankR l r
  (forward : simulation left right invL rankL) (reverse : simulation right left invR rankR) :
  invL l r -> invR r l -> forall o, reaches left l o <-> reaches right r o.
Proof.
  intros Hleft Hright o. split; eapply product_inclusion; eassumption.
Qed.
Print Assumptions product_outcomes.
