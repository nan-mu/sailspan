(** Raw finite executions only refer to the program's arms and their
    local meaning. No proposal, resource policy or enumeration is used. *)
From Sailspan.replay Require Export Graph.
Import ListNotations.
Set Implicit Arguments.

Section Runs.
Context {V E : Type} (M : semantics V E) (default : V) (P : program).

Definition fires (a : visit V E) (r : outcome V E) :=
  exists b, In b (P (pc a)) /\ execute M default (live a) b = Some r.

Inductive reaches : visit V E -> visit V E -> Prop :=
| here a : reaches a a
| later a r j b : fires a r -> destination r = Resume j ->
    reaches (arrive a r j) b -> reaches a b.

Inductive finishes : visit V E -> nat -> terminal -> history V E -> Prop :=
| stop a r t : fires a r -> destination r = Finish t ->
    finishes a 1 t (extend a r)
| advance a r j n t h : fires a r -> destination r = Resume j ->
    finishes (arrive a r j) n t h -> finishes a (S n) t h.

Definition behavior a t h := exists n, finishes a n t h.

Lemma reconnect a b t h : reaches a b -> behavior b t h -> behavior a t h.
Proof.
  intro H. induction H; auto. intro B. destruct (IHreaches B) as [k K].
  exists (S k). eapply advance; eauto.
Qed.

Definition supported (a : visit V E) (x : result V E) :=
  match x with Ended t h => behavior a t h | Open _ b => reaches a b end.

Lemma predecessor a r j x : fires a r -> destination r = Resume j ->
  supported (arrive a r j) x -> supported a x.
Proof.
  intros F D. destruct x as [t h|d b]; simpl.
  - intros [k K]. exists (S k). eapply advance; eauto.
  - intro R. eapply later; eauto.
Qed.

(** Covers a particular terminating run. In the second case the suffix
    must still be executable from the exact visit on the frontier. *)
Definition covered a (xs : list (result V E)) t h :=
  In (Ended t h) xs \/
  exists d b, In (Open d b) xs /\ reaches a b /\ behavior b t h.

Lemma cut_covers a d t h : behavior a t h -> covered a [Open d a] t h.
Proof. intros B. right. exists d,a. simpl. auto using here. Qed.

Lemma lift_cover a r j xs ys t h :
  fires a r -> destination r = Resume j -> incl xs ys ->
  covered (arrive a r j) xs t h -> covered a ys t h.
Proof.
  intros F D I [H|[d [b [C [R B]]]]].
  - left. now apply I.
  - right. exists d,b. split; [now apply I|]. split; [eapply later; eauto|exact B].
Qed.

Lemma included (more : expansion V E) a c rs r :
  In r rs ->
  incl (follow more a (permit c (length rs)) r) (spread more a c rs).
Proof.
  unfold spread. destruct rs as [|b rs]; [contradiction|].
  intros R x H. change (In x (flat_map (follow more a (permit c (length (b::rs)))) (b::rs))).
  apply in_flat_map. now exists r.
Qed.

Variable (plan : visit V E -> allowance).
Variables (demand : visit V E -> profile) (offer : visit V E -> option proposal).

Local Abbreviation out := (selected M default P demand offer).
Local Abbreviation tree := (fun n => explore plan n out).

Lemma fork_sound n a c :
  (forall b x, In x (tree n b) -> supported b x) ->
  forall x, In x (spread (tree n) a c (out a)) -> supported a x.
Proof.
  intros IH x. unfold spread.
  destruct (Nat.eqb (length (out a)) 0) eqn:Z.
  - intros [<-|[]]. apply here.
  - rewrite in_flat_map. intros [r [R F]]. apply selected_spec in R.
    unfold follow in F. destruct (destination r) as [j|t] eqn:D.
    + eapply predecessor; [exact R|exact D|].
      destruct (permit c (length (out a))) eqn:Q.
      * now apply IH.
      * destruct F as [<-|[]]. apply here.
    + destruct F as [<-|[]]. exists 1. now apply stop.
Qed.

Theorem supported_result fuel a x :
  In x (tree fuel a) -> supported a x.
Proof.
  induction fuel as [|n IH] in a,x |- *.
  - intros [<-|[]]. apply here.
  - cbn [explore]. destruct (plan a) as [|[|k]|];
      try (intros [<-|[]]; apply here); now apply fork_sound.
Qed.

Theorem finite_sound fuel a t h :
  In (Ended t h) (tree fuel a) -> behavior a t h.
Proof. apply supported_result. Qed.

Theorem frontier_sound fuel a d b :
  In (Open d b) (tree fuel a) -> reaches a b.
Proof. apply supported_result. Qed.

Lemma fork_covers fuel a c :
  (forall b t h, behavior b t h -> covered b (tree fuel b) t h) ->
  forall t h, behavior a t h ->
    covered a (spread (tree fuel) a c (out a)) t h.
Proof.
  intros IH t h [n F]. destruct F as [a r t R D|a r j n t h R D F].
  - left. apply (included (tree fuel) a c (out a) r).
    + now apply selected_spec.
    + unfold follow. rewrite D. now left.
  - assert (B : behavior (arrive a r j) t h) by (now exists n).
    eapply lift_cover; [exact R|exact D|apply (included (tree fuel) a c (out a) r); now apply selected_spec|].
    unfold follow. rewrite D. destruct (permit c (length (out a)));
      [now apply IH|now apply cut_covers].
Qed.

Theorem frontier_complete fuel a t h :
  behavior a t h -> covered a (tree fuel a) t h.
Proof.
  induction fuel as [|n IH] in a,t,h |- *.
  - apply cut_covers.
  - cbn [explore]. destruct (plan a) as [|[|k]|];
      try apply cut_covers; now apply fork_covers.
Qed.

Theorem frontier_exact fuel a t h :
  behavior a t h <-> covered a (tree fuel a) t h.
Proof.
  split; [apply frontier_complete|].
  intros [H|[d [b [_ [R F]]]]].
  - now apply (finite_sound fuel).
  - now apply (reconnect R).
Qed.

Theorem closed_exact fuel a :
  (forall d b, ~In (Open d b) (tree fuel a)) ->
  forall t h, In (Ended t h) (tree fuel a) <-> behavior a t h.
Proof.
  intros closed t h. split; [apply finite_sound|].
  intro B. destruct (frontier_complete fuel B) as [H|[d [b [H _]]]]; auto.
  now exfalso; apply (closed d b).
Qed.
End Runs.
