(** Reference finite scanner. Only destinations are searched. There is
    no equality test or enumerator on the input and choice space X. *)
From Stdlib Require Import List Bool PeanoNat Lia.
From Sailspan.frontier Require Import Dispatch.
Import ListNotations.
Set Implicit Arguments.

Section Picker.
Variable code : list nat.
Variable possible : nat -> bool.

Definition fresh (seen : list nat) d :=
  if in_dec Nat.eq_dec d seen then false else possible d.
Definition choose seen := find (fresh seen) code.
Definition finished seen := match choose seen with None => true | _ => false end.

Context {X : Type}.
Variable G : X -> Prop.
Variable pc cpu : X -> nat.
Hypothesis exact_target :
  forall d, In d code -> (possible d = true <-> exists x, guard G pc d x).

Lemma choose_sound seen d : choose seen = Some d ->
  ~In d seen /\ feasible G pc code d.
Proof.
  intros H. apply find_some in H as [I F].
  unfold fresh in F. destruct (in_dec Nat.eq_dec d seen); [discriminate|].
  split; auto. split; [assumption|]. now apply (exact_target d I).
Qed.

Lemma finished_complete seen :
  (forall x, ~residual G pc seen x) -> finished seen = true.
Proof.
  intros H. unfold finished. destruct (choose seen) as [d|] eqn:P; auto.
  destruct (@choose_sound seen d P) as [N [_ [x [Gx E]]]].
  exfalso. apply (H x). unfold residual. rewrite E. auto.
Qed.

Hypothesis linked : forall x, G x -> In (pc x) code.

Lemma choose_total seen x : residual G pc seen x -> exists d, choose seen = Some d.
Proof.
  intros [Gx H]. unfold choose. destruct (find _ _) eqn:F; [eauto|].
  pose proof (@linked x Gx) as I.
  pose proof (find_none _ _ F (pc x) I) as B.
  unfold fresh in B. destruct (in_dec Nat.eq_dec (pc x) seen); [contradiction|].
  assert (possible (pc x) = true) by (apply (exact_target _ I); exists x; split; auto).
  congruence.
Qed.

Lemma finished_sound seen :
  finished seen = true -> forall x, ~residual G pc seen x.
Proof.
  intros F x H. unfold finished in F.
  destruct (@choose_total seen x H) as [d D]. rewrite D in F. discriminate.
Qed.

Definition selected slots := scan choose finished slots [].
Definition targets := nodup Nat.eq_dec (filter possible code).

Theorem sufficient_slots slots :
  length targets <= slots -> finished (selected slots) = true.
Proof.
  intros C. unfold selected.
  eapply scan_complete with (directory:=code) (cover:=targets) (G:=G) (pc:=pc).
  - exact choose_sound.
  - exact choose_total.
  - exact finished_complete.
  - intros d [I E]. unfold targets. rewrite nodup_In, filter_In. split; auto.
    apply (exact_target _ I). exact E.
  - constructor.
  - constructor.
  - exact C.
Qed.

Theorem necessary_slots slots :
  finished (selected slots) = true -> length targets <= slots.
Proof.
  intros F. destruct (Nat.eq_dec slots 0) as [->|N].
  - assert (targets = []).
    { destruct targets as [|d l] eqn:E; auto. exfalso.
      assert (In d targets) as T by (rewrite E; now left).
      unfold targets in T. rewrite nodup_In, filter_In in T.
      destruct T as [I P]. apply (exact_target _ I) in P as [x [Gx H]].
      apply (@finished_sound _ F x). exact (conj Gx (fun h => h)). }
    rewrite H. reflexivity.
  - pose proof (scan_quota choose finished slots []) as Q.
    fold (selected slots) in Q. unfold cost in Q. rewrite F in Q.
    assert (incl targets (selected slots)).
    { intros d T. unfold targets in T. rewrite nodup_In, filter_In in T.
      destruct T as [I P]. apply (exact_target _ I) in P as [x [Gx E]].
      destruct (in_dec Nat.eq_dec d (selected slots)); auto.
      exfalso. apply (@finished_sound _ F x). unfold residual. rewrite E. auto. }
    pose proof (NoDup_incl_length (NoDup_nodup Nat.eq_dec _) H).
    simpl length in Q. unfold targets. lia.
Qed.

Hypothesis pc_agrees : forall x, G x -> cpu x = pc x.
Context {Y : Type}.
Variable transfer : X -> nat -> nat -> Y -> Prop.

Theorem checked_dispatch slots :
  length targets <= slots ->
  forall x y,
    emitted G pc (fun _ => true) transfer (selected slots) x y <->
    native G pc cpu transfer x y.
Proof.
  intros H x y.
  apply dispatch_exact with (closed:=finished).
  - intros d z _ [A B]. now rewrite pc_agrees, B.
  - exact finished_sound.
  - unfold pending. rewrite (@sufficient_slots slots H). intuition discriminate.
Qed.
End Picker.
