(** Retain the dependency closure of all observable roots at once. *)
From Stdlib Require Import List Arith.
From Sailspan.extensions Require Import Extension.
Import ListNotations.
Set Implicit Arguments.

Section Slicing.
Context {V : Type}.
Implicit Types b : @binding V.
Implicit Types bs : list (@binding V).
Implicit Types v : @env V.

(** The first component intentionally retains the bound names. This
    makes it a support both of the query and of every surviving clause. *)
Fixpoint slice (roots : list name) bs : list name * list (@binding V) :=
  match bs with
  | [] => (roots,[])
  | b::tl =>
      let '(needed,kept) := slice roots tl in
      if in_dec Nat.eq_dec (lhs b) needed
      then (reads b ++ needed, b::kept)
      else (needed, kept)
  end.

Lemma covers_roots roots bs : incl_names roots (fst (slice roots bs)).
Proof.
  induction bs as [|b bs IH]; [red;easy|].
  simpl. destruct (slice roots bs) as [X ks]. simpl in IH.
  destruct (in_dec Nat.eq_dec (lhs b) X) as [Inside|Outside]; simpl; [|exact IH].
  intros i I. apply in_or_app. right. now apply IH.
Qed.

Lemma covers_clauses roots bs b :
  In b (snd (slice roots bs)) ->
  incl_names (lhs b :: reads b) (fst (slice roots bs)).
Proof.
  induction bs as [|c bs IH]; [easy|].
  simpl. destruct (slice roots bs) as [X ks]. simpl in IH.
  destruct (in_dec Nat.eq_dec (lhs c) X) as [P|]; simpl; [|exact IH].
  intros [E|I] i J; apply in_or_app.
  - subst c. destruct J as [<-|J]; tauto.
  - right. now apply IH.
Qed.

Lemma slice_stable roots bs :
  sees (fst (slice roots bs)) (realizes (snd (slice roots bs))).
Proof.
  intros v u E Hv. apply Forall_forall. intros b I.
  apply (holds_agree b (v:=v)).
  - intros i J. apply E. eapply covers_clauses; eauto.
  - exact (proj1 (Forall_forall _ _) Hv b I).
Qed.

Lemma restrict roots bs v :
  realizes bs v -> realizes (snd (slice roots bs)) v.
Proof.
  induction bs as [|b bs IH]; [easy|].
  intros H. inversion H; subst. simpl.
  destruct (slice roots bs) as [X ks]. simpl in IH.
  destruct (in_dec Nat.eq_dec (lhs b) X) as [Inside|Outside]; simpl.
  - constructor; [exact H2|exact (IH H3)].
  - exact (IH H3).
Qed.

(** Recover a full valuation without changing the old inputs or any
    observable root. No uniqueness assumption on unobserved choices. *)
Theorem repair roots X bs : ordered X bs -> forall v,
  realizes (snd (slice roots bs)) v ->
  exists u, agrees X v u /\ agrees roots v u /\ realizes bs u.
Proof.
  intros H. induction H as [X|X b bs N D O IH]; intros v H.
  - exists v. repeat split; try constructor; red; easy.
  - simpl in H. destruct (slice roots bs) as [Y ks] eqn:S. simpl in IH.
    destruct (in_dec Nat.eq_dec (lhs b) Y) as [P|P]; simpl in H.
    + inversion H; subst. destruct (IH v ltac:(assumption)) as [u [A [R T]]].
      exists u. split.
      * intros i I. now apply A; right.
      * split; [exact R|]. constructor; [|exact T]. eapply holds_old; eauto.
    + assert (M : agrees Y v (extend b v)).
      { unfold extend. now apply assign_elsewhere. }
      assert (H' : realizes ks (extend b v)).
      { pose proof (slice_stable roots bs) as K. rewrite S in K. simpl in K.
        exact (K _ _ M H). }
      destruct (IH _ H') as [u [A [R T]]]. exists u. split.
      * eapply agree_trans; [exact (assign_elsewhere v _ (pick b v) X N)|].
        intros i I. now apply A; right.
      * split.
        -- eapply agree_trans; [|exact R]. intros i I. apply M.
           pose proof (covers_roots roots bs) as B. rewrite S in B. now apply B.
        -- constructor; [|exact T]. eapply holds_old; [exact D|exact A|].
           exact (@extend_realizes V X b v N D).
Qed.

Theorem projection_exact roots X bs P :
  ordered X bs -> sees (X ++ roots) P ->
  ((exists v, P v /\ realizes bs v) <->
   (exists v, P v /\ realizes (snd (slice roots bs)) v)).
Proof.
  intros O S. split; intros [v [A T]].
  - exists v. split; [exact A|now apply restrict].
  - destruct (repair roots O T) as [u [E [R U]]].
    exists u. split; [|exact U]. apply (S v u); [|exact A].
    intros i I. apply in_app_or in I as [I|I]; auto.
Qed.

End Slicing.
