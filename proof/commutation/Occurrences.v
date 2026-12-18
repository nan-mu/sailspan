(** The kth occurrence of a whole event has a stable identity across
    reorderings. Its absolute index in the input word can change. *)
From Stdlib Require Import List Arith Bool Lia.
From Sailspan.commutation Require Import Traces.
Import ListNotations.

Section Occurrences.
Context {A : Type} (dec : forall x y : A, {x = y} + {x <> y}).
Variable apart : A -> A -> bool.

Definition occurrence := (A * nat)%type.
Definition present (w : list A) (p : occurrence) :=
  snd p < count_occ dec w (fst p).

(** For an absent occurrence the sentinel is the length of the word. *)
Fixpoint locate (w : list A) (p : occurrence) : nat :=
  match w with
  | [] => 0
  | a :: t =>
      if dec a (fst p) then
        match snd p with
        | 0 => 0
        | S i => S (locate t (a,i))
        end
      else S (locate t p)
  end.

Lemma locate_valid w p : present w p <-> locate w p < length w.
Proof.
  revert p. induction w as [|a w IH]; intros [x i]; unfold present; simpl.
  - lia.
  - destruct (dec a x) as [->|N].
    + destruct i; [lia|]. specialize (IH (x,i)). unfold present in IH. simpl in IH. lia.
    + specialize (IH (x,i)). unfold present in IH. simpl in IH. lia.
Qed.

Lemma locate_event w p : present w p -> nth_error w (locate w p) = Some (fst p).
Proof.
  revert p. induction w as [|a w IH]; intros [x i]; unfold present; simpl.
  - lia.
  - destruct (dec a x) as [->|N].
    + destruct i; [reflexivity|]. intro H. apply (IH (x,i)). unfold present. simpl. lia.
    + apply (IH (x,i)).
Qed.

Lemma locate_rank w p : present w p ->
  count_occ dec (firstn (locate w p) w) (fst p) = snd p.
Proof.
  revert p. induction w as [|a w IH]; intros [x i]; unfold present; simpl.
  - lia.
  - destruct (dec a x) as [->|N].
    + destruct i; [reflexivity|]. simpl. destruct (dec x x); [|contradiction].
      intro H. f_equal. apply (IH (x,i)). unfold present. simpl. lia.
    + simpl. destruct (dec a x); [contradiction|]. apply (IH (x,i)).
Qed.

Lemma locate_at w n x : nth_error w n = Some x ->
  locate w (x, count_occ dec (firstn n w) x) = n.
Proof.
  revert n. induction w as [|a w IH]; intros [|n]; simpl; try discriminate.
  - intro E. inversion E; subst. destruct (dec x x); congruence.
  - intro H. destruct (dec a x) as [->|N]; f_equal; exact (IH n H).
Qed.

Definition edge w p q :=
  apart (fst p) (fst q) = false /\ present w p /\ present w q /\
  locate w p < locate w q.

Inductive precedes (w : list A) : occurrence -> occurrence -> Prop :=
| direct p q : edge w p q -> precedes w p q
| via p q r : precedes w p q -> precedes w q r -> precedes w p r.

Lemma increasing w p q : precedes w p q -> locate w p < locate w q.
Proof. induction 1; [apply H|lia]. Qed.

Theorem strict_order w p : ~ precedes w p p.
Proof. intro H. apply increasing in H. lia. Qed.

Lemma filter_count (f : A -> bool) w x : f x = true ->
  count_occ dec (filter f w) x = count_occ dec w x.
Proof.
  intro K. induction w as [|a w IH]; simpl; auto.
  destruct (f a) eqn:B; simpl; destruct (dec a x); congruence.
Qed.

Lemma filter_locate (f : A -> bool) w p q :
  f (fst p) = true -> f (fst q) = true ->
  (locate (filter f w) p < locate (filter f w) q <->
   locate w p < locate w q).
Proof.
  revert p q. induction w as [|a w IH]; intros [x i] [y j]; simpl; [tauto|].
  intros K L. destruct (f a) eqn:B; simpl.
  - destruct (dec a x) as [F|N], (dec a y) as [E|M]; subst;
      destruct i, j; try lia.
    all: rewrite <- !Nat.succ_lt_mono; apply IH; assumption.
  - destruct (dec a x), (dec a y); try congruence.
    rewrite <- Nat.succ_lt_mono. apply IH; assumption.
Qed.

Lemma view_edge w p q :
  edge w p q <-> edge (view dec (fst p) (fst q) w) p q.
Proof.
  unfold edge, present, view.
  rewrite filter_locate by auto using keep_left, keep_right.
  now rewrite !filter_count by auto using keep_left, keep_right.
Qed.

Lemma ordered_precedes u v : ordered dec apart u v ->
  forall p q, precedes u p q -> precedes v p q.
Proof.
  intros H p q P. induction P.
  - apply direct. apply view_edge.
    rewrite <- H by apply H0. exact (proj1 (view_edge u p q) H0).
  - eapply via; eauto.
Qed.

Definition same_poset u v :=
  (forall x, count_occ dec u x = count_occ dec v x) /\
  (forall p q, precedes u p q <-> precedes v p q).

Hypothesis symmetric : forall x y, apart x y = apart y x.
Hypothesis self : forall x, apart x x = false.

Theorem swaps_poset u v : swaps apart u v -> same_poset u v.
Proof.
  intro S. split; [exact (swaps_count dec apart u v S)|].
  intros p q. split; apply ordered_precedes; apply swaps_ordered; auto.
  now apply swaps_sym.
Qed.

(** For the converse only the forward preservation of direct edges and
    equality of counts are required. *)
Definition covers u v :=
  (forall x, count_occ dec u x = count_occ dec v x) /\
  (forall p q, edge u p q -> edge v p q).

Lemma poset_covers u v : same_poset u v -> covers u v.
Proof.
  intros [C P]. split; [exact C|].
  intros p q H. pose proof (proj1 (P p q) (direct _ _ _ H)) as L.
  apply increasing in L. unfold edge, present in *. rewrite <- !C. tauto.
Qed.

Definition lift (a : A) (p : occurrence) :=
  if dec a (fst p) then (a, S (snd p)) else p.

Lemma lift_fst a p : fst (lift a p) = fst p.
Proof. unfold lift. destruct (dec a (fst p)); auto. Qed.

Lemma lift_present w a p : present (a :: w) (lift a p) <-> present w p.
Proof.
  unfold present. rewrite lift_fst. simpl. unfold lift.
  destruct (dec a (fst p)); simpl; lia.
Qed.

Lemma lift_locate w a p : locate (a :: w) (lift a p) = S (locate w p).
Proof.
  simpl. rewrite lift_fst. unfold lift. destruct p as [x i]; simpl.
  destruct (dec a x) as [->|N]; reflexivity.
Qed.

Lemma lift_edge w a p q :
  edge (a :: w) (lift a p) (lift a q) <-> edge w p q.
Proof.
  unfold edge. now rewrite !lift_fst, !lift_present, !lift_locate, <- Nat.succ_lt_mono.
Qed.

Lemma covers_tail u v x : covers (x :: u) (x :: v) -> covers u v.
Proof.
  intros [C E]. split.
  - intro y. specialize (C y). simpl in C. destruct (dec x y); lia.
  - intros p q H. apply (proj1 (lift_edge v x p q)), E.
    now apply (proj2 (lift_edge u x p q)).
Qed.

Lemma first_take x v : present v (x,0) ->
  (forall y, apart x y = false -> locate v (x,0) <= locate v (y,0)) ->
  exists r, take dec apart x v = Some r.
Proof.
  induction v as [|a v IH]; intros C L.
  - unfold present in C. simpl in C. lia.
  - simpl. destruct (dec x a) as [->|N]; [eauto|].
    assert (D : apart x a = true).
    { destruct (apart x a) eqn:D; auto.
      specialize (L a D). simpl in L. destruct (dec a x); [congruence|].
      destruct (dec a a); [lia|contradiction]. }
    rewrite D. destruct IH as [r R].
    + unfold present in *. simpl in *. destruct (dec a x); congruence.
    + intros y E. specialize (L y E). simpl in L.
      destruct (dec a x), (dec a y); try congruence; lia.
    + rewrite R. eexists. reflexivity.
Qed.

Lemma covers_take x u v : covers (x :: u) v -> exists r, take dec apart x v = Some r.
Proof.
  intros [C E]. apply first_take.
  - unfold present. simpl. rewrite <- C. simpl. destruct (dec x x); intuition lia.
  - intros y D. destruct (dec x y) as [->|N]; [lia|].
    destruct (Nat.eq_dec (count_occ dec v y) 0) as [Z|P].
    + assert (B : ~ present v (y,0)) by (unfold present; simpl; lia).
      assert (F : present v (x,0)).
      { unfold present. simpl. rewrite <- C. simpl. destruct (dec x x); intuition lia. }
      rewrite locate_valid in B, F. lia.
    + assert (H : edge (x :: u) (x,0) (y,0)).
      { unfold edge, present. simpl. rewrite <- C in P. simpl in P.
        destruct (dec x x), (dec x y); intuition lia. }
      specialize (E _ _ H). unfold edge in E. lia.
Qed.

Theorem covers_accepts u v : covers u v -> accepts dec apart u v = true.
Proof.
  revert v. induction u as [|x u IH]; intros v H.
  - destruct v as [|a v]; auto. destruct H as [C _]. specialize (C a).
    simpl in C. destruct (dec a a); congruence.
  - destruct (covers_take x u v H) as [r R].
    simpl. rewrite R. apply IH, (covers_tail _ _ x).
    pose proof (take_swap dec apart _ _ _ R) as S.
    apply swaps_sym in S; [|assumption].
    destruct (poset_covers _ _ (swaps_poset _ _ S)) as [B F].
    destruct H as [C E]. split.
    + intro a. now rewrite C.
    + intros p q H. auto.
Qed.

Theorem accepts_iff_poset u v : accepts dec apart u v = true <-> same_poset u v.
Proof.
  split.
  - intro H. apply swaps_poset, (accepts_sound dec apart), H.
  - intro H. now apply covers_accepts, poset_covers.
Qed.
End Occurrences.
