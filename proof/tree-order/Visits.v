(** One concrete input at a time. Site numbers represent the fixed correspondence,
    never machine positions shared by two architectures. Repeated visits to a
    site are distinguished by their rank in its own projected word. *)
From Stdlib Require Import Arith Lia List.
From Sailspan.commutation Require Import Traces Occurrences.
Import ListNotations.

Definition visit := (nat * nat)%type.
Definition vd (x y : visit) : {x = y} + {x <> y}.
Proof. decide equality; apply Nat.eq_dec. Defined.
Definition at_index (w : list nat) (i : nat) : visit :=
  let a := nth i w 0 in (a, count_occ Nat.eq_dec (firstn i w) a).
Definition enumerate (w : list nat) := map (at_index w) (seq 0 (length w)).
Definition seen := @present nat Nat.eq_dec.
Definition pos := @locate nat Nat.eq_dec.

Lemma length_enumerate w : length (enumerate w) = length w.
Proof. unfold enumerate. now rewrite length_map, length_seq. Qed.

Lemma nth_enumerate w i : i < length w ->
  nth_error (enumerate w) i = Some (at_index w i).
Proof.
  intros H. unfold enumerate. rewrite nth_error_map, nth_error_seq.
  rewrite (proj2 (Nat.ltb_lt _ _) H). reflexivity.
Qed.

Lemma pos_index w i : i < length w -> pos w (at_index w i) = i.
Proof.
  intro H. unfold at_index, pos. apply locate_at. apply nth_error_nth'. assumption.
Qed.

Lemma enumerate_pos w p : seen w p -> nth_error (enumerate w) (pos w p) = Some p.
Proof.
  intros H. rewrite nth_enumerate by now apply locate_valid.
  pose proof (locate_event Nat.eq_dec w p H) as N.
  pose proof (locate_rank Nat.eq_dec w p H) as R.
  unfold at_index, pos. rewrite (nth_error_nth _ _ _ N), R. now destruct p.
Qed.

Lemma enumerate_index w i p : nth_error (enumerate w) i = Some p ->
  pos w p = i /\ seen w p.
Proof.
  intro N. assert (L : i < length w).
  { rewrite <- length_enumerate. apply nth_error_Some. congruence. }
  rewrite nth_enumerate in N by assumption. injection N as <-.
  split; [now apply pos_index|]. apply locate_valid.
  change (pos w (at_index w i) < length w). now rewrite pos_index.
Qed.

Lemma enumerate_nodup w : NoDup (enumerate w).
Proof.
  apply NoDup_nth_error. intros i j L E.
  rewrite length_enumerate in L. rewrite nth_enumerate in E by assumption.
  symmetry in E. apply enumerate_index in E as [H _]. now rewrite pos_index in H.
Qed.

Lemma enumerate_in w p : In p (enumerate w) <-> seen w p.
Proof.
  split.
  - intro H. apply In_nth_error in H as [i E]. now apply enumerate_index in E as [_ ?].
  - intro H. eapply nth_error_In. now apply enumerate_pos.
Qed.

Lemma enumerate_count w p : count_occ vd (enumerate w) p <= 1.
Proof. apply (proj1 (NoDup_count_occ vd _) (enumerate_nodup w)). Qed.

Lemma token_seen w p k : present vd (enumerate w) (p,k) <-> k = 0 /\ seen w p.
Proof.
  unfold present at 1. cbn [fst snd]. rewrite <- enumerate_in, count_occ_In with (eq_dec:=vd).
  pose proof (enumerate_count w p). lia.
Qed.

Lemma token_pos w p : seen w p -> locate vd (enumerate w) (p,0) = pos w p.
Proof.
  intro H. pose proof (locate_event vd _ (p,0) (proj2 (token_seen w p 0) (conj eq_refl H))) as E.
  symmetry. now apply enumerate_index in E as [E _].
Qed.

(** [prior w p b] is the number of occurrences of b strictly before p. *)
Definition prior w p b := count_occ Nat.eq_dec (firstn (pos w p) w) b.

Lemma prefix_cut w n p : n <= length w ->
  (seen (firstn n w) p <-> pos w p < n).
Proof.
  revert n p. induction w as [|x w IH]; intros [|n] [y k] L;
    unfold seen, present, pos; simpl in *; try lia.
  destruct (Nat.eq_dec x y) as [->|N]; simpl.
  - destruct k; [lia|]. specialize (IH n (y,k) ltac:(lia)).
    unfold seen, present, pos in IH. simpl in IH. lia.
  - specialize (IH n (y,k) ltac:(lia)).
    unfold seen, present, pos in IH. simpl in IH. lia.
Qed.

Lemma prior_exact w p q : seen w p ->
  (snd q < prior w p (fst q) <-> pos w q < pos w p).
Proof.
  intro H. apply locate_valid in H. apply prefix_cut. unfold pos. lia.
Qed.

Definition agree (u v : list nat) :=
  forall s, count_occ Nat.eq_dec u s = count_occ Nat.eq_dec v s.
Definition changed (u v : list nat) (p q : visit) :=
  Nat.min (prior u p (fst q)) (prior v p (fst q)) <= snd q <
  Nat.max (prior u p (fst q)) (prior v p (fst q)).

Lemma agree_seen u v : agree u v -> forall p, seen u p <-> seen v p.
Proof. intros C p. unfold seen, present. now rewrite C. Qed.

Lemma agree_enum u v : agree u v ->
  forall p, count_occ vd (enumerate u) p = count_occ vd (enumerate v) p.
Proof.
  intros C p.
  pose proof (enumerate_count u p). pose proof (enumerate_count v p).
  pose proof (agree_seen u v C p) as E.
  rewrite <- !enumerate_in, !count_occ_In with (eq_dec:=vd) in E. lia.
Qed.

Lemma changed_order u v p q : seen u p -> seen v p ->
  (changed u v p q <->
   ~ (pos u q < pos u p <-> pos v q < pos v p)).
Proof.
  intros U V. unfold changed.
  rewrite <- (prior_exact u p q U), <- (prior_exact v p q V). lia.
Qed.

Lemma unequal_positions w p q : seen w p -> seen w q -> p <> q -> pos w p <> pos w q.
Proof.
  intros P Q N E. pose proof (enumerate_pos w p P).
  pose proof (enumerate_pos w q Q). congruence.
Qed.

Lemma changed_symmetric u v p q : agree u v -> seen u p -> seen u q ->
  changed u v p q -> changed u v q p.
Proof.
  intros C P Q H.
  pose proof (proj1 (agree_seen _ _ C p) P) as X.
  pose proof (proj1 (agree_seen _ _ C q) Q) as Y.
  rewrite (changed_order _ _ _ _ P X) in H.
  rewrite (changed_order _ _ _ _ Q Y).
  assert (N : p <> q) by (intros D; subst; lia).
  pose proof (unequal_positions u p q P Q N).
  pose proof (unequal_positions v p q X Y N). lia.
Qed.

Lemma own_rank u v p q : agree u v -> seen u p ->
  fst p = fst q -> ~ changed u v p q.
Proof.
  intros C P E. pose proof (proj1 (agree_seen _ _ C p) P) as V.
  unfold changed, prior, pos. rewrite <- E.
  rewrite (locate_rank _ u _ P), (locate_rank _ v _ V). lia.
Qed.

Section Criterion.
Variable apart : visit -> visit -> bool.
Hypothesis sym : forall p q, apart p q = apart q p.
Hypothesis irr : forall p, apart p p = false.

(** An implementation need only test one orientation of each pair of sites. *)
Definition checked u v :=
  forall p q, seen u p -> seen u q -> fst p < fst q -> changed u v p q ->
              apart p q = true.

Lemma both_directions u v : agree u v -> checked u v ->
  forall p q, seen u p -> seen u q -> changed u v p q -> apart p q = true.
Proof.
  intros C T p q P Q K. destruct (Nat.lt_trichotomy (fst p) (fst q)) as [A|[E|B]].
  - now apply T.
  - exfalso. now apply (own_rank _ _ _ _ C P E).
  - rewrite sym. now apply T, changed_symmetric.
Qed.

Theorem prior_covers u v : agree u v -> checked u v ->
  covers vd apart (enumerate u) (enumerate v).
Proof.
  intros C T. split; [now apply agree_enum|].
  intros [p i] [q j] [D [Pi [Qj O]]].
  apply token_seen in Pi as [Ei P]. apply token_seen in Qj as [Ej Q]. subst i j.
  pose proof (proj1 (agree_seen _ _ C p) P) as X.
  pose proof (proj1 (agree_seen _ _ C q) Q) as Y.
  split; [exact D|]. split; [now apply token_seen|]. split; [now apply token_seen|].
  assert (O' : pos u p < pos u q).
  { rewrite <- (token_pos _ _ P), <- (token_pos _ _ Q). exact O. }
  enough (pos v p < pos v q) as L.
  { rewrite <- (token_pos _ _ X), <- (token_pos _ _ Y) in L. exact L. }
  destruct (lt_dec (pos v p) (pos v q)) as [L|N]; [exact L|].
  assert (K : changed u v q p) by (rewrite (changed_order _ _ _ _ Q Y); lia).
  pose proof (both_directions _ _ C T _ _ Q P K) as H.
  cbn [fst] in D. rewrite sym in H. congruence.
Qed.

Theorem prior_swaps u v : agree u v -> checked u v ->
  swaps apart (enumerate u) (enumerate v).
Proof.
  intros C T. apply (accepts_sound vd), covers_accepts; auto using prior_covers.
Qed.

Lemma preserve_before u v : swaps apart (enumerate u) (enumerate v) ->
  forall p q, seen u p -> seen u q -> seen v p -> seen v q ->
  apart p q = false -> pos u p < pos u q -> pos v p < pos v q.
Proof.
  intros S p q P Q X Y D L.
  destruct (poset_covers vd apart _ _ (swaps_poset vd apart sym irr _ _ S)) as [_ R].
  assert (H : edge vd apart (enumerate u) (p,0) (q,0)).
  { split; [assumption|]. split; [now apply token_seen|]. split; [now apply token_seen|].
    rewrite <- (token_pos _ _ P), <- (token_pos _ _ Q) in L. exact L. }
  destruct (R _ _ H) as [_ [_ [_ K]]]. rewrite <- (token_pos _ _ X), <- (token_pos _ _ Y). exact K.
Qed.

Theorem prior_exact_swaps u v : agree u v ->
  (checked u v <-> swaps apart (enumerate u) (enumerate v)).
Proof.
  intro C. split; [now apply prior_swaps|].
  intros S p q P Q _ K.
  pose proof (proj1 (agree_seen _ _ C p) P) as X.
  pose proof (proj1 (agree_seen _ _ C q) Q) as Y.
  apply (changed_order _ _ _ _ P X) in K.
  destruct (apart p q) eqn:H; [reflexivity|]. exfalso.
  rewrite sym in H. apply K. split.
  - exact (preserve_before _ _ S q p Q P Y X H).
  - exact (preserve_before _ _ (swaps_sym apart sym _ _ S) q p Y X Q P H).
Qed.
End Criterion.
