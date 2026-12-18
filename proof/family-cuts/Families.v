(** A joint partition never licenses a choice of one execution per family.
    Each projection is taken from the same whole word. *)
From Stdlib Require Import List Arith Bool Lia.
From Sailspan.commutation Require Import Traces Occurrences Memory Events Replay Visits Bridge Cuts.
Import ListNotations.

Lemma filtered_count (f : nat -> bool) w a :
  count_occ Nat.eq_dec (filter f w) a =
  if f a then count_occ Nat.eq_dec w a else 0.
Proof.
  induction w as [|x w IH].
  - simpl. destruct (f a); reflexivity.
  - simpl. destruct (f x) eqn:F; simpl; rewrite IH;
      destruct (Nat.eq_dec x a) as [->|N]; try rewrite F;
      destruct (f a); congruence.
Qed.

Lemma filtered_seen f w p :
  seen (filter f w) p <-> f (fst p) = true /\ seen w p.
Proof.
  unfold seen, present. rewrite filtered_count. destruct (f (fst p)); [tauto|].
  split; [lia|intuition discriminate].
Qed.

Lemma filtered_agree f u v : agree u v -> agree (filter f u) (filter f v).
Proof.
  intro C. apply by_visits. intro p.
  now rewrite !filtered_seen, (agree_seen u v C p).
Qed.

(** Local positions are sums of previous visits retained by the family.
    No rank is renumbered within its own tree. *)
Theorem local_position f w p : seen w p -> f (fst p) = true ->
  pos (filter f w) p = length (filter f (firstn (pos w p) w)).
Proof.
  intros P F.
  pose proof (locate_event _ _ _ P) as A.
  pose proof (locate_rank _ _ _ P) as B.
  destruct (nth_error_split _ _ A) as [l [r [H M]]].
  fold (pos w p) in A, B, M.
  assert (L : firstn (pos w p) w = l).
  { rewrite <- M. rewrite H. rewrite firstn_app, firstn_all, Nat.sub_diag. now rewrite app_nil_r. }
  rewrite L in B |- *.
  assert (N : nth_error (filter f w) (length (filter f l)) = Some (fst p)).
  { rewrite H, filter_app, nth_error_app2 by lia. simpl. rewrite F, Nat.sub_diag. trivial. }
  pose proof (locate_at Nat.eq_dec _ _ _ N) as T.
  assert (K : firstn (length (filter f l)) (filter f w) = filter f l).
  { rewrite H, filter_app, firstn_app, firstn_all, Nat.sub_diag. now rewrite app_nil_r. }
  rewrite K, filtered_count, F, B in T. now destruct p.
Qed.

Lemma filter_precedes f w p q : seen w p -> seen w q ->
  f (fst p) = true -> f (fst q) = true -> pos w p < pos w q ->
  pos (filter f w) p < pos (filter f w) q.
Proof.
  intros P Q A B H.
  rewrite <- (prior_exact _ _ _ (proj2 (filtered_seen _ _ _) (conj B Q))).
  unfold prior. rewrite (local_position _ _ _ Q B).
  assert (Prefix : forall n, firstn (length (filter f (firstn n w))) (filter f w) =
                                filter f (firstn n w)).
  { intro n. replace (filter f w) with
      (filter f (firstn n w) ++ filter f (skipn n w))
      by now rewrite <- filter_app, firstn_skipn.
    rewrite firstn_app, firstn_all, Nat.sub_diag. now rewrite app_nil_r. }
  rewrite Prefix, filtered_count, A. apply (proj2 (prior_exact _ _ _ Q)), H.
Qed.

Lemma filter_change f u v p q :
  agree u v -> seen u p -> seen u q ->
  f (fst p) = true -> f (fst q) = true ->
  changed u v p q -> changed (filter f u) (filter f v) p q.
Proof.
  intros C P Q A B H.
  pose proof (proj1 (agree_seen u v C p) P) as P'.
  pose proof (proj1 (agree_seen u v C q) Q) as Q'.
  rewrite (changed_order _ _ _ _ P P') in H.
  rewrite (changed_order _ _ _ _ (proj2 (filtered_seen f u p) (conj A P))
    (proj2 (filtered_seen f v p) (conj A P'))).
  pose proof (filter_precedes f u p q P Q A B).
  pose proof (filter_precedes f u q p Q P B A).
  pose proof (filter_precedes f v p q P' Q' A B).
  pose proof (filter_precedes f v q p Q' P' B A).
  assert (D : p <> q) by (intros ->; lia).
  pose proof (unequal_positions u p q P Q D).
  pose proof (unequal_positions v p q P' Q' D). lia.
Qed.

(** Intrafamily checks can use synchronization. Every changed pair from
    different families still requires an explicit license. *)
Definition member (tag : nat -> nat) b i := Nat.eqb (tag i) b.
Definition project tag b := filter (member tag b).
Definition between (tag : nat -> nat) (apart : visit -> visit -> bool) u v :=
  forall p q, seen u p -> seen u q -> fst p < fst q ->
    tag (fst p) <> tag (fst q) -> changed u v p q -> apart p q = true.

Theorem by_family (tag : nat -> nat) apart u v cuts :
  agree u v ->
  between tag apart u v ->
  (forall b n, In n (cuts b) -> cut (project tag b u) (project tag b v) n) ->
  (forall b, local_check apart (project tag b u) (project tag b v) (cuts b)) ->
  checked apart u v.
Proof.
  intros C X K L p q P Q S H.
  destruct (Nat.eq_dec (tag (fst p)) (tag (fst q))) as [J|J].
  - set (b := tag (fst p)).
    assert (G : member tag b (fst p) = true) by now apply Nat.eqb_eq.
    assert (T : member tag b (fst q) = true) by now apply Nat.eqb_eq.
    pose proof (filtered_agree (member tag b) _ _ C) as D.
    pose proof (proj1 (local_exact apart _ _ _ D (K b)) (L b)) as R.
    apply R.
    + apply filtered_seen. auto.
    + apply filtered_seen. auto.
    + exact S.
    + now apply filter_change.
  - now apply X.
Qed.

Theorem family_replay {Env} (external : @contract Env) policy u v
    (f g : visit -> event) tag cuts :
  agree u v ->
  (forall x, seen u x -> f x = g x) ->
  between tag (license policy f) u v ->
  (forall b n, In n (cuts b) -> cut (project tag b u) (project tag b v) n) ->
  (forall b, local_check (license policy f) (project tag b u) (project tag b v) (cuts b)) ->
  forall s t, replay external s (event_word u f) t <->
              replay external s (event_word v g) t.
Proof.
  intros C H X K L. apply (rank_to_replay external policy); auto.
  exact (by_family tag _ _ _ cuts C X K L).
Qed.
