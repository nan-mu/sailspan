(** Synchronize sets of completed visits, not the instructions or even the
    event at a particular offset. A cut beyond a shorter execution denotes
    the full projection of that execution. *)
From Stdlib Require Import Arith Bool List Lia.
From Sailspan.commutation Require Import Occurrences Visits.
Import ListNotations.

Definition cut (u v : list nat) (n : nat) :=
  agree (firstn n u) (firstn n v).

Lemma visible w n p :
  seen (firstn n w) p <-> seen w p /\ pos w p < n.
Proof.
  destruct (Nat.le_ge_cases n (length w)) as [L|L].
  - split.
    + intro H. split.
      * unfold seen, present in *. rewrite <- (firstn_skipn n w).
        rewrite count_occ_app. lia.
      * apply (proj1 (prefix_cut _ _ _ L) H).
    + intros [_ H]. apply (proj2 (prefix_cut _ _ _ L) H).
  - rewrite firstn_all2 by exact L. split.
    + intro H. split; [exact H|]. apply locate_valid in H. unfold pos. lia.
    + tauto.
Qed.

Lemma by_visits u v :
  agree u v <-> forall p, seen u p <-> seen v p.
Proof.
  split; [apply agree_seen|].
  intros H s.
  specialize (H (s, Nat.min (count_occ Nat.eq_dec u s) (count_occ Nat.eq_dec v s))).
  unfold seen, present in H. simpl in H. lia.
Qed.

Theorem cut_exact u v n : agree u v ->
  (cut u v n <-> forall p, seen u p -> (pos u p < n <-> pos v p < n)).
Proof.
  intro C. unfold cut. rewrite by_visits. split.
  - intros H p P. specialize (H p). rewrite !visible, <- (agree_seen u v C p) in H. tauto.
  - intros H p. rewrite !visible, <- (agree_seen u v C p).
    split; intros [P R]; split; try assumption; now apply H.
Qed.

Definition on_same_side (n i j : nat) : bool := Bool.eqb (i <? n) (j <? n).
Definition admissible (ranges : list (nat * nat)) n :=
  forallb (fun r => on_same_side n (fst r) (snd r)) ranges.
Definition select (bound : nat) ranges :=
  filter (admissible ranges) (seq 0 (S bound)).

Lemma side_exact n i j :
  on_same_side n i j = true <-> (i < n <-> j < n).
Proof.
  unfold on_same_side. rewrite Bool.eqb_true_iff.
  rewrite <- !Nat.ltb_lt. destruct (i <? n), (j <? n); intuition discriminate.
Qed.

Lemma admissible_exact ranges n :
  admissible ranges n = true <->
    forall i j, In (i,j) ranges -> (i < n <-> j < n).
Proof.
  unfold admissible. rewrite forallb_forall. split.
  - intros H i j InR. exact (proj1 (side_exact n i j) (H (i,j) InR)).
  - intros H [i j] InR. exact (proj2 (side_exact n i j) (H i j InR)).
Qed.

Definition contains (ranges : list (nat * nat)) u v :=
  forall p, seen u p -> In (pos u p, pos v p) ranges.

Lemma cuts_certified ranges bound u v :
  agree u v -> contains ranges u v ->
  forall n, In n (select bound ranges) -> cut u v n.
Proof.
  intros C R n H. apply filter_In in H as [_ H].
  apply (proj2 (cut_exact u v n C)). intros p P.
  apply (proj1 (admissible_exact _ _) H), R, P.
Qed.

Definition exact_ranges u v :=
  map (fun p => (pos u p, pos v p)) (enumerate u).

Theorem single_execution u v n : agree u v ->
  (In n (select (length u) (exact_ranges u v)) <-> n <= length u /\ cut u v n).
Proof.
  intro C. unfold select. rewrite filter_In, in_seq, admissible_exact, (cut_exact u v n C).
  split.
  - intros [B H]. split; [lia|]. intros p P. apply H.
    unfold exact_ranges. apply in_map_iff. exists p. split; [trivial|]. now apply enumerate_in.
  - intros [B H]. split; [lia|]. intros i j A. apply in_map_iff in A.
    destruct A as [p [E P]]. inversion E. apply H. now apply enumerate_in.
Qed.

(** A partition by numeric cuts is a property of one projected word.
    It never selects another execution for an individual interval. *)
Definition together cuts (i j : nat) :=
  forall n, In n cuts -> (i < n <-> j < n).

Theorem inversions_stay_inside u v cuts :
  agree u v -> (forall n, In n cuts -> cut u v n) ->
  forall p q, seen u p -> seen u q -> changed u v p q ->
    together cuts (pos u p) (pos u q).
Proof.
  intros C A p q P Q H n N. specialize (A n N).
  pose proof (proj1 (cut_exact _ _ _ C) A p P).
  pose proof (proj1 (cut_exact _ _ _ C) A q Q).
  rewrite (changed_order _ _ _ _ P (proj1 (agree_seen _ _ C _) P)) in H. lia.
Qed.

Definition local_check apart u v cuts :=
  forall p q, seen u p -> seen u q -> fst p < fst q ->
    together cuts (pos u p) (pos u q) -> changed u v p q -> apart p q = true.

Theorem local_exact apart u v cuts :
  agree u v -> (forall n, In n cuts -> cut u v n) ->
  (local_check apart u v cuts <-> checked apart u v).
Proof.
  intros C A. split.
  - intros H p q P Q L X. apply H; auto. eapply inversions_stay_inside; eauto.
  - intros H p q P Q L _ X. now apply H.
Qed.
