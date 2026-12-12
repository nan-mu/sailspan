From Stdlib Require Import List Bool Arith Lia Strings.Byte.
From ByteTraces Require Import Projections.
Import ListNotations.

Definition array := list byte.
Definition slice a (xs : array) := firstn (width a) (skipn (offset a) xs).
Definition enabled a (xs : array) :=
  (limit a <=? length xs) &&
  match mode a with
  | Read => if list_eq_dec byte_eq_dec (slice a xs) (payload a) then true else false
  | Write => true
  end.
Definition modify a (xs : array) :=
  match mode a with
  | Read => xs
  | Write => firstn (offset a) xs ++ payload a ++ skipn (limit a) xs
  end.

Lemma bounds a xs : enabled a xs = true -> limit a <= length xs.
Proof. unfold enabled. rewrite andb_true_iff, Nat.leb_le. tauto. Qed.

Lemma size_preserved a xs : enabled a xs = true -> length (modify a xs) = length xs.
Proof.
  intro H. apply bounds in H. unfold modify. destruct (mode a); auto.
  rewrite !length_app, length_firstn, length_skipn. unfold limit, width in *. lia.
Qed.

Lemma modify_at a xs i : enabled a xs = true ->
  nth_error (modify a xs) i =
  if inside a i then nth_error (payload a) (i - offset a) else nth_error xs i.
Proof.
  intro H. pose proof (bounds _ _ H) as L.
  unfold modify, inside. destruct (offset a <=? i) eqn:B, (i <? limit a) eqn:T;
    first [apply Nat.leb_le in B | apply Nat.leb_gt in B];
    first [apply Nat.ltb_lt in T | apply Nat.ltb_ge in T].
  - unfold enabled in H. destruct (mode a).
    + apply andb_true_iff in H as [_ H].
      destruct (list_eq_dec _ _ _) as [E|N]; [|discriminate].
      rewrite <- E. unfold slice. rewrite nth_error_firstn, nth_error_skipn.
      rewrite (proj2 (Nat.ltb_lt (i - offset a) (width a)) ltac:(unfold limit in T; lia)).
      now replace (offset a + (i - offset a)) with i by lia.
    + rewrite nth_error_app2 by (rewrite length_firstn; lia).
      rewrite length_firstn, Nat.min_l by (unfold limit in L; lia).
      rewrite nth_error_app1 by (unfold limit, width in T; lia). reflexivity.
  - destruct (mode a); [reflexivity|].
    rewrite nth_error_app2 by (rewrite length_firstn; lia).
    rewrite length_firstn, Nat.min_l by (unfold limit in L; lia).
    rewrite nth_error_app2 by (unfold limit, width in T; lia).
    rewrite nth_error_skipn. unfold limit, width in *.
    now replace (offset a + length (payload a) + (i - offset a - length (payload a))) with i by lia.
  - destruct (mode a); [reflexivity|].
    rewrite nth_error_app1 by (rewrite length_firstn; lia).
    rewrite nth_error_firstn, (proj2 (Nat.ltb_lt _ _) B). reflexivity.
  - pose proof (nonempty a). lia.
Qed.

Theorem read_frame a b xs : separated a b -> enabled a xs = true ->
  slice b (modify a xs) = slice b xs.
Proof.
  intros D A. apply nth_error_ext. intro i. unfold slice. rewrite !nth_error_firstn.
  destruct (i <? width b) eqn:I; [apply Nat.ltb_lt in I|reflexivity].
  rewrite !nth_error_skipn, modify_at by assumption.
  destruct (inside a (offset b + i)) eqn:E; auto.
  apply inside_spec in E. unfold separated, limit in *. lia.
Qed.

Lemma enabled_frame a b xs : separated a b -> enabled a xs = true ->
  enabled b (modify a xs) = enabled b xs.
Proof.
  intros D A. unfold enabled at 1.
  rewrite size_preserved, read_frame by assumption. reflexivity.
Qed.

Lemma array_square a b xs :
  separated a b -> enabled a xs = true -> enabled b (modify a xs) = true ->
  enabled b xs = true /\ enabled a (modify b xs) = true /\
  modify b (modify a xs) = modify a (modify b xs).
Proof.
  intros D A B. assert (R : separated b a) by (unfold separated in *; tauto).
  pose proof B as B0. rewrite enabled_frame in B0 by assumption.
  assert (A1 : enabled a (modify b xs) = true) by (now rewrite enabled_frame).
  repeat split; auto. apply nth_error_ext. intro i.
  rewrite !modify_at by assumption.
  destruct (inside a i) eqn:X, (inside b i) eqn:Y; auto.
  apply inside_spec in X, Y. unfold separated in D. lia.
Qed.

(** Finite packet arrays indexed by instance. The first binding wins.
    A missing object, short array or incorrect read cannot commit. *)
Definition heap := list (instance * array).

Fixpoint lookup (o : instance) (m : heap) : array :=
  match m with
  | [] => []
  | (k, xs) :: t => if instance_dec o k then xs else lookup o t
  end.

Fixpoint run a (m : heap) : option heap :=
  match m with
  | [] => None
  | (k, xs) :: t =>
      if instance_dec (owner a) k then
        if enabled a xs then Some ((k, modify a xs) :: t) else None
      else option_map (cons (k, xs)) (run a t)
  end.

Definition byte_at m (q : cell) := nth_error (lookup (fst q) m) (snd q).

Theorem frame a m n q : run a m = Some n -> covers q a = false ->
  byte_at n q = byte_at m q.
Proof.
  unfold byte_at, covers. revert n. induction m as [|[k xs] t IH]; intros n R O;
    simpl in R; [discriminate|].
  destruct (instance_dec (owner a) k) as [E|N].
  - destruct (enabled a xs) eqn:A; inversion R; subst. simpl.
    destruct (instance_dec (fst q) (owner a)); auto.
    rewrite modify_at by assumption. now rewrite O.
  - destruct (run a t) as [s|] eqn:S; inversion R; subst. simpl.
    destruct (instance_dec (fst q) k); auto.
Qed.

Theorem square a b m n f :
  disjoint a b -> run a m = Some n -> run b n = Some f ->
  exists r, run b m = Some r /\ run a r = Some f.
Proof.
  intros D. revert n f. induction m as [|[k xs] t IH]; intros n f A B;
    simpl in A; [discriminate|].
  destruct (instance_dec (owner a) k) as [X|X].
  - destruct (enabled a xs) eqn:U; [|discriminate]. injection A as <-.
    simpl in B |- *. destruct (instance_dec (owner b) k) as [Y|Y].
    + destruct (enabled b (modify a xs)) eqn:V; [|discriminate]. injection B as <-.
      assert (S : separated a b) by (unfold disjoint in D; intuition congruence).
      destruct (array_square a b xs S U V) as [L [M E]]. rewrite L.
      eexists. split; [reflexivity|]. simpl. destruct (instance_dec (owner a) k);
        [now rewrite M, E|contradiction].
    + destruct (run b t) as [s|]; [|discriminate]. injection B as <-.
      eexists. split; [reflexivity|]. simpl. destruct (instance_dec (owner a) k);
        [now rewrite U|contradiction].
  - destruct (run a t) as [s|] eqn:R; [|discriminate]. injection A as <-.
    simpl in B |- *. destruct (instance_dec (owner b) k) as [Y|Y].
    + destruct (enabled b xs); [|discriminate]. injection B as <-.
      eexists. split; [reflexivity|]. simpl. destruct (instance_dec (owner a) k);
        [contradiction|now rewrite R].
    + destruct (run b s) as [z|] eqn:Z; [|discriminate]. injection B as <-.
      destruct (IH _ _ eq_refl Z) as [r [P Q]]. rewrite P.
      eexists. split; [reflexivity|]. simpl. destruct (instance_dec (owner a) k);
        [contradiction|now rewrite Q].
Qed.
