(** The address domain is natural numbers. A checked addition cannot wrap.
    Each endpoint is the address of an actual linked fetch. *)
From Stdlib Require Import List PeanoNat Bool Lia.
Import ListNotations.
Set Implicit Arguments.

Definition aligned (stride x : nat) := exists k, x = stride * k.

Lemma mask_aligned x b :
  Nat.land x (Nat.pred (2 ^ b)) = 0 <-> aligned (2 ^ b) x.
Proof.
  rewrite <- Nat.ones_equiv, Nat.land_ones.
  split.
  - intros H. exists (x / (2 ^ b)).
    pose proof (Nat.div_mod_eq x (2 ^ b)). lia.
  - intros [k H]. symmetry. apply Nat.mod_unique with (q := k).
    + pose proof (Nat.pow_nonzero 2 b ltac:(lia)). lia.
    + lia.
Qed.

Lemma next_aligned a x y :
  aligned a x -> aligned a y -> x < y -> x + a <= y.
Proof.
  intros [n ->] [m ->] H.
  assert (n < m) by nia.
  nia.
Qed.

Definition run := (nat * nat)%type.

Definition insert (a x : nat) (rs : list run) :=
  match rs with
  | [] => [(x,x)]
  | (l,h) :: tail =>
      if Nat.eqb (x+a) l then (x,h) :: tail else (x,x) :: rs
  end.

Definition pack (a : nat) (code : list nat) := fold_right (insert a) [] code.

Definition contains (x : nat) (r : run) := fst r <= x <= snd r.
Definition inside (x : nat) (rs : list run) := Exists (contains x) rs.
Definition ordered (r : run) := fst r <= snd r.

Lemma pack_bounds a code : Forall ordered (pack a code).
Proof.
  induction code as [|x xs IH]; [constructor|].
  change (Forall ordered (insert a x (pack a xs))).
  destruct (pack a xs) as [|[l h] tail].
  - repeat constructor.
  - inversion IH as [|? ? H T]; subst.
    cbn [insert]. destruct (x+a =? l) eqn:E.
    + apply Nat.eqb_eq in E. constructor; [unfold ordered in *; simpl in *; lia|exact T].
    + constructor; [apply Nat.le_refl|exact IH].
Qed.

Lemma insert_exact a q x rs :
  aligned a q -> aligned a x -> Forall ordered rs ->
  (inside q (insert a x rs) <-> x = q \/ inside q rs).
Proof.
  intros Q X F. unfold inside.
  destruct rs as [|[l h] tail].
  - cbn [insert]. rewrite Exists_cons. unfold contains. simpl.
    split; intros [H|H]; [left; lia|inversion H|left; lia|inversion H].
  - inversion F as [|? ? H T]; subst.
    cbn [insert]. destruct (x+a =? l) eqn:E.
    + apply Nat.eqb_eq in E. subst l. rewrite !Exists_cons.
      unfold contains, ordered in *. simpl in *.
      destruct (Nat.lt_ge_cases x q).
      * pose proof (next_aligned X Q H0). intuition lia.
      * intuition lia.
    + rewrite !Exists_cons. unfold contains. simpl. intuition lia.
Qed.

(** Even unsorted inputs or duplicate addresses leave the same set.
    Gaps cannot be introduced by widening a run. *)
Theorem pack_exact a code q :
  Forall (aligned a) code ->
  (aligned a q /\ inside q (pack a code) <-> In q code).
Proof.
  intros C. induction C as [|x xs X F IH].
  - split; [intros [_ H]; inversion H|contradiction].
  - change (aligned a q /\ inside q (insert a x (pack a xs)) <-> x = q \/ In q xs).
    split.
    + intros [Q R]. apply (insert_exact Q X (pack_bounds a xs)) in R. tauto.
    + intros [->|I].
      * split; [exact X|]. apply (insert_exact X X (pack_bounds a xs)). auto.
      * apply IH in I as [Q I]. split; [exact Q|].
        apply (insert_exact Q X (pack_bounds a xs)). auto.
Qed.

Theorem masked_directory b code q :
  Forall (aligned (2 ^ b)) code ->
  (Nat.land q (Nat.pred (2 ^ b)) = 0 /\ inside q (pack (2 ^ b) code)
    <-> In q code).
Proof. intros C. rewrite mask_aligned. apply pack_exact. exact C. Qed.

Example holes : pack 2 [0;2;6;8;10;16] = [(0,2); (6,10); (16,16)].
Proof. reflexivity. Qed.

Example hull_fails : 0 <= 4 <= 16 /\ aligned 2 4 /\ ~In 4 [0;2;6;8;10;16].
Proof. unfold aligned. split; [lia|]. split; [exists 2; reflexivity|simpl; lia]. Qed.
