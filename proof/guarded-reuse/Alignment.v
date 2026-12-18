(** A finite sufficient certificate: compare operator tags and corresponding
    reads. Numeric coincidences without a scoped binder are not evidence. *)
From Stdlib Require Import List Arith Bool.
From Sailspan.reuse Require Export Cut.
Import ListNotations.
Set Implicit Arguments.

Definition pair_ok (G : links) x y :=
  existsb (fun p => Nat.eqb x (fst p) && Nat.eqb y (snd p)) G.

Lemma pair_ok_iff G x y : pair_ok G x y = true <-> In (x,y) G.
Proof.
  unfold pair_ok. rewrite existsb_exists. split.
  - intros [[i j] [H A]]. simpl in A.
    now rewrite andb_true_iff,!Nat.eqb_eq in A; destruct A; subst.
  - intro H. exists (x,y); simpl. now rewrite !Nat.eqb_refl.
Qed.

Fixpoint compatible G xs ys :=
  match xs, ys with
  | [], [] => true
  | x::p,y::q => pair_ok G x y && compatible G p q
  | _,_ => false
  end.

Theorem compatible_iff G xs ys : compatible G xs ys = true <-> matched G xs ys.
Proof.
  unfold matched. induction xs as [|x xs IH] in ys |- *; destruct ys as [|y ys]; simpl.
  - split; auto.
  - split; [discriminate|intro H; inversion H].
  - split; [discriminate|intro H; inversion H].
  - rewrite andb_true_iff, pair_ok_iff, IH. split.
    + intros [A B]. now constructor.
    + intro H. inversion H; auto.
Qed.

Definition unused x xs := negb (existsb (Nat.eqb x) xs).

Lemma unused_iff i xs : unused i xs = true <-> ~ In i xs.
Proof.
  unfold unused. rewrite negb_true_iff.
  rewrite <- not_true_iff_false, existsb_exists. split.
  - intros A H. apply A. exists i. now rewrite Nat.eqb_refl.
  - intros N [y [H E]]. apply Nat.eqb_eq in E; subst. contradiction.
Qed.

Fixpoint check (G : links) (p q : code) : option links :=
  match p,q with
  | [],[] => Some G
  | Define i k xs::ps, Define j l ys::qs =>
    if Nat.eqb k l && compatible G xs ys &&
       unused i (map fst G) && unused j (map snd G)
    then check ((i,j)::G) ps qs else None
  | Guard k xs::ps, Guard l ys::qs
  | Emit k xs::ps, Emit l ys::qs =>
    if Nat.eqb k l && compatible G xs ys then check G ps qs else None
  | _,_ => None
  end.

Theorem check_sound G p q D :
  check G p q = Some D -> aligned G p q D.
Proof.
  induction p as [|a p IH] in G,q |- *.
  - destruct q as [|[] q]; simpl; try discriminate.
    intros H. inversion H; constructor.
  - destruct a, q as [|[] q]; simpl; try discriminate;
    match goal with |- (if ?b then _ else _) = _ -> _ =>
      destruct b eqn:E; [|discriminate] end;
    rewrite !andb_true_iff, Nat.eqb_eq, compatible_iff, ?unused_iff in E;
    intro H; apply IH in H; destruct E as [L R].
    + destruct L as [[K C] I]. subst. now constructor.
    + subst. now constructor.
    + subst. now constructor.
Qed.

Theorem check_complete G p q D : aligned G p q D -> check G p q = Some D.
Proof.
  intro A. induction A; simpl; auto.
  - rewrite Nat.eqb_refl, (proj2 (compatible_iff _ _ _) H1),
      (proj2 (unused_iff _ _) H), (proj2 (unused_iff _ _) H0). exact IHA.
  - rewrite Nat.eqb_refl, (proj2 (compatible_iff _ _ _) H). exact IHA.
  - rewrite Nat.eqb_refl, (proj2 (compatible_iff _ _ _) H). exact IHA.
Qed.

Theorem checked_prefix {V E} (M : semantics V E) G p q D v u :
  check G p q = Some D -> paired G v u -> forall n,
  fst (run M (firstn n p) v) = fst (run M (firstn n q) u).
Proof.
  intros C P. eapply observed_prefix; [eapply check_sound; exact C|exact P].
Qed.
