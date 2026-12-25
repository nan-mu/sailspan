(* The finite preimage product for a fixed input and two terminal histories.
   Positions count events after certified initial fields, including finish.
   Local tests are on the original prefixes. They must depend only on
   the two positions, the block, and this fixed input, never a prior plan. *)
From Stdlib Require Import List Bool Arith Lia.
Import ListNotations.

Inductive block := Keep | Packet16 (wide_left : bool) | Counter32 (wide_left : bool).
Definition blocks := [Keep; Packet16 true; Packet16 false; Counter32 true; Counter32 false].
Definition span b :=
  match b with
  | Keep => (1,1)
  | Packet16 true => (1,2) | Packet16 false => (2,1)
  | Counter32 true => (2,8) | Counter32 false => (8,2)
  end.

Section Product.
Variable test : nat -> nat -> block -> bool.

(* A partition consumes both prefixes contiguously with no omissions. *)
Inductive partition : nat -> nat -> Prop :=
| empty : partition 0 0
| extend i j b : partition i j -> test i j b = true ->
    partition (i + fst (span b)) (j + snd (span b)).

(* Incoming edges of a product cell. Rust propagates these same disjuncts
   forward and shares the resulting predicates at each destination. *)
Definition incoming (prev : nat -> nat -> bool) i j b :=
  let '(a,c) := span b in
  (a <=? i) && (c <=? j) && prev (i-a) (j-c) && test (i-a) (j-c) b.

Fixpoint cell fuel i j :=
  ((i =? 0) && (j =? 0)) ||
  match fuel with
  | 0 => false
  | S n => existsb (incoming (cell n) i j) blocks
  end.

Lemma incoming_spec prev i j b :
  incoming prev i j b = true <->
  exists x y, i = x + fst (span b) /\ j = y + snd (span b) /\
    prev x y = true /\ test x y b = true.
Proof.
  unfold incoming. destruct (span b) as [a c]. cbn [fst snd].
  rewrite !andb_true_iff, !Nat.leb_le. split.
  - intros [[[A C] P] T]. exists (i-a), (j-c). repeat split; auto; lia.
  - intros (x & y & -> & -> & P & T). rewrite !Nat.add_sub. auto with arith.
Qed.

Lemma sound fuel i j : cell fuel i j = true -> partition i j.
Proof.
  revert i j. induction fuel as [|n IH]; intros i j H;
    cbn [cell] in H; apply orb_true_iff in H; destruct H as [H|H].
  all: try (rewrite andb_true_iff, !Nat.eqb_eq in H; destruct H as [-> ->]; constructor).
  - discriminate.
  - apply existsb_exists in H as (b & _ & H). apply incoming_spec in H.
    destruct H as (x & y & -> & -> & P & T). apply extend; auto.
Qed.

Lemma complete i j : partition i j -> forall fuel, i <= fuel -> cell fuel i j = true.
Proof.
  induction 1 as [|i j b P IH T].
  - intros [|n] _; reflexivity.
  - assert (showspan : 0 < fst (span b)) by (destruct b as [|[]|[]]; cbn; lia).
    intros [|n] F; [lia|]. cbn [cell]. apply orb_true_iff. right.
    apply existsb_exists. exists b. split.
    + destruct b as [|[]|[]]; simpl; tauto.
    + apply incoming_spec. exists i,j. repeat split; auto. apply IH. lia.
Qed.

Theorem product_exact i j : cell i i j = true <-> partition i j.
Proof. split; [apply sound | intros H; apply complete; auto]. Qed.
End Product.

Section Coverage.
Context {H : Type}.
Variable active : H -> bool.
Variable matches : H -> H -> bool.
Definition direction (rel : H -> H -> bool) (xs ys : list H) :=
  forallb (fun x => negb (active x) ||
    existsb (fun y => active y && rel x y) ys) xs.
Definition covers (rel : H -> H -> bool) (xs ys : list H) :=
  forall x, In x xs -> active x = true ->
    exists y, In y ys /\ active y = true /\ rel x y = true.

Theorem direction_exact rel xs ys : direction rel xs ys = true <-> covers rel xs ys.
Proof.
  unfold direction, covers. rewrite forallb_forall. split.
  - intros F x X A. specialize (F x X). rewrite A in F. simpl in F.
    apply existsb_exists in F as (y & Y & P). exists y. rewrite andb_true_iff in P. auto.
  - intros F x X. destruct (active x) eqn:A; [|reflexivity]. simpl.
    specialize (F x X A) as (y & Y & B & R).
    apply existsb_exists. exists y. rewrite andb_true_iff. auto.
Qed.

Theorem bidirectional xs ys :
  direction matches xs ys && direction (fun y x => matches x y) ys xs = true <->
  covers matches xs ys /\ covers (fun y x => matches x y) ys xs.
Proof. rewrite andb_true_iff, !direction_exact. reflexivity. Qed.
End Coverage.

Print Assumptions product_exact.
Print Assumptions bidirectional.
