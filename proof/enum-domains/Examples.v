From Stdlib Require Import Arith List Lia.
From Sailspan.Quantifiers Require Import Paths Renaming.
From Sailspan.Enums Require Import Registry Prefix Types Tuples Copies Behavior Expressions.
Import ListNotations.

Definition pair : declarations := [(37,2)].
Definition triple : declarations := [(37,3)].
Definition lr : table := [((1,37),3); ((0,37),2)].
Definition rl : table := [((0,37),2); ((1,37),3)].

Example import_left_first :
  load 0 pair [] = Some [((0,37),2)] /\
  load 1 triple [((0,37),2)] = Some lr /\
  image 1 triple lr [Enum 37] = Some [Finite (1,37) 3].
Proof. repeat split; reflexivity. Qed.

Example import_right_first :
  load 1 triple [] = Some [((1,37),3)] /\
  load 0 pair [((1,37),3)] = Some rl /\
  image 0 pair rl [Enum 37] = image 0 pair lr [Enum 37] /\
  image 1 triple rl [Enum 37] = image 1 triple lr [Enum 37].
Proof. repeat split; reflexivity. Qed.

Example idempotent : load 1 (triple ++ triple) lr = Some lr.
Proof. reflexivity. Qed.

Example conflicting : load 1 pair lr = None.
Proof. reflexivity. Qed.

Example impossible_size : load 0 [(5,0)] [] = None.
Proof. reflexivity. Qed.

Example prefix_reset : image 1 [] lr [Enum 37] = None.
Proof. reflexivity. Qed.

Example nominal_separation :
  change 0 pair [((1,37),2); ((0,37),2)] (Enum 37) <>
  change 1 pair [((1,37),2); ((0,37),2)] (Enum 37).
Proof. discriminate. Qed.

Example reused_name :
  change 1 triple lr (Array (Enum 37) (Array (Bits 8) (Enum 37))) =
  Some (Array (Enum 1) (Array (Bits 8) (Enum 1))).
Proof. reflexivity. Qed.

Example element_scope :
  change 1 triple lr (Array (Bits 8) (Array (Enum 37) (Enum 38))) = None.
Proof. reflexivity. Qed.

Example index_scope :
  change 1 triple lr (Array (Array (Enum 38) (Enum 37)) (Bits 8)) = None.
Proof. reflexivity. Qed.

Example third_member :
  change_literal 1 triple lr 37 2 = Some (1,2) /\
  change_literal 0 pair lr 37 2 = None /\
  change_literal 1 [] lr 37 2 = None.
Proof. repeat split; reflexivity. Qed.

(* A program emits and returns the same action. The third choice
   produces a new word, including when the common input is fixed. *)
Definition selector (n : nat) := tuple [Finite (0,37) n].
Definition action (n : nat) (u : selector n) :=
  if proj1_sig (fst u) <? 2 then 2 else 3.

Definition test (n : nat) : path unit nat nat :=
  Path (selector n) (unit * nat) (Bind Empty (App (Const (action n)) Private))
    (Const true) [App (Const (@snd unit nat)) Locals]
    (App (Const (@snd unit nat)) Locals).

Definition select_at (n m : nat) (H : m < n) : selector n := (exist _ m H, tt).

Lemma test_outcome n u :
  run (test n) tt u = Some ([action n u],action n u).
Proof. reflexivity. Qed.

Lemma pair_action (u : selector 2) : action 2 u = 2.
Proof.
  destruct u as [[m M] []]. unfold action. simpl.
  destruct (m <? 2) eqn:E; [reflexivity|]. apply Nat.ltb_ge in E. lia.
Qed.

Example pair_determined : single (test 2) tt.
Proof. intros u v. now rewrite !test_outcome, !pair_action. Qed.

Example triple_varies : ~single (test 3) tt.
Proof.
  intro H. specialize (H (select_at 3 0 (ltac:(lia))) (select_at 3 2 (ltac:(lia)))).
  discriminate.
Qed.

Example missing_choice :
  joint (test 3) tt ([3],3) /\ ~joint (test 2) tt ([3],3).
Proof.
  rewrite !joint_exact. split.
  - exists (select_at 3 2 (ltac:(lia))). reflexivity.
  - intros [u H]. rewrite test_outcome, pair_action in H. discriminate.
Qed.

Example genuine_residual :
  residual (fun _ => True) (test 3) (test 2).
Proof.
  exists tt, ([3],3). split; [exact I|exact missing_choice].
Qed.

(* Reusing the first domain erases the residual precisely when it
   should rule out a certificate of agreement. *)
Definition by_number (r : declarations) (k n : nat) :=
  match size r k with
  | Some m => (r,m)
  | None => ((k,n) :: r,n)
  end.

Definition import_two (x n y m : nat) : path unit nat nat * path unit nat nat :=
  let '(r,i) := by_number [] x n in
  let '(_,j) := by_number r y m in
  (test i,test j).

Example no_collision :
  import_two 37 2 38 3 = (test 2,test 3).
Proof. reflexivity. Qed.

Example collapsed : let '(p,q) := import_two 37 2 37 3 in
  single p tt /\ single q tt /\ (forall w, joint p tt w <-> joint q tt w).
Proof. simpl. split; [exact pair_determined|]. split; [exact pair_determined|tauto]. Qed.

Example reversed : let '(p,q) := import_two 37 3 37 2 in ~single p tt /\ ~single q tt.
Proof. split; exact triple_varies. Qed.

Definition update {i n} (f : ordinal i -> ordinal n) (x : ordinal i) (y : ordinal n)
    (z : ordinal i) : ordinal n :=
  if Nat.eqb (proj1_sig z) (proj1_sig x) then y else f z.

Lemma select_store {i n} (f : ordinal i -> ordinal n) x y :
  update f x y x = y.
Proof. unfold update. now rewrite Nat.eqb_refl. Qed.

Lemma select_store_away {i n} (f : ordinal i -> ordinal n) x y z :
  proj1_sig z <> proj1_sig x -> update f x y z = f z.
Proof. intro D. apply Nat.eqb_neq in D. unfold update. now rewrite D. Qed.

Definition third : ordinal 3 := exist (fun m => m < 3) 2 (Nat.lt_succ_diag_r 2).

Example array_member :
  image 1 triple lr [Array (Enum 37) (Enum 37)] =
    Some [Mapping (Finite (1,37) 3) (Finite (1,37) 3)] /\
  forall f : values (Mapping (Finite (1,37) 3) (Finite (1,37) 3)),
    proj1_sig (update f third third third) = 2.
Proof. split; [reflexivity|]. intro f. now rewrite select_store. Qed.

(* The tag names only stand for fixed operations. Normalization is
   checked before an evaluator can use the root tag to ignore a child. *)
Inductive code := Store | Select | ArrayVar | Ignore.
Definition update_at (k m : nat) : raw code :=
  let a := Join (SortAt (Array (Enum k) (Enum k))) (Atom ArrayVar) in
  let x := MemberAt (k,m) in
  Join (Join (Atom Select) (Join (Join (Join (Atom Store) a) x) x)) x.

Example whole_tree :
  transfer 1 triple lr (update_at 37 2) = Some (update_at 1 2).
Proof. reflexivity. Qed.

Example whole_tree_reverse :
  transfer 1 triple rl (update_at 37 2) = Some (update_at 0 2) /\
  normalize (entry rl) (update_at 0 2) = normalize (entry lr) (update_at 1 2).
Proof. split; reflexivity. Qed.

Example reject_unused :
  collect (transfer 0 pair lr) [update_at 37 1; Join (Atom Ignore) (MemberAt (37,2))] = None.
Proof. reflexivity. Qed.
