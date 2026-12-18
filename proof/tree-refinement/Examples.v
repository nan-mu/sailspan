From Stdlib Require Import List Bool PeanoNat PArith Strings.Byte.
From TreeRefinement Require Import Model Index Matching Finite.
Import ListNotations.

Definition one : enumeration unit.
Proof.
  refine {| items := [tt] |}.
  - intros []; now left.
  - constructor; [simpl; auto|constructor].
  - decide equality.
Defined.

Definition two : enumeration bool.
Proof.
  refine {| items := [false;true]; decide := bool_dec |}.
  - intros []; simpl; auto.
  - repeat constructor; simpl; intuition discriminate.
Defined.

Definition together {X} (_ : X) := 1%positive.
Definition apart (x : bool) := if x then 2%positive else 1%positive.

Module Packet.
(* The only valid inputs are exactly one byte long. *)
Definition returns (zero other : nat) : forest (list byte) unit nat unit unit :=
  {| kind := fun _ => tt;
     valid := fun bs _ => length bs =? 1;
     cell := fun bs _ _ =>
       match bs with
       | [b] => Some (if Byte.to_nat b =? 0 then zero else other)
       | _ => None
       end |}.

Definition L := returns 1 2.
Definition R := returns 2 1.

Example at_zero :
  cell L [x00] tt tt = Some 1 /\ cell R [x00] tt tt = Some 2.
Proof. easy. Qed.

Example at_nonzero b : b <> x00 ->
  cell L [b] tt tt = Some 2 /\ cell R [b] tt tt = Some 1.
Proof.
  intro N. assert ((Byte.to_nat b =? 0) = false).
  { apply Nat.eqb_neq. intro E. apply N.
    pose proof (Byte.of_to_nat b) as H. rewrite E in H. now inversion H. }
  cbn [cell L R returns]. now rewrite H.
Qed.

Definition range (F : forest (list byte) unit nat unit unit) v :=
  exists bs, possible F bs tt (Some v).

Lemma range_returns z n v : range (returns z n) v <-> v = z \/ v = n.
Proof.
  split.
  - intros ([|b [|b' bs]] & [] & Hv & E); try discriminate.
    cbn [cell returns] in E. destruct (Byte.to_nat b =? 0); inversion E; auto.
  - intros [-> | ->].
    + exists [x00], tt. easy.
    + exists [x01], tt. easy.
Qed.

Example same_ranges v :
  (range L v <-> v = 1 \/ v = 2) /\ (range R v <-> v = 1 \/ v = 2).
Proof. unfold L, R. rewrite !range_returns. tauto. Qed.

Example neither_refines : ~ refines L R tt tt /\ ~ refines R L tt tt.
Proof.
  split; intros [_ M].
  - destruct (M [x00] (Some 1) (ex_intro _ tt (conj eq_refl eq_refl)))
      as ([] & _ & E). discriminate.
  - destruct (M [x00] (Some 2) (ex_intro _ tt (conj eq_refl eq_refl)))
      as ([] & _ & E). discriminate.
Qed.
End Packet.

Module Correlation.
(* The same two classes, with rows 00/11 on the left and 01/10 on
   the right. Both unary projections even agree in both directions. *)
Definition rows (flip : bool) : forest unit bool bool bool bool :=
  {| kind := fun a => a; valid := fun _ _ => true;
     cell := fun _ h a => Some (if flip && a then negb h else h) |}.
Definition L := rows false.
Definition R := rows true.

Lemma marginals f g a b : refines (rows f) (rows g) a b <-> a = b.
Proof.
  split; [intros [E _]; exact E|]. intros <-. split; [reflexivity|].
  intros i v (h & _ & <-).
  exists (if xorb f g && a then negb h else h).
  destruct f, g, a, h; easy.
Qed.

Example unique_locally f g : graph (refines (rows f) (rows g)).
Proof.
  exists (fun a => a). split; [|apply marginals].
  split; [auto|intro b; now exists b].
Qed.

Example no_common_row : ~ joint L R (refines L R).
Proof.
  intro J. destruct (J tt false eq_refl) as (k & _ & M).
  pose proof (M false false (proj2 (marginals _ _ _ _) eq_refl)) as X.
  pose proof (M true true (proj2 (marginals _ _ _ _) eq_refl)) as Y.
  destruct k; discriminate.
Qed.

Example missing_behavior :
  let r := fun a => (a, Some false) in
  behavior L (fun a => a) tt r /\ ~ behavior R (fun a => a) tt r.
Proof.
  split; [exists false; easy|]. intros ([] & _ & H).
  - specialize (H false). discriminate.
  - specialize (H true). discriminate.
Qed.

Definition local_edges := edges one two two bool_dec bool_dec L R two two apart apart.
Example computed_local : local_edges = [(false,false); (true,true)] /\
  degrees two two local_edges = true.
Proof. easy. Qed.
Example computed_joint :
  check one two two bool_dec bool_dec L R two two apart apart apart = false /\
  check one two two bool_dec bool_dec L L two two apart apart apart = true.
Proof. easy. Qed.
(* Reversing the logical names and complementing the history labels
   on the target side does not change the observed row set. *)
Definition renamed : forest unit bool bool bool bool :=
  {| kind := negb; valid := fun _ _ => true; cell := fun _ k _ => Some (negb k) |}.
Example reindexed :
  let right := fun a => apart (negb a) in
  edges one two two bool_dec bool_dec L renamed two two apart right =
    [(false,true); (true,false)] /\
  check one two two bool_dec bool_dec L renamed two two apart right apart = true.
Proof. easy. Qed.
End Correlation.

Module Direction.
Definition fixed : forest unit unit bool unit unit :=
  {| kind := fun _ => tt; valid := fun _ _ => true; cell := fun _ _ _ => Some false |}.
Definition choice : forest unit unit bool unit bool :=
  {| kind := fun _ => tt; valid := fun _ _ => true; cell := fun _ h _ => Some h |}.

Example strict_inclusion :
  check one one two (decide one) bool_dec fixed choice one one
    together together together = true /\
  check one two one (decide one) bool_dec choice fixed one one
    together together together = false /\
  ~ refines choice fixed tt tt.
Proof.
  split; [reflexivity|]. split; [reflexivity|]. intros [_ M].
  destruct (M tt (Some true) (ex_intro _ true (conj eq_refl eq_refl)))
    as ([] & _ & E). discriminate.
Qed.
End Direction.

Module Triangle.
(* A concrete refinement graph with one perfect matching and a spare edge. *)
Definition L : forest unit unit bool bool unit :=
  {| kind := fun _ => tt; valid := fun _ _ => true; cell := fun _ _ a => Some a |}.
Definition R : forest unit unit bool bool bool :=
  {| kind := fun _ => tt; valid := fun _ _ => true; cell := fun _ h b => Some (b && h) |}.

Lemma triangle a b : refines L R a b <-> a = b \/ a = false.
Proof.
  rewrite <- (refinesb_spec one one two (decide one) bool_dec).
  destruct a, b; cbn; intuition discriminate.
Qed.

Example only_permutation : unique_perfect (refines L R).
Proof.
  exists (fun a => a). split.
  - split.
    + split; [auto|intro b; now exists b].
    + intro a. apply triangle. auto.
  - intros f [[inj _] E] a.
    assert (T : true = f true) by (specialize (E true); apply triangle in E; intuition discriminate).
    destruct a; [exact T|]. destruct (f false) eqn:F; [|reflexivity].
    exfalso. assert (false = true) by (apply inj; congruence). discriminate.
Qed.

Example not_pointwise : ~ pointwise (refines L R).
Proof.
  intros [M _]. destruct (M false) as (b & _ & U).
  assert (b = false) by (apply U, triangle; auto).
  assert (b = true) by (apply U, triangle; auto). congruence.
Qed.
End Triangle.

Module Scope.
Definition repeated : forest unit unit nat bool unit :=
  {| kind := fun _ => tt; valid := fun _ _ => true; cell := fun _ _ _ => Some 7 |}.

Example duplicate_slots :
  check one one one (decide one) Nat.eq_dec repeated repeated two two
    together together together = false /\
  joint repeated repeated (refines repeated repeated).
Proof. split; [reflexivity|]. intros i h _. exists h. split; [reflexivity|]. now intros a b _. Qed.

(* Tagging equal observations by a private slot identity would manufacture
   a diagonal. The coverage obligation forbids this pruning. *)
Example spurious_diagonal :
  degrees two two (edges one one one (decide one) Nat.eq_dec
    repeated repeated two two apart apart) = true /\
  check one one one (decide one) Nat.eq_dec repeated repeated two two
    apart apart together = false /\
  ~ covers two two apart apart (refines repeated repeated).
Proof.
  split; [reflexivity|]. split; [reflexivity|]. intro H.
  assert (E : refines repeated repeated false true) by (split; [reflexivity|auto]).
  specialize (H _ _ E). apply candidate_iff in H. discriminate.
Qed.

(* Two mutually exclusive guarded fragments need a proof of regrouping. *)
Definition whole : forest bool unit nat unit unit :=
  {| kind := fun _ => tt; valid := fun _ _ => true; cell := fun _ _ _ => Some 7 |}.
Definition pieces : forest bool unit nat bool unit :=
  {| kind := fun _ => tt; valid := fun _ _ => true;
     cell := fun i _ a => if Bool.eqb i a then Some 7 else None |}.

Example split_fails :
  edges two one one (decide one) Nat.eq_dec whole pieces one two together together = [] /\
  edges two one one (decide one) Nat.eq_dec pieces whole two one together together = [].
Proof. easy. Qed.

Example regroup i h :
  match cell pieces i h false, cell pieces i h true with
  | Some v, None | None, Some v => cell whole i h tt = Some v
  | _, _ => False
  end.
Proof. destruct i; reflexivity. Qed.

(* Even an empty row needs a target history. *)
Definition empty : enumeration Empty_set.
Proof.
  refine {| items := [] |}; [intros []|constructor|intros []].
Defined.
Definition blank (ok : bool) : forest unit unit nat Empty_set unit :=
  {| kind := fun _ => tt; valid := fun _ _ => ok; cell := fun _ _ _ => None |}.
Example empty_guard :
  degrees empty empty [] = true /\
  check one one one (decide one) Nat.eq_dec (blank true) (blank false) empty empty
    together together together = false.
Proof. easy. Qed.
End Scope.

Module Partial.
Definition pending x y :=
  if Bool.eqb x y then Yes else if x then No else Open.

Example shortcut_unsound :
  degrees two two (select lower (table two two together together pending)) = true /\
  certified two two together together pending = false.
Proof. easy. Qed.

Example two_completions :
  completion two two together together pending (@eq bool) /\
  completion two two together together pending (refines Triangle.L Triangle.R).
Proof.
  unfold completion, included, bound.
  split; split; intros [] []; rewrite ?candidate_iff, ?Triangle.triangle;
    simpl; intuition discriminate.
Qed.

Definition report (q : bool -> bool -> answer) x :=
  let rows := table two two together together q in
  diagnose (neighbors two (select lower rows) x) (neighbors two (select upper rows) x).

Example four_cases :
  report pending false = Pending /\ report pending true = Forced /\
  report (fun _ _ => No) false = Missing /\ report (fun _ _ => Yes) false = Multiple.
Proof. easy. Qed.

Example closed_diagonal :
  certified two two together together (fun x y => if Bool.eqb x y then Yes else No) = true.
Proof. reflexivity. Qed.
End Partial.
