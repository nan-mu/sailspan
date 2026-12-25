(* A location is the complete ordered tuple of (case, offset, width)
   for all packet writes in one terminal history. A model supplies only
   the next tuple. The final exclusion query covers the original guard.
   The decision below is per input, so neither history choice nor a
   counterexample can independently choose a tuple. *)
From Stdlib Require Import List Bool.
From Sailspan.commutation Require Effects.
Import ListNotations.

Section Partitions.
Context {Input Terminal Tuple Result : Type}.
Variable equal : forall a b : Tuple, {a=b}+{a<>b}.
Variable guard : Terminal -> Input -> bool.
Variable locations : Terminal -> Input -> Tuple.
Variable candidates : Terminal -> list Tuple.

Definition cell h x t :=
  guard h x && (if equal (locations h x) t then true else false).

Definition remaining h x ts :=
  guard h x && negb (existsb (cell h x) ts).

Lemma cell_iff h x t :
  cell h x t = true <-> guard h x = true /\ locations h x = t.
Proof.
  unfold cell. rewrite andb_true_iff.
  destruct (equal _ _); intuition congruence.
Qed.

Theorem disjoint h x a b : cell h x a = true -> cell h x b = true -> a = b.
Proof. rewrite !cell_iff. intuition congruence. Qed.

Theorem exclusion h x ts t :
  remaining h x (t::ts) = remaining h x ts && negb (cell h x t).
Proof.
  unfold remaining. simpl.
  now destruct (guard h x), (cell h x t), (existsb (cell h x) ts).
Qed.

Theorem exhausted_iff h x ts :
  remaining h x ts = false <-> (guard h x = true -> In (locations h x) ts).
Proof.
  unfold remaining. destruct (guard h x) eqn:G; simpl.
  - rewrite negb_false_iff, existsb_exists. split.
    + intros [t [I H]] _. apply cell_iff in H as [_ ->]. assumption.
    + intro I. exists (locations h x). split; auto. now apply cell_iff.
  - intuition discriminate.
Qed.

Theorem fresh h x ts :
  remaining h x ts = true -> ~ In (locations h x) ts.
Proof.
  unfold remaining. rewrite andb_true_iff, negb_true_iff.
  intros [G N] I. assert (E : existsb (cell h x) ts = true).
  { apply existsb_exists. exists (locations h x). split; auto. now apply cell_iff. }
  congruence.
Qed.

Definition certified h :=
  NoDup (candidates h) /\ forall x, remaining h x (candidates h) = false.

Lemma no_cells h x ts : ~ In (locations h x) ts ->
  filter (cell h x) ts = [].
Proof.
  induction ts as [|t ts IH]; [reflexivity|].
  intros N. simpl in *. destruct (cell h x t) eqn:C.
  - apply cell_iff in C. exfalso. intuition congruence.
  - apply IH. tauto.
Qed.

Lemma only_cell h x ts :
  NoDup ts -> guard h x = true -> In (locations h x) ts ->
  filter (cell h x) ts = [locations h x].
Proof.
  induction 1 as [|t ts N D IH]; simpl; [tauto|].
  intros G I. destruct (cell h x t) eqn:C.
  - apply cell_iff in C as [_ <-]. now rewrite no_cells.
  - apply IH; auto. destruct I as [->|I]; auto.
    assert (E : cell h x (locations h x) = true) by (now apply cell_iff).
    congruence.
Qed.

Theorem unique_active_tuple h x : certified h ->
  filter (cell h x) (candidates h) =
  if guard h x then [locations h x] else [].
Proof.
  intros [D E]. destruct (guard h x) eqn:G.
  - apply only_cell; auto. apply (proj1 (exhausted_iff _ _ _) (E x) G).
  - unfold cell. rewrite G. clear D E. induction (candidates h); simpl; auto.
Qed.

(* Project each original history on its true locations, or expand every
   certified cell and evaluate its constant locations. This is equality
   of whole active result lists, preserving repetitions and their order. *)
Variable evaluate : Terminal -> Input -> Tuple -> Result.
Definition original hs x :=
  map (fun h => evaluate h x (locations h x))
    (filter (fun h => guard h x) hs).
Definition expanded hs x :=
  flat_map (fun h => map (evaluate h x) (filter (cell h x) (candidates h))) hs.

Theorem active_results hs x : Forall certified hs ->
  expanded hs x = original hs x.
Proof.
  unfold expanded, original. induction 1 as [|h hs C _ IH]; simpl; auto.
  rewrite unique_active_tuple by assumption.
  destruct (guard h x); simpl; now rewrite IH.
Qed.

Variable same : Result -> Result -> bool.
Variables left right : list Terminal.
Hypothesis left_ok : Forall certified left.
Hypothesis right_ok : Forall certified right.

Theorem equivalent_iff x :
  negb (Effects.different Result same (expanded left x) (expanded right x)) = true <->
  Effects.covered Result same (original left x) (original right x) /\
  Effects.covered Result same (original right x) (original left x).
Proof.
  rewrite !active_results by assumption. apply Effects.equivalent_iff.
Qed.

Theorem different_iff x :
  Effects.different Result same (expanded left x) (expanded right x) = true <->
  Effects.witness Result same (original left x) (original right x) \/
  Effects.witness Result same (original right x) (original left x).
Proof.
  rewrite !active_results by assumption. apply Effects.different_iff.
Qed.

Theorem missing_cell_blocks h x : guard h x = true ->
  ~ In (locations h x) (candidates h) -> ~ certified h.
Proof. intros G N [_ C]. apply N. now apply (proj1 (exhausted_iff _ _ _) (C x)). Qed.
End Partitions.

Print Assumptions disjoint.
Print Assumptions exclusion.
Print Assumptions exhausted_iff.
Print Assumptions fresh.
Print Assumptions unique_active_tuple.
Print Assumptions active_results.
Print Assumptions equivalent_iff.
Print Assumptions different_iff.
Print Assumptions missing_cell_blocks.
