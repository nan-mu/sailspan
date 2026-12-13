From Stdlib Require Import Bool List Lia.
From Sailspan.Local Require Import Expressions Machine LocalCompiler.
Import ListNotations.
Set Implicit Arguments.

(* The two flags are the disjunction and the existence of a pair of
   simultaneous successes. No assumption of disjointness is used. *)
Fixpoint scan (bs : list bool) : bool * bool :=
  match bs with
  | [] => (false, false)
  | b :: rest =>
      let '(seen, overlap) := scan rest in
      (b || seen, overlap || (b && seen))
  end.

Definition bad bs := negb (fst (scan bs)) || snd (scan bs).
Definition hits (bs : list bool) := length (filter (fun b => b) bs).

Lemma hits_app a b : hits (a ++ b) = hits a + hits b.
Proof. unfold hits. now rewrite filter_app, length_app. Qed.

Lemma flags bs :
  (fst (scan bs) = true <-> 0 < hits bs) /\
  (snd (scan bs) = true <-> 1 < hits bs).
Proof.
  unfold hits. induction bs as [|b bs IH]; [simpl; intuition (try discriminate; try lia)|].
  simpl. destruct (scan bs) as [seen overlap].
  destruct b, seen, overlap; simpl in *; intuition (try discriminate; try lia).
Qed.

Theorem partition_test bs : bad bs = false <-> hits bs = 1.
Proof.
  unfold bad. pose proof (flags bs).
  destruct (scan bs) as [[] []]; simpl in *; intuition (try discriminate; try lia).
Qed.

Lemma mapped_hits {A} (f : A -> bool) ds :
  hits (map f ds) = length (filter f ds).
Proof.
  unfold hits. induction ds as [|x xs IH]; [reflexivity|].
  simpl. destruct (f x); simpl; now rewrite IH.
Qed.

Section Application.
  Context {K V E T : Type}.
  Variable eqK : forall k l : K, {k = l} + {k <> l}.

  Theorem prepared_guards (c : command K V E T) p s :
    fits p s (reads eqK c) ->
    bad (map (enabled s) (prepare eqK c p)) = false.
  Proof.
    intro H. rewrite partition_test, mapped_hits. now apply exactly_one.
  Qed.

  (* Any satisfiable query for a miss or an overlap refutes unique
     coverage. Failure of a query to return a result supplies no premise. *)
  Definition counterexample (domain : (K -> V) -> Prop)
    (ds : list (direction K V E T)) :=
    exists s, domain s /\ bad (map (enabled s) ds) = true.

  Theorem no_counterexample domain ds :
    ~ counterexample domain ds <->
    forall s, domain s -> length (filter (enabled s) ds) = 1.
  Proof.
    unfold counterexample. split.
    - intros H s Hs. rewrite <- mapped_hits, <- partition_test.
      destruct (bad (map (enabled s) ds)) eqn:X; [|reflexivity].
      exfalso. apply H. now exists s.
    - intros H [s [Hs X]]. specialize (H s Hs).
      rewrite <- mapped_hits, <- partition_test in H. congruence.
  Qed.
End Application.

Section IndependentNames.
  Context {P : Type}.
  Local Abbreviation G := (P -> bool).

  (* Shared operands are already fixed. Each arm receives one independent
     private assignment. Only equal-length choices are in the domain. *)
  Fixpoint votes (gs : list G) (ps : list P) : list bool :=
    match gs, ps with
    | g :: rest, p :: choices => g p :: votes rest choices
    | _, _ => []
    end.

  Definition independent (gs : list G) :=
    forall ps, length ps = length gs -> bad (votes gs ps) = false.

  Definition copies (x : P) (gs : list G) := map (fun _ => x) gs.

  Lemma votes_fixed gs x :
    votes gs (copies x gs) = map (fun g => g x) gs.
  Proof. induction gs; simpl; congruence. Qed.

  Lemma vote_at gs x tail ps :
    votes (gs ++ tail) (copies x gs ++ ps) =
    map (fun g => g x) gs ++ votes tail ps.
  Proof. induction gs; simpl; congruence. Qed.

  Lemma at_center a b g x p :
    independent (a ++ g :: b) ->
    hits (map (fun f => f x) a ++ g p :: map (fun f => f x) b) = 1.
  Proof.
    intro H. specialize (H (copies x a ++ p :: copies x b)).
    assert (L : length (copies x a ++ p :: copies x b) = length (a ++ g :: b)).
    { unfold copies. rewrite !length_app. simpl. now rewrite !length_map. }
    specialize (H L). rewrite partition_test, vote_at in H.
    simpl in H. now rewrite votes_fixed in H.
  Qed.

  (* Varying just one fresh private assignment cannot change that
     direction's truth if every assignment enables exactly one arm. *)
  Theorem stable_guard gs :
    independent gs -> forall g, In g gs -> forall x y, g x = g y.
  Proof.
    intros H g Hin x y. apply in_split in Hin as [a [b ->]].
    pose proof (at_center a b g x x H) as X.
    pose proof (at_center a b g x y H) as Y.
    rewrite hits_app in X, Y. unfold hits in X, Y.
    simpl in X, Y. destruct (g x), (g y); simpl in *; try reflexivity; lia.
  Qed.

  Theorem shared_follows gs :
    independent gs -> forall x, bad (map (fun g => g x) gs) = false.
  Proof.
    intros H x. rewrite <- votes_fixed. apply H. unfold copies. apply length_map.
  Qed.

  Lemma stable_votes gs ps x :
    length ps = length gs ->
    (forall g, In g gs -> forall y, g y = g x) ->
    votes gs ps = map (fun g => g x) gs.
  Proof.
    revert ps. induction gs as [|g gs IH]; intros [|p ps] L H; try discriminate.
    - reflexivity.
    - simpl in *. rewrite H by auto. f_equal. apply IH; [lia|].
      intros f Hf y. now apply H, or_intror.
  Qed.

  Theorem independent_iff gs x :
    independent gs <->
    bad (map (fun g => g x) gs) = false /\
    (forall g, In g gs -> forall y, g y = g x).
  Proof.
    split.
    - intro H. split; [now apply shared_follows|].
      intros g Hg y. now apply (stable_guard H).
    - intros [Hb H] ps Hp. now rewrite (stable_votes gs ps Hp H).
  Qed.
End IndependentNames.
