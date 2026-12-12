(** A caller supplies the complete finite family at one common input, or
    reports why enumeration is unresolved. An empty enumeration is guarded
    separately to avoid a vacuous positive answer at a legal input. *)
From Stdlib Require Import List Bool.
From Sailspan.commutation Require Import Traces Events Replay Behaviors.
Import ListNotations.

Inductive issue := Uncovered | SolverUnknown | Budget | Unsupported | Empty.
Inductive enumeration := Pending (why : issue) | Complete (paths : family).
Inductive side := First | Second.
Inductive verdict :=
| Unknown (which : side) (why : issue)
| Equivalent
| Different (which : side) (word : list event).

Definition missing p (xs ys : family) :=
  find (fun x => negb (existsb (compare_trace p x) ys)) xs.

Definition classify p xs ys :=
  match missing p xs ys with
  | Some x => Different First x
  | None => match missing p ys xs with
            | Some y => Different Second y
            | None => Equivalent
            end
  end.

Definition decide p a b :=
  match a, b with
  | Pending why, _ => Unknown First why
  | Complete [], _ => Unknown First Empty
  | _, Pending why => Unknown Second why
  | _, Complete [] => Unknown Second Empty
  | Complete xs, Complete ys => classify p xs ys
  end.

Lemma missing_none p xs ys : missing p xs ys = None <-> included p xs ys = true.
Proof.
  unfold included, missing. rewrite forallb_forall. split.
  - intros H x X. exact (proj1 (negb_false_iff _) (find_none _ _ H x X)).
  - intro H. destruct (find _ xs) as [x|] eqn:M; auto.
    apply find_some in M as [X N]. rewrite (H x X) in N. discriminate.
Qed.

Lemma classify_spec p xs ys : classify p xs ys = Equivalent <->
  compare_family p xs ys = true.
Proof.
  unfold classify, compare_family. rewrite andb_true_iff, <- !missing_none.
  destruct (missing p xs ys), (missing p ys xs); intuition congruence.
Qed.

Theorem decide_positive p a b :
  decide p a b = Equivalent <->
  exists xs ys, a = Complete xs /\ b = Complete ys /\ xs <> [] /\ ys <> [] /\
                compare_family p xs ys = true.
Proof.
  split.
  - destruct a as [|[|x xs]], b as [|[|y ys]]; try discriminate.
    intro H. exists (x::xs), (y::ys). repeat split; try discriminate.
    now apply classify_spec.
  - intros [xs [ys [-> [-> [X [Y C]]]]]].
    destruct xs, ys; try contradiction. now apply classify_spec.
Qed.

Section Witness.
Context {E : Type} (external : @contract E) (p : policy) (initial : @state E).

Definition distinguishes xs ys x :=
  In x xs /\ exists t, behavior external p initial xs x t /\
                       ~ behavior external p initial ys x t.

Lemma missing_witness xs ys x : feasible external initial xs ->
  missing p xs ys = Some x -> distinguishes xs ys x.
Proof.
  intros F M. apply find_some in M as [X N]. apply negb_true_iff in N.
  destruct (F x X) as [t [R T]]. split; auto. exists t. split.
  - exists x. auto using unchanged.
  - intros [y [Y [_ [_ S]]]].
    assert (B : existsb (compare_trace p x) ys = true).
    { apply existsb_exists. exists y. split; auto.
      apply compare_swaps, swaps_sym; auto using independent_sym. }
    congruence.
Qed.

Theorem decide_negative xs ys which x :
  feasible external initial xs -> feasible external initial ys ->
  decide p (Complete xs) (Complete ys) = Different which x ->
  match which with
  | First => distinguishes xs ys x
  | Second => distinguishes ys xs x
  end.
Proof.
  intros X Y. destruct xs as [|a xs], ys as [|b ys]; try discriminate.
  cbn [decide].
  unfold classify. destruct (missing p (a::xs) (b::ys)) eqn:M.
  - inversion 1; subst. eapply missing_witness; eauto.
  - destruct (missing p (b::ys) (a::xs)) eqn:N; inversion 1; subst.
    eapply missing_witness; eauto.
Qed.

Theorem decide_exact xs ys :
  xs <> [] -> ys <> [] ->
  feasible external initial xs -> feasible external initial ys ->
  (decide p (Complete xs) (Complete ys) = Equivalent <->
   forall w t, behavior external p initial xs w t <-> behavior external p initial ys w t).
Proof.
  intros X Y F G. rewrite <- (family_exact external p initial xs ys F G).
  destruct xs, ys; try contradiction. apply classify_spec.
Qed.
End Witness.
