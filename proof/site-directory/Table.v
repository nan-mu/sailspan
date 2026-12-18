(** An executable finite presentation discharges both bookkeeping
    hypotheses of the saturation proof. A missing or duplicated PC stays
    open, including targets outside the linked image. *)
From Stdlib Require Import List PeanoNat Bool.
From Sailspan.directory Require Import Closure Roles.
Import ListNotations.
Set Implicit Arguments.

Record Row := row {
  address : nat;
  roles : list nat;
  successors : option (list nat)
}.
Definition destinations r :=
  match successors r with Some ds => ds | None => [] end.
Definition entries table p :=
  filter (fun r => address r =? p) table.
Definition unique table p :=
  match entries table p with [r] => Some r | _ => None end.

Definition from_table table := graph
  (fun p => match unique table p with Some r => successors r | None => None end)
  (map address table ++ flat_map destinations table)
  (fun p => match unique table p with Some r => roles r | None => [] end)
  (flat_map roles table).

Lemma unique_member table p r : unique table p = Some r ->
  In r table /\ address r = p.
Proof.
  intros U.
  assert (I : In r (entries table p)).
  { unfold unique in U. destruct (entries table p) as [|x [|y tail]];
      try discriminate. injection U as E. subst x. now left. }
  unfold entries in I. apply filter_In in I. now rewrite Nat.eqb_eq in I.
Qed.

Lemma table_bounded table : bounded (from_table table).
Proof.
  intros p q I. unfold links in I. cbn in I.
  destruct (unique table p) as [r|] eqn:E; [|inversion I].
  apply in_app_iff. right. apply in_flat_map.
  exists r. split; [eapply unique_member; eauto|exact I].
Qed.

Lemma table_listed table : listed (from_table table).
Proof.
  intros p s I. cbn in I.
  destruct (unique table p) as [r|] eqn:E; [|inversion I].
  apply in_flat_map. exists r. split; [eapply unique_member; eauto|exact I].
Qed.

Theorem table_exact table p s :
  let g := from_table table in
  In s (future g p) <->
  reachable_role g p s \/ (gap g p /\ In s (declared g)).
Proof. intro g. apply future_exact; [apply table_bounded|apply table_listed]. Qed.

Example gap_after_declared_target :
  let g := from_table [row 0 [] (Some [8]); row 4 [11] (Some [])] in
  unclassified g 0 = true /\ future g 0 = [11].
Proof. split; reflexivity. Qed.

Example conflicting_rows_stay_open :
  let g := from_table [row 0 [1] (Some []); row 0 [2] (Some [])] in
  unclassified g 0 = true /\ future g 0 = [1;2].
Proof. split; reflexivity. Qed.
