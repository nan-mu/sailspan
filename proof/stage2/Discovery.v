(* Finite specialization of Tsukada and Unno, PLDI 2024, Algorithm 1.
   Each model identifies a legal input. Only edge choices remain free in
   the resulting constraint. A round checks all active source histories
   in BOTH directions. An alternative is a single complete peer history. *)
From Stdlib Require Import List Bool Lia.
Import ListNotations.

Section Projection.
Context {Edge Input Source Peer : Type}.
Definition selection := Edge -> bool.
Variable cover : selection -> bool.
Variable sources : list Source.
Variable peers : Source -> list Peer.
Variable active : Input -> Source -> bool.
Variable enabled : Input -> Source -> Peer -> bool.
Variable required : Source -> Peer -> list Edge.
Variable candidates : list Edge.
Variable valid : Input -> Source -> Peer -> Edge -> bool.

Definition pair (m : selection) u s p :=
  enabled u s p && forallb m (required s p) &&
  forallb (fun e => negb (m e) || valid u s p e) candidates.

Definition option_at (m : selection) u s p :=
  forallb m (required s p) &&
  forallb (fun e => negb (m e))
    (filter (fun e => negb (valid u s p e)) candidates).

Definition projected m u :=
  forallb (fun s => existsb (option_at m u s)
                    (filter (enabled u s) (peers s)))
          (filter (active u) sources).

Definition witnessed m u :=
  forall s, In s sources -> active u s = true ->
    exists p, In p (peers s) /\ pair m u s p = true.

Lemma filter_exact (m : selection) (v : Edge -> bool) edges :
  forallb (fun e => negb (m e)) (filter (fun e => negb (v e)) edges) =
  forallb (fun e => negb (m e) || v e) edges.
Proof.
  induction edges as [|e rest IH]; [reflexivity|].
  simpl. destruct (v e); simpl; rewrite IH; destruct (m e); reflexivity.
Qed.

Theorem projected_exact m u : projected m u = true <-> witnessed m u.
Proof.
  unfold projected, witnessed. rewrite forallb_forall. split.
  - intros F s S A. specialize (F s (proj2 (filter_In _ _ _) (conj S A))).
    apply existsb_exists in F as (p & H & P).
    apply filter_In in H as [I E]. exists p. split; auto.
    unfold option_at in P. rewrite filter_exact in P. unfold pair. rewrite E. exact P.
  - intros F s S. apply filter_In in S as [I A].
    specialize (F s I A) as (p & H & P). unfold pair in P.
    destruct (enabled u s p) eqn:E; [|discriminate].
    apply existsb_exists. exists p. split.
    + apply filter_In. auto.
    + unfold option_at. rewrite filter_exact. exact P.
Qed.

(* Input ranges over the legal contract. In the implementation this is
   enforced by SAT queries with all pins and hash ownership present. *)
Definition remain samples m := cover m && forallb (projected m) samples.
Definition solution m := cover m = true /\ forall u, witnessed m u.
Definition exhausted samples :=
  forall m u, remain samples m = true -> ~ (projected m u = false).

Lemma preserves samples m : solution m -> remain samples m = true.
Proof.
  intros [C W]. unfold remain. rewrite C. simpl. apply forallb_forall.
  intros u _. apply projected_exact. apply W.
Qed.

Theorem all_solutions samples : exhausted samples ->
  forall m, remain samples m = true <-> solution m.
Proof.
  intros H m. split; [|apply preserves]. intro A.
  split; [apply andb_true_iff in A; tauto|].
  intro u. apply projected_exact. specialize (H m u A).
  destruct (projected m u); auto.
Qed.

(* Counting the remaining selections gives a termination measure for
   exact queries over a finite catalogue. No claim follows from timeout. *)
Lemma strict_progress samples u (catalogue : list selection) m :
  In m catalogue -> remain samples m = true -> projected m u = false ->
  length (filter (remain (u::samples)) catalogue) <
  length (filter (remain samples) catalogue).
Proof.
  intros I A B.
  assert (sub : forall x, remain (u::samples) x = true -> remain samples x = true).
  { intro x. unfold remain. simpl. rewrite !andb_true_iff. tauto. }
  assert (out : remain (u::samples) m = false).
  { unfold remain. simpl. rewrite B, andb_false_r. reflexivity. }
  assert (weak : forall xs, length (filter (remain (u::samples)) xs) <=
                            length (filter (remain samples) xs)).
  { induction xs as [|x xs IH]; simpl; [lia|].
    specialize (sub x). destruct (remain (u::samples) x), (remain samples x);
    simpl; try lia; intuition discriminate. }
  induction catalogue as [|x xs IH]; [contradiction|].
  simpl in I. destruct I as [->|I].
  - simpl. rewrite A, out. simpl. specialize (weak xs). lia.
  - specialize (IH I). simpl. specialize (sub x).
    destruct (remain (u::samples) x), (remain samples x);
    simpl; try lia; intuition discriminate.
Qed.
End Projection.

Print Assumptions projected_exact.
Print Assumptions all_solutions.
Print Assumptions strict_progress.
