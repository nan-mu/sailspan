(** Exact saturation of a finite static graph, before any use of a
    concrete machine. A missing row also represents an open destination.
    A known terminal row is [Some []]. *)
From Stdlib Require Import List Arith Lia.
Import ListNotations.
Set Implicit Arguments.

Definition Graph := nat -> option (list nat).
Definition links (g : Graph) p :=
  match g p with Some ns => ns | None => [] end.
Definition bounded_graph (g : Graph) nodes :=
  forall p, incl (links g p) nodes.

Inductive reaches (g : Graph) (root : nat) : nat -> Prop :=
| initial : reaches g root root
| follow p q : reaches g root p -> In q (links g p) -> reaches g root q.

Section Closure.
Variable g : Graph.
Definition stable (seen : list nat) :=
  forall p, In p seen -> incl (links g p) seen.

Definition grow seen :=
  nodup Nat.eq_dec (seen ++ flat_map (links g) seen).

Lemma grow_exact p seen :
  In p (grow seen) <-> In p seen \/ exists q, In q seen /\ In p (links g q).
Proof. unfold grow. rewrite nodup_In, in_app_iff, in_flat_map. reflexivity. Qed.

Lemma includes_seen seen : incl seen (grow seen).
Proof. intros p I. apply grow_exact. now left. Qed.

Lemma stationary seen :
  NoDup seen -> length (grow seen) <= length seen -> stable seen.
Proof.
  intros D L p P q Q.
  apply (NoDup_length_incl D L (includes_seen seen)).
  apply grow_exact. right. now exists p.
Qed.

Fixpoint saturate k seen :=
  match k with
  | 0 => seen
  | S n =>
      let fresh := grow seen in
      if length fresh <=? length seen then seen else saturate n fresh
  end.

Lemma monotone k seen : incl seen (saturate k seen).
Proof.
  revert seen. induction k; intros seen p I; cbn [saturate]; auto.
  destruct (length (grow seen) <=? length seen); auto.
  apply IHk. now apply includes_seen.
Qed.

Lemma only_reached k seen root :
  (forall p, In p seen -> reaches g root p) ->
  forall p, In p (saturate k seen) -> reaches g root p.
Proof.
  revert seen. induction k; intros seen H; cbn [saturate]; auto.
  destruct (length (grow seen) <=? length seen); auto.
  apply IHk. intros p I. apply grow_exact in I.
  destruct I as [I|[q [Q E]]]; [now apply H|].
  eapply follow; [apply H, Q|exact E].
Qed.

Lemma saturation k universe seen :
  NoDup seen -> incl seen universe ->
  bounded_graph g universe -> length universe <= k + length seen ->
  stable (saturate k seen).
Proof.
  revert seen. induction k as [|k IH]; intros seen D U B L; cbn [saturate].
  - intros p P q Q. apply (NoDup_length_incl D L U). now apply (B p).
  - destruct (length (grow seen) <=? length seen) eqn:H.
    + apply stationary; [exact D|now apply Nat.leb_le].
    + apply Nat.leb_gt in H. apply IH.
      * apply NoDup_nodup.
      * intros p I. apply grow_exact in I. destruct I as [I|[q [Q E]]].
        -- now apply U.
        -- now apply (B q).
      * exact B.
      * lia.
Qed.

Definition closure (nodes : list nat) root := saturate (length nodes) [root].

Theorem closure_exact nodes root :
  bounded_graph g nodes ->
  forall p, In p (closure nodes root) <-> reaches g root p.
Proof.
  intros B p. split.
  - apply only_reached. intros q [<-|[]]. constructor.
  - intro R. induction R as [|q p H IH E].
    + apply monotone. now left.
    + assert (S : stable (closure nodes root)).
      { apply saturation with (universe := root::nodes).
        - repeat constructor. easy.
        - intros x [<-|[]]. now left.
        - intros x y I. right. now apply (B x).
        - simpl. lia. }
      exact (S q IH p E).
Qed.
End Closure.
