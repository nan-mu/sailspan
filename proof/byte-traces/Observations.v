From Stdlib Require Import List Strings.Byte Arith.
From ByteTraces Require Import Projections.
Import ListNotations.

Inductive boundary :=
| Helper (number : nat) (arguments : list (list byte)) (result effects : list byte)
| MapOp (map_id operation : nat) (key request result effects : list byte)
| External (channel : nat) (data : list byte)
| Return (result : list byte)
| Fault (code : nat) (request partial_commits : list byte).

Inductive event :=
| Commit (a : access)
| Barrier (tag : nat) (detail : boundary).

Definition independent x y :=
  match x, y with Commit a, Commit b => disjoint a b | _, _ => False end.

Definition observes q e :=
  match e with Commit a => covers q a | Barrier _ _ => true end.
Definition view q := filter (observes q).
Definition same_views u v := forall q, view q u = view q v.

Definition probe := (Packet 0 0, 0).

Theorem behavior_iff u v : same_views u v <-> swaps independent u v.
Proof.
  apply projection_theorem.
  - intros [a|]; [apply access_visible|exists probe; reflexivity].
  - intros [a|] [b|]; simpl; [apply disjoint_spec| | |]; split; try contradiction.
    + destruct (access_visible a) as [q H]. intro F. discriminate (F q H).
    + destruct (access_visible b) as [q H]. intro F. specialize (F q eq_refl). congruence.
    + intro F. discriminate (F probe eq_refl).
Qed.

Definition access_dec (a b : access) : {a = b} + {a <> b}.
Proof.
  decide equality; auto using Nat.eq_dec, instance_dec, byte_eq_dec, list_eq_dec.
  decide equality.
Defined.

Definition boundary_dec (a b : boundary) : {a = b} + {a <> b}.
Proof. decide equality; auto using Nat.eq_dec, byte_eq_dec, list_eq_dec. Defined.

Definition event_dec (x y : event) : {x = y} + {x <> y}.
Proof. decide equality; auto using access_dec, boundary_dec, Nat.eq_dec. Defined.

(** Enumerate bytes of committed accesses on either side. One extra probe
    also compares the barriers when both words have empty byte support. *)
Definition cells e :=
  match e with
  | Commit a => map (pair (owner a)) (seq (offset a) (width a))
  | Barrier _ _ => []
  end.

Definition candidates u v := probe :: flat_map cells (u ++ v).
Definition mismatch u v q :=
  if list_eq_dec event_dec (view q u) (view q v) then false else true.
Definition difference u v := find (mismatch u v) (candidates u v).
Definition check u v := match difference u v with None => true | Some _ => false end.

Definition barrier e := match e with Barrier _ _ => true | _ => false end.

Lemma barriers_in_view q u : filter barrier (view q u) = filter barrier u.
Proof.
  unfold view. induction u as [|[a|] u IH]; simpl; auto.
  - destruct (covers q a); simpl; assumption.
  - now rewrite IH.
Qed.

Lemma outside q u : ~ In q (flat_map cells u) -> view q u = filter barrier u.
Proof.
  intros N. apply filter_ext_in. intros [a|] A; simpl; auto.
  destruct (covers q a) eqn:X; auto. exfalso. apply N, in_flat_map.
  exists (Commit a). split; auto. cbn [cells]. apply in_map_iff.
  apply covers_spec in X as [E B]. exists (snd q).
  split; [rewrite <- E; now destruct q|apply in_seq, B].
Qed.

Definition cell_dec (q r : cell) : {q = r} + {q <> r}.
Proof. decide equality; auto using instance_dec, Nat.eq_dec. Defined.

Lemma finite_views u v :
  (forall q, In q (candidates u v) -> view q u = view q v) -> same_views u v.
Proof.
  intros H q. unfold candidates in H. rewrite flat_map_app in H.
  destruct (in_dec cell_dec q
              (flat_map cells u ++ flat_map cells v)) as [I|N].
  - apply H. now right.
  - rewrite in_app_iff in N. rewrite !outside by tauto.
    rewrite <- (barriers_in_view probe u), <- (barriers_in_view probe v).
    now rewrite H by (left; reflexivity).
Qed.

Theorem difference_sound u v q :
  difference u v = Some q -> view q u <> view q v.
Proof.
  unfold difference. intro H. apply find_some in H as [_ D].
  unfold mismatch in D. destruct (list_eq_dec _ _ _); congruence.
Qed.

Theorem check_views u v : check u v = true <-> same_views u v.
Proof.
  unfold check. destruct (difference u v) as [q|] eqn:D.
  - split; [discriminate|intro H; exfalso; exact (difference_sound _ _ _ D (H q))].
  - split; [|reflexivity]. intros _. apply finite_views. intros q I.
    pose proof (find_none _ _ D q I) as H.
    unfold mismatch in H. destruct (list_eq_dec _ _ _); congruence.
Qed.

Theorem check_swaps u v : check u v = true <-> swaps independent u v.
Proof. now rewrite check_views, behavior_iff. Qed.

Theorem rejection_witness u v : ~ swaps independent u v <->
  exists q, difference u v = Some q /\ view q u <> view q v.
Proof.
  rewrite <- check_swaps. unfold check. destruct (difference u v) as [q|] eqn:D.
  - split; [intro; exists q; split; [reflexivity|now apply difference_sound]|congruence].
  - split; [congruence|intros [q [H _]]; discriminate].
Qed.

Lemma packet_view q u : view q (map Commit u) = map Commit (project q u).
Proof.
  unfold view, project. induction u as [|a u IH]; [reflexivity|].
  simpl. rewrite IH. destruct (covers q a); reflexivity.
Qed.

Lemma commit_injective u v : map Commit u = map Commit v -> u = v.
Proof.
  revert v. induction u; intros [|b v]; simpl; try congruence.
  injection 1 as -> H. now rewrite (IHu _ H).
Qed.

Theorem check_packets u v :
  check (map Commit u) (map Commit v) = true <-> swaps disjoint u v.
Proof.
  rewrite check_views, <- packet_iff. unfold same_views.
  split; intros H q; specialize (H q); rewrite !packet_view in *.
  - now apply commit_injective.
  - now rewrite H.
Qed.

Theorem multiplicity u v : check u v = true ->
  forall e, count_occ event_dec u e = count_occ event_dec v e.
Proof.
  rewrite check_swaps. induction 1 as [|pre a b post v D _ IH]; [reflexivity|].
  intro e. rewrite <- IH, !count_occ_app. simpl.
  destruct (event_dec a e), (event_dec b e); reflexivity.
Qed.
