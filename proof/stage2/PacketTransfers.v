(* The ordered packet-byte alphabet is deliberately independent of
   joint match plans. Only complete, adjacent, same-direction transfers
   may use it. Offsets are mathematical (non-wrapping) addresses. *)
From Stdlib Require Import List NArith Lia.
From Sailspan.commutation Require Effects Refinement.
Import ListNotations.
Local Open Scope N_scope.

Definition packet (write : bool) :=
  if write then Refinement.Store else Refinement.Packet.

Definition expand e :=
  match e with
  | Refinement.Store off n v =>
      Refinement.singles Refinement.Store off (Refinement.digits n v)
  | _ => Refinement.bytes e
  end.
Definition word := flat_map expand.

Lemma transfer_bytes w a n v :
  expand (packet w a n v) =
  Refinement.singles (packet w) a (Refinement.digits n v).
Proof. now destruct w. Qed.

Lemma individual w bs a :
  Forall (fun b => b < 256) bs ->
  word (Refinement.singles (packet w) a bs) =
  Refinement.singles (packet w) a bs.
Proof.
  intros F. revert a. induction F as [|b rest R _ IH]; intro a; [reflexivity|].
  cbn [Refinement.singles word flat_map]. rewrite transfer_bytes.
  cbn [Refinement.digits Refinement.singles]. rewrite N.mod_small by assumption.
  simpl. f_equal. apply IH.
Qed.

Theorem little_endian w a n v :
  v < Refinement.radix n ->
  Refinement.pack (Refinement.digits n v) = v /\
  word [packet w a n v] =
  word (Refinement.singles (packet w) a (Refinement.digits n v)).
Proof.
  intros B. split; [now apply Refinement.assemble|].
  rewrite individual by apply Refinement.byte_range.
  unfold word. simpl. rewrite app_nil_r. apply transfer_bytes.
Qed.

Theorem contiguous w prefix suffix a n v :
  v < Refinement.radix n ->
  word (prefix ++ [packet w a n v] ++ suffix) =
  word (prefix ++ Refinement.singles (packet w) a (Refinement.digits n v) ++ suffix).
Proof.
  intros H. pose proof (proj2 (little_endian w a n v H)) as E.
  unfold word in *. now rewrite !flat_map_app, E.
Qed.

(* The slot validator supplies a live key, provenance and bounds.
   No constraint on arithmetic or previous writes enters the expansion. *)
Theorem map_transfer id key w a n v :
  word [Refinement.MapOp id key w a n v] =
  word (Refinement.singles (Refinement.MapOp id key w) a (Refinement.digits n v)).
Proof.
  unfold word. simpl. rewrite app_nil_r.
  generalize (Refinement.byte_range n v). generalize (Refinement.digits n v).
  intros bs F. revert a. induction F as [|b rest R _ IH]; intro a; [reflexivity|].
  cbn [Refinement.singles flat_map expand Refinement.bytes Refinement.digits].
  rewrite N.mod_small by assumption. simpl. f_equal. apply IH.
Qed.

(* This state lemma also applies to the isolated map rule after selecting
   a valid slot and proving the entire transfer is within its extent. *)
Definition octets n v := map N.to_nat (Refinement.digits n v).

Lemma octets_size n v : length (octets n v) = n.
Proof.
  unfold octets. rewrite length_map. revert v. induction n; simpl; auto.
Qed.

Lemma octets_round_trip n v :
  v < Refinement.radix n -> Refinement.pack (map N.of_nat (octets n v)) = v.
Proof.
  intro B. unfold octets. rewrite map_map.
  replace (map (fun x => N.of_nat (N.to_nat x)) (Refinement.digits n v))
    with (Refinement.digits n v); [now apply Refinement.assemble|].
  symmetry. rewrite <- (map_id (Refinement.digits n v)) at 2.
  apply map_ext. apply N2Nat.id.
Qed.

Fixpoint stores (a : nat) (bs : list nat) :=
  match bs with
  | [] => []
  | b :: t => Effects.Store a [b] :: stores (S a) t
  end.

Lemma store_bytes a bs tail m i :
  Effects.observe (stores a bs ++ tail) m i =
  Effects.observe (Effects.Store a bs :: tail) m i.
Proof.
  revert a m. induction bs as [|b rest IH]; intros a m; simpl; auto.
Qed.

Theorem every_later_barrier a n v tail m i :
  Effects.projected (Effects.erase (stores a (octets n v) ++ tail)) m
    (fun _ => None) i =
  Effects.observe (Effects.Store a (octets n v) :: tail) m i.
Proof. rewrite Effects.projection. now apply store_bytes. Qed.

Print Assumptions little_endian.
Print Assumptions contiguous.
Print Assumptions map_transfer.
Print Assumptions octets_size.
Print Assumptions octets_round_trip.
Print Assumptions every_later_barrier.
