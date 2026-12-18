(** Symbolic comparison of one candidate pair. An assignment contains
    the common input and all local definitions used in the two prefixes.
    The observable words are specified independently of the queries. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From Sailspan.membership Require Import Table.
From Sailspan.Queries Require Import Domain Visit Scan.
Unset Implicit Arguments.

Section Pair.
  Context {A X O : Type}.
  Variable input : A -> X.
  Variable cells : X -> table.
  Variable terms : A -> Prop.
  Variable contract : X -> Prop.
  Variable left right : X -> list O.
  Variable l r : nat -> A -> list O.
  Variable cmp : nat -> A -> O -> O -> option bool.
  Variable bound : nat.

  Definition native a := contract (input a) /\ terms a.
  Definition image a := cells (input a).
  Definition admissible := domain image native.
  Definition intended := domain cells contract.

  Record obligations : Prop := {
    lift : forall x, intended x -> exists a, input a = x /\ terms a;
    lengths : forall x, intended x ->
      length (left x) <= bound /\ length (right x) <= bound;
    origin_l : forall k a, k < bound -> admissible a ->
      describes (l k a) (nth_error (left (input a)) k);
    origin_r : forall k a, k < bound -> admissible a ->
      describes (r k a) (nth_error (right (input a)) k);
    observation : forall k a, k < bound -> admissible a ->
      faithful (l k a) (r k a) (cmp k a)
  }.

  Hypothesis ready : obligations.

  Lemma usable a : admissible a -> intended (input a).
  Proof. unfold admissible, intended, domain, native, image. tauto. Qed.

  Lemma represent x : intended x -> exists a, admissible a /\ input a = x.
  Proof.
    intro H. destruct (lift ready x H) as [a [E T]].
    exists a. unfold admissible, domain, image, native. rewrite E.
    unfold intended, domain in H. tauto.
  Qed.

  Definition bad k a := violation (l k a) (r k a) (cmp k a).
  Definition stuck k a := blocked (l k a) (r k a) (cmp k a).

  Definition meaning q :=
    match q with
    | Entry => owned image native (fun _ => True)
    | Wide k => unrestricted image native (bad k)
    | Full k => owned image native (bad k)
    | Missing k => owned image native (stuck k)
    end.

  Variable ask : request -> answer A.
  Variable enabled : bool.
  Hypothesis trusted : reliable meaning ask.

  Lemma checked k :
    valid_answer (fun a => admissible a /\ bad k a) (narrow enabled ask k).
  Proof.
    exact (@probe_sound A enabled image native ask k (bad k)
             (trusted (Wide k)) (trusted (Full k))).
  Qed.

  Lemma resolved k :
    valid_answer (fun a => admissible a /\ stuck k a) (ask (Missing k)).
  Proof.
    exact (@strict_sound A image native (stuck k) (ask (Missing k))
             (trusted (Missing k))).
  Qed.

  Lemma entry_correct :
    valid_answer (fun a => admissible a /\ True) (ask Entry).
  Proof. exact (@strict_sound A image native (fun _ => True) _ (trusted Entry)). Qed.

  Definition visit k :=
    match narrow enabled ask k with
    | Witness a => Witness a
    | Inconclusive => Inconclusive
    | Excluded =>
      match ask (Missing k) with
      | Excluded => Excluded
      | _ => Inconclusive
      end
    end.

  Definition rank_mismatch k x :=
    nth_error (left x) k <> nth_error (right x) k.

  Theorem visit_valid k : k < bound ->
    valid_answer (fun a => admissible a /\ rank_mismatch k (input a)) (visit k).
  Proof.
    intro K. unfold visit.
    pose proof (checked k) as V.
    destruct (narrow enabled ask k); simpl in V; [| |exact I].
    - destruct V as [A0 B]. split; [assumption|].
      exact (violation_sound (origin_l ready k a K A0) (origin_r ready k a K A0)
               (observation ready k a K A0) B).
    - pose proof (resolved k) as W.
      destruct (ask (Missing k)) as [found| |]; [exact I| |exact I].
      simpl in W |- *.
      intros a [A0 D]. apply D.
      apply (clear_sound (origin_l ready k a K A0) (origin_r ready k a K A0)
              (observation ready k a K A0)).
      + intro H. apply (V a). now split.
      + intro H. apply (W a). now split.
  Qed.

  Lemma exact_at k x : k < bound -> visit k = Excluded -> intended x ->
    nth_error (left x) k = nth_error (right x) k.
  Proof.
    intros K E H. destruct (represent x H) as [a [A0 <-]].
    unfold visit in E.
    pose proof (checked k) as V.
    destruct (narrow enabled ask k); try discriminate.
    pose proof (resolved k) as W.
    destruct (ask (Missing k)); try discriminate.
    apply (clear_sound (origin_l ready k a K A0) (origin_r ready k a K A0)
             (observation ready k a K A0)).
    - intro B. apply (V a). now split.
    - intro B. apply (W a). now split.
  Qed.

  Definition all_equal := forall x, intended x -> left x = right x.

  (** Exclude an empty domain before admitting even an empty word. *)
  Definition compare :=
    match ask Entry with
    | Witness _ => scan visit (seq 0 bound)
    | _ => Inconclusive
    end.

  Lemma compare_ready : compare <> Inconclusive ->
    (exists x, intended x) /\ compare = scan visit (seq 0 bound).
  Proof.
    unfold compare. pose proof (entry_correct) as V.
    destruct (ask Entry); try congruence.
    intro. split; [exists (input a); apply usable; exact (proj1 V)|reflexivity].
  Qed.

  Theorem compare_clear : compare = Excluded -> (exists x, intended x) /\ all_equal.
  Proof.
    intro E. destruct compare_ready as [N R]; [congruence|].
    split; [assumption|]. rewrite R, scan_clear in E.
    intros x H. destruct (lengths ready x H) as [L M].
    apply (@bounded_word_ext O _ _ bound L M).
    intros i I. apply exact_at; auto. apply E. rewrite in_seq. lia.
  Qed.

  Theorem compare_witness k a : compare = Witness (k,a) ->
    intended (input a) /\ rank_mismatch k (input a) /\
    (forall i x, i < k -> intended x ->
      nth_error (left x) i = nth_error (right x) i) /\
    ~all_equal.
  Proof.
    intro E. destruct compare_ready as [_ R]; [congruence|].
    rewrite R in E. apply first_in_order in E as [K [B E]].
    pose proof (visit_valid k K) as V. rewrite E in V.
    destruct V as [A0 D]. pose proof (usable a A0) as H.
    split; [assumption|]. split; [assumption|]. split.
    - intros i x I X0. apply exact_at; auto; lia.
    - intro All. apply D. now rewrite All.
  Qed.

  (** This completeness condition is stronger than necessary on an
      early return. It only requires results on legal, enabled pairs. *)
  Definition comparable := forall k a,
    k < bound -> admissible a -> ~ stuck k a.

  Definition answered :=
    ask Entry <> Inconclusive /\
    forall k, k < bound ->
      (enabled = true -> ask (Wide k) <> Inconclusive) /\
      ask (Full k) <> Inconclusive /\
      ask (Missing k) <> Inconclusive.

  Theorem decided_on_supported_domains :
    (exists x, intended x) -> answered -> comparable ->
    compare <> Inconclusive.
  Proof.
    intros [x H] T C. unfold compare.
    pose proof (entry_correct) as V.
    destruct T as [J T].
    destruct (ask Entry) as [z| |].
    - apply scan_decided. intros k I. rewrite in_seq in I.
      assert (K : k < bound) by lia.
      unfold visit. destruct (T k K) as [W [F P]].
      pose proof (@narrow_total A enabled ask k W F) as D.
      destruct (narrow enabled ask k) as [p| |].
      + discriminate.
      + pose proof (resolved k) as U.
        destruct (ask (Missing k)) as [p| |].
        * destruct U as [L B]. exfalso. apply (C k p K L B).
        * discriminate.
        * contradiction.
      + contradiction.
    - destruct (represent x H) as [a [A0 _]]. exfalso. apply (V a). now split.
    - contradiction.
  Qed.

  Theorem exact_when_decided :
    compare <> Inconclusive ->
    (compare = Excluded <-> all_equal) /\
    ((exists k a, compare = Witness (k,a)) <-> ~ all_equal).
  Proof.
    intro H. split.
    - split; [intro E; now apply compare_clear|].
      intro A0. destruct compare as [[k a]| |] eqn:E; try congruence.
      apply compare_witness in E. tauto.
    - split; [intros [k [a E]]; apply compare_witness in E; tauto|].
      intro N. destruct compare as [[k a]| |] eqn:E.
      + now exists k,a.
      + apply compare_clear in E. tauto.
      + contradiction.
  Qed.

  Theorem empty_is_undecided :
    (forall x, ~ intended x) -> compare = Inconclusive.
  Proof.
    intro N. destruct compare eqn:E; [| |reflexivity];
      exfalso; destruct compare_ready as [[x H] _]; [congruence|exact (N x H)|congruence|exact (N x H)].
  Qed.

End Pair.
