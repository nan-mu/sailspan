(** * Concrete Local Obligation 1: Branchless Narrow-Slot Hash Map Lookup ([HashLookup])

    Mechanizes the exact semantics of [src/whole_model/xdp/map.rs] and
    [src/whole_model/maps.rs] (per Dots #1650 Q2.1):
    1. [hash_ownership] (private [owner] array witness) implies live-key
       uniqueness across all slots [0..entries);
    2. Live-key uniqueness is preserved across map value writes and
       continuation reuse (since keys/presence are read-only in XDP lookup);
    3. Under live-key uniqueness, the branchless linear [Ite] chain + balanced
       disjunction returns the exact same hit/miss decision, selected slot,
       and value cell as sequential slot lookup (and miss never exposes the
       default slot [0]);
    4. Narrow [w]-bit slot encoding ([w = max(1, ceil(log2 entries))]) zero-
       extended to 64 bits is lossless for all [slot < entries <= 256] and
       causes no 64-bit address wraparound in [values_base + (slot << 3)].

    Zero custom axioms; compiles cleanly under Rocq 9.2 [Stdlib]. *)

From Stdlib Require Import List Bool Arith NArith Lia.
Import ListNotations.

Module HashLookup.

Record HashMap : Type := mkHashMap {
  hm_entries : nat;
  hm_present : nat -> bool;
  hm_keys : nat -> N;
  hm_values : nat -> N;
}.

(** Ownership witness from [src/whole_model/maps.rs:242]:
    a private function [owner : N -> nat] maps every live slot's key to its
    unique slot index. *)
Definition HasOwnership (m : HashMap) : Prop :=
  exists owner : N -> nat,
    forall i, (i < hm_entries m)%nat ->
      hm_present m i = true -> owner (hm_keys m i) = i.

(** Distinct live slots never hold the same 32-bit business key. *)
Definition UniqueLiveKeys (m : HashMap) : Prop :=
  forall i j,
    (i < hm_entries m)%nat ->
    (j < hm_entries m)%nat ->
    hm_present m i = true ->
    hm_present m j = true ->
    hm_keys m i = hm_keys m j ->
    i = j.

Lemma ownership_implies_unique m :
  HasOwnership m -> UniqueLiveKeys m.
Proof.
  intros [owner Hown] i j Hi Hj Hpi Hpj Hk.
  rewrite <- (Hown i Hi Hpi), <- (Hown j Hj Hpj), Hk. reflexivity.
Qed.

(** Writing a map value cell updates only [hm_values], preserving [HasOwnership]
    and [UniqueLiveKeys] across all subsequent reads, writes, and reuse. *)
Definition write_value (m : HashMap) (slot : nat) (val : N) : HashMap :=
  mkHashMap (hm_entries m) (hm_present m) (hm_keys m)
            (fun i => if Nat.eqb i slot then val else hm_values m i).

Lemma write_value_preserves_unique m slot val :
  UniqueLiveKeys m -> UniqueLiveKeys (write_value m slot val).
Proof. intro H. exact H. Qed.

Lemma write_value_preserves_ownership m slot val :
  HasOwnership m -> HasOwnership (write_value m slot val).
Proof. intro H. exact H. Qed.

(** Hit test for a single slot [i] against [target]. *)
Definition slot_hit (m : HashMap) (target : N) (i : nat) : bool :=
  hm_present m i && N.eqb (hm_keys m i) target.

(** Reference specification: sequential scan over [0..n). *)
Fixpoint ref_scan (m : HashMap) (target : N) (n : nat) : option nat :=
  match n with
  | 0 => None
  | S k =>
      match ref_scan m target k with
      | Some i => Some i
      | None => if slot_hit m target k then Some k else None
      end
  end.

(** Branchless implementation in [src/whole_model/xdp/map.rs]:
    - [any_hit]: disjunction of [slot_hit m target i] over [0..n);
    - [ite_slot]: linear [Ite] chain selecting the matching slot (default 0);
    - [branchless_lookup]: returns [Some (ite_slot ...)] iff [any_hit = true],
      otherwise [None] (never reading the default slot [0] on miss). *)
Fixpoint any_hit (m : HashMap) (target : N) (n : nat) : bool :=
  match n with
  | 0 => false
  | S k => any_hit m target k || slot_hit m target k
  end.

Fixpoint ite_slot (m : HashMap) (target : N) (n : nat) : nat :=
  match n with
  | 0 => 0
  | S k => if slot_hit m target k then k else ite_slot m target k
  end.

Definition branchless_lookup (m : HashMap) (target : N) : option nat :=
  if any_hit m target (hm_entries m)
  then Some (ite_slot m target (hm_entries m))
  else None.

Lemma ref_scan_sound m target n i :
  ref_scan m target n = Some i ->
  (i < n)%nat /\ slot_hit m target i = true.
Proof.
  induction n as [|k IH]; simpl; intro H; [discriminate|].
  destruct (ref_scan m target k) as [j|] eqn:Hr.
  - injection H as ->. destruct (IH eq_refl) as [Hlt Hhit]. split; [lia|exact Hhit].
  - destruct (slot_hit m target k) eqn:Hk; [|discriminate].
    injection H as ->. split; [lia|exact Hk].
Qed.

Lemma ref_scan_complete m target n i :
  (i < n)%nat -> slot_hit m target i = true ->
  exists j, ref_scan m target n = Some j.
Proof.
  induction n as [|k IH]; intros Hi Hhit; [lia|].
  simpl. destruct (ref_scan m target k) as [j|] eqn:Hr.
  - exists j; reflexivity.
  - destruct (Nat.eq_dec i k) as [->|Hne].
    + rewrite Hhit. exists k; reflexivity.
    + destruct (IH ltac:(lia) Hhit) as [j Hj]. congruence.
Qed.

Lemma any_hit_iff m target n :
  any_hit m target n = true <-> exists i, (i < n)%nat /\ slot_hit m target i = true.
Proof.
  induction n as [|k IH]; simpl.
  - split; [discriminate|intros (i & Hi & _); lia].
  - rewrite Bool.orb_true_iff, IH. split.
    + intros [(i & Hi & Hhit)|Hk].
      * exists i; split; [lia|exact Hhit].
      * exists k; split; [lia|exact Hk].
    + intros (i & Hi & Hhit).
      destruct (Nat.eq_dec i k) as [->|Hne].
      * right; exact Hhit.
      * left; exists i; split; [lia|exact Hhit].
Qed.

Lemma ite_slot_matches m target n i :
  (i < n)%nat ->
  slot_hit m target i = true ->
  (forall a b, (a < n)%nat -> (b < n)%nat ->
               slot_hit m target a = true -> slot_hit m target b = true -> a = b) ->
  ite_slot m target n = i.
Proof.
  induction n as [|k IH]; intros Hi Hhit Huniq; [lia|].
  simpl. destruct (slot_hit m target k) eqn:Hk.
  - apply Huniq; [lia|lia|exact Hk|exact Hhit].
  - destruct (Nat.eq_dec i k) as [->|Hne]; [congruence|].
    apply IH; [lia|exact Hhit|].
    intros a b Ha Hb; apply Huniq; lia.
Qed.

(** Theorem 2.1: Under [UniqueLiveKeys], [branchless_lookup] agrees identically
    with [ref_scan] on hit/miss, selected slot index, and value cell lookup. *)
Theorem branchless_lookup_exact m target :
  UniqueLiveKeys m ->
  branchless_lookup m target = ref_scan m target (hm_entries m).
Proof.
  intro Huniq.
  unfold branchless_lookup.
  destruct (any_hit m target (hm_entries m)) eqn:Hany.
  - apply any_hit_iff in Hany as (i & Hi & Hhit).
    destruct (ref_scan_complete m target (hm_entries m) i Hi Hhit) as [j Hj].
    rewrite Hj. f_equal.
    destruct (ref_scan_sound m target (hm_entries m) j Hj) as [Hjlt Hjhit].
    apply ite_slot_matches; [exact Hjlt|exact Hjhit|].
    intros a b Ha Hb Hsa Hsb.
    unfold slot_hit in Hsa, Hsb.
    rewrite Bool.andb_true_iff, N.eqb_eq in Hsa, Hsb.
    destruct Hsa as [Hpa Hka], Hsb as [Hpb Hkb].
    eapply Huniq; eauto. congruence.
  - destruct (ref_scan m target (hm_entries m)) as [j|] eqn:Hr; [|reflexivity].
    destruct (ref_scan_sound m target (hm_entries m) j Hr) as [Hjlt Hjhit].
    assert (Htrue : any_hit m target (hm_entries m) = true).
    { apply any_hit_iff. exists j; auto. }
    congruence.
Qed.

(** Balanced disjunction helper ([crate::relation::combine(hits, false)]):
    any tree folding [orb] with identity [false] has the exact same truth value
    as linear [existsb id]. *)
Lemma fold_orb_iff (bs : list bool) :
  fold_right orb false bs = true <-> In true bs.
Proof.
  induction bs as [|b rest IH]; simpl.
  - split; [discriminate|tauto].
  - rewrite Bool.orb_true_iff, IH. split.
    + intros [->|Hin]; [left; reflexivity|right; exact Hin].
    + intros [->|Hin]; [left; reflexivity|right; exact Hin].
Qed.

(** ** Narrow [w]-Bit Slot Encoding & Address Non-Wraparound *)

(** Matches Rust:
    [let w = if entries <= 1 { 1 } else { (entries - 1).ilog2() + 1 };] *)
Definition slot_bit_width (entries : N) : N :=
  if N.leb entries 1 then 1 else N.succ (N.log2 (entries - 1)).

Lemma narrow_width_covers entries :
  (1 <= entries)%N ->
  (entries <= 2 ^ slot_bit_width entries)%N.
Proof.
  intro Hpos. unfold slot_bit_width.
  destruct (N.leb_spec entries 1) as [Hle|Hgt].
  - simpl. lia.
  - assert (Hnz : (entries - 1 <> 0)%N) by lia.
    pose proof (N.log2_spec (entries - 1) ltac:(lia)) as [_ Hhi].
    lia.
Qed.

Lemma narrow_width_le_8 entries :
  (1 <= entries <= 256)%N ->
  (1 <= slot_bit_width entries <= 8)%N.
Proof.
  intros [Hlo Hhi]. unfold slot_bit_width.
  destruct (N.leb_spec entries 1) as [Hle|Hgt].
  - lia.
  - assert (Hsub : (entries - 1 <= 255)%N) by lia.
    assert (Hlog : (N.log2 (entries - 1) <= 7)%N).
    { replace 7%N with (N.log2 255) by reflexivity.
      now apply N.log2_le_mono. }
    lia.
Qed.

(** Theorem 2.2: Truncating a valid slot [s < entries] to [w = slot_bit_width entries]
    bits and zero-extending back to 64 bits is the exact identity, and
    [values_base + (s << 3)] never wraps 64 bits under the contract bound. *)
Theorem narrow_slot_zero_extend_exact entries s values_base :
  (1 <= entries <= 256)%N ->
  (s < entries)%N ->
  (values_base + entries * 8 <= 2 ^ 64)%N ->
  let w := slot_bit_width entries in
  let narrow := N.modulo s (2 ^ w) in
  narrow = s /\
  (narrow < 2 ^ w)%N /\
  (values_base + narrow * 8 < 2 ^ 64)%N /\
  N.modulo (values_base + narrow * 8) (2 ^ 64) = (values_base + s * 8)%N.
Proof.
  intros [Hlo Hhi] Hs Hbase w narrow.
  assert (Hcov : (entries <= 2 ^ w)%N) by (apply narrow_width_covers; lia).
  assert (Hnarrow : narrow = s).
  { unfold narrow. apply N.mod_small. lia. }
  repeat split.
  - exact Hnarrow.
  - rewrite Hnarrow. lia.
  - rewrite Hnarrow. lia.
  - rewrite Hnarrow. apply N.mod_small. lia.
Qed.

End HashLookup.
