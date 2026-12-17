(** * Concrete Local Obligation 1: Branchless Hash Lookup & Narrow Slot ([HashLookup])

    Faithfully mechanizes [src/whole_model/xdp/map.rs:44-97] and
    [src/relation.rs:24-37]:
    1. [hash_ownership] invariant => distinct live keys ([ownership_implies_unique])
       and preservation under value-only map writes ([write_value_preserves_unique]);
    2. Exact Rust [lookup] pipeline:
       - skipping statically-[false] candidates ([filter_false_candidates]),
       - first-candidate direct slot initialization ([first = true => slot_w := i]),
       - subsequent linear [Ite] updates,
       - pairwise balanced OR reduction ([balanced_orb], matching
         [crate::relation::combine(hits, false)] in [src/relation.rs:24-37]),
       - narrow [w]-bit zero-extension ([ext(narrow, 64 - w)]) and 64-bit
         non-wraparound pointer construction ([values_base + slot * 8]);
    3. Explicit memory-access trace ([HashAccessTrace]) proving that on a miss,
       the lookup emits [AccessNone] and NEVER reads [values_base + 0].

    Zero custom axioms; compiles cleanly under Rocq 9.2 [Stdlib]. *)

From Stdlib Require Import List Bool Arith NArith Lia.
Import ListNotations.

Module HashLookup.

Record MapState : Type := mkMapState {
  map_entries : nat;
  map_present : nat -> bool;
  map_keys : nat -> N;
  map_values : nat -> N;
  map_owner : N -> nat;
}.

(** Initial [hash_ownership] invariant from [src/whole_model/xdp/maps.rs]:
    every present slot [i < entries] is owned by its key [map_keys i]. *)
Definition hash_ownership (m : MapState) : Prop :=
  forall i, (i < map_entries m)%nat ->
    map_present m i = true ->
    map_owner m (map_keys m i) = i.

Definition live_key_unique (m : MapState) : Prop :=
  forall i j,
    (i < map_entries m)%nat ->
    (j < map_entries m)%nat ->
    map_present m i = true ->
    map_present m j = true ->
    map_keys m i = map_keys m j ->
    i = j.

Theorem ownership_implies_unique (m : MapState) :
  hash_ownership m -> live_key_unique m.
Proof.
  intros Hown i j Hi Hj Hpi Hpj Hk.
  rewrite <- (Hown i Hi Hpi), <- (Hown j Hj Hpj), Hk.
  reflexivity.
Qed.

Definition write_value (m : MapState) (slot : nat) (val : N) : MapState :=
  mkMapState
    (map_entries m)
    (map_present m)
    (map_keys m)
    (fun s => if Nat.eqb s slot then val else map_values m s)
    (map_owner m).

Lemma write_value_preserves_ownership (m : MapState) slot val :
  hash_ownership m -> hash_ownership (write_value m slot val).
Proof. intros Hown i Hi Hpi. apply Hown; assumption. Qed.

Lemma write_value_preserves_unique (m : MapState) slot val :
  live_key_unique m -> live_key_unique (write_value m slot val).
Proof. intros Huniq i j Hi Hj Hpi Hpj Hk. apply Huniq; assumption. Qed.

(** Hit predicate for slot [i] and query [key]. *)
Definition hit_at (m : MapState) (key : N) (i : nat) : bool :=
  map_present m i && N.eqb (map_keys m i) key.

(** Reference sequential linear scan over slots [0 .. n-1]. *)
Fixpoint seq_lookup_aux (m : MapState) (key : N) (i fuel : nat) : option nat :=
  match fuel with
  | 0 => None
  | S fuel' =>
      if hit_at m key i then Some i
      else seq_lookup_aux m key (S i) fuel'
  end.

Definition seq_lookup (m : MapState) (key : N) : option nat :=
  seq_lookup_aux m key 0 (map_entries m).

Lemma seq_lookup_aux_some m key i fuel s :
  seq_lookup_aux m key i fuel = Some s ->
  (i <= s < i + fuel)%nat /\ hit_at m key s = true.
Proof.
  revert i. induction fuel as [|k IH]; intros i H; simpl in H; [discriminate|].
  destruct (hit_at m key i) eqn:Hh.
  - injection H as <-. split; [lia | exact Hh].
  - apply IH in H as [Hrng Hhit]. split; [lia | exact Hhit].
Qed.

Lemma seq_lookup_aux_none m key i fuel :
  seq_lookup_aux m key i fuel = None ->
  forall s, (i <= s < i + fuel)%nat -> hit_at m key s = false.
Proof.
  revert i. induction fuel as [|k IH]; intros i H s Hrng; simpl in H; [lia|].
  destruct (hit_at m key i) eqn:Hh; [discriminate|].
  destruct (Nat.eq_dec s i) as [-> | Hneq].
  - exact Hh.
  - apply (IH (S i) H s). lia.
Qed.

(** ** Exact Pairwise Balanced OR Reduction ([src/relation.rs:24-37]) *)

Fixpoint combine_or_pass (bs : list bool) : list bool :=
  match bs with
  | [] => []
  | [a] => [a]
  | a :: b :: rest => (a || b) :: combine_or_pass rest
  end.

Lemma combine_or_pass_props :
  forall n bs, (length bs <= n)%nat ->
    (length (combine_or_pass bs) <= length bs)%nat /\
    ((2 <= length bs)%nat -> (length (combine_or_pass bs) < length bs)%nat) /\
    (In true (combine_or_pass bs) <-> In true bs).
Proof.
  induction n as [|n IH]; intros bs Hlen.
  - destruct bs; simpl in *; [repeat split; lia | lia].
  - destruct bs as [|a [|b rest]]; simpl in *.
    + repeat split; try lia; tauto.
    + repeat split; try lia; tauto.
    + destruct (IH rest ltac:(lia)) as (Hle & _ & Hin).
      repeat split; try lia.
      * intros [Hab | Hrest].
        -- apply Bool.orb_true_iff in Hab as [-> | ->]; auto.
        -- apply Hin in Hrest. auto.
      * intros [-> | [-> | Hrest]].
        -- left. reflexivity.
        -- left. apply Bool.orb_true_r.
        -- right. apply Hin. exact Hrest.
Qed.

(** Bounded pairwise halving matching [crate::relation::combine(hits, false)]. *)
Fixpoint balanced_orb_fuel (fuel : nat) (bs : list bool) : bool :=
  match fuel, bs with
  | _, [] => false
  | _, [a] => a
  | 0, _ => fold_left orb bs false
  | S fuel', _ => balanced_orb_fuel fuel' (combine_or_pass bs)
  end.

Definition balanced_orb (bs : list bool) : bool :=
  balanced_orb_fuel (length bs) bs.

Lemma fold_orb_iff_aux acc bs :
  fold_left orb bs acc = true <-> acc = true \/ In true bs.
Proof.
  revert acc. induction bs as [|b rest IH]; intro acc; simpl.
  - split; [intro H; left; exact H | intros [H|[]]; exact H].
  - rewrite IH, Bool.orb_true_iff.
    split; [intros [[H|H]|H]; [left; exact H | right; left; exact H | right; right; exact H]
           |intros [H|[H|H]]; [left; left; exact H | left; right; exact H | right; exact H]].
Qed.

Theorem balanced_orb_iff bs :
  balanced_orb bs = true <-> In true bs.
Proof.
  unfold balanced_orb.
  assert (Hgen : forall fuel xs, balanced_orb_fuel fuel xs = true <-> In true xs).
  { induction fuel as [|k IH]; intros xs; destruct xs as [|a [|b rest]]; simpl.
    - split; [discriminate | intros []].
    - split; [intros ->; left; reflexivity | intros [<- | []]; reflexivity].
    - rewrite fold_orb_iff_aux. simpl. rewrite Bool.orb_true_iff. tauto.
    - split; [discriminate | intros []].
    - split; [intros ->; left; reflexivity | intros [<- | []]; reflexivity].
    - change ((a || b) :: combine_or_pass rest) with (combine_or_pass (a :: b :: rest)).
      rewrite IH.
      destruct (combine_or_pass_props (length (a :: b :: rest)) (a :: b :: rest) (Nat.le_refl _))
        as (_ & _ & Hpass).
      exact Hpass. }
  apply Hgen.
Qed.

(** ** Exact Rust Loop in [xdp/map.rs:62-94]

    1. Build candidate list [(i, hit_at m key i)] for [i = 0 .. entries - 1];
    2. Skip candidates known to be statically [false] (modeled by an arbitrary
       sound static filter [skip_false : nat -> bool] satisfying
       [skip_false i = true -> hit_at m key i = false]);
    3. Fold candidates with [first = true] initializing [slot := i] directly,
       and subsequent candidates updating [slot := if hit then i else slot];
    4. Reduce the kept hit flags using [balanced_orb];
    5. Narrow [slot] to [w] bits and zero-extend to 64 bits ONLY when
       [balanced_orb hits = true]; return [None] (and [AccessNone]) otherwise. *)

Record Cand : Type := mkCand {
  cand_idx : nat;
  cand_hit : bool;
}.

Definition build_candidates (m : MapState) (key : N) (skip_false : nat -> bool) : list Cand :=
  flat_map
    (fun i => if skip_false i then [] else [mkCand i (hit_at m key i)])
    (seq 0 (map_entries m)).

(** Exact fold matching [if first { slot = i; first = false } else { slot = Ite(hit, i, slot) }]. *)
Fixpoint fold_slot_after_first (acc : nat) (cs : list Cand) : nat :=
  match cs with
  | [] => acc
  | c :: rest =>
      let next := if cand_hit c then cand_idx c else acc in
      fold_slot_after_first next rest
  end.

Definition first_candidate_slot (cs : list Cand) : option (bool * nat) :=
  match cs with
  | [] => None
  | c0 :: rest =>
      let any := balanced_orb (map cand_hit (c0 :: rest)) in
      let slot := fold_slot_after_first (cand_idx c0) rest in
      Some (any, slot)
  end.

(** Helper: if a list [cs] has at most one [cand_hit = true] element, then:
    - if [c] is that unique hit in [cs], [fold_slot_after_first acc cs = cand_idx c];
    - if [cs] has no hits, [fold_slot_after_first acc cs = acc]. *)
Lemma fold_slot_no_hits acc cs :
  (forall c, In c cs -> cand_hit c = false) ->
  fold_slot_after_first acc cs = acc.
Proof.
  revert acc. induction cs as [|c rest IH]; intros acc Hnone; simpl.
  - reflexivity.
  - rewrite (Hnone c (or_introl eq_refl)).
    apply IH. intros x Hx. apply Hnone. right; exact Hx.
Qed.

Lemma fold_slot_unique_hit acc cs target :
  In target cs ->
  cand_hit target = true ->
  (forall c, In c cs -> cand_hit c = true -> cand_idx c = cand_idx target) ->
  fold_slot_after_first acc cs = cand_idx target.
Proof.
  revert acc target. induction cs as [|c rest IH]; intros acc target Hin Hhit Huniq; simpl in *.
  - contradiction.
  - destruct Hin as [<- | Hrest].
    + rewrite Hhit.
      destruct (existsb cand_hit rest) eqn:Hex.
      * apply existsb_exists in Hex as (c' & Hc' & Hh').
        rewrite (IH (cand_idx c) c' Hc' Hh').
        -- apply Huniq; [right; exact Hc' | exact Hh'].
        -- intros x Hx Hhx.
           transitivity (cand_idx c); [apply Huniq; [right; exact Hx | exact Hhx]|].
           symmetry. apply Huniq; [right; exact Hc' | exact Hh'].
      * apply fold_slot_no_hits. intros x Hx.
        destruct (cand_hit x) eqn:Hhx; [|reflexivity].
        assert (Htrue : existsb cand_hit rest = true).
        { apply existsb_exists. exists x; split; assumption. }
        congruence.
    + apply (IH _ target); [exact Hrest | exact Hhit |].
      intros x Hx Hhx. apply Huniq; [right; exact Hx | exact Hhx].
Qed.

(** Narrow [w]-bit slot width computation matching [xdp/map.rs:57-61]. *)
Definition narrow_width (entries : N) : N :=
  if N.leb entries 1 then 1%N else (N.log2 (entries - 1) + 1)%N.

Lemma narrow_width_covers entries slot :
  (1 <= entries)%N ->
  (slot < entries)%N ->
  (slot < 2 ^ narrow_width entries)%N.
Proof.
  intros Hge Hlt. unfold narrow_width.
  destruct (N.leb entries 1) eqn:Hle.
  - apply N.leb_le in Hle. simpl. lia.
  - apply N.leb_gt in Hle.
    assert (Hpos : (entries - 1 > 0)%N) by lia.
    pose proof (N.log2_spec (entries - 1) ltac:(lia)) as [_ Hhi].
    assert (Hpow : (2 ^ (N.log2 (entries - 1) + 1) = 2 * 2 ^ N.log2 (entries - 1))%N).
    { rewrite N.pow_add_r, N.pow_1_r. lia. }
    assert (Hbound : (entries - 1 < 2 ^ (N.log2 (entries - 1) + 1))%N).
    { rewrite N.pow_succ_r' in Hhi. rewrite Hpow. exact Hhi. }
    lia.
Qed.

Lemma narrow_width_le_8 entries :
  (entries <= 256)%N ->
  (narrow_width entries <= 8)%N.
Proof.
  intro Hle. unfold narrow_width.
  destruct (N.leb entries 1) eqn:H1; [lia|].
  apply N.leb_gt in H1.
  assert (Hlog : (N.log2 (entries - 1) <= N.log2 255)%N).
  { apply N.log2_le_mono. lia. }
  simpl in Hlog. lia.
Qed.

Definition narrow_and_zext64 (w slot : N) : N :=
  N.modulo (N.modulo slot (2 ^ w)) (2 ^ 64).

(** Explicit memory-access trace modeling value-array dereference gating
    (proving miss NEVER reads [values_base + 0]). *)
Inductive HashAccessTrace : Type :=
| AccessNone : HashAccessTrace
| AccessValueAt (addr64 : N) : HashAccessTrace.

Definition rust_hash_lookup
    (m : MapState) (key : N) (skip_false : nat -> bool) (values_base : N)
    : option N * HashAccessTrace :=
  let entries_N := N.of_nat (map_entries m) in
  let w := narrow_width entries_N in
  let cs := build_candidates m key skip_false in
  match first_candidate_slot cs with
  | None => (None, AccessNone)
  | Some (false, _) => (None, AccessNone)
  | Some (true, slot) =>
      let slot64 := narrow_and_zext64 w (N.of_nat slot) in
      let ptr := N.modulo (values_base + slot64 * 8) (2 ^ 64) in
      (Some slot64, AccessValueAt ptr)
  end.

Definition ref_hash_lookup (m : MapState) (key : N) (values_base : N)
    : option N * HashAccessTrace :=
  match seq_lookup m key with
  | None => (None, AccessNone)
  | Some slot =>
      let ptr := (values_base + N.of_nat slot * 8)%N in
      (Some (N.of_nat slot), AccessValueAt ptr)
  end.

Lemma build_candidates_in m key skip_false c :
  In c (build_candidates m key skip_false) <->
  (cand_idx c < map_entries m)%nat /\
  skip_false (cand_idx c) = false /\
  cand_hit c = hit_at m key (cand_idx c).
Proof.
  unfold build_candidates.
  rewrite in_flat_map.
  split.
  - intros (i & Hi & Hc).
    apply in_seq in Hi.
    destruct (skip_false i) eqn:Hsk; [contradiction|].
    destruct Hc as [<- | []]; simpl.
    split; [lia | split; [exact Hsk | reflexivity]].
  - intros (Hlt & Hsk & Hhit).
    exists (cand_idx c).
    split; [apply in_seq; lia|].
    rewrite Hsk. left. destruct c; simpl in *; congruence.
Qed.

(** Theorem 1.1 (Exact Refinement of Full Rust [xdp/map.rs] Pipeline + No Miss Slot-0 Read):
    Under [hash_ownership], any sound static false-skipping filter [skip_false],
    [entries <= 256], and 64-bit pointer non-wraparound:
    1. [rust_hash_lookup] returns the exact same [option N] slot AND exact same
       [HashAccessTrace] (including 64-bit value pointer) as [ref_hash_lookup];
    2. On a miss, [rust_hash_lookup] returns [(None, AccessNone)] and NEVER
       constructs or reads [values_base + 0]. *)
Theorem rust_hash_lookup_exact m key skip_false values_base :
  hash_ownership m ->
  (forall i, skip_false i = true -> hit_at m key i = false) ->
  (map_entries m <= 256)%nat ->
  (values_base + N.of_nat (map_entries m) * 8 < 2 ^ 64)%N ->
  rust_hash_lookup m key skip_false values_base =
  ref_hash_lookup m key values_base.
Proof.
  intros Hown Hskip Hcap Hbase.
  pose proof (ownership_implies_unique m Hown) as Huniq.
  unfold rust_hash_lookup, ref_hash_lookup.
  remember (build_candidates m key skip_false) as cs eqn:Hcs.
  destruct (seq_lookup m key) as [s|] eqn:Hseq.
  - (* Hit case: unique slot [s < map_entries m] with [hit_at m key s = true] *)
    unfold seq_lookup in Hseq.
    apply seq_lookup_aux_some in Hseq as [Hs_rng Hs_hit].
    assert (Hs_lt : (s < map_entries m)%nat) by lia.
    assert (Hs_not_skip : skip_false s = false).
    { destruct (skip_false s) eqn:Hsk; [|reflexivity].
      pose proof (Hskip s Hsk). congruence. }
    assert (Hs_in : In (mkCand s true) cs).
    { rewrite Hcs, build_candidates_in. simpl.
      split; [exact Hs_lt | split; [exact Hs_not_skip | symmetry; exact Hs_hit]]. }
    assert (Hcand_uniq : forall c, In c cs -> cand_hit c = true -> cand_idx c = s).
    { intros c Hcin Hchit.
      rewrite Hcs, build_candidates_in in Hcin.
      destruct Hcin as (Hclt & _ & Hce).
      rewrite Hchit in Hce.
      unfold hit_at in Hce, Hs_hit.
      symmetry in Hce.
      rewrite Bool.andb_true_iff, N.eqb_eq in Hce, Hs_hit.
      destruct Hce as [Hcp Hck], Hs_hit as [Hsp Hsk].
      eapply Huniq; eauto; congruence. }
    destruct cs as [|c0 rest] eqn:Hcs_struct; [contradiction|].
    simpl.
    assert (Hany : balanced_orb (cand_hit c0 :: map cand_hit rest) = true).
    { rewrite balanced_orb_iff.
      change (cand_hit c0 :: map cand_hit rest) with (map cand_hit (c0 :: rest)).
      apply in_map_iff. exists (mkCand s true). split; [reflexivity | exact Hs_in]. }
    rewrite Hany.
    assert (Hslot_eq : fold_slot_after_first (cand_idx c0) rest = s).
    { destruct Hs_in as [Heq | Hrest].
      - (* [c0 = mkCand s true], so [rest] has no other hit *)
        subst c0; simpl.
        destruct (existsb cand_hit rest) eqn:Hex.
        + apply existsb_exists in Hex as (c' & Hc' & Hh').
          pose proof (Hcand_uniq c' (or_intror Hc') Hh') as Hc'idx.
          rewrite (fold_slot_unique_hit s rest c' Hc' Hh').
          * exact Hc'idx.
          * intros x Hx Hhx.
            rewrite (Hcand_uniq x (or_intror Hx) Hhx), Hc'idx. reflexivity.
        + apply fold_slot_no_hits. intros x Hx.
          destruct (cand_hit x) eqn:Hhx; [|reflexivity].
          assert (Htrue : existsb cand_hit rest = true)
            by (apply existsb_exists; exists x; split; assumption).
          congruence.
      - apply (fold_slot_unique_hit (cand_idx c0) rest (mkCand s true) Hrest eq_refl).
        intros x Hx Hhx. simpl. apply Hcand_uniq; [right; exact Hx | exact Hhx]. }
    rewrite Hslot_eq.
    assert (Hw_cov : (N.of_nat s < 2 ^ narrow_width (N.of_nat (map_entries m)))%N).
    { apply narrow_width_covers; lia. }
    assert (Hw_le8 : (narrow_width (N.of_nat (map_entries m)) <= 8)%N).
    { apply narrow_width_le_8; lia. }
    cbv zeta; unfold narrow_and_zext64.
    rewrite (N.mod_small (N.of_nat s) (2 ^ narrow_width (N.of_nat (map_entries m))) Hw_cov).
    assert (Hs64 : (N.of_nat s < 2 ^ 64)%N).
    { assert (H28 : (2 ^ 8 < 2 ^ 64)%N) by reflexivity.
      assert (Hpow : (2 ^ narrow_width (N.of_nat (map_entries m)) <= 2 ^ 8)%N).
      { apply N.pow_le_mono_r; lia. }
      lia. }
    rewrite (N.mod_small (N.of_nat s) (2 ^ 64) Hs64).
    rewrite N.mod_small by (change 18446744073709551616%N with (2 ^ 64)%N; lia).
    reflexivity.
  - (* Miss case: no slot hits => [balanced_orb = false] => [(None, AccessNone)] *)
    unfold seq_lookup in Hseq.
    pose proof (seq_lookup_aux_none m key 0 (map_entries m) Hseq) as Hnone.
    destruct cs as [|c0 rest] eqn:Hcs_struct; [reflexivity|].
    simpl.
    destruct (balanced_orb (cand_hit c0 :: map cand_hit rest)) eqn:Hany; [|reflexivity].
    apply balanced_orb_iff in Hany.
    change (cand_hit c0 :: map cand_hit rest) with (map cand_hit (c0 :: rest)) in Hany.
    apply in_map_iff in Hany as (c & Hchit & Hcin).
    rewrite Hcs, build_candidates_in in Hcin.
    destruct Hcin as (Hclt & _ & Hce).
    pose proof (Hnone (cand_idx c) ltac:(lia)) as Hfalse.
    congruence.
Qed.

Corollary rust_hash_lookup_miss_no_slot0_read m key skip_false values_base :
  hash_ownership m ->
  (forall i, skip_false i = true -> hit_at m key i = false) ->
  (map_entries m <= 256)%nat ->
  (values_base + N.of_nat (map_entries m) * 8 < 2 ^ 64)%N ->
  seq_lookup m key = None ->
  rust_hash_lookup m key skip_false values_base = (None, AccessNone).
Proof.
  intros Hown Hskip Hcap Hbase Hmiss.
  rewrite (rust_hash_lookup_exact m key skip_false values_base Hown Hskip Hcap Hbase).
  unfold ref_hash_lookup. rewrite Hmiss. reflexivity.
Qed.

End HashLookup.
