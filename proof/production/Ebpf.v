From Stdlib Require Import NArith ZArith Lia List.
From SailStdpp Require MachineWord.
From SailStdpp Require Import Base State_lifting State_monad.
Require Import ebpf_xdp_types ebpf_xdp.
From Sailspan Require Import BlockSummary.
Import ListNotations.

(* These identifiers are from the generated full adapter + ISA, including
   the register access hooks. The arithmetic representation is the N-based
   word operation actually used by the block summary evaluator. *)
Theorem upstream_add64 (a b : mword 64) :
  mword_to_N (alu64_add a b) =
  BlockSummary.calc add 64 (mword_to_N a) (mword_to_N b).
Proof.
  unfold alu64_add, to_64bits, to_bits. rewrite get_slice_int_eta.
  change (mword_to_N (@autocast mword 64 64 _
          (@autocast mword 64 64 _ (to_word_idx
           (MachineWord.MachineWord.slice 64 (mword_of_int (len:=64) (uint a + uint b)) 0)))) = BlockSummary.calc add 64 (mword_to_N a) (mword_to_N b)).
  rewrite !autocast_refl. unfold to_word_idx.
  rewrite MachineWord.MachineWord.cast_idx_refl.
  change (Z.to_N (Z.shiftr ((Z.of_N (mword_to_N a) + Z.of_N (mword_to_N b))
                     mod Z.of_N (2 ^ 64)) 0 mod Z.of_N (2 ^ 64)) =
          ((mword_to_N a + mword_to_N b) mod (2 ^ 64))%N).
  rewrite Z.shiftr_0_r, Z.mod_mod by discriminate.
  rewrite <- N2Z.inj_add, <- N2Z.inj_mod, N2Z.id. reflexivity.
Qed.

Theorem upstream_add64_composed (a b c : mword 64) :
  mword_to_N (alu64_add (alu64_add a b) c) =
  BlockSummary.calc add 64 (mword_to_N a)
    (BlockSummary.calc add 64 (mword_to_N b) (mword_to_N c)).
Proof.
  rewrite !upstream_add64. unfold BlockSummary.calc, narrow.
  rewrite N.Div0.add_mod_idemp_l, N.Div0.add_mod_idemp_r, N.add_assoc by discriminate.
  reflexivity.
Qed.

Theorem upstream_emit k o n v (s : sequential_state regstate) cs :
  List.map (fun '(r,st,_) => (r, register_lookup xdp_event (ss_regstate st)))
    (liftState register_accessors (xdp_emit k o n v) s cs) =
  [(Value tt, {| xdp_observation_kind := k; xdp_observation_offset := o;
                 xdp_observation_width := get_slice_int 8 n 0;
                 xdp_observation_value := v; xdp_observation_map_id := zeros 64;
                 xdp_observation_key := zeros 32 |})].
Proof. destruct s as [regs mem tags output]. destruct regs. reflexivity. Qed.

Print Assumptions upstream_add64.
Print Assumptions upstream_add64_composed.
Print Assumptions upstream_emit.

(* Descending Sail vectors number the last list element zero. The abstract
   slot stays in Sail index space on both sides of this representation. *)
Lemma nth_updated {T} (xs : list T) n q (x def : T) :
  (n < length xs)%nat ->
  nth q (list_update xs n x) def =
  if Nat.eq_dec q n then x else nth q xs def.
Proof.
  revert n q. induction xs as [|h xs IH]; intros [|n] [|q] H; simpl in H;
    try lia; unfold list_update; simpl; try reflexivity.
  change (nth q (list_update xs n x) def =
          (if Nat.eq_dec (S q) (S n) then x else nth q xs def)).
  rewrite IH by lia. destruct (Nat.eq_dec q n), (Nat.eq_dec (S q) (S n)); congruence.
Qed.

Lemma vector_slot_update {T} {sz} `{Inhabited T} (v : vec T sz) i q x :
  0 <= i < sz -> 0 <= q < sz ->
  vec_access_dec (vec_update_dec v i x) q =
  if Z.eq_dec q i then x else vec_access_dec v q.
Proof.
  intros Hi Hq. destruct v as [xs Hlen]. unfold vec_update_dec.
  destruct (sumbool_of_bool _) as [valid|invalid].
  - unfold vec_access_dec, access_list_dec. simpl projT1. unfold length_list, update_list_dec.
    rewrite (update_list_inc_length (l:=xs)) by
      (unfold length_list; lia).
    unfold access_list_inc, update_list_dec, update_list_inc, length_list.
    destruct (Z.ltb_spec (Z.of_nat (length xs)-1-q) 0); [lia|].
    rewrite nth_updated by lia.
    destruct (Nat.eq_dec _ _), (Z.eq_dec q i); try reflexivity; lia.
  - apply Bool.andb_false_iff in invalid. destruct invalid as [Hle|Hlt];
      [apply Z.leb_gt in Hle|apply Z.ltb_ge in Hlt]; lia.
Qed.

Definition physical_read regs i :=
  vec_access_dec (register_lookup xdp_regs regs) i.

Theorem adapter_set_then_read i q v (s : sequential_state regstate) cs :
  0 <= i < 32 -> 0 <= q < 32 ->
  List.map (fun '(r,_,_) => r)
    (liftState register_accessors (set_reg i v >> get_reg q) s cs) =
  [Value (if Z.eq_dec q i then v else physical_read (ss_regstate s) q)].
Proof.
  intros Hi Hq. destruct s as [regs mem tags output].
  cbn -[vec_update_dec vec_access_dec Z.eq_dec].
  rewrite register_lookup_set. now rewrite vector_slot_update.
Qed.

Print Assumptions vector_slot_update.
Print Assumptions adapter_set_then_read.
