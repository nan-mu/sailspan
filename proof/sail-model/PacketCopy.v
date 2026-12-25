(** Whole-word and split packet copies on arbitrary legal packet data.
    The PC source and width of each original operation survive in play. *)
From Stdlib Require Import List NArith ZArith Bool Lia.
From SailspanStage1 Require Import SailStep.
From SailspanModel Require Import XdpSail SailArchBridge.
Import ListNotations.
Open Scope N_scope.

(* r2 = ctx->data; r0 = load32(r2); store32(r2 + 4, r0); exit. *)
Definition copy_program pc :=
  match pc with
  | 0 => Some (E.instruction 0x1261 0)
  | 8 => Some (E.instruction 0x2061 0)
  | 16 => Some (E.instruction 0x40263 0)
  | 24 => Some (E.instruction 0x95 0)
  | _ => None
  end.
Definition copy_config := E.config demo_layout 0x8000 copy_program.
Definition copy_image := ebpf_image copy_config 0 ebpf_regs packet_domain.
Definition copy_history v :=
  S.mkHistory [ctx_load 0 0x1261 0; pkt_load 0 8 0x2061 0 v;
               pkt_store 0 16 0x40263 0 4 4 v; done 0 24 0x95 0 v] (S.OutFinish v).

Lemma copy_steps m : 8 <= packet_len m ->
  let f := ebpf_step copy_config in
  let s := E.initial 0 ebpf_regs m in
  let v := packet_value m in
  exists a b c t,
    f s = S.StepNormal [ctx_load 0 0x1261 0] a /\
    f a = S.StepNormal [pkt_load 0 8 0x2061 0 v] b /\
    f b = S.StepNormal [pkt_store 0 16 0x40263 0 4 4 v] c /\
    f c = S.StepFinish [done 0 24 0x95 0 v] v t.
Proof.
  intros L f s x.
  assert (H4 : (packet_len m <? 0 + 4) = false) by (apply N.ltb_ge; lia).
  assert (H8 : (packet_len m <? 4 + 4) = false) by (apply N.ltb_ge; lia).
  set (s1 := next (E.xdp_step copy_config s 0)).
  set (s2 := next (E.write_result s1 2 0 (packet_value m) m [] E.Unbound)).
  exists s1, s2. eexists. eexists. split; [reflexivity|]. split.
  - unfold f, ebpf_step.
    change (E.xdp_step _ s1 _) with
      (E.memory_step copy_config s1 (E.instruction 0x2061 0) 2 2 0 E.MemWord None 0 false).
    unfold E.memory_step. cbn beta iota zeta.
    change (E.check_request _ _ _ _ _ _ _ _) with
      (E.check_request demo_layout s1 E.Packet 0x1000 4 false true false).
    assert (OK : E.check_request demo_layout s1 E.Packet 0x1000 4 false true false =
                 E.checked 0 0 0).
    { unfold E.check_request. change (packet_len (E.mem s1) <? _) with (packet_len m <? 0 + 4).
      rewrite H4. reflexivity. }
    rewrite OK.
    change (E.checked_access _ _ _ _ _ _ _ _ _) with
      (packet_access demo_layout m 0 4 false 0).
    unfold packet_access. rewrite H4. reflexivity.
  - unfold f at 1. unfold ebpf_step at 1.
    change (E.xdp_step _ s2 _) with
      (E.memory_step copy_config s2 (E.instruction 0x40263 0) 3 2 4 E.MemWord
         (Some (E.Register 0)) 0 false).
    unfold E.memory_step. cbn beta iota zeta.
    change (E.check_request _ _ _ _ _ _ _ _) with
      (E.check_request demo_layout s2 E.Packet 0x1004 4 true true false).
    assert (OK : E.check_request demo_layout s2 E.Packet 0x1004 4 true true false =
                 E.checked 0 4 0).
    { unfold E.check_request. change (packet_len (E.mem s2) <? _) with (packet_len m <? 4 + 4).
      rewrite H8. reflexivity. }
    rewrite OK.
    change (E.checked_access _ _ _ _ _ _ _ _ _) with
      (packet_access demo_layout m 4 4 true (E.reg s2 0)).
    unfold packet_access. rewrite H8.
    assert (V : u32 (E.reg s2 0) = x).
    { change (u32 (u64 (u64 (u64 (packet_value m)))) = packet_value m).
      unfold u32, u64, bits. rewrite !N.Div0.mod_mod.
      pose proof (packet_value_bound m) as Hb.
      rewrite (N.mod_small (packet_value m) (2 ^ 64) ltac:(lia)).
      now apply N.mod_small. }
    change (low_bytes 4 (E.reg s2 0)) with (u32 (E.reg s2 0)).
    rewrite V. split; [reflexivity|].
    assert (V' : u32 (u64 (E.reg s2 0)) = x).
    { unfold E.reg, u64, bits. rewrite N.Div0.mod_mod. exact V. }
    rewrite <- V'. reflexivity.
Qed.

Lemma copy_supported m :
  inputs copy_image m -> supported (fire copy_image) 3 (boot copy_image m) = true.
Proof.
  intros (_ & _ & _ & _ & _ & _ & _ & L).
  destruct (copy_steps m L) as (a & b & c & t & Ctx & Load & Store & Exit).
  cbn [copy_image ebpf_image boot fire supported]. now rewrite Ctx, Load, Store, Exit.
Qed.

Theorem copy_play m :
  8 <= packet_len m ->
  play (fixed_arch copy_image) (repeat tt 4) (boot copy_image m) =
    Some (copy_history (packet_value m)).
Proof.
  intro L. destruct (copy_steps m L) as (a & b & c & t & Ctx & Load & Store & Exit).
  cbn [repeat play S.step fixed_arch copy_image ebpf_image fire boot].
  now rewrite Ctx, Load, Store, Exit.
Qed.

(* lw a1,0(a0); lw a0,0(a1); sh a0,4(a1); sh zero/a0,6(a1); ret. *)
Definition high_store (mutated : bool) := if mutated then 0xa59323 else 0x59323.
Definition split_program (mutated : bool) pc :=
  match pc with
  | 0 | 4 => rv32_program pc
  | 8 => Some (V.instruction 0xa59223)
  | 12 => Some (V.instruction (high_store mutated))
  | 16 => Some (V.instruction 0x8067)
  | _ => None
  end.

Definition low_state m :=
  let g := V.bank (loaded_state m) in
  let v := V.reg g 10 in
  let c := V.data_request demo_layout m (V.window 8 0xa59223 4) V.idle
              0x1004 2 (Some v) [(0, 2)] in
  V.state 12 g (with_packet m (vector_write (packet m) 8258 4 2 (low_bytes 2 v)))
              (V.final_port c) (V.frame 0 0 true) 0 false 3.

Lemma first_half m mutated :
  8 <= packet_len m ->
  let f := rv32_step (rv32_config (split_program mutated)) in
  f (loaded_state m) = S.StepNormal
    [pkt_store 1 8 0xa59223 4 4 2 (low_bytes 2 (packet_value m))] (low_state m).
Proof.
  intros L f. unfold f, rv32_step.
  change (V.xdp_step _ (loaded_state m) _) with
    (V.memory_step (rv32_config (split_program mutated)) (loaded_state m) (V.instruction 0xa59223)
       (V.window 8 0xa59223 4) V.idle 11 4 2 [(0, 2)] (Some 10%nat) 0 false).
  unfold V.memory_step. cbn beta iota zeta.
  set (v := V.reg (V.bank (loaded_state m)) 10).
  change (V.data_request _ _ _ _ _ _ _ _) with
    (V.data_request demo_layout m (V.window 8 0xa59223 4) V.idle 0x1004 2 (Some v) [(0, 2)]).
  destruct (V.full_store demo_layout m (V.window 8 0xa59223 4) V.idle 0x1004 2 v
            eq_refl ltac:(reflexivity) eq_refl) as [End Transfer].
  rewrite End, Transfer.
  change (xdp_access _ _ _ _ _ _ _) with (packet_access demo_layout m 4 2 true (low_bytes 2 v)).
  unfold packet_access. rewrite (proj2 (N.ltb_ge (packet_len m) (4 + 2)) ltac:(lia)).
  assert (Low : low_bytes 2 (low_bytes 2 v) = low_bytes 2 (packet_value m)).
  { unfold low_bytes, bits. rewrite N.Div0.mod_mod. unfold v. now rewrite loaded_word. }
  rewrite Low. reflexivity.
Qed.

Lemma second_half m mutated :
  8 <= packet_len m ->
  let f := rv32_step (rv32_config (split_program mutated)) in
  let v := packet_value m in
  exists t r,
    f (low_state m) = S.StepNormal
      [pkt_store 1 12 (high_store mutated) 4 6 2 (if mutated then low_bytes 2 v else 0)] t /\
    f t = S.StepFinish [done 1 16 0x8067 4 v] v r.
Proof.
  intros L f x. unfold f at 1. unfold rv32_step at 1.
  set (w := high_store mutated).
  set (i := if mutated then 10%nat else 0%nat).
  assert (H : V.xdp_step (rv32_config (split_program mutated)) (low_state m) 1 =
    V.memory_step (rv32_config (split_program mutated)) (low_state m) (V.instruction w)
       (V.window 12 w 4) V.idle 11 6 2 [(0, 2)] (Some i) 0 false).
  { destruct mutated; reflexivity. }
  rewrite H. unfold V.memory_step. cbn beta iota zeta.
  set (v := V.reg (V.bank (low_state m)) i).
  set (u := V.mem (low_state m)).
  change (V.data_request _ _ _ _ _ _ _ _) with
    (V.data_request demo_layout u (V.window 12 w 4) V.idle 0x1006 2 (Some v) [(0, 2)]).
  destruct (V.full_store demo_layout u (V.window 12 w 4) V.idle 0x1006 2 v
            eq_refl ltac:(reflexivity) eq_refl) as [End Transfer].
  rewrite End, Transfer.
  change (xdp_access _ _ _ _ _ _ _) with (packet_access demo_layout u 6 2 true (low_bytes 2 v)).
  unfold packet_access. rewrite (proj2 (N.ltb_ge (packet_len u) (6 + 2)) L).
  assert (Low : low_bytes 2 (low_bytes 2 v) = (if mutated then low_bytes 2 x else 0)).
  { unfold low_bytes, bits. rewrite N.Div0.mod_mod.
    unfold v, i. destruct mutated; [|reflexivity].
    change (low_bytes 2 (V.reg (V.bank (loaded_state m)) 10) = low_bytes 2 x).
    now rewrite loaded_word. }
  rewrite Low.
  assert (Val : u32 (V.reg (V.bank (loaded_state m)) 10) = x).
  { rewrite loaded_word. apply N.mod_small, packet_value_bound. }
  destruct mutated; eexists; eexists; split; try reflexivity;
    rewrite <- Val; reflexivity.
Qed.

Definition split_image mutated :=
  rv32_image (rv32_config (split_program mutated)) 0 rv32_regs packet_domain.
Definition split_history mutated v :=
  S.mkHistory [ctx_load 1 0x52583 4; pkt_load 1 4 0x5a503 4 v;
               pkt_store 1 8 0xa59223 4 4 2 (low_bytes 2 v);
               pkt_store 1 12 (high_store mutated) 4 6 2 (if mutated then low_bytes 2 v else 0);
               done 1 16 0x8067 4 v] (S.OutFinish v).

Lemma split_supported mutated m :
  let p := split_image mutated in
  inputs p m -> supported (fire p) 4 (boot p m) = true.
Proof.
  intros p (_ & _ & _ & _ & _ & _ & _ & _ & _ & L).
  change (supported (rv32_step (rv32_config (split_program mutated))) 4
            (V.initial 0 rv32_regs m) = true).
  rewrite (packet_prefix (split_program mutated) m 2 eq_refl eq_refl L).
  destruct (second_half m mutated L) as (t & r & High & Exit).
  cbn [supported]. now rewrite (first_half m mutated L), High, Exit.
Qed.

Theorem split_play mutated m :
  8 <= packet_len m ->
  play (fixed_arch (split_image mutated)) (repeat tt 5) (boot (split_image mutated) m) =
    Some (split_history mutated (packet_value m)).
Proof.
  intro L. destruct (second_half m mutated L) as (t & r & High & Exit).
  cbn [repeat play S.step fixed_arch split_image rv32_image fire boot].
  rewrite (rv32_same_pc (split_program mutated) rv32_program
             (V.initial 0 rv32_regs m) eq_refl), rv32_context_step.
  rewrite (rv32_same_pc (split_program mutated) rv32_program
             (context_loaded m) eq_refl), (rv32_packet_step m L).
  now rewrite (first_half m mutated L), High, Exit.
Qed.

Lemma copy_legal m : legal_memory demo_layout m -> packet_domain m -> inputs copy_image m.
Proof.
  intros H L. repeat first [exact H | exact L | reflexivity | split].
  do 2 eexists. split; reflexivity.
Qed.

Lemma word_legal m : legal_memory demo_layout m -> packet_domain m -> rv32_legal m.
Proof.
  intros H L. repeat first [exact H | exact L | reflexivity | split].
  - eexists. reflexivity.
  - eexists. split; [reflexivity|split; discriminate].
Qed.

Lemma split_legal mutated m :
  legal_memory demo_layout m -> packet_domain m -> inputs (split_image mutated) m.
Proof. apply word_legal. Qed.

Definition copy_closed := close_image copy_image 3
  (ex_intro _ demo_mem (copy_legal _ demo_memory_legal (N.le_refl 8))) copy_supported.
Definition split_closed mutated := close_image (split_image mutated) 4
  (ex_intro _ demo_mem (split_legal mutated _ demo_memory_legal (N.le_refl 8)))
  (split_supported mutated).
