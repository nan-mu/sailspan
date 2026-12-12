From Stdlib Require Import List ZArith.
From SailStdpp Require Import Base State_lifting State_monad.
Require Import ebpf_xdp_types ebpf_xdp.
Import ListNotations.

(* A checked image provides one 64-bit word at each aligned byte PC.
   Missing fetches and failed initialization remain visible in the result. *)
Definition image_fetch (image : list (mword 64)) (pc : mword 64) :=
  if Z.eqb (uint pc mod 8) 0
  then nth_error image (Z.to_nat (uint pc / 8))
  else None.

Definition fields e :=
  (uint (xdp_observation_kind e), uint (xdp_observation_offset e),
   uint (xdp_observation_width e), uint (xdp_observation_value e),
   uint (xdp_observation_map_id e), uint (xdp_observation_key e)).

Definition fetch_step (image : list (mword 64)) : M (option ((Z*Z*Z*Z*Z*Z) * (Z*Z*Z*Z*Z*Z))) :=
  read_reg xdp_pc >>= fun pc =>
  match image_fetch image pc with
  | None => returnM None
  | Some word =>
      let extra := nth (S (Z.to_nat (uint pc / 8))) image (zeros 64) in
      xdp_step (Ox"00") word extra >>
      read_reg xdp_event >>= fun first =>
      read_reg xdp_event2 >>= fun second =>
      returnM (Some (fields first, fields second))
  end.

Definition fetch_pair image :=
  xdp_initialize_ebpf (Ox"00") >>= fun ready =>
  if ready then
    fetch_step image >>= fun first =>
    fetch_step image >>= fun second =>
    returnM (Some (first, second))
  else returnM None.

Definition drop_image : list (mword 64) :=
  [Ox"00000001000000b4"; Ox"0000000000000095"].

Definition entry_state regs (gprs : Z -> mword 64) :=
  register_set xdp_pc (zeros 64)
    (register_set ebpf_observe_gprs false (register_set ebpf_dirty_gprs (zeros 16)
      (register_set xdp_regs (vec_init_fn 32 gprs) regs))).

Definition objects regs :=
  (register_lookup xdp_packet regs, register_lookup xdp_len regs,
   register_lookup xdp_ctx_extra regs, register_lookup xdp_map_present regs,
   register_lookup xdp_map_keys regs, register_lookup xdp_map_values regs,
   register_lookup xdp_stack regs, register_lookup xdp_rodata regs).

Definition projected image regs gprs mem tags output cs :=
  let s := {| ss_regstate := entry_state regs gprs; ss_memstate := mem;
              ss_tagstate := tags; ss_output := output |} in
  List.map (fun '(r,st,c) => ((r, objects (ss_regstate st)),c))
    (liftState register_accessors (fetch_pair image) s cs).

Definition returns_constant (image : list (mword 64)) (action : Z) : Prop :=
  forall regs gprs mem tags output cs,
  let idle := (0,0,0,0,0,0)%Z in
  let exit_event := (1,0,0,action,0,0)%Z in
  projected image regs gprs mem tags output cs =
  [((Value (Some (Some (idle,idle), Some (exit_event,idle))), objects regs), cs)].

Theorem drop_fetch_pair : returns_constant drop_image 1.
Proof. intros regs gprs mem tags output cs. destruct regs. vm_compute. reflexivity. Qed.
Print Assumptions drop_fetch_pair.

(* The sites need only share the named entry objects. Each side retains
   its own general registers, memory, tag state, output and choice source. *)
Theorem same_return_projection left right action :
  returns_constant left action -> returns_constant right action ->
  forall l gl ml tl ol cl r gr mr tr or_ cr, objects l = objects r ->
  List.map fst (projected left l gl ml tl ol cl) =
  List.map fst (projected right r gr mr tr or_ cr).
Proof.
  intros Hl Hr l gl ml tl ol cl r gr mr tr or_ cr Hobj.
  rewrite Hl,Hr. simpl. now rewrite Hobj.
Qed.
Print Assumptions same_return_projection.
