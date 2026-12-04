From Stdlib Require Import ZArith List Lia.
From SailStdpp Require Import Base State_lifting State_monad.
Require Import ebpf_xdp_types ebpf_xdp.
From Sailspan.production Require Import Ebpf.
Import ListNotations.

Definition offset regs addr := sub_vec addr (register_lookup xdp_packet_base regs).
Definition denied_event p n := {| xdp_observation_kind := Ox"04";
  xdp_observation_offset := p; xdp_observation_width := get_slice_int 8 n 0;
  xdp_observation_value := zeros 64; xdp_observation_map_id := zeros 64;
  xdp_observation_key := zeros 32 |}.
Theorem packet_denied regs mem tags output cs addr n writing input word :
  let s := {| ss_regstate:=regs; ss_memstate:=mem; ss_tagstate:=tags; ss_output:=output |} in
  let p := offset regs addr in
  uint p < uint (register_lookup xdp_packet_extent regs) ->
  (uint (register_lookup xdp_len regs) < uint p + n \/
   uint (register_lookup xdp_packet_extent regs) < uint p + n) ->
  liftState register_accessors (xdp_access addr n writing input word) s cs =
    [(Value (zeros 64), {| ss_regstate:=register_set xdp_event (denied_event p n) regs;
                            ss_memstate:=mem; ss_tagstate:=tags; ss_output:=output |}, cs)].
Proof.
  cbv zeta. intros Hin Hbad. unfold offset in *. unfold xdp_access.
  cbn -[register_lookup register_set uint sub_vec get_slice_int vec_access_dec vec_update_dec].
  apply Z.ltb_lt in Hin. rewrite Hin.
  cbn -[register_lookup register_set uint sub_vec get_slice_int vec_access_dec vec_update_dec].
  destruct (Z.gtb_spec (uint (sub_vec addr (register_lookup xdp_packet_base regs)) + n)
                       (uint (register_lookup xdp_len regs))).
  - destruct writing; destruct regs; reflexivity.
  - cbn -[register_lookup register_set uint sub_vec get_slice_int vec_access_dec vec_update_dec].
    assert (Hext : (uint (sub_vec addr (register_lookup xdp_packet_base regs)) + n >?
                    uint (register_lookup xdp_packet_extent regs)) = true) by (apply Z.gtb_lt; lia).
    rewrite Hext. destruct writing; destruct regs; reflexivity.
Qed.
Print Assumptions packet_denied.

(* Projection at an arbitrary queried byte, including a disjoint byte. *)
Theorem packet_write_byte regs mem tags output cs addr input word q :
  let s := {| ss_regstate:=regs; ss_memstate:=mem; ss_tagstate:=tags; ss_output:=output |} in
  let i := uint (offset regs addr) in
  0 <= i < uint (register_lookup xdp_packet_extent regs) ->
  i < uint (register_lookup xdp_len regs) ->
  i < 8258 -> 0 <= q < 8258 ->
  List.map (fun '(r,st,_) => (r,vec_access_dec (register_lookup xdp_packet (ss_regstate st)) q))
    (liftState register_accessors (xdp_access addr 1 true input word) s cs) =
  [(Value (zeros 64), if Z.eq_dec q i then vector_truncate (shiftr input 0) 8
                        else vec_access_dec (register_lookup xdp_packet regs) q)].
Proof.
  cbv zeta. intros [Hpos Hin] Hlen Hsize Hq. unfold offset in *.
  unfold xdp_access.
  Ltac reduce_access := cbn -[register_lookup register_set uint sub_vec get_slice_int
      vec_access_dec vec_update_dec eq_vec vector_truncate shiftr Z.eq_dec].
  reduce_access. apply Z.ltb_lt in Hin. rewrite Hin. reduce_access.
  repeat match goal with
  | |- context [(?a >? ?b)%Z] => assert ((a >? b)%Z = false) as H by
      (destruct (Z.gtb_spec a b); [apply Z.ltb_lt in Hin; lia|reflexivity]); rewrite H; clear H; reduce_access
  end.
  set (i := uint (sub_vec addr (register_lookup xdp_packet_base regs))) in *.
  replace (0+0)%Z with 0%Z by reflexivity. rewrite Z.add_0_r.
  assert (Hi : ((i >=? 0) && (i <? 8258)) = true)
    by (apply Bool.andb_true_iff; split; [apply Z.geb_le|apply Z.ltb_lt]; lia).
  rewrite Hi.
  lazy -[register_lookup register_set eq_vec vec_access_dec vec_update_dec uint sub_vec get_slice_int vector_truncate shiftr Z.eq_dec i shiftl or_vec xdp_observation_kind zeros zero_extend'].
  match goal with |- context [if eq_vec ?a ?b then _ else _] =>
    destruct (eq_vec a b)
  end; cbn -[register_lookup register_set vec_update_dec vec_access_dec uint sub_vec
               vector_truncate shiftr Z.eq_dec i]; simpl ss_regstate.
  all: repeat first [rewrite irrelevant_register_set by reflexivity | rewrite register_lookup_set].
  all: rewrite vector_slot_update by lia; reflexivity.
Qed.
Print Assumptions packet_write_byte.
