From Stdlib Require Import ZArith List Lia Bool.
From SailStdpp Require Import Base State_lifting State_monad.
Require Import ebpf_xdp_types ebpf_xdp.
From Sailspan.production Require Import Ebpf Packet.
Import ListNotations.

(* K2's write table for one object. New entries precede older entries.
   Addresses and guards share the same valuation as the initial object. *)
Section Table.
Context {Input Byte : Type} {size : Z} `{Inhabited Byte}.
Record entry := store { enabled : Input -> bool; address : Input -> Z;
                        stored : Input -> Byte }.
Fixpoint read_table input (initial : vec Byte size) writes q :=
  match writes with
  | [] => vec_access_dec initial q
  | w :: older =>
      if enabled w input && Z.eqb q (address w input) then stored w input
      else read_table input initial older q
  end.
Fixpoint apply_writes input (initial : vec Byte size) writes :=
  match writes with
  | [] => initial
  | w :: older =>
      let before := apply_writes input initial older in
      if enabled w input then vec_update_dec before (address w input) (stored w input)
      else before
  end.
Definition valid input (w : entry) :=
  enabled w input = true -> 0 <= address w input < size.
Theorem read_table_correct input initial writes q :
  Forall (valid input) writes -> 0 <= q < size ->
  read_table input initial writes q = vec_access_dec (apply_writes input initial writes) q.
Proof.
  intros Hvalid Hq. induction Hvalid as [|w older Hw _ IH]; simpl; auto.
  destruct (enabled w input) eqn:Hg; simpl; [|exact IH].
  rewrite vector_slot_update by (auto; apply Hw; exact Hg).
  destruct (Z.eqb_spec q (address w input)), (Z.eq_dec q (address w input)); congruence.
Qed.
End Table.

(* A legal one-byte XDP write extends any older table representing the
   actual packet. q and the new address may both depend on the input. *)
Theorem packet_extends_table {Input} (u : Input) regs mem tags output cs addr input word q
    (base : vec (mword 8) 8258) older :
  let s := {| ss_regstate:=regs; ss_memstate:=mem; ss_tagstate:=tags; ss_output:=output |} in
  let i := uint (offset regs addr) in
  0 <= i < uint (register_lookup xdp_packet_extent regs) ->
  i < uint (register_lookup xdp_len regs) -> i < 8258 -> 0 <= q < 8258 ->
  (forall j, 0 <= j < 8258 ->
     read_table u base older j = vec_access_dec (register_lookup xdp_packet regs) j) ->
  List.map (fun '(r,st,_) => (r,vec_access_dec (register_lookup xdp_packet (ss_regstate st)) q))
    (liftState register_accessors (xdp_access addr 1 true input word) s cs) =
  [(Value (zeros 64), read_table u base
    (store (fun _ => true) (fun _ => i) (fun _ => vector_truncate (shiftr input 0) 8) :: older) q)].
Proof.
  cbv zeta. intros Hi Hl Hs Hq Hprevious.
  rewrite packet_write_byte by assumption. cbn [read_table enabled address stored andb].
  rewrite Hprevious by assumption. destruct (Z.eqb_spec q (uint (offset regs addr))),
    (Z.eq_dec q (uint (offset regs addr))); congruence.
Qed.
Print Assumptions read_table_correct.
Print Assumptions packet_extends_table.

(* A later conditional symbolic write either shadows the fixed write,
   reaches another byte, or leaves both bytes at their preceding versions. *)
Example mixed_alias (on : bool) (i q : Z) (initial : vec (mword 8) 8258) :
  read_table (on,i) initial
    [store (@fst bool Z) (@snd bool Z) (fun _ => (Ox"bb" : mword 8));
     store (fun _ => true) (fun _ => 3) (fun _ => (Ox"aa" : mword 8))] q =
  if on && Z.eqb q i then (Ox"bb")
  else if Z.eqb q 3 then (Ox"aa") else vec_access_dec initial q.
Proof. reflexivity. Qed.

(* Reads use the same table as writes, including reads falling back to an
   arbitrary input byte. A successful packet read changes no Sail state. *)
Theorem packet_read_from_table {Input} (u : Input) regs mem tags output cs addr input word
    (base : vec (mword 8) 8258) writes :
  let s := {| ss_regstate:=regs; ss_memstate:=mem; ss_tagstate:=tags; ss_output:=output |} in
  let i := uint (offset regs addr) in
  0 <= i < uint (register_lookup xdp_packet_extent regs) ->
  i < uint (register_lookup xdp_len regs) -> i < 8258 ->
  (forall j, 0 <= j < 8258 ->
     read_table u base writes j = vec_access_dec (register_lookup xdp_packet regs) j) ->
  liftState register_accessors (xdp_access addr 1 false input word) s cs =
  [(Value (or_vec (zeros 64) (shiftl (zero_extend' 64 (read_table u base writes i)) 0)), s, cs)].
Proof.
  cbv zeta. intros [Hpos Hin] Hlen Hsize Htable. unfold offset in *.
  unfold xdp_access.
  Ltac simplify_read := cbn -[register_lookup uint sub_vec vec_access_dec get_slice_int
     shiftl zero_extend' or_vec zeros].
  simplify_read. apply Z.ltb_lt in Hin. rewrite Hin. simplify_read.
  repeat match goal with
  | |- context [(?a >? ?b)%Z] => assert ((a >? b)%Z = false) as H by
      (destruct (Z.gtb_spec a b); [apply Z.ltb_lt in Hin; lia|reflexivity]);
      rewrite H; clear H; simplify_read
  end.
  set (i := uint (sub_vec addr (register_lookup xdp_packet_base regs))) in *.
  replace (0+0)%Z with 0%Z by reflexivity. repeat rewrite Z.add_0_r.
  assert (Hi : ((i >=? 0) && (i <? 8258)) = true)
    by (apply Bool.andb_true_iff; split; [apply Z.geb_le|apply Z.ltb_lt]; lia).
  rewrite Hi, Htable by lia. reflexivity.
Qed.
Print Assumptions packet_read_from_table.
