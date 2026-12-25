(** Single-function eBPF adapter.  The decoder supplies a tagged instruction,
    the arrival supplies an operand binding, and this step checks the binding
    before committing any register or memory update. *)
From Stdlib Require Import List Bool NArith ZArith Lia.
From SailspanStage1 Require Import HashLookup.
From SailspanModel Require Import XdpSail.
Import ListNotations HashLookup.
Open Scope N_scope.

Inductive Size := MemByte | MemHalf | MemWord | MemDouble.
Definition bytes sz :=
  match sz with MemByte => 1 | MemHalf => 2 | MemWord => 4 | MemDouble => 8 end.

(* Object zero grants no memory authority.  A map binding names the pointer
   and business key carried by this operand; it need not be the newest one. *)
Inductive Binding :=
| Unbound | Packet | ContextBytes | Stack | Rodata
| MapValue (ptr key : N) | LastLookup.
Definition object_tag b :=
  match b with
  | Unbound => 0 | Packet => 1 | ContextBytes => 2 | Stack => 3
  | Rodata => 4 | MapValue _ _ | LastLookup => 5
  end.
Definition bound_ptr m b := match b with MapValue p _ => p | _ => last_ptr m end.
Definition bound_key m b := match b with MapValue _ k => k | _ => last_key m end.

Record State := state {
  pc : N; regs : Bank; dirty : N; mem : Memory;
  key_witness : option N; redirected : bool
}.
Definition reg s i := u64 (regs s i).
Definition dirty_read s i := N.testbit (dirty s) (N.of_nat i).
Definition load_pc s := u64 (pc s) / 8.
Definition save_pc slot := u64 (8 * slot).
Definition save_bank s (r : Bank) : Bank :=
  fun i => if Nat.leb i 10 then u64 (r i) else regs s i.
Definition initial addr r m := state addr r 0x03fd m None false.
Definition can_initialize isa addr := (isa =? 0) && (addr mod 8 =? 0).

Definition check_address (invalid : bool) (address : Z) : N :=
  if invalid then 0x11
  else if ((address <? 0) || (2 ^ 64 <=? address))%Z then 0x27 else 0.

(* Status and interval written before a possible throw. *)
Record Check := checked { reason : N; relative : N; failed_width : N }.
Definition check_request l s b addr n (writing supported invalid : bool) :=
  let m := mem s in
  if invalid then checked 0x11 0 0
  else if negb (supported && width_ok n) then checked 0x20 0 0
  else match b with
  | Packet =>
      let p := sub64 addr (packet_base l) in
      if packet_extent l <=? p then checked 0x22 p 0
      else if (packet_len m <? p + n) || (packet_extent l <? p + n)
           then checked 4 p n else checked 0 p 0
  | ContextBytes =>
      let c := sub64 addr (ctx_base l) in
      checked (if (16 <? c + n) || (writing && (c <? 8)) then 0x23 else 0) c 0
  | Stack =>
      let i := sub64 addr (stack_base l) in
      let off := sub64 addr (stack_top l) in
      if negb (reg s 10 =? stack_top l) || (i <? 512) || (1024 <? i + n)
      then checked 0x24 off 0
      else if negb writing && check_stack l && negb (stack_can_read (initialized m) 512 i n)
           then checked 10 off n else checked 0 off 0
  | Rodata =>
      let ro := sub64 addr (ro_base l) in
      checked (if writing || (ro_len l <? ro + n) then 0x25 else 0) ro 0
  | MapValue _ _ | LastLookup =>
      let ptr := bound_ptr m b in
      let slot := sub64 ptr (values_base l) in
      let off := sub64 addr ptr in
      if (map_base l =? 0) || (ptr =? 0) || negb (slot mod 8 =? 0) ||
         (N.of_nat (map_entries (table m)) <=? slot / 8) || (value_width l <? off + n)
      then checked 0x26 off 0 else checked 0 off 0
  | Unbound => checked 0x21 0 0
  end.

Definition commit_stack m i n v :=
  with_stack m (vector_write (stack m) 1024 i n v) (mark_written (initialized m) i n).

Definition checked_access l m b addr off n (writing : bool) input raw :=
  match b with
  | Packet => packet_access l m off n writing input
  | ContextBytes => context_access l m off n writing input raw
  | Stack =>
      let i := sub64 addr (stack_base l) in
      if writing then transfer (commit_stack m i n input) 0 3 off quiet
      else transfer m (vector_read (stack m) 1024 i n) 3 off quiet
  | Rodata => transfer m (vector_read (rodata m) 512 off n) 4 off quiet
  | MapValue _ _ | LastLookup =>
      let slot := N.to_nat (sub64 (bound_ptr m b) (values_base l) / 8) in
      slot_access l m slot (bound_key m b) off n writing input
  | Unbound => unsupported m raw
  end.

Definition lookup l m key :=
  let ptr := lookup_ptr l (table m) key in
  (remember_lookup m ptr (u32 key), negb (ptr =? 0)).

Inductive Operand := Register (i : nat) | Immediate (z : Z).
Inductive CallKind := StaticID | Internal | ByBTF.
Inductive WideKind := Constant | MapFd | OtherOperand.
Inductive Op :=
| Move (dst : nat) (src : Operand)
| Add (dst : nat) (src : Operand)
| Lddw (dst : nat) (binding : WideKind)
| Load (dst base : nat) (off : Z) (sz : Size) (signed : bool)
| Store (base : nat) (off : Z) (sz : Size) (src : Operand)
| Jump (off : Z)
| CompareEq (i : nat) (src : Operand) (off : Z)
| TailCall
| Helper (k : CallKind) (id : N)
| Exit | Other.

Record Instruction := instruction {
  canonical : N; extra : N; decoded_op : option Op; authority : Binding
}.
Record Config := config {
  environment : Layout; map_handle : N; program : N -> option Instruction
}.

Definition to_u64 (z : Z) := Z.to_N (z mod 2 ^ 64).
Definition wide ins := u8 (canonical ins) =? 0x18.
Definition wide_immediate ins :=
  u32 (N.shiftr (canonical ins) 32) + 2 ^ 32 * u32 (N.shiftr (extra ins) 32).
Definition slot_width ins := if wide ins then 2 else 1.
Definition access_shape (op : Op) fall base (off : Z) sz r :=
  shape op (u64 fall) (u64 fall) 0 r (u8 (N.of_nat base)) (bits 16 (to_u64 off)) (bytes sz).

Definition decode addr ins :=
  let fall := u64 (addr + 8 * slot_width ins) in
  let target := fun d => to_u64 (Z.of_N fall + 8 * d) in
  match decoded_op ins with
  | None => None
  | Some op =>
      let mk := fun dst f r => xdp_shape_of op fall dst f r in
      Some (match op with
      | Jump d => mk (target d) 2 0
      | CompareEq _ _ d => mk (target d) 1 0
      | TailCall => mk fall 3 0
      | Exit => mk fall 4 4
      | Helper Internal _ => mk fall 5 0
      | Helper StaticID 1 => access_shape op fall 2 0 MemWord 3
      | Helper _ _ => mk fall 0 3
      | Load _ base off sz _ => access_shape op fall base off sz 1
      | Store base off sz _ => access_shape op fall base off sz 2
      | _ => mk fall 0 0
      end)
  end.

Definition operand s src :=
  match src with Register i => reg s i | Immediate z => to_u64 z end.
Definition invalid_operand s src :=
  match src with
  | Register i => Nat.ltb 10 i || dirty_read s i
  | Immediate _ => false
  end.
Definition sign_extend n v :=
  if N.testbit v (8 * n - 1) then u64 (v + 2 ^ 64 - 2 ^ (8 * n)) else u64 v.

Definition advance s slot r mask m witness jumped :=
  state (save_pc slot) (save_bank s r) mask m witness jumped.
Definition write_result s slot i v m events :=
  if Nat.leb 10 i then refused s 0x12
  else retire (advance s slot (set_reg (regs s) i (u64 v))
                 (N.clearbit (dirty s) (N.of_nat i)) m (key_witness s) false) events.

Definition memory_step cfg s ins slot base (off : Z) sz (src : option Operand) dst
    (signed : bool) :=
  let l := environment cfg in
  let b := authority ins in
  let n := bytes sz in
  let sum := (Z.of_N (reg s base) + off)%Z in
  let bad := check_address (Nat.ltb 10 base || dirty_read s base) sum in
  if negb (bad =? 0) then refused s bad
  else let addr := Z.to_N sum in
       let '(writing, input, invalid) := match src with
       | None => (false, 0, false)
       | Some v => (true, operand s v, invalid_operand s v)
       end in
       let c := check_request l s b addr n writing true invalid in
       if reason c =? 0 then
         let x := checked_access l (mem s) b addr (relative c) n writing input (canonical ins) in
         let events := access_trace addr x in
         if writing then
           retire (advance s slot (regs s) (dirty s) (after x) (key_witness s) false) events
         else let v := if signed then sign_extend n (answer x) else answer x in
              write_result s slot dst v (after x) events
       else let fault := emit (reason c) (relative c) (failed_width c) 0 in
            run s (reason c) (relative c) (failed_width c) 0 [Notice (object_tag b) addr fault].

(* The bridge records a native request before binding its return.  The
   witness, if requested, is the very key consumed at arrival, not a second
   load or the slot's business key. *)
Definition call_boundary s id := call id (reg s 1) (reg s 2).
Definition helper_return s slot ins h :=
  let x := reply h in
  let witness := if object_tag (authority ins) =? 0 then key_witness s
                 else Some (last_key (after x)) in
  advance s slot (set_reg (regs s) 0 (answer x))
    (N.lor (N.land (dirty s) 0x03c0) 0x003e) (after x) witness false.

Definition invoke_ebpf_helper cfg s ins slot k id :=
  let static := match k with StaticID => true | _ => false end in
  if negb (static && (id =? 1)) then refused s 0x14
  else if negb (N.land (dirty s) 6 =? 0) then refused s 0x15
  else let l := environment cfg in
       let site := call_boundary s id in
       let h := invoke_helper l (mem s) site (sub64 (stack_top l) 512) (reg s 10) (canonical ins) in
       let x := reply h in
       from_transfer (if status (event x) =? 0 then helper_return s slot ins h else s)
                     x (markers h).

Definition execute cfg s ins op :=
  let slot := load_pc s + slot_width ins in
  let branch := fun (d : Z) (take : bool) =>
    let target := if take then to_u64 (Z.of_N slot + d) else slot in
    retire (advance s target (regs s) (dirty s) (mem s) (key_witness s) take) [] in
  match op with
  | Lddw i k =>
      let v := wide_immediate ins in
      let allowed := match k with
        | Constant => true
        | MapFd => (v =? map_handle cfg) && negb (map_handle cfg =? 0)
        | OtherOperand => false
        end in
      if wide ins && allowed then write_result s slot i v (mem s) [] else refused s 5
  | _ => if wide ins then refused s 5 else
         match op with
         | Move i src =>
             if invalid_operand s src then refused s 0x11
             else write_result s slot i (operand s src) (mem s) []
         | Add i src =>
             if invalid_operand s src || dirty_read s i then refused s 0x11
             else write_result s slot i (reg s i + operand s src) (mem s) []
         | Load i base d sz signed => memory_step cfg s ins slot base d sz None i signed
         | Store base d sz v => memory_step cfg s ins slot base d sz (Some v) 0 false
         | Jump d => branch d true
         | CompareEq i src d =>
             if dirty_read s i || invalid_operand s src then refused s 0x11
             else branch d (reg s i =? operand s src)
         | Helper Internal _ => refused s 5
         | Helper k id => invoke_ebpf_helper cfg s ins slot k (u32 id)
         | Exit => if dirty_read s 0 then refused s 0x13 else finish s (reg s 0)
         | _ => refused s 5
         end
  end.

Definition xdp_step cfg s isa :=
  if negb (isa =? 0) then refused s 0x10
  else match program cfg (pc s) with
  | None => refused s 5
  | Some ins => match decoded_op ins with
    | None => refused s 5
    | Some op => execute cfg (state (pc s) (regs s) (dirty s) (mem s) (key_witness s) false) ins op
    end
  end.

Lemma helper_return_dirty s slot ins h :
  dirty (helper_return s slot ins h) = N.lor (N.land (dirty s) 0x03c0) 0x003e.
Proof. reflexivity. Qed.

Lemma address_sum_outside (z : Z) :
  (z < 0 \/ 2 ^ 64 <= z)%Z -> check_address false z = 0x27.
Proof.
  intro H. unfold check_address.
  assert (((z <? 0) || (2 ^ 64 <=? z))%Z = true)
    by (rewrite Bool.orb_true_iff, Z.ltb_lt, Z.leb_le; exact H).
  now rewrite H0.
Qed.

Lemma unbound_refused l s a n writing :
  width_ok n = true -> reason (check_request l s Unbound a n writing true false) = 0x21.
Proof. intro H. unfold check_request. now rewrite H. Qed.

Theorem helper_result_register s slot ins h :
  reg (helper_return s slot ins h) 0 = u64 (answer (reply h)).
Proof. apply N.Div0.mod_mod. Qed.

Theorem helper_rejects_dirty_args cfg s ins slot :
  N.land (dirty s) 6 <> 0 ->
  invoke_ebpf_helper cfg s ins slot StaticID 1 = refused s 0x15.
Proof.
  intro H. unfold invoke_ebpf_helper.
  rewrite (proj2 (N.eqb_neq _ _) H). reflexivity.
Qed.

Theorem null_map_pointer_refused l s addr n writing :
  last_ptr (mem s) = 0 -> width_ok n = true ->
  reason (check_request l s LastLookup addr n writing true false) = 0x26.
Proof.
  intros Hptr Hw. unfold check_request. rewrite Hw. cbn [bound_ptr].
  rewrite Hptr. destruct (map_base l =? 0); reflexivity.
Qed.

Theorem exit_returns_low_word cfg s ins :
  wide ins = false -> dirty_read s 0 = false ->
  code (execute cfg s ins Exit) = 1 /\
  action (execute cfg s ins Exit) = u32 (reg s 0).
Proof. intros Hwide Hclean. unfold execute. rewrite Hwide, Hclean. split; reflexivity. Qed.

Theorem lookup_agrees_with_arrival l site base top x :
  let h := finish_lookup l site base top x in
  lookup l (after x) (u32 (answer x)) =
    (after (reply h), negb (answer (reply h) =? 0)).
Proof.
  cbn [finish_lookup reply after answer lookup].
  unfold lookup. unfold u32, bits. rewrite N.Div0.mod_mod. reflexivity.
Qed.
