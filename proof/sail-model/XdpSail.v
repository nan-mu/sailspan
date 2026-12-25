(** Shared XDP environment.  Each access below starts after begin_xdp_step.
    The observation registers are projected onto the fields that are live
    at that boundary.  An empty marker is distinct from a load of zero. *)
From Stdlib Require Import List Bool NArith ZArith Lia.
From SailspanStage1 Require Import HashLookup.
Import ListNotations HashLookup.
Open Scope N_scope.

Definition bits (width x : N) := x mod 2 ^ width.
Definition u8 := bits 8.
Definition u32 := bits 32.
Definition u64 := bits 64.
Definition sub64 (x y : N) := u64 (x + 2 ^ 64 - y).
Definition low_bytes (n x : N) := bits (8 * n) x.
Definition slice (x off n : N) := low_bytes n (N.shiftr x (8 * off)).
Definition byte (x i : N) := slice x i 1.
Definition width_ok (w : N) := (1 <=? w) && (w <=? 8).

(* Bit fields in the two canonical, little-endian instruction formats. *)
Definition field (x lo n : N) := bits n (N.shiftr x lo).
Definition signed_field (x lo n : N) :=
  let v := field x lo n in
  if N.testbit v (n - 1) then (Z.of_N v - 2 ^ Z.of_N n)%Z else Z.of_N v.

(* The ABI carries an arbitrary u32, even for an unknown action. *)
Inductive Action := XDP_ABORTED | XDP_DROP | XDP_PASS | XDP_TX | XDP_REDIRECT.
Definition action_code (a : Action) : N :=
  match a with
  | XDP_ABORTED => 0 | XDP_DROP => 1 | XDP_PASS => 2
  | XDP_TX => 3 | XDP_REDIRECT => 4
  end.

(* xdp-decode.sail.  The upstream instruction survives classification. *)
Record Shape (I : Type) := shape {
  decoded : I; sequential : N; destination : N; flow : N;
  role : N; base_reg : N; displacement : N; access_width : N
}.
Arguments shape {I} _ _ _ _ _ _ _ _.
Definition xdp_shape_of {I} (op : I) (fall target f r : N) : Shape I :=
  shape op (u64 fall) (u64 target) (u8 f) (u8 r) 255 0 0.

Definition Bytes := N -> N.
Definition Bank := nat -> N.
Definition set_reg (r : Bank) (i : nat) (v : N) : Bank :=
  fun j => if Nat.eqb j i then v else r j.

(* Byte 0 occupies the low 8 bits.  The vector bound is independent of
   the logical interval authorized by the packet length / reservation. *)
Fixpoint read_le (mem : Bytes) (addr : N) (n : nat) : N :=
  match n with
  | O => 0
  | S k => u8 (mem addr) + 256 * read_le mem (addr + 1) k
  end.

Definition vector_read (mem : Bytes) (capacity off n : N) :=
  read_le (fun i => if i <? capacity then mem i else 0) off (N.to_nat n).

Definition vector_write (mem : Bytes) (capacity off n v : N) : Bytes :=
  fun i => if (off <=? i) && (i <? off + n) && (i <? capacity)
           then byte v (i - off) else mem i.

Definition mark_written (flags : N -> bool) (off n : N) :=
  fun i => ((off <=? i) && (i <? off + n) && (i <? 1024)) || flags i.

Definition stack_can_read (flags : N -> bool) (lower off n : N) :=
  forallb (fun j => let i := off + N.of_nat j in
                     (lower <=? i) && (i <? 1024) && flags i)
          (seq 0 (N.to_nat n)).

(* xdp-hash.sail.  Keep both the all-ones mask and the separate found bit.
   No map value is an input to this loop. *)
Definition zero_test32 (d : N) :=
  negb (N.testbit (N.lor d (u32 (2 ^ 32 - d))) 31).

Definition sail_hit (present : bool) (stored key : N) :=
  present && zero_test32 (N.lxor (u32 stored) (u32 key)).

Definition masked_slot (i : nat) (hit : bool) :=
  N.land (u8 (N.of_nat i)) (u8 (256 - if hit then 1 else 0)).

Fixpoint hash_scan (entries : nat) (present : nat -> bool) (keys : nat -> N)
    (key : N) (n : nat) : bool * N :=
  match n with
  | O => (false, 0)
  | S i =>
      let '(found, slot) := hash_scan entries present keys key i in
      if Nat.ltb i entries then
        let hit := sail_hit (present i) (keys i) key in
        (found || hit, N.lor slot (masked_slot i hit))
      else (found, slot)
  end.

Definition hash_slot (m : MapState) (key : N) :=
  let '(found, slot) :=
    hash_scan (map_entries m) (map_present m) (map_keys m) key 256 in
  if found then Some slot else None.

Definition value_pointer (base : N) (slot : option N) :=
  match slot with Some i => u64 (base + i * 8) | None => 0 end.

Definition xdp_lookup_hash (m : MapState) (key base : N) :=
  value_pointer base (hash_slot m key).

Lemma high_bit32 x :
  2 ^ 31 <= x < 2 ^ 32 -> N.testbit x 31 = true.
Proof.
  intro H. replace 31 with (N.log2 x) by
    (apply N.log2_unique; [lia | exact H]).
  apply N.bit_log2. lia.
Qed.

Lemma zero_test32_exact d : d < 2 ^ 32 -> zero_test32 d = (d =? 0).
Proof.
  intro Hd. destruct (N.eqb_spec d 0) as [->|Hnz]; [reflexivity|].
  unfold zero_test32, u32, bits.
  rewrite N.mod_small by lia. rewrite N.lor_spec.
  destruct (N.le_gt_cases (2 ^ 31) d).
  - rewrite (high_bit32 d) by lia. reflexivity.
  - rewrite (high_bit32 (2 ^ 32 - d)) by lia. now rewrite Bool.orb_true_r.
Qed.

Lemma sail_hit_exact p stored key :
  stored < 2 ^ 32 -> key < 2 ^ 32 ->
  sail_hit p stored key = (p && (stored =? key)).
Proof.
  intros Hs Hk. unfold sail_hit, u32, bits.
  rewrite !N.mod_small by assumption.
  rewrite zero_test32_exact.
  - destruct (N.eqb_spec stored key) as [->|Hne].
    + now rewrite N.lxor_nilpotent.
    + assert (N.lxor stored key <> 0) by (intro H; apply Hne, N.lxor_eq, H).
      now rewrite (proj2 (N.eqb_neq _ _) H).
  - destruct (N.eq_dec (N.lxor stored key) 0) as [->|H]; [reflexivity|].
    apply (N.log2_lt_pow2 (N.lxor stored key) 32 ltac:(lia)).
    eapply N.le_lt_trans; [apply N.log2_lxor|]. apply N.max_lub_lt.
    + destruct (N.eq_dec stored 0) as [->|?]; [reflexivity|].
      now apply (N.log2_lt_pow2 stored 32 ltac:(lia)).
    + destruct (N.eq_dec key 0) as [->|?]; [reflexivity|].
      now apply (N.log2_lt_pow2 key 32 ltac:(lia)).
Qed.

Lemma masked_slot_exact i hit :
  (i < 256)%nat -> masked_slot i hit = if hit then N.of_nat i else 0.
Proof.
  intro Hi. destruct hit.
  - change (N.land (N.of_nat i mod 2 ^ 8) (N.ones 8) = N.of_nat i).
    rewrite N.land_ones, N.Div0.mod_mod, N.mod_small by lia. reflexivity.
  - apply N.land_0_r.
Qed.

(* xdp-environment.sail registers.  The ownership witness is ghost data in
   MapState.  Physical slots always have an eight-byte stride. *)
Record Layout := layout {
  packet_base : N; packet_extent : N; ctx_base : N; stack_top : N;
  ro_base : N; ro_len : N; map_base : N; values_base : N; map_id : N;
  is_array : bool; value_width : N; check_stack : bool
}.

Record Memory := memory {
  packet : Bytes; packet_len : N; ctx_extra : Bytes; stack : Bytes;
  initialized : N -> bool; rodata : Bytes; table : MapState;
  last_ptr : N; last_key : N
}.

Definition stack_base l := sub64 (stack_top l) 1024.
Definition with_packet m p :=
  memory p (packet_len m) (ctx_extra m) (stack m) (initialized m)
    (rodata m) (table m) (last_ptr m) (last_key m).
Definition with_ctx m c :=
  memory (packet m) (packet_len m) c (stack m) (initialized m)
    (rodata m) (table m) (last_ptr m) (last_key m).
Definition with_stack m s init :=
  memory (packet m) (packet_len m) (ctx_extra m) s init
    (rodata m) (table m) (last_ptr m) (last_key m).
Definition with_table m t :=
  memory (packet m) (packet_len m) (ctx_extra m) (stack m) (initialized m)
    (rodata m) t (last_ptr m) (last_key m).
Definition remember_lookup m ptr key :=
  memory (packet m) (packet_len m) (ctx_extra m) (stack m) (initialized m)
    (rodata m) (table m) ptr key.

Definition lookup_slot l t key :=
  if is_array l then
    if u32 key <? N.of_nat (map_entries t) then Some (u32 key) else None
  else hash_slot t key.
Definition lookup_ptr l t key := value_pointer (values_base l) (lookup_slot l t key).

Definition disjoint (a b : N * N) :=
  fst a + snd a <= fst b \/ fst b + snd b <= fst a.

Fixpoint separate (regions : list (N * N)) : Prop :=
  match regions with
  | [] => True
  | r :: rest => fst r + snd r <= 2 ^ 64 /\ Forall (disjoint r) rest /\ separate rest
  end.

Definition legal_memory (l : Layout) (m : Memory) : Prop :=
  let t := table m in
  packet_len m <= packet_extent l /\ 4096 <= packet_extent l <= 8258 /\
  1024 <= stack_top l < 2 ^ 64 /\ ro_len l <= 512 /\
  last_ptr m = 0 /\
  (map_base l <> 0 ->
     (1 <= map_entries t <= 256)%nat /\ (value_width l = 4 \/ value_width l = 8) /\
     0 < values_base l /\ values_base l + 8 * N.of_nat (map_entries t) < 2 ^ 64 /\
     (forall i, (i < map_entries t)%nat -> map_keys t i < 2 ^ 32) /\
     (is_array l = false -> hash_ownership t)) /\
  separate ([(packet_base l, packet_extent l); (ctx_base l, 16); (stack_base l, 1024)] ++
    (if ro_len l =? 0 then [] else [(ro_base l, ro_len l)]) ++
    (if map_base l =? 0 then [] else [(values_base l, 8 * N.of_nat (map_entries t))])).

Record Observation := observation {
  kind : N; offset : N; width : N; value : N; event_map : N; business_key : N
}.
Record Call := call { call_id : N; handle : N; key_addr : N }.

(* Preserve the source of a successful key read even when xdp_emit(0)
   subsequently clears the first event register. *)
Inductive Marker :=
| Notice (object addr : N) (event : Observation)
| Request (site : Call) (frame_base frame_top : N)
| KeyRead (object addr off key : N) (source : Observation).

Definition emit k off n v := observation k off (u8 n) (u64 v) 0 0.
Definition quiet := emit 0 0 0 0.
(* Additional observation labels for successful reads. They do not change
   the legacy status register, including on a zero-valued read. *)
Definition packet_read := 11.
Definition context_read := 12.
Definition status e :=
  let k := kind e in
  if (k =? 1) || (k =? 4) || (k =? 5) || (k =? 10) then k else 0.

Record Transfer := transfer {
  after : Memory; answer : N; object : N; object_offset : N;
  event : Observation
}.
Definition unsupported m word := transfer m 0 0 0 (emit 5 0 0 word).
Definition failed m obj off n code := transfer m 0 obj off (emit code off n 0).
Definition access_trace addr x :=
  if kind (event x) =? 0 then [] else [Notice (object x) addr (event x)].

Definition packet_access l m p n (writing : bool) input :=
  if (packet_len m <? p + n) || (packet_extent l <? p + n)
  then failed m 1 p n 4
  else if writing then
    transfer (with_packet m (vector_write (packet m) 8258 p n input)) 0 1 p
      (emit 2 p n (low_bytes n input))
  else let v := vector_read (packet m) 8258 p n in
       transfer m v 1 p (emit packet_read p n v).

Definition data_end l m := u32 (packet_base l + packet_len m).
Definition ctx_byte l m i :=
  if i <? 4 then byte (packet_base l) i
  else if i <? 8 then byte (data_end l m) (i - 4) else ctx_extra m i.
Definition context_value l m c n :=
  if (n =? 4) && (c =? 0) then u32 (packet_base l)
  else if (n =? 4) && (c =? 4) then data_end l m
  else vector_read (ctx_byte l m) 16 c n.

Definition context_access l m c n (writing : bool) input word :=
  if writing then
    (* The legacy environment writes ctx_extra before reporting status 5. *)
    transfer (with_ctx m (vector_write (ctx_extra m) 16 c n input)) 0 2 c
      (if c <? 8 then emit 5 0 0 word else emit 3 c n (low_bytes n input))
  else let v := context_value l m c n in
       transfer m v 2 c (emit context_read c n v).

Lemma packet_read_trace l m addr p n :
  p + n <= packet_len m -> p + n <= packet_extent l ->
  let x := packet_access l m p n false 0 in
  status (event x) = 0 /\
  access_trace addr x = [Notice 1 addr (emit packet_read p n (answer x))].
Proof.
  intros Hlen Hext. unfold packet_access.
  rewrite (proj2 (N.ltb_ge _ _) Hlen), (proj2 (N.ltb_ge _ _) Hext).
  split; reflexivity.
Qed.

Lemma context_read_trace l m addr c n raw :
  let x := context_access l m c n false 0 raw in
  status (event x) = 0 /\
  access_trace addr x = [Notice 2 addr (emit context_read c n (answer x))].
Proof. split; reflexivity. Qed.

Definition stack_access l m addr s n (writing : bool) input :=
  let off := sub64 addr (stack_top l) in
  if writing then
    let init := if check_stack l then mark_written (initialized m) s n else initialized m in
    transfer (with_stack m (vector_write (stack m) 1024 s n input) init) 0 3 off quiet
  else if check_stack l && negb (stack_can_read (initialized m) 0 s n)
       then failed m 3 off n 10
       else transfer m (vector_read (stack m) 1024 s n) 3 off quiet.

Definition replace_bytes old off n input :=
  let shift := 8 * off in
  let mask := N.shiftl (N.ones (8 * n)) shift in
  u64 (N.lor (N.ldiff old mask) (N.shiftl (low_bytes n input) shift)).

Definition slot_access l m slot key off n (writing : bool) input :=
  let t := table m in
  let old := u64 (map_values t slot) in
  let result := if writing then low_bytes n input else slice old off n in
  let next := if writing
    then with_table m (write_value t slot (replace_bytes old off n input)) else m in
  transfer next result 5 off
    (observation (if writing then 9 else 8) off n result (map_id l) key).

Definition map_access l m addr n writing input word :=
  let delta := sub64 addr (values_base l) in
  if (map_base l =? 0) || (2048 <=? delta) then unsupported m word else
  let slot := N.to_nat (delta / 8) in
  let off := delta mod 8 in
  let recent := negb (last_ptr m =? 0) && (sub64 addr (last_ptr m) <? 8) in
  let bound := recent || (Nat.ltb slot (map_entries (table m)) && map_present (table m) slot) in
  if bound && (off + n <=? value_width l)
  then slot_access l m slot (if recent then last_key m else map_keys (table m) slot)
         off n writing input
  else unsupported m word.

Definition xdp_access l m addr n (writing : bool) input word :=
  let p := sub64 addr (packet_base l) in
  let c := sub64 addr (ctx_base l) in
  let s := sub64 addr (stack_base l) in
  let ro := sub64 addr (ro_base l) in
  if negb (width_ok n) then unsupported m word
  else if p <? packet_extent l then packet_access l m p n writing input
  else if (c <? 16) && (c + n <=? 16) then context_access l m c n writing input word
  else if (s <? 1024) && (s + n <=? 1024) then stack_access l m addr s n writing input
  else if (ro <? 512) && (ro + n <=? ro_len l) then
    if writing then transfer m 0 4 ro (emit 5 0 0 word)
    else transfer m (vector_read (rodata m) 512 ro n) 4 ro quiet
  else map_access l m addr n writing input word.

Lemma packet_fault_exact l m p n writing v :
  packet_len m < p + n \/ packet_extent l < p + n ->
  packet_access l m p n writing v = failed m 1 p n 4.
Proof.
  intros H. unfold packet_access.
  assert ((packet_len m <? p + n) || (packet_extent l <? p + n) = true)
    by (rewrite Bool.orb_true_iff, !N.ltb_lt; exact H).
  now rewrite H0.
Qed.

Lemma slot_write_preserves_ownership l m slot k off n v :
  hash_ownership (table m) ->
  hash_ownership (table (after (slot_access l m slot k off n true v))).
Proof. apply write_value_preserves_ownership. Qed.

Definition live_map_key l m addr :=
  let ptr := last_ptr m in
  let delta := sub64 ptr (values_base l) in
  if (ptr =? 0) || (2048 <=? delta) || negb (delta mod 8 =? 0) ||
     (value_width l <? sub64 addr ptr + 4) then false
  else let i := N.to_nat (delta / 8) in
       Nat.ltb i (map_entries (table m)) && map_present (table m) i &&
       (map_keys (table m) i =? last_key m).

(* Acknowledge successful, observable packet and live map reads. The
   original observation survives in KeyRead. Stack and rodata stay quiet. *)
Definition read_key l m addr base top word : Transfer * bool :=
  let ro := sub64 addr (ro_base l) in
  let p := sub64 addr (packet_base l) in
  if (base <=? addr) && (addr + 4 <=? top) then
    let i := sub64 addr (stack_base l) in
    if check_stack l && negb (stack_can_read (initialized m) 0 i 4)
    then (failed m 3 (sub64 addr top) 4 10, false)
    else (transfer m (vector_read (stack m) 1024 i 4) 3 (sub64 addr (stack_top l)) quiet, false)
  else if ((ro <? 512) && (ro + 4 <=? ro_len l)) || (p + 4 <=? packet_len m)
       then let x := xdp_access l m addr 4 false 0 word in
            (x, kind (event x) =? packet_read)
  else if live_map_key l m addr then
    let x := xdp_access l m addr 4 false 0 word in
    if kind (event x) =? 8 then (x, true) else (unsupported m word, false)
  else (unsupported m word, false).

Record HelperResult := helper_result {
  reply : Transfer; event2 : Observation; markers : list Marker
}.

Definition rejected_call site base top x :=
  helper_result x quiet (Request site base top :: access_trace (key_addr site) x).

Definition finish_lookup l site base top x :=
  let key := u32 (answer x) in
  let ptr := lookup_ptr l (table (after x)) key in
  let updated := remember_lookup (after x) ptr key in
  let result := observation 7 0 (if ptr =? 0 then 0 else 1) 0 (map_id l) key in
  helper_result
    (transfer updated ptr (object x) (object_offset x) (emit 6 0 0 (call_id site))) result
    [Request site base top;
     KeyRead (object x) (key_addr site) (object_offset x) key (event x);
     Notice 5 ptr result].

Definition xdp_lookup l m site base top word :=
  if (map_base l =? 0) || negb (handle site =? map_base l)
  then rejected_call site base top (unsupported m word)
  else let '(x, acknowledged) := read_key l m (key_addr site) base top word in
       if acknowledged || (kind (event x) =? 0)
       then finish_lookup l site base top x
       else rejected_call site base top x.

Definition invoke_helper l m site base top word :=
  if (base <? stack_base l) || (top <? base) || (stack_top l <? top)
  then helper_result (unsupported m word) quiet []
  else if call_id site =? 1 then xdp_lookup l m site base top word
       else rejected_call site base top (unsupported m word).

Lemma rejected_read_has_no_result l m site base top word x :
  read_key l m (key_addr site) base top word = (x, false) ->
  kind (event x) <> 0 ->
  event2 (xdp_lookup l m site base top word) = quiet.
Proof.
  intros Hread Hk. unfold xdp_lookup.
  destruct (_ || _); [reflexivity|]. rewrite Hread, (proj2 (N.eqb_neq _ _) Hk).
  reflexivity.
Qed.

Lemma lookup_records_read_key l site base top x :
  last_key (after (reply (finish_lookup l site base top x))) = u32 (answer x) /\
  business_key (event2 (finish_lookup l site base top x)) = u32 (answer x).
Proof. split; reflexivity. Qed.

(* Adapter result before injection into SailStep.  Nonzero refusal codes
   remain distinct from the two memory faults and from program exit. *)
Record Run (S : Type) := run {
  next : S; code : N; at_offset : N; fault_width : N; action : N; trace : list Marker
}.
Arguments run {S} _ _ _ _ _ _.
Arguments next {S} _.
Arguments code {S} _.
Arguments at_offset {S} _.
Arguments fault_width {S} _.
Arguments action {S} _.
Arguments trace {S} _.

Definition retire {S} (s : S) events := run s 0 0 0 0 events.
Definition refused {S} (s : S) reason := run s reason 0 0 0 [].
Definition finish {S} (s : S) result :=
  run s 1 0 0 (u32 result) [Notice 0 0 (emit 1 0 0 (u32 result))].
Definition from_transfer {S} (s : S) x events :=
  run s (status (event x)) (object_offset x) (width (event x)) 0 events.

(* Arithmetic and memory probes on actual environment operations. *)
Example little_endian_unaligned :
  vector_read (vector_write (fun _ => 0) 16 3 4 0x89abcdef) 16 4 2 = 0xabcd.
Proof. reflexivity. Qed.

Example partial_slot_overwrite :
  replace_bytes 0x1122334455667788 2 2 0xabcd1234 = 0x1122334412347788.
Proof. reflexivity. Qed.

(* Integer packing is little-endian even for accesses spanning fields. *)
Lemma byte_next x i : byte x (i + 1) = byte (x / 256) i.
Proof.
  unfold byte, slice. rewrite !N.shiftr_div_pow2, N.Div0.div_div.
  replace (8 * (i + 1)) with (8 + 8 * i) by lia. rewrite N.pow_add_r. reflexivity.
Qed.

Lemma read_le_bytes n mem a v :
  (forall j, j < N.of_nat n -> u8 (mem (a + j)) = byte v j) ->
  read_le mem a n = low_bytes (N.of_nat n) v.
Proof.
  revert a v. induction n as [|k IH]; intros a v H.
  - change (0 = v mod 1). now rewrite N.mod_1_r.
  - rewrite Nat2N.inj_succ in H. cbn [read_le].
    pose proof (H 0 ltac:(lia)) as Hhead. rewrite N.add_0_r in Hhead.
    rewrite Hhead, (IH (a + 1) (v / 256)).
    + unfold low_bytes, bits. rewrite Nat2N.inj_succ.
      replace (8 * N.succ (N.of_nat k)) with (8 + 8 * N.of_nat k) by lia.
      rewrite N.pow_add_r, N.Div0.mod_mul_r. reflexivity.
    + intros j Hj. rewrite <- byte_next.
      replace (a + 1 + j) with (a + (j + 1)) by lia. apply H. lia.
Qed.

Theorem vector_write_read mem capacity off n v :
  off + n <= capacity ->
  vector_read (vector_write mem capacity off n v) capacity off n = low_bytes n v.
Proof.
  intro Hbound. unfold vector_read.
  replace (low_bytes n v) with (low_bytes (N.of_nat (N.to_nat n)) v) by now rewrite N2Nat.id.
  apply read_le_bytes.
  intros j Hj. rewrite N2Nat.id in Hj. unfold vector_write.
  rewrite (proj2 (N.ltb_lt (off + j) capacity) ltac:(lia)).
  rewrite (proj2 (N.leb_le off (off + j)) ltac:(lia)).
  rewrite (proj2 (N.ltb_lt (off + j) (off + n)) ltac:(lia)).
  replace (off + j - off) with j by lia.
  change ((byte v j) mod 256 = byte v j). apply N.Div0.mod_mod.
Qed.

Theorem slot_slice_after_write old off n v :
  off + n <= 8 -> slice (replace_bytes old off n v) off n = low_bytes n v.
Proof.
  intro H. apply N.bits_inj. intro i. unfold slice, replace_bytes, u64, low_bytes, bits.
  destruct (N.lt_ge_cases i (8 * n)) as [Hin|Hout].
  - rewrite N.mod_pow2_bits_low by lia. rewrite N.shiftr_spec'.
    rewrite N.mod_pow2_bits_low by lia.
    rewrite N.lor_spec, N.ldiff_spec, !N.shiftl_spec_alt, N.ones_spec_low by assumption.
    now rewrite Bool.andb_false_r, Bool.orb_false_l.
  - rewrite !N.mod_pow2_bits_high by assumption. reflexivity.
Qed.

Theorem slot_write_read l m i k off n v :
  off + n <= 8 ->
  let m' := after (slot_access l m i k off n true v) in
  answer (slot_access l m' i k off n false 0) = low_bytes n v.
Proof.
  intro Hbound. cbn [slot_access after answer with_table table write_value map_values].
  rewrite Nat.eqb_refl. unfold replace_bytes, u64, bits.
  rewrite N.Div0.mod_mod. apply slot_slice_after_write. exact Hbound.
Qed.

Lemma byte_is_u8 v j : u8 (byte v j) = byte v j.
Proof. apply N.Div0.mod_mod. Qed.

Theorem context_fields_le l m c :
  c = 0 \/ c = 4 ->
  vector_read (ctx_byte l m) 16 c 4 = context_value l m c 4.
Proof.
  intros [-> | ->].
  - unfold vector_read. change (context_value l m 0 4) with (low_bytes (N.of_nat 4) (packet_base l)).
    apply read_le_bytes. intros j H. change (j < 4) in H. unfold ctx_byte.
    rewrite N.add_0_l, (proj2 (N.ltb_lt j 16) ltac:(lia)), (proj2 (N.ltb_lt _ _) H).
    apply byte_is_u8.
  - assert (Hend : low_bytes (N.of_nat 4) (data_end l m) = data_end l m)
      by apply N.Div0.mod_mod.
    unfold vector_read. change (context_value l m 4 4) with (data_end l m).
    rewrite <- Hend at 1. apply read_le_bytes. intros j H. change (j < 4) in H.
    unfold ctx_byte.
    rewrite (proj2 (N.ltb_lt (4 + j) 16) ltac:(lia)),
            (proj2 (N.ltb_ge (4 + j) 4) ltac:(lia)),
            (proj2 (N.ltb_lt (4 + j) 8) ltac:(lia)).
    replace (4 + j - 4) with j by lia. apply byte_is_u8.
Qed.
