(** RV32 platform callbacks.  The raw request registers are shared with
    stage 1.  Control state also distinguishes a reset/completed port from
    an aborted request; a successful end does not erase the registers. *)
From Stdlib Require Import List Bool NArith ZArith Lia.
From SailspanStage1 Require Import Rv32Reductions.
From SailspanModel Require Import XdpSail.
Import ListNotations.
Open Scope N_scope.
Module R := Rv32Reductions.Rv32Reductions.

Inductive Phase := ReqIdle | ReqActive | ReqUnsupported.
Record Port := port {
  phase : Phase; data_seen : bool; latched : R.ReqState
}.
Definition idle := port ReqIdle false (R.mkReqState R.ReqUnsupported 0 0 0 0 false).
Definition abort_request p := port ReqUnsupported (data_seen p) (R.abort_req (latched p)).
Definition begin_request p addr n k :=
  let data := negb (R.req_kind_eqb k R.ReqFetch) in
  if negb (width_ok n) || R.req_kind_eqb k R.ReqUnsupported || (data && data_seen p)
  then abort_request p
  else port ReqActive (data || data_seen p) (R.mkReqState k addr n 0 0 false).

Definition byte_mask w := u8 (N.shiftl 1 w + 256 - 1).
Definition record_fragment (s : R.ReqState) a w :=
  let off := sub64 a (R.req_addr s) in
  if R.req_width s <? off + w then (R.abort_req s, None)
  else let mask := u8 (N.shiftl (byte_mask w) off) in
       if negb (N.land (R.req_mask s) mask =? 0) then (R.abort_req s, None)
       else (R.mkReqState (R.req_kind s) (R.req_addr s) (R.req_width s)
               (N.lor (R.req_mask s) mask) (R.req_data s) (R.req_aborted s), Some off).

Definition with_data s v :=
  R.mkReqState (R.req_kind s) (R.req_addr s) (R.req_width s)
    (R.req_mask s) v (R.req_aborted s).
Definition put_fragment s off w v :=
  let piece := u64 (N.shiftl (low_bytes w v) (8 * off)) in
  with_data s (N.lor (R.req_data s) piece).

Definition end_request s expected :=
  if R.req_kind_eqb (R.req_kind s) R.ReqUnsupported ||
     negb (R.req_mask s =? byte_mask (R.req_width s)) ||
     negb (R.req_data s =? expected) then R.EndAbort
  else if R.req_kind_eqb (R.req_kind s) R.ReqStore then
    if R.req_width s <? 1 then R.EndAbort
    else R.EndOkStoreCommit (R.req_addr s) (R.req_width s)
           (low_bytes (R.req_width s) (R.req_data s))
  else R.EndOkNoCommit.

(* No write is issued before end_request checks both coverage and data.
   The concrete backend can be flat RAM or the checked XDP binding. *)
Definition commit {M : Type} (write : M -> N -> N -> N -> M) (m : M) res :=
  match res with
  | R.EndOkStoreCommit a w v => write m a w v
  | R.EndOkNoCommit | R.EndAbort => m
  end.
Definition flat_write (mem : Bytes) a w v :=
  R.write_bytes_phys mem a (R.encode_le_bytes (N.to_nat w) v).
Definition flat_read (mem : Bytes) a w := read_le mem a (N.to_nat w).

Record Completion (M : Type) := completion {
  final_port : Port; last_end : R.EndRequestResult; final_memory : M
}.
Arguments completion {M} _ _ _.
Arguments final_port {M} _.
Arguments last_end {M} _.
Arguments final_memory {M} _.
Definition complete {M} (write : M -> N -> N -> N -> M) m seen s expected :=
  let result := end_request s expected in
  let mode := match result with R.EndAbort => ReqUnsupported | _ => ReqIdle end in
  completion (port mode seen (R.finish_req s result)) result (commit write m result).

Record Window := window { code_address : N; code_word : N; code_size : N }.
Definition read_ram win (read : N -> N -> N) s (fetch plain : bool) a w :=
  let valid := if fetch then R.req_kind_eqb (R.req_kind s) R.ReqFetch
               else plain && R.req_kind_eqb (R.req_kind s) R.ReqLoad in
  if negb (width_ok w && valid) then (R.abort_req s, 0)
  else let first := R.req_mask s =? 0 in
       let '(s1, off) := record_fragment s a w in
       match off with
       | None => (s1, 0)
       | Some o =>
           if fetch then
             let i := sub64 a (code_address win) in
             if code_size win <? i + w then (R.abort_req s1, 0)
             else let v := slice (code_word win) i w in (put_fragment s1 o w v, v)
           else if first && (R.req_width s <? 1) then (R.abort_req s1, 0)
           else let size := R.req_width s in
                let data := if first then low_bytes size (read (R.req_addr s) size)
                            else R.req_data s in
                (with_data s1 data, slice data o w)
       end.

Definition write_ram s (plain : bool) a w v :=
  if negb (plain && width_ok w && R.req_kind_eqb (R.req_kind s) R.ReqStore)
  then (R.abort_req s, false)
  else let '(s1, off) := record_fragment s a w in
       match off with
       | None => (s1, false)
       | Some o => (put_fragment s1 o w v, true)
       end.

(* Write fragments carry addresses, widths and data from the RAM callbacks.
   Once a fragment fails, the Sail kind guard refuses all later callbacks. *)
Fixpoint writes s (frags : list (N * N * N)) :=
  match frags with
  | [] => s
  | (a, w, v) :: rest => writes (fst (write_ram s true a w v)) rest
  end.

(* Besides the request registers, reconstruct the upstream read result from
   the returned fragments.  end_request compares those two independent paths. *)
Fixpoint reads win read fetch s (frags : list (N * N)) : R.ReqState * N :=
  match frags with
  | [] => (s, 0)
  | (a, w) :: rest =>
      let '(s1, v) := read_ram win read s fetch true a w in
      if R.req_aborted s1 then (s1, 0)
      else let '(s2, more) := reads win read fetch s1 rest in
           (s2, N.lor (N.shiftl v (8 * sub64 a (R.req_addr s))) more)
  end.

Lemma begin_rejects_second_data p a w k :
  data_seen p = true -> k <> R.ReqFetch ->
  begin_request p a w k = abort_request p.
Proof.
  intros Hseen Hkind. unfold begin_request. rewrite Hseen.
  destruct k; [contradiction | | | ]; destruct (width_ok w); reflexivity.
Qed.

Lemma failed_end_keeps_memory {M} (write : M -> N -> N -> N -> M) m seen s v :
  end_request s v = R.EndAbort ->
  final_memory (complete write m seen s v) = m /\
  final_port (complete write m seen s v) = port ReqUnsupported seen (R.abort_req s).
Proof. intro H. unfold complete. rewrite H. split; reflexivity. Qed.

(* The zero-count shortcut is valid in any privilege mode.  The actual
   profile has 16 entries.  A nonzero count uses the full stage-1 scanner. *)
Record Hardware := hardware {
  lets : R.Rv32Lets; priv : R.Privilege; pmp : nat -> R.PmpEntry;
  regions : list R.PmaRegion; misaligned : N -> N -> R.MagResult
}.
Definition main_ram := R.mkPmaRegion 0 (2 ^ 32).
Definition pmp_allows hw access addr w :=
  match N.to_nat (R.let_pmp_count (lets hw)) with
  | O => true
  | S n => R.pmp_scan_entries (priv hw) access (pmp hw) addr w 0 (S n)
  end.
Definition pma_allows hw a w :=
  (a <? 2 ^ 34) &&
  match R.matching_pma_region (regions hw) a w with
  | Some _ => true | None => false
  end.
Definition alignment hw a w :=
  if a mod w =? 0 then R.MagOk R.CannotSplit 0 else misaligned hw a w.
Definition permitted hw access a w :=
  width_ok w && pmp_allows hw access a w && pma_allows hw a w &&
  match alignment hw a w with R.MagOk _ _ => true | R.MagErr _ => false end.

Lemma pmp_zero_all_modes hw access a w :
  R.let_pmp_count (lets hw) = 0 -> pmp_allows hw access a w = true.
Proof. intro H. unfold pmp_allows. now rewrite H. Qed.

Lemma main_ram_interval a w :
  R.pma_contains main_ram a w = true <-> a + w <= 2 ^ 32.
Proof.
  unfold main_ram, R.pma_contains. cbn [R.pma_base R.pma_size].
  rewrite Bool.andb_true_iff, !N.leb_le. lia.
Qed.

(* Scalar RAM binding.  A schedule is the list of physical callbacks from
   the memory layer, expressed as byte offsets/widths in this request. *)
Definition Schedule := list (N * N).
Definition addresses a (schedule : Schedule) :=
  map (fun '(off, n) => (u64 (a + off), n)) schedule.
Definition pieces a v (schedule : Schedule) :=
  map (fun '(off, n) => (u64 (a + off), n, slice v off n)) schedule.

Definition fetch_code win previous :=
  let pc := code_address win in
  let w := code_size win in
  let p := begin_request (port ReqIdle false previous) pc w R.ReqFetch in
  let fs := if w =? 2 then [(pc, 2)] else [(pc, 2); (pc + 2, 2)] in
  let '(s, v) := reads win (fun _ _ => 0) true (latched p) fs in
  if v =? low_bytes w (code_word win) then
    match end_request s v with
    | R.EndOkNoCommit => port ReqIdle false s
    | _ => port ReqUnsupported false (R.abort_req s)
    end
  else port ReqUnsupported false (R.abort_req s).

Definition xdp_write l word (x : Transfer) a n v :=
  xdp_access l (after x) a n true v word.

Definition data_request l m win p a n (store : option N) schedule :=
  let word := code_word win in
  let write := xdp_write l word in
  match store with
  | None =>
      let q := begin_request p a n R.ReqLoad in
      let x := xdp_access l m a n false 0 word in
      let '(s, v) := reads win (fun _ _ => answer x) false (latched q)
                             (addresses a schedule) in
      complete write x (data_seen q) s v
  | Some v =>
      let q := begin_request p a n R.ReqStore in
      let s := writes (latched q) (pieces a v schedule) in
      complete write (transfer m 0 0 0 quiet) (data_seen q) s (low_bytes n v)
  end.

(* The raw decoder uses one whole scalar callback. Prove its exact result
   for arbitrary data, without replacing the fragment protocol by a flat
   load or an eager write. *)
Lemma sub64_self a : sub64 a a = 0.
Proof.
  unfold sub64, u64, bits. replace (a + 2 ^ 64 - a) with (2 ^ 64) by lia.
  apply N.Div0.mod_same.
Qed.

Lemma full_fragment k a n :
  record_fragment (R.mkReqState k a n 0 0 false) a n =
    (R.mkReqState k a n (byte_mask n) 0 false, Some 0).
Proof.
  unfold record_fragment. cbn [R.req_addr R.req_width].
  rewrite sub64_self, N.add_0_l, N.ltb_irrefl, N.shiftl_0_r.
  unfold byte_mask, u8, bits. rewrite N.Div0.mod_mod. reflexivity.
Qed.

Lemma full_load l m win p a n :
  data_seen p = false -> a < 2 ^ 64 -> width_ok n = true ->
  let x := xdp_access l m a n false 0 (code_word win) in
  let c := data_request l m win p a n None [(0, n)] in
  last_end c = R.EndOkNoCommit /\ final_memory c = x.
Proof.
  intros Hseen Ha Hw x c.
  assert (Hlo : 1 <= n) by (apply Bool.andb_true_iff in Hw; apply N.leb_le; tauto).
  assert (Haddr : u64 (a + 0) = a).
  { unfold u64, bits. rewrite N.add_0_r. now apply N.mod_small. }
  unfold c, data_request, addresses. cbn [map].
  unfold begin_request. rewrite Hseen, Hw, Haddr.
  cbn [negb orb andb R.req_kind_eqb latched data_seen reads]. unfold read_ram.
  cbn [R.req_kind R.req_mask R.req_addr R.req_width]. rewrite Hw.
  rewrite full_fragment.
  rewrite (proj2 (N.ltb_ge _ _) Hlo).
  cbn [N.eqb negb andb R.req_kind_eqb R.req_aborted with_data R.req_addr R.req_width R.req_data].
  unfold complete, end_request.
  cbn [with_data last_end final_memory R.req_kind R.req_mask R.req_data R.req_width].
  unfold slice. rewrite sub64_self, N.mul_0_r, N.shiftr_0_r, N.shiftl_0_r, N.lor_0_r.
  unfold low_bytes, bits.
  rewrite !N.Div0.mod_mod, !N.eqb_refl. split; reflexivity.
Qed.

Lemma full_store l m win p a n v :
  data_seen p = false -> a < 2 ^ 64 -> width_ok n = true ->
  let c := data_request l m win p a n (Some v) [(0, n)] in
  last_end c = R.EndOkStoreCommit a n (low_bytes n v) /\
  final_memory c = xdp_access l m a n true (low_bytes n v) (code_word win).
Proof.
  intros Hseen Ha Hw c.
  assert (Hlo : 1 <= n) by (apply Bool.andb_true_iff in Hw; apply N.leb_le; tauto).
  assert (Haddr : u64 (a + 0) = a).
  { unfold u64, bits. rewrite N.add_0_r. now apply N.mod_small. }
  unfold c, data_request, pieces. cbn [map].
  unfold begin_request. rewrite Hseen, Hw, Haddr.
  cbn [negb orb andb R.req_kind_eqb latched data_seen writes]. unfold write_ram.
  cbn [R.req_kind R.req_mask R.req_addr R.req_width]. rewrite Hw.
  rewrite full_fragment.
  cbn [N.eqb negb andb R.req_kind_eqb R.req_aborted with_data R.req_addr R.req_width R.req_data fst].
  unfold complete, end_request.
  cbn [put_fragment with_data last_end final_memory R.req_kind R.req_mask R.req_data
       R.req_width R.req_addr N.lor].
  rewrite (proj2 (N.ltb_ge _ _) Hlo).
  unfold slice. rewrite N.mul_0_r, N.shiftr_0_r, N.shiftl_0_r.
  unfold low_bytes, bits.
  rewrite !N.Div0.mod_mod.
  assert (U : u64 (v mod 2 ^ (8 * n)) = v mod 2 ^ (8 * n)).
  { unfold u64, bits. apply N.mod_small. eapply N.lt_le_trans.
    - apply N.mod_upper_bound. apply N.pow_nonzero. discriminate.
    - apply N.pow_le_mono_r; [discriminate|]. unfold width_ok in Hw.
      rewrite Bool.andb_true_iff, !N.leb_le in Hw. lia. }
  rewrite U, !N.Div0.mod_mod, !N.eqb_refl. split; reflexivity.
Qed.

(* Project only the GPR callbacks enabled during try_step.  Register zero
   reads as zero and discards writes.  A dirty scratch copy propagates
   invalidity after the destination write has cleared its old bit. *)
Record Gprs := gprs { regs : Bank; dirty : N }.
Definition reg g (i : nat) := if Nat.eqb i 0 then 0 else u32 (regs g i).
Definition dirty_read g i := negb (Nat.eqb i 0) && N.testbit (dirty g) (N.of_nat i).
Definition write_gpr g i v :=
  if Nat.eqb i 0 then g
  else gprs (set_reg (regs g) i (u32 v)) (N.clearbit (dirty g) (N.of_nat i)).
Definition scratch i :=
  ((5 <=? i) && (i <=? 7) || (13 <=? i) && (i <=? 17) || (28 <=? i))%nat.
Definition finish_copy g i size (invalid : bool) :=
  if (size =? 4) && invalid && scratch i then
    (gprs (regs g) (N.setbit (dirty g) (N.of_nat i)), false)
  else (g, invalid).

Record Frame := frame { frame_top : N; frame_return : N; frame_known : bool }.
Record State := state {
  pc : N; bank : Gprs; mem : Memory; bus : Port;
  current_frame : Frame; dirty_stack_top : N; prepared : bool; retired : N
}.

(* Control displacements are signed byte offsets. *)
Inductive Op :=
| Addi (rd rs : nat) (imm : Z)
| Upper (rd : nat) (relative : bool) (imm : Z)
| Load (rd base : nat) (off : Z) (n : N) (signed : bool) (frags : Schedule)
| Store (src base : nat) (off : Z) (n : N) (frags : Schedule)
| BranchEq (rs rt : nat) (off : Z) (equal : bool)
| Jal (rd : nat) (off : Z)
| Jalr (rd rs : nat) (off : Z)
| OtherLinear | Unknown.

Record Instruction := instruction { word : N }.
Record Config := config {
  environment : Layout; hw : Hardware; lookup_target : N;
  jit_frame : bool; zero_enabled : bool; base_E : bool;
  zero_helper_calls : N -> bool;
  program : N -> option Instruction
}.

(* Relocation metadata belongs to the pinned artifact. The width and
   decoded operation (including the scalar callback schedule) are functions
   of the raw word alone. Unsupported and over-wide encodings fail closed. *)
Definition zero_site cfg addr := zero_enabled cfg && zero_helper_calls cfg addr.
Definition zero_upper cfg addr := zero_site cfg (addr + 4).
Definition size ins := if field (word ins) 0 2 =? 3 then 4 else 2.
Definition reg_field w lo := N.to_nat (field w lo 5).
Definition s_offset w := signed_field (field w 7 5 + 32 * field w 25 7) 0 12.
Definition b_offset w :=
  signed_field (2 * field w 8 4 + 32 * field w 25 6 +
                2048 * field w 7 1 + 4096 * field w 31 1) 0 13.
Definition j_offset w :=
  signed_field (2 * field w 21 10 + 2048 * field w 20 1 +
                4096 * field w 12 8 + 1048576 * field w 31 1) 0 21.

Definition compressed_op w :=
  let rd := reg_field w 7 in
  let imm := signed_field (field w 2 5 + 32 * field w 12 1) 0 6 in
  if (N.land w 0xe003 =? 1) then Addi rd rd imm
  else if (N.land w 0xe07f =? 0x8002) && negb (Nat.eqb rd 0)
       then Jalr (if N.testbit w 12 then 1%nat else 0%nat) rd 0
  else Unknown.

Definition op ins :=
  let w := word ins in
  let rd := reg_field w 7 in
  let rs := reg_field w 15 in
  let rt := reg_field w 20 in
  let imm := signed_field w 20 12 in
  let f := field w 12 3 in
  let load := fun n signed => Load rd rs imm n signed [(0, n)] in
  let store := fun n => Store rt rs (s_offset w) n [(0, n)] in
  if 2 ^ (8 * size ins) <=? w then Unknown
  else if size ins =? 2 then compressed_op w
  else match field w 0 7 with
  | 0x13 => if f =? 0 then Addi rd rs imm else Unknown
  | 0x37 => Upper rd false (signed_field (N.land w 0xfffff000) 0 32)
  | 0x17 => Upper rd true (signed_field (N.land w 0xfffff000) 0 32)
  | 0x03 => match f with
            | 0 => load 1 true | 1 => load 2 true | 2 => load 4 true
            | 4 => load 1 false | 5 => load 2 false | _ => Unknown
            end
  | 0x23 => match f with 0 => store 1 | 1 => store 2 | 2 => store 4 | _ => Unknown end
  | 0x63 => if f <=? 1 then BranchEq rs rt (b_offset w) (f =? 0) else Unknown
  | 0x6f => Jal rd (j_offset w)
  | 0x67 => if f =? 0 then Jalr rd rs imm else Unknown
  | _ => Unknown
  end.

Lemma raw_words_determine_op i j : word i = word j -> size i = size j /\ op i = op j.
Proof. destruct i, j. cbn [word]. intros ->. split; reflexivity. Qed.

Example unsupported_linear_word : op (instruction 0x33) = Unknown.
Proof. reflexivity. Qed.

Example compressed_return :
  size (instruction 0x8082) = 2 /\ op (instruction 0x8082) = Jalr 0 1 0.
Proof. split; reflexivity. Qed.

Definition add_signed (x : N) (d : Z) := Z.to_N ((Z.of_N x + d) mod 2 ^ 32).
Definition sign_extend (n v : N) :=
  if N.testbit v (8 * n - 1) then u32 (v + 2 ^ 32 - 2 ^ (8 * n)) else u32 v.

Definition decode cfg addr ins :=
  let fall := u32 (addr + size ins) in
  let mk := fun target f r => xdp_shape_of (op ins) fall target f r in
  match op ins with
  | BranchEq _ _ d _ => mk (add_signed addr d) 1 0
  | Jal rd d =>
      let dst := add_signed addr d in
      if Nat.eqb rd 1 && negb (dst =? 0) && (dst =? lookup_target cfg)
      then mk fall 0 3 else mk dst 2 0
  | Jalr rd rs d =>
      let returns := Nat.eqb rd 0 && Nat.eqb rs 1 && Z.eqb d 0 in
      let helper := Nat.eqb rd 1 && (zero_site cfg addr || negb (lookup_target cfg =? 0)) in
      mk fall 3 (if returns then 4 else if helper then 3 else 0)
  | Load _ _ _ _ _ _ => mk fall 0 1
  | Store _ _ _ _ _ => mk fall 0 2
  | Unknown => mk fall 5 0
  | _ => mk fall 0 0
  end.

Definition can_initialize cfg isa xlen addr :=
  (isa =? 1) && (xlen =? 32) && (addr mod 2 =? 0) && negb (base_E cfg).
Definition initial addr r m :=
  state addr (gprs (fun i => if Nat.eqb i 0 then 0 else u32 (r i)) 0)
    m idle (frame 0 0 true) 0 false 0.

Definition helper_top cfg s :=
  if jit_frame cfg then reg (bank s) 21
  else if frame_return (current_frame s) =? 0 then stack_top (environment cfg)
       else frame_top (current_frame s).

Definition dispatch_helper cfg s link raw :=
  let l := environment cfg in
  let g := bank s in
  let sp := reg g 2 in
  let top := helper_top cfg s in
  let base := if jit_frame cfg then sub64 top 512 else sp in
  if base_E cfg || negb (frame_known (current_frame s)) ||
     negb (sp mod 16 =? 0) || negb (N.land (dirty g) 0x1c00 =? 0) ||
     (jit_frame cfg && negb ((top =? sub64 (stack_top l) 80) && (base =? sp)))
  then refused s 5
  else let site := call (reg g 10) (reg g 11) (reg g 12) in
       let h := invoke_helper l (mem s) site base top raw in
       let x := reply h in
       let g' := gprs (set_reg (regs g) 10 (u32 (answer x))) 0xf003f8e2 in
       let s' := state (u32 link) g' (after x) (bus s) (current_frame s)
                       (N.max sp (dirty_stack_top s)) (prepared s) (retired s) in
       from_transfer (if status (event x) =? 0 then s' else s) x (markers h).

Definition update_frame f (called returns : bool) link sp target :=
  if called then
    if frame_return f =? 0 then frame sp link (frame_known f)
    else frame (frame_top f) (frame_return f) false
  else if returns && (target =? frame_return f)
       then frame (frame_top f) 0 (frame_known f) else f.

Definition after_retirement cfg s ins target g p m (redirected wrote_link returns : bool) :=
  let fall := u64 (pc s + size ins) in
  let link := reg g 1 in
  let called := wrote_link && redirected && (link =? fall) in
  let token := zero_upper cfg (pc s) && negb redirected && (size ins =? 4) && (target =? fall) in
  let advance := fun f => state target g m p f (dirty_stack_top s) token (u64 (retired s + 1)) in
  let s' := advance (current_frame s) in
  if target =? 0xfffffffe then
    if returns && redirected && (N.land link 0xfffffffe =? target)
    then finish s' (reg g 10) else refused s' 5
  else if zero_site cfg (pc s) || ((target =? lookup_target cfg) && negb (lookup_target cfg =? 0))
  then if called && (target =? lookup_target cfg) && (negb (zero_site cfg (pc s)) || prepared s)
       then dispatch_helper cfg s' link (word ins) else refused s' 5
  else if zero_enabled cfg || negb (lookup_target cfg =? 0) then
    retire (advance (update_frame (current_frame s) called returns link (reg g 2) target)) []
  else retire s' [].

Definition with_prefix {S} prefix (r : Run S) :=
  run (next r) (code r) (at_offset r) (fault_width r) (action r) (prefix ++ trace r).

(* Use unbounded endpoint arithmetic after forming the RV32 address. The
   cleared watermark (zero) denotes an empty dirty interval. *)
Definition dirty_overlap lo hi a n :=
  (lo <? hi) && (0 <? n) && (a <? hi) && (lo <? a + n).

Lemma dirty_overlap_exact lo hi a n :
  dirty_overlap lo hi a n = true <->
  exists i, lo <= i < hi /\ a <= i < a + n.
Proof.
  unfold dirty_overlap. rewrite !Bool.andb_true_iff, !N.ltb_lt.
  split; [intros; exists (N.max lo a)|intros (i & H & K)]; lia.
Qed.

Definition memory_step cfg s ins win p base off n schedule
    (src : option nat) rd (signed : bool) :=
  let g := bank s in
  let a := add_signed (reg g base) off in
  let store := option_map (reg g) src in
  let l := environment cfg in
  let invalid := match src with
    | Some i => dirty_read g i
    | None => dirty_overlap (stack_base l) (dirty_stack_top s) a n
    end in
  let access := match src with Some _ => R.AccWrite | None => R.AccRead end in
  if dirty_read g base || invalid || negb (permitted (hw cfg) access a n) then refused s 5
  else let c := data_request l (mem s) win p a n store schedule in
       let x := final_memory c in
       match last_end c with
       | R.EndAbort => refused s 5
       | _ =>
           let events := access_trace a x in
           if status (event x) =? 0 then
             let g' := match src with
               | None => write_gpr g rd (if signed then sign_extend n (answer x) else answer x)
               | Some _ => g
               end in
             with_prefix events
               (after_retirement cfg s ins (u32 (pc s + size ins)) g' (final_port c)
                                 (after x) false (Nat.eqb rd 1) false)
           else from_transfer s x events
       end.

Theorem load_crossing_dirty_base_refused cfg s ins win p base off n fs rd signed :
  let lo := stack_base (environment cfg) in
  let a := add_signed (reg (bank s) base) off in
  a < lo -> lo < a + n -> lo < dirty_stack_top s ->
  memory_step cfg s ins win p base off n fs None rd signed = refused s 5.
Proof.
  intros lo a Ha Hend Hdirty.
  assert (H : dirty_overlap lo (dirty_stack_top s) a n = true).
  { apply dirty_overlap_exact. exists lo. lia. }
  unfold memory_step. unfold lo, a in H. rewrite H, Bool.orb_true_r. reflexivity.
Qed.

Example dirty_stack_boundaries :
  (dirty_overlap 0x4c00 0x4ff0 0x4bfe 4,
   dirty_overlap 0x4c00 0x4ff0 0x4bfc 4,
   dirty_overlap 0x4c00 0x4ff0 0x4ff0 4,
   dirty_overlap 0x4c00 0 0x4bfe 4) = (true, false, false, false).
Proof. reflexivity. Qed.

Definition execute cfg s ins win p :=
  let g := bank s in
  let fall := u32 (pc s + size ins) in
  let advance := fun target g' => after_retirement cfg s ins target g' p (mem s) in
  match op ins with
  | Addi rd rs imm =>
      let g1 := write_gpr g rd (add_signed (reg g rs) imm) in
      let '(g2, invalid) := if Z.eqb imm 0 then finish_copy g1 rd (size ins) (dirty_read g rs)
                            else (g1, dirty_read g rs) in
      if invalid then refused s 5 else advance fall g2 false (Nat.eqb rd 1) false
  | Upper rd relative imm =>
      let v := add_signed (if relative then pc s else 0) imm in
      advance fall (write_gpr g rd v) false (Nat.eqb rd 1) false
  | Load rd base d n signed fs => memory_step cfg s ins win p base d n fs None rd signed
  | Store src base d n fs => memory_step cfg s ins win p base d n fs (Some src) 0 false
  | BranchEq rs rt off equal =>
      if dirty_read g rs || dirty_read g rt then refused s 5
      else let take := Bool.eqb equal (reg g rs =? reg g rt) in
           advance (if take then add_signed (pc s) off else fall) g take false false
  | Jal rd off =>
      advance (add_signed (pc s) off) (write_gpr g rd fall) true (Nat.eqb rd 1) false
  | Jalr rd rs off =>
      if dirty_read g rs then refused s 5
      else let target := N.land (add_signed (reg g rs) off) 0xfffffffe in
           let returns := Nat.eqb rd 0 && Nat.eqb rs 1 && Z.eqb off 0 in
           advance target (write_gpr g rd fall) true (Nat.eqb rd 1) returns
  | OtherLinear | Unknown => refused s 5
  end.

Definition xdp_step cfg s isa :=
  if negb (isa =? 1) || base_E cfg || negb (u32 (pc s) =? pc s) then refused s 5
  else match program cfg (pc s) with
  | None => refused s 5
  | Some ins =>
      let n := size ins in
      if negb ((n =? 2) || (n =? 4)) ||
         negb (permitted (hw cfg) R.AccExec (pc s) n) then refused s 5
      else let win := window (pc s) (word ins) n in
           let p := fetch_code win (latched (bus s)) in
           match phase p with
           | ReqIdle => execute cfg s ins win p
           | _ => refused s 5
           end
  end.

Definition raw_at (p : N -> option Instruction) addr := option_map word (p addr).

Lemma same_fetch p q addr : raw_at p addr = raw_at q addr -> p addr = q addr.
Proof.
  unfold raw_at. destruct (p addr) as [[w]|], (q addr) as [[v]|]; cbn; congruence.
Qed.

Theorem raw_words_determine_step l hw target jit zero e sites p q s :
  (forall addr, raw_at p addr = raw_at q addr) ->
  xdp_step (config l hw target jit zero e sites p) s 1 =
  xdp_step (config l hw target jit zero e sites q) s 1.
Proof.
  intro H. unfold xdp_step. cbn [program].
  rewrite (same_fetch _ _ _ (H (pc s))). reflexivity.
Qed.

(* A split load samples the full flat value once. Subsequent fragments
   cannot depend on a different backend, even if called out of order. *)
Theorem first_read_samples_whole win read s a w r off :
  R.req_kind s = R.ReqLoad -> width_ok w = true -> R.req_mask s = 0 ->
  1 <= R.req_width s -> record_fragment s a w = (r, Some off) ->
  let v := low_bytes (R.req_width s) (read (R.req_addr s) (R.req_width s)) in
  read_ram win read s false true a w = (with_data r v, slice v off w).
Proof.
  intros Hk Hw Hz Hin Hrec. unfold read_ram.
  rewrite Hk, Hw, Hz, Hrec, (proj2 (N.ltb_ge _ _) Hin). reflexivity.
Qed.

Theorem later_reads_ignore_backend win read1 read2 s a w :
  R.req_mask s <> 0 ->
  read_ram win read1 s false true a w = read_ram win read2 s false true a w.
Proof.
  intro H. unfold read_ram. rewrite (proj2 (N.eqb_neq _ _) H). reflexivity.
Qed.

Lemma write_bytes_below mem addr bs x :
  x < addr -> R.write_bytes_phys mem addr bs x = mem x.
Proof.
  revert mem addr. induction bs as [|b rest IH]; intros mem addr Hlt; [reflexivity|].
  cbn [R.write_bytes_phys]. rewrite IH by lia.
  rewrite (proj2 (N.eqb_neq x addr) ltac:(lia)). reflexivity.
Qed.

Lemma flat_read_encoded mem a n v :
  read_le (R.write_bytes_phys mem a (R.encode_le_bytes n v)) a n =
  low_bytes (N.of_nat n) v.
Proof.
  revert mem a v. induction n as [|k IH]; intros mem a v.
  - change (0 = v mod 1). now rewrite N.mod_1_r.
  - cbn [R.encode_le_bytes R.write_bytes_phys read_le].
    rewrite write_bytes_below by lia. rewrite N.eqb_refl, IH.
    unfold low_bytes, u8, bits. rewrite Nat2N.inj_succ.
    replace (8 * N.succ (N.of_nat k)) with (8 + 8 * N.of_nat k) by lia.
    rewrite N.pow_add_r, N.Div0.mod_mul_r, N.Div0.mod_mod. reflexivity.
Qed.

Theorem flat_write_read mem a w v :
  flat_read (flat_write mem a w v) a w = low_bytes w v.
Proof. unfold flat_read, flat_write. now rewrite flat_read_encoded, N2Nat.id. Qed.
