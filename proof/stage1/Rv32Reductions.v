(** * Concrete Local Obligation 3: Six Guarded RV32 Memory Reductions ([Rv32Reductions])

    Models the six reductions in [src/whole_model/rv32/reductions.rs].
    The reference functions follow selected behaviors from [model/rv32-xdp.ir]
    and [model/upstream/rv32-memory.sail].

    - Rule 0 ([zsplit_on_page_boundary -> zsailspan_bare_split]):
      Full bare M-mode call-context read+write refinement ([bare_split_context_exact])
      under [vaddr <= 2^32 - w], plus [bare_split_wrap_counterexample];
    - Rule 1 ([zpmpCheck -> zsailspan_off_pmp]):
      Faithful pinned Jib semantics ([model/rv32-xdp.ir:38545-38635]):
      * [sys_pmp_count = 0] returns [true] (no exception) unconditionally in
        ALL privilege modes (including User/Supervisor);
      * [sys_pmp_count > 0] scans entries [0 .. n - 1] with access width [w]
        and 3-way match [PmpNoMatch | PmpPartialMatch | PmpFullMatch]
        ([PmpPartialMatch] faults immediately; [A = 0] OFF always returns
        [PmpNoMatch]; exhaustion with [n > 0] allows only in Machine mode);
      * Stateful [Rv32Lets] ([let_pmp_count], [let_other]) scoped [replace_count]
        ([src/whole_model/rv32/reductions.rs:264-272, 405-422]) restores exact
        structural equality [env_lets e_after = env_lets e_before] on BOTH
        [CallOk] and [CallErr] exits (zero functional extensionality);
    - Rule 2 ([zmatching_pma_region -> zsailspan_first_pma]):
      First PMA region [[0, 2^32)] with 34-bit [paddr <= 2^32 - w] non-wraparound;
    - Rules 3 & 4 ([zmag_pma_check -> zsailspan_aligned_mag],
      [zis_aligned_vaddr -> zsailspan_byte_aligned]):
      For [w in {1, 2, 4, 8}], low [log2(w)] bits zero iff [addr mod w = 0],
      AND exact Jib [zmag_pma_check] return type ([MagResult := MagOk Splittability N
      | MagErr N], returning [MagOk CannotSplit 0] on aligned accesses matching
      [model/rv32-xdp.ir:75551-75555] and delegating to parameterized
      [upstream_misaligned_mag] on misaligned accesses);
    - Rule 5 ([zrv32_record_fragment -> zsailspan_first_fragment]):
      Full [model/upstream/rv32-memory.sail:35-67] lifecycle, arbitrary-length
      fragment list composition, AND exact store-commit truncation
      [req_data mod 2 ^ (8 * req_width)] matching [truncate(rv32_request_data, 8 * width)].

    Zero custom axioms; compiles cleanly under Rocq 9.2 [Stdlib]. *)

From Stdlib Require Import List Bool Arith NArith Lia.
Import ListNotations.

Module Rv32Reductions.

Definition bit_slice (x hi lo : N) : N :=
  N.modulo (N.shiftr x lo) (2 ^ (hi - lo + 1)).

Definition bit_at (x idx : N) : N := bit_slice x idx idx.

Inductive Privilege : Type := PrivUser | PrivSupervisor | PrivMachine.

Definition priv_eqb (a b : Privilege) : bool :=
  match a, b with
  | PrivUser, PrivUser | PrivSupervisor, PrivSupervisor | PrivMachine, PrivMachine => true
  | _, _ => false
  end.

(** ** Rule 0: Bare M-Mode Unsplit in Call Context ([zsailspan_bare_split]) *)

Definition add32 (a b : N) : N := N.modulo (a + b) (2 ^ 32).

Definition translate_bare (vaddr : N) : N := N.modulo vaddr (2 ^ 32).

Definition bare_guard (vaddr : N) (w : N) (eff cur : Privilege) (mstatus_bits : N) : bool :=
  N.leb 1 w && N.leb w 8 &&
  priv_eqb eff PrivMachine && priv_eqb cur PrivMachine &&
  N.eqb (bit_at mstatus_bits 17) 0 &&
  N.ltb vaddr (2 ^ 32) &&
  N.leb vaddr (2 ^ 32 - w).

Definition read_bytes_phys (mem : N -> N) (paddr : N) (n : nat) : list N :=
  map (fun i => mem (paddr + N.of_nat i)%N) (seq 0 n).

Definition read_bytes_v32 (mem : N -> N) (vaddr : N) (n : nat) : list N :=
  map (fun i => mem (translate_bare (add32 vaddr (N.of_nat i)))) (seq 0 n).

Fixpoint write_bytes_phys (mem : N -> N) (paddr : N) (bs : list N) : N -> N :=
  match bs with
  | [] => mem
  | b :: rest =>
      let mem1 := fun a => if N.eqb a paddr then b else mem a in
      write_bytes_phys mem1 (paddr + 1)%N rest
  end.

Lemma seq_add_map n a :
  seq a n = map (fun i => (a + i)%nat) (seq 0 n).
Proof.
  revert a. induction n as [|k IH]; intro a; simpl; [reflexivity|].
  f_equal; [lia|].
  rewrite (IH (S a)).
  rewrite <- (seq_shift k 0), map_map.
  apply map_ext. intro x. lia.
Qed.

Lemma read_bytes_phys_split mem base n1 n2 :
  read_bytes_phys mem base (n1 + n2) =
  read_bytes_phys mem base n1 ++ read_bytes_phys mem (base + N.of_nat n1)%N n2.
Proof.
  unfold read_bytes_phys.
  rewrite seq_app, map_app. f_equal.
  rewrite seq_add_map, map_map.
  apply map_ext. intro i. f_equal. lia.
Qed.

Lemma write_bytes_phys_app mem base b1 b2 :
  write_bytes_phys mem base (b1 ++ b2) =
  write_bytes_phys (write_bytes_phys mem base b1) (base + N.of_nat (length b1))%N b2.
Proof.
  revert mem base. induction b1 as [|b rest IH]; intros mem base; simpl.
  - rewrite N.add_0_r. reflexivity.
  - rewrite IH. f_equal. lia.
Qed.

Theorem bare_split_context_exact mem vaddr w1 w2 eff cur mstatus (b1 b2 : list N) :
  let w := (w1 + w2)%nat in
  (1 <= w2)%nat ->
  bare_guard vaddr (N.of_nat w) eff cur mstatus = true ->
  length b1 = w1 ->
  translate_bare (add32 vaddr (N.of_nat w1)) = (vaddr + N.of_nat w1)%N /\
  read_bytes_v32 mem vaddr w1 ++
    read_bytes_v32 mem (add32 vaddr (N.of_nat w1)) w2 =
    read_bytes_phys mem (translate_bare vaddr) w /\
  write_bytes_phys
    (write_bytes_phys mem (translate_bare vaddr) b1)
    (translate_bare (add32 vaddr (N.of_nat w1))) b2 =
  write_bytes_phys mem (translate_bare vaddr) (b1 ++ b2).
Proof.
  intros w Hw2 Hg Hlen1.
  unfold bare_guard in Hg.
  rewrite !Bool.andb_true_iff, !N.leb_le, !N.ltb_lt in Hg.
  destruct Hg as ((((((_ & Hw8) & _) & _) & _) & Hv32) & Hnowr).
  unfold w in Hw8, Hnowr.
  assert (Hsum : (vaddr + N.of_nat w1 + N.of_nat w2 <= 2 ^ 32)%N).
  { change (2 ^ 32)%N with 4294967296%N in *. rewrite Nat2N.inj_add in Hw8, Hnowr. lia. }
  assert (Hv_tr : translate_bare vaddr = vaddr).
  { unfold translate_bare. apply N.mod_small. exact Hv32. }
  assert (Hadd_eq : add32 vaddr (N.of_nat w1) = (vaddr + N.of_nat w1)%N).
  { unfold add32. apply N.mod_small. lia. }
  assert (Htr2 : translate_bare (add32 vaddr (N.of_nat w1)) = (vaddr + N.of_nat w1)%N).
  { rewrite Hadd_eq. unfold translate_bare. apply N.mod_small. lia. }
  split; [exact Htr2 | split].
  - unfold w. rewrite Hv_tr, read_bytes_phys_split. f_equal.
    + unfold read_bytes_v32, read_bytes_phys.
      apply map_ext_in. intros i Hi. apply in_seq in Hi.
      f_equal. unfold translate_bare, add32.
      rewrite (N.mod_small (vaddr + N.of_nat i) (2 ^ 32)) by lia.
      apply N.mod_small. lia.
    + unfold read_bytes_v32, read_bytes_phys.
      apply map_ext_in. intros i Hi. apply in_seq in Hi.
      f_equal. rewrite Hadd_eq. unfold translate_bare, add32.
      rewrite (N.mod_small (vaddr + N.of_nat w1 + N.of_nat i) (2 ^ 32)) by lia.
      apply N.mod_small. lia.
  - rewrite Hv_tr, Htr2, write_bytes_phys_app, Hlen1. reflexivity.
Qed.

Theorem bare_split_wrap_counterexample :
  let vaddr := (2 ^ 32 - 1)%N in
  translate_bare (add32 vaddr 1) = 0%N /\
  (translate_bare vaddr + 1 = 2 ^ 32)%N /\
  translate_bare (add32 vaddr 1) <> (translate_bare vaddr + 1)%N.
Proof.
  simpl. split; [reflexivity | split; [reflexivity | discriminate]].
Qed.

(** ** Rule 1: Faithful Pinned-Jib PMP Semantics & Structural [Rv32Lets] Restore *)

Inductive AccessType : Type := AccRead | AccWrite | AccExec.

(** 3-way PMP address match outcome matching [zpmpMatchAddr] in
    [model/rv32-xdp.ir:38620-38625]. *)
Inductive PmpMatch : Type :=
| PmpNoMatch
| PmpPartialMatch
| PmpFullMatch.

Record PmpEntry : Type := mkPmpEntry {
  pmp_cfg_byte : N;
  (** Address/width match function; entries with [A = 0] ([OFF]) always return
      [PmpNoMatch] in RISC-V [zpmpMatchAddr]. *)
  pmp_match_range : N -> N -> PmpMatch;
}.

Definition pmp_a_field (cfg_byte : N) : N := bit_slice cfg_byte 4 3.
Definition pmp_r (cfg_byte : N) : bool := N.eqb (bit_at cfg_byte 0) 1.
Definition pmp_w (cfg_byte : N) : bool := N.eqb (bit_at cfg_byte 1) 1.
Definition pmp_x (cfg_byte : N) : bool := N.eqb (bit_at cfg_byte 2) 1.
Definition pmp_l (cfg_byte : N) : bool := N.eqb (bit_at cfg_byte 7) 1.

Definition pmp_perm_allows (cfg_byte : N) (acc : AccessType) : bool :=
  match acc with
  | AccRead => pmp_r cfg_byte
  | AccWrite => pmp_w cfg_byte
  | AccExec => pmp_x cfg_byte
  end.

(** Entry match wrapper enforcing [A = 0 (OFF) => PmpNoMatch]. *)
Definition pmp_eval_match (e : PmpEntry) (paddr w : N) : PmpMatch :=
  if N.eqb (pmp_a_field (pmp_cfg_byte e)) 0 then PmpNoMatch
  else pmp_match_range e paddr w.

(** Non-zero PMP entry scan matching [model/rv32-xdp.ir:38568-38635]:
    - [PmpNoMatch]: continue to next entry;
    - [PmpPartialMatch]: immediate access fault ([false]);
    - [PmpFullMatch]: enforce permissions (Machine unlocked allows; locked or U/S enforces R/W/X);
    - Exhaustion after scanning [n > 0] entries: Machine allows, U/S faults. *)
Fixpoint pmp_scan_entries (priv : Privilege) (acc : AccessType)
    (entries : nat -> PmpEntry) (paddr w : N) (idx fuel : nat) : bool :=
  match fuel with
  | 0 => priv_eqb priv PrivMachine
  | S fuel' =>
      let e := entries idx in
      match pmp_eval_match e paddr w with
      | PmpNoMatch => pmp_scan_entries priv acc entries paddr w (S idx) fuel'
      | PmpPartialMatch => false
      | PmpFullMatch =>
          match priv with
          | PrivMachine =>
              if pmp_l (pmp_cfg_byte e) then pmp_perm_allows (pmp_cfg_byte e) acc else true
          | _ => pmp_perm_allows (pmp_cfg_byte e) acc
          end
      end
  end.

(** Exact pinned-Jib [zpmpCheck] ([model/rv32-xdp.ir:38545-38559]):
    when [sys_pmp_count == 0], immediately returns [true] ([None] exception)
    in ALL privilege modes (User, Supervisor, and Machine)! *)
Definition upstream_pmp_check (priv : Privilege) (acc : AccessType)
    (entries : nat -> PmpEntry) (paddr w : N) (sys_pmp_count : nat) : bool :=
  match sys_pmp_count with
  | 0 => true
  | S _ => pmp_scan_entries priv acc entries paddr w 0 sys_pmp_count
  end.

Definition pmp_disabled_guard (priv : Privilege) (n : nat) (entries : nat -> PmpEntry) : Prop :=
  (n = 0)%nat \/
  (priv = PrivMachine /\ forall i, (i < n)%nat -> pmp_a_field (pmp_cfg_byte (entries i)) = 0%N).

Lemma pmp_scan_entries_all_off priv acc entries paddr w idx fuel :
  (forall i, (idx <= i < idx + fuel)%nat -> pmp_a_field (pmp_cfg_byte (entries i)) = 0%N) ->
  pmp_scan_entries priv acc entries paddr w idx fuel = priv_eqb priv PrivMachine.
Proof.
  revert idx. induction fuel as [|k IH]; intros idx Hall; simpl.
  - reflexivity.
  - unfold pmp_eval_match. rewrite (Hall idx ltac:(lia)), N.eqb_refl.
    apply IH. intros i Hi. apply Hall. lia.
Qed.

(** Theorem 3.1a (Faithful Pinned-Jib PMP Refinement):
    Under [pmp_disabled_guard], running [upstream_pmp_check] with
    [sys_pmp_count = 0] equals running with the real [sys_pmp_count = n],
    including [sys_pmp_count = 0] allowing all privileges and [A = 0] skipping
    partial/full match checks. *)
Theorem off_pmp_exact priv acc entries paddr w n :
  pmp_disabled_guard priv n entries ->
  upstream_pmp_check priv acc entries paddr w n =
  upstream_pmp_check priv acc entries paddr w 0.
Proof.
  intros [-> | [-> Hall]].
  - reflexivity.
  - destruct n as [|k]; [reflexivity|].
    unfold upstream_pmp_check.
    rewrite pmp_scan_entries_all_off; [reflexivity|].
    intros i Hi. apply Hall. lia.
Qed.

(** Regression probe (Round-2 B4): [sys_pmp_count = 0] allows User mode in
    pinned [model/rv32-xdp.ir:38545-38559]. *)
Lemma zero_pmp_user_allows (es : nat -> PmpEntry) paddr w :
  pmp_disabled_guard PrivUser 0 es /\
  upstream_pmp_check PrivUser AccRead es paddr w 0 = true.
Proof. split; [left; reflexivity | reflexivity]. Qed.

(** Structured [let]-binding record modeling [Frame::lets_mut] and
    [replace_count] in [src/whole_model/rv32/reductions.rs:264-272, 405-422].
    Using a structured record guarantees exact structural equality restoration
    ([env_lets e_after = env_lets e_before]) with ZERO extensionality axioms! *)
Record Rv32Lets : Type := mkRv32Lets {
  let_pmp_count : N;
  let_other : N;
}.

Record Rv32LetsEnv (State : Type) : Type := mkLetsEnv {
  env_lets : Rv32Lets;
  env_state : State;
}.

Arguments mkLetsEnv {State} _ _.
Arguments env_lets {State} _.
Arguments env_state {State} _.

Definition replace_pmp_count {State : Type} (new_val : N) (e : Rv32LetsEnv State)
    : N * Rv32LetsEnv State :=
  let old := let_pmp_count (env_lets e) in
  let lets' := mkRv32Lets new_val (let_other (env_lets e)) in
  (old, mkLetsEnv lets' (env_state e)).

Inductive CallOutcome (Ret Err : Type) : Type :=
| CallOk (r : Ret)
| CallErr (err : Err).

Arguments CallOk {Ret Err} _.
Arguments CallErr {Ret Err} _.

Definition run_with_scoped_pmp_zero {State Ret Err : Type}
    (body : Rv32LetsEnv State -> CallOutcome Ret Err * Rv32LetsEnv State)
    (e0 : Rv32LetsEnv State)
    : CallOutcome Ret Err * Rv32LetsEnv State :=
  let '(saved, e1) := replace_pmp_count 0%N e0 in
  let '(res, e2) := body e1 in
  let '(_, e3) := replace_pmp_count saved e2 in
  (res, e3).

(** Theorem 3.1b (Structural Scoped [replace_count] Restoration):
    For ANY body preserving [env_lets], [run_with_scoped_pmp_zero] restores
    [env_lets] with exact structural equality ([=]) on BOTH [CallOk] and
    [CallErr] exits. *)
Theorem off_pmp_restores_lets {State Ret Err : Type}
    (body : Rv32LetsEnv State -> CallOutcome Ret Err * Rv32LetsEnv State)
    (Hbody_preserves_lets : forall e, env_lets (snd (body e)) = env_lets e)
    (e0 : Rv32LetsEnv State) :
  env_lets (snd (run_with_scoped_pmp_zero body e0)) = env_lets e0.
Proof.
  destruct e0 as [[cnt oth] st].
  unfold run_with_scoped_pmp_zero, replace_pmp_count; simpl.
  specialize (Hbody_preserves_lets (mkLetsEnv (mkRv32Lets 0%N oth) st)).
  destruct (body (mkLetsEnv (mkRv32Lets 0%N oth) st)) as [res e2].
  simpl in Hbody_preserves_lets |- *.
  rewrite Hbody_preserves_lets. reflexivity.
Qed.

(** ** Rule 2: First PMA Region Coverage ([zsailspan_first_pma]) *)

Record PmaRegion : Type := mkPmaRegion {
  pma_base : N;
  pma_size : N;
}.

Definition pma_contains (r : PmaRegion) (paddr w : N) : bool :=
  N.leb (pma_base r) paddr &&
  N.leb (paddr + w) (pma_base r + pma_size r).

Fixpoint matching_pma_region (rs : list PmaRegion) (paddr w : N) : option PmaRegion :=
  match rs with
  | [] => None
  | r :: rest =>
      if pma_contains r paddr w then Some r
      else matching_pma_region rest paddr w
  end.

Definition covered_guard (rs : list PmaRegion) (paddr w : N) : Prop :=
  match rs with
  | r :: _ =>
      (1 <= w <= 8)%N /\
      pma_base r = 0%N /\
      pma_size r = (2 ^ 32)%N /\
      (paddr < 2 ^ 34)%N /\
      (paddr <= 2 ^ 32 - w)%N
  | [] => False
  end.

Theorem first_pma_exact r rest paddr w :
  covered_guard (r :: rest) paddr w ->
  matching_pma_region (r :: rest) paddr w = Some r /\
  (paddr + w <= 2 ^ 32)%N /\
  (paddr + w < 2 ^ 34)%N.
Proof.
  intros (Hw & Hbase & Hsize & Hp34 & Hlim).
  assert (Hsum : (paddr + w <= 2 ^ 32)%N) by lia.
  assert (Hsum34 : (paddr + w < 2 ^ 34)%N).
  { change (2 ^ 32)%N with 4294967296%N in Hsum.
    change (2 ^ 34)%N with 17179869184%N. lia. }
  split; [|split; [exact Hsum | exact Hsum34]].
  simpl. unfold pma_contains. rewrite Hbase, Hsize.
  assert (H1 : N.leb 0 paddr = true) by (apply N.leb_le; lia).
  assert (H2 : N.leb (paddr + w) (0 + 2 ^ 32) = true) by (apply N.leb_le; lia).
  rewrite H1, H2. reflexivity.
Qed.

(** ** Rules 3 & 4: Alignment & Faithful Jib [zmag_pma_check] Return Type *)

Definition aligned_guard (p w : N) : bool :=
  if N.eqb w 1 then true
  else if N.eqb w 2 then N.eqb (bit_slice p 0 0) 0
  else if N.eqb w 4 then N.eqb (bit_slice p 1 0) 0
  else if N.eqb w 8 then N.eqb (bit_slice p 2 0) 0
  else false.

Definition is_aligned (p w : N) : bool :=
  N.eqb (N.modulo p w) 0.

Theorem aligned_guard_exact p w :
  (w = 1 \/ w = 2 \/ w = 4 \/ w = 8)%N ->
  aligned_guard p w = is_aligned p w.
Proof.
  intros [-> | [-> | [-> | ->]]]; unfold aligned_guard, is_aligned, bit_slice; simpl.
  - now rewrite N.mod_1_r.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

(** Faithful [Splittability] and [MagResult] types matching
    [model/rv32-xdp.ir:75551-75567] and [src/whole_model/rv32/reductions.rs:365-372]:
    on aligned accesses, returns [MagOk CannotSplit 0]; on misaligned accesses,
    delegates to the parameterized upstream MAG/PMA exception policy [misaligned_policy]. *)
Inductive Splittability : Type :=
| CannotSplit
| CanSplit.

Inductive MagResult : Type :=
| MagOk (sp : Splittability) (mag_width : N)
| MagErr (exc : N).

Definition upstream_mag_pma_check (misaligned_policy : N -> N -> MagResult) (p w : N) : MagResult :=
  if is_aligned p w then MagOk CannotSplit 0%N else misaligned_policy p w.

Definition fast_mag_pma_check (misaligned_policy : N -> N -> MagResult) (p w : N) : MagResult :=
  if aligned_guard p w then MagOk CannotSplit 0%N else upstream_mag_pma_check misaligned_policy p w.

Theorem aligned_mag_exact misaligned_policy p w :
  (w = 1 \/ w = 2 \/ w = 4 \/ w = 8)%N ->
  fast_mag_pma_check misaligned_policy p w =
  upstream_mag_pma_check misaligned_policy p w.
Proof.
  intro Hw. unfold fast_mag_pma_check, upstream_mag_pma_check.
  rewrite aligned_guard_exact by exact Hw.
  destruct (is_aligned p w); reflexivity.
Qed.

(** Regression probe (Round-2 B4): aligned addresses [4] and [8] both yield
    the identical [MagOk CannotSplit 0] (NOT address-dependent [Some (p, 0)]). *)
Lemma mag_aligned_4_eq_8 misaligned_policy :
  fast_mag_pma_check misaligned_policy 4 4 = fast_mag_pma_check misaligned_policy 8 4 /\
  fast_mag_pma_check misaligned_policy 4 4 = MagOk CannotSplit 0%N.
Proof. split; reflexivity. Qed.

(** ** Rule 5: Full [rv32-memory.sail] Lifecycle, Arbitrary-Length Fragments & Truncated Store Commit *)

Inductive Rv32ReqKind : Type :=
| ReqFetch
| ReqLoad
| ReqStore
| ReqUnsupported.

Definition req_kind_eqb (a b : Rv32ReqKind) : bool :=
  match a, b with
  | ReqFetch, ReqFetch | ReqLoad, ReqLoad
  | ReqStore, ReqStore | ReqUnsupported, ReqUnsupported => true
  | _, _ => false
  end.

Definition byte_mask8 (w : N) : N :=
  N.modulo (N.shiftl 1 w + 256 - 1) 256.

Lemma byte_mask8_closed w :
  (1 <= w <= 8)%N ->
  byte_mask8 w = N.modulo (2 ^ w - 1) 256 /\
  byte_mask8 w = (2 ^ w - 1)%N.
Proof.
  intros [Hlo Hhi].
  assert (Hcases : (w = 1 \/ w = 2 \/ w = 3 \/ w = 4 \/
                    w = 5 \/ w = 6 \/ w = 7 \/ w = 8)%N) by lia.
  destruct Hcases as [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]];
    unfold byte_mask8; split; reflexivity.
Qed.

Lemma byte_mask8_full : byte_mask8 8 = 255%N.
Proof. reflexivity. Qed.

Record ReqState : Type := mkReqState {
  req_kind : Rv32ReqKind;
  req_addr : N;
  req_width : N;
  req_mask : N;
  req_data : N;
  req_aborted : bool;
}.

Definition abort_req (st : ReqState) : ReqState :=
  mkReqState ReqUnsupported (req_addr st) (req_width st) (req_mask st) (req_data st) true.

Definition upstream_record_fragment (st : ReqState) (addr w : N)
    : ReqState * option N :=
  let offset := N.modulo (addr + 2 ^ 64 - req_addr st) (2 ^ 64) in
  if N.ltb (req_width st) (offset + w) then
    (abort_req st, None)
  else
    let mask := N.modulo (N.shiftl (byte_mask8 w) offset) 256 in
    if negb (N.eqb (N.land (req_mask st) mask) 0) then
      (abort_req st, None)
    else
      let new_mask := N.lor (req_mask st) mask in
      (mkReqState (req_kind st) (req_addr st) (req_width st) new_mask (req_data st) (req_aborted st), Some offset).

Definition first_fragment_guard (st : ReqState) (addr w : N) : bool :=
  N.leb 1 w && N.leb w 8 &&
  N.leb 1 (req_width st) && N.leb (req_width st) 8 &&
  N.leb w (req_width st) &&
  N.eqb (req_mask st) 0 &&
  N.eqb addr (req_addr st).

Definition fast_record_fragment (st : ReqState) (addr w : N)
    : ReqState * option N :=
  if first_fragment_guard st addr w then
    let new_mask := N.modulo (N.shiftl 1 w - 1) 256 in
    (mkReqState (req_kind st) (req_addr st) (req_width st) new_mask (req_data st) (req_aborted st), Some 0%N)
  else
    upstream_record_fragment st addr w.

Lemma sub_self_mod64 a :
  (a < 2 ^ 64)%N ->
  N.modulo (a + 2 ^ 64 - a) (2 ^ 64) = 0%N.
Proof.
  intro Ha.
  replace (a + 2 ^ 64 - a)%N with (2 ^ 64)%N by lia.
  apply N.Div0.mod_same.
Qed.

Theorem first_fragment_exact st addr w :
  (addr < 2 ^ 64)%N ->
  (req_addr st < 2 ^ 64)%N ->
  fast_record_fragment st addr w = upstream_record_fragment st addr w.
Proof.
  intros Haddr Hreq.
  unfold fast_record_fragment.
  destruct (first_fragment_guard st addr w) eqn:Hg; [|reflexivity].
  unfold first_fragment_guard in Hg.
  rewrite !Bool.andb_true_iff, !N.leb_le, !N.eqb_eq in Hg.
  destruct Hg as ((((((Hw1 & Hw8) & Hrw1) & Hrw8) & Hle) & Hmask0) & Heq).
  unfold upstream_record_fragment.
  rewrite Heq, sub_self_mod64 by exact Hreq.
  rewrite N.add_0_l.
  assert (Hnotlt : N.ltb (req_width st) w = false) by (apply N.ltb_ge; exact Hle).
  rewrite Hnotlt, N.shiftl_0_r, Hmask0, N.land_0_l, N.eqb_refl, N.lor_0_l.
  simpl.
  destruct (byte_mask8_closed w (conj Hw1 Hw8)) as [_ Hbm].
  rewrite Hbm.
  assert (Hcases : (w = 1 \/ w = 2 \/ w = 3 \/ w = 4 \/
                    w = 5 \/ w = 6 \/ w = 7 \/ w = 8)%N) by lia.
  destruct Hcases as [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]; reflexivity.
Qed.

(** Real little-endian fragment byte-slice assembler: inserts the low [8 * w]
    bits of [payload] at byte offset [off] inside 64-bit [req_data]. *)
Definition insert_fragment_bytes (st : ReqState) (off : option N) (w payload : N) : ReqState :=
  match off with
  | None => st
  | Some o =>
      let piece := N.modulo payload (2 ^ (8 * w)) in
      let shifted := N.modulo (N.shiftl piece (8 * o)) (2 ^ 64) in
      mkReqState (req_kind st) (req_addr st) (req_width st) (req_mask st)
        (N.lor (req_data st) shifted) (req_aborted st)
  end.

Lemma insert_fragment_bytes_preserves_addr st off w p :
  req_addr (insert_fragment_bytes st off w p) = req_addr st.
Proof. destruct off; reflexivity. Qed.

Fixpoint run_fragments
    (rec : ReqState -> N -> N -> ReqState * option N)
    (put_data : ReqState -> option N -> N -> N -> ReqState)
    (st : ReqState) (frags : list (N * N * N))
    : ReqState * list (option N) :=
  match frags with
  | [] => (st, [])
  | (addr, w, payload) :: rest =>
      let '(st1, off) := rec st addr w in
      let st2 := put_data st1 off w payload in
      let '(st_end, offs) := run_fragments rec put_data st2 rest in
      (st_end, off :: offs)
  end.

(** Exact [rv32_end_request] semantics matching [model/upstream/rv32-memory.sail:52-67]:
    truncates committed store data to [8 * width] bits
    ([truncate(rv32_request_data, 8 * width)] at line 63). *)
Inductive EndRequestResult : Type :=
| EndAbort : EndRequestResult
| EndOkNoCommit : EndRequestResult
| EndOkStoreCommit (addr width data_truncated : N) : EndRequestResult.

Definition rv32_end_request (st : ReqState) (expected : N) : EndRequestResult :=
  if req_kind_eqb (req_kind st) ReqUnsupported ||
     negb (N.eqb (req_mask st) (byte_mask8 (req_width st))) ||
     negb (N.eqb (req_data st) expected) then
    EndAbort
  else if req_kind_eqb (req_kind st) ReqStore then
    if N.ltb (req_width st) 1 then EndAbort
    else
      let truncated := N.modulo (req_data st) (2 ^ (8 * req_width st)) in
      EndOkStoreCommit (req_addr st) (req_width st) truncated
  else
    EndOkNoCommit.

(** Regression probe (Round-2 B4): 1-byte store with [req_data = expected = 257]
    truncates committed data to [257 mod 256 = 1] matching [rv32-memory.sail:63]. *)
Lemma store_1byte_truncates :
  rv32_end_request (mkReqState ReqStore 0 1 1 257 false) 257 =
  EndOkStoreCommit 0 1 1.
Proof. reflexivity. Qed.

Theorem first_fragment_list_and_end_request_exact put_data st frags expected :
  (forall s off w p, req_addr (put_data s off w p) = req_addr s) ->
  (req_addr st < 2 ^ 64)%N ->
  (forall a w p, In (a, w, p) frags -> (a < 2 ^ 64)%N) ->
  let '(st_fast, offs_fast) := run_fragments fast_record_fragment put_data st frags in
  let '(st_up, offs_up) := run_fragments upstream_record_fragment put_data st frags in
  st_fast = st_up /\
  offs_fast = offs_up /\
  rv32_end_request st_fast expected = rv32_end_request st_up expected.
Proof.
  intros Hput. revert st.
  induction frags as [|[[addr w] payload] rest IH]; intros st Hreq Haddrs; simpl.
  - repeat split; reflexivity.
  - assert (Ha : (addr < 2 ^ 64)%N) by (apply (Haddrs addr w payload); left; reflexivity).
    rewrite (first_fragment_exact st addr w Ha Hreq).
    destruct (upstream_record_fragment st addr w) as [st1 off] eqn:Hu.
    assert (Hreq1 : req_addr st1 = req_addr st).
    { unfold upstream_record_fragment in Hu.
      destruct (N.ltb _ _); [injection Hu as <- _; reflexivity|].
      destruct (negb _); injection Hu as <- _; reflexivity. }
    assert (Hreq2 : (req_addr (put_data st1 off w payload) < 2 ^ 64)%N).
    { rewrite Hput, Hreq1. exact Hreq. }
    specialize (IH (put_data st1 off w payload) Hreq2
      (fun a w0 p Hin => Haddrs a w0 p (or_intror Hin))).
    destruct (run_fragments fast_record_fragment put_data (put_data st1 off w payload) rest) as [sf of_].
    destruct (run_fragments upstream_record_fragment put_data (put_data st1 off w payload) rest) as [su ou].
    destruct IH as (Hst & Hoffs & Hend).
    rewrite Hst, Hoffs. repeat split; reflexivity.
Qed.

(** Little-endian byte encoder for committed store values ([EndOkStoreCommit]). *)
Fixpoint encode_le_bytes (n : nat) (v : N) : list N :=
  match n with
  | 0 => []
  | S k => N.modulo v 256 :: encode_le_bytes k (N.div v 256)
  end.

Lemma length_encode_le_bytes n v :
  length (encode_le_bytes n v) = n.
Proof.
  revert v; induction n as [|k IH]; intro v; simpl; [reflexivity | f_equal; apply IH].
Qed.

Lemma run_fragments_preserves_addr_width_up put_data st frags :
  (forall s off w p, req_addr (put_data s off w p) = req_addr s /\
                     req_width (put_data s off w p) = req_width s) ->
  req_addr (fst (run_fragments upstream_record_fragment put_data st frags)) = req_addr st /\
  req_width (fst (run_fragments upstream_record_fragment put_data st frags)) = req_width st.
Proof.
  intro Hput. revert st.
  induction frags as [|[[addr w] payload] rest IH]; intro st; simpl; [split; reflexivity|].
  destruct (upstream_record_fragment st addr w) as [st1 off] eqn:Hu.
  assert (H1 : req_addr st1 = req_addr st /\ req_width st1 = req_width st).
  { unfold upstream_record_fragment in Hu.
    destruct (N.ltb _ _); [injection Hu as <- _; split; reflexivity|].
    destruct (negb _); injection Hu as <- _; split; reflexivity. }
  destruct (run_fragments upstream_record_fragment put_data (put_data st1 off w payload) rest) as [su ou] eqn:Hr.
  specialize (IH (put_data st1 off w payload)). rewrite Hr in IH; simpl in IH.
  destruct (Hput st1 off w payload) as [Ha Hw].
  destruct H1 as [H1a H1w]. destruct IH as [IHa IHw].
  simpl. split; congruence.
Qed.

(** [rv32-memory.sail:16-19,52-67] invalidates the kind on failure.
    A successful end leaves the request registers untouched. *)
Definition finish_req (st : ReqState) (res : EndRequestResult) : ReqState :=
  match res with
  | EndAbort => abort_req st
  | _ => st
  end.

Lemma finish_req_invalidates_kind st :
  req_kind (finish_req st EndAbort) = ReqUnsupported /\
  req_aborted (finish_req st EndAbort) = true.
Proof. split; reflexivity. Qed.

Lemma run_fragments_unsupported_stays_unsupported put_data st frags :
  (forall s off w p, req_kind (put_data s off w p) = req_kind s) ->
  req_kind st = ReqUnsupported ->
  req_kind (fst (run_fragments upstream_record_fragment put_data st frags)) = ReqUnsupported.
Proof.
  intros Hput. revert st.
  induction frags as [|[[addr w] payload] rest IH]; intros st Hk; simpl; [exact Hk|].
  destruct (upstream_record_fragment st addr w) as [st1 off] eqn:Hu.
  assert (Hk1 : req_kind st1 = ReqUnsupported).
  { unfold upstream_record_fragment in Hu.
    destruct (N.ltb _ _); [injection Hu as <- _; reflexivity|].
    destruct (negb _); injection Hu as <- _; [reflexivity | exact Hk]. }
  specialize (IH (put_data st1 off w payload) ltac:(rewrite Hput; exact Hk1)).
  destruct (run_fragments upstream_record_fragment put_data (put_data st1 off w payload) rest).
  exact IH.
Qed.

Lemma end_request_unsupported_aborts st expected :
  req_kind st = ReqUnsupported ->
  rv32_end_request st expected = EndAbort.
Proof.
  intro Hk. unfold rv32_end_request. rewrite Hk. reflexivity.
Qed.

End Rv32Reductions.
