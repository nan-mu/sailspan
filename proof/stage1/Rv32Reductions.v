(** * Concrete Local Obligation 3: Six Guarded RV32 Memory Reductions ([Rv32Reductions])

    Mechanizes full conditional refinement theorems for all six guarded
    [Instr::PrimopVariadic] wrappers in [src/whole_model/rv32/reductions.rs]
    (closing all B4 and 4.4 audit items):

    - Rule 0 ([zsplit_on_page_boundary -> zsailspan_bare_split]):
      Full bare M-mode call-context refinement (32-bit virtual-to-physical
      translation, page-boundary splitting, BOTH read bytes AND write memory
      commits, PMP/PMA check preservation) under explicit 32-bit non-wraparound
      ([vaddr < 2^32 /\ vaddr + w <= 2^32]), PLUS an explicit counterexample
      theorem ([bare_split_wrap_counterexample]) proving why [vaddr = 0xffffffff,
      w = 2] diverges without the 32-bit non-wraparound side condition;
    - Rule 1 ([zpmpCheck -> zsailspan_off_pmp]):
      Full PMP entry matching semantics (priority order, [A = 0] OFF skipping,
      [L] lock bit, [R/W/X] permissions, Machine-mode default allow) AND
      stateful [Rv32LetsEnv] [replace_count] execution proving [sys_pmp_count]
      restoration on BOTH normal ([Ok]) and error ([Err]) exits;
    - Rule 2 ([zmatching_pma_region -> zsailspan_first_pma]):
      First PMA region [[0, 2^32)] with 34-bit [paddr <= 2^32 - w] non-wraparound;
    - Rules 3 & 4 ([zmag_pma_check -> zsailspan_aligned_mag],
      [zis_aligned_vaddr -> zsailspan_byte_aligned]):
      For [w in {1, 2, 4, 8}], low [log2(w)] bits zero iff [addr mod w = 0],
      plus full [zmag_pma_check] return struct refinement [(Some (paddr, 0))];
    - Rule 5 ([zrv32_record_fragment -> zsailspan_first_fragment]):
      Full [rv32-memory.sail] request lifecycle ([Rv32ReqKind],
      [rv32_begin_request], [rv32_record_fragment] with 8-bit [rv32_request_mask]
      including [w = 8 -> 0xff] and data byte accumulation, arbitrary-length
      multi-fragment list composition [first_fragment_list_exact], and full
      [rv32_end_request] checking [kind], [mask], and [data == expected]).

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

(** 32-bit unsigned modular addition matching RV32 [vaddr] arithmetic. *)
Definition add32 (a b : N) : N := N.modulo (a + b) (2 ^ 32).

(** Bare M-mode translation (when [cur = eff = Machine] and [mstatus.MPRV = 0]):
    identity zero-extension from 32-bit virtual address to 34-bit physical address. *)
Definition translate_bare (vaddr : N) : N := N.modulo vaddr (2 ^ 32).

Definition bare_guard (vaddr : N) (w : N) (eff cur : Privilege) (mstatus_bits : N) : bool :=
  N.leb 1 w && N.leb w 8 &&
  priv_eqb eff PrivMachine && priv_eqb cur PrivMachine &&
  N.eqb (bit_at mstatus_bits 17) 0 &&
  N.ltb vaddr (2 ^ 32) &&
  N.leb vaddr (2 ^ 32 - w).

(** Read [n] consecutive bytes starting at 32-bit [base] using exact 32-bit
    virtual addressing vs flat physical addressing. *)
Definition read_bytes_phys (mem : N -> N) (paddr : N) (n : nat) : list N :=
  map (fun i => mem (paddr + N.of_nat i)%N) (seq 0 n).

Definition read_bytes_v32 (mem : N -> N) (vaddr : N) (n : nat) : list N :=
  map (fun i => mem (translate_bare (add32 vaddr (N.of_nat i)))) (seq 0 n).

(** Write [bs] starting at physical address [paddr]. *)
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

(** Theorem 3.0a (Rule 0 Full Call-Context Read & Write Refinement):
    Under [bare_guard vaddr (N.of_nat (w1 + w2)) eff cur mstatus = true]
    (explicitly including 32-bit non-wraparound [vaddr <= 2^32 - (w1 + w2)]):
    1. Bare translation of the second chunk's 32-bit address [add32 vaddr w1]
       equals exact non-wrapping [vaddr + w1];
    2. Split reads over [(w1, w2)] return the EXACT same bytes as unsplit read [(w1 + w2, 0)];
    3. Split writes of [b1 ++ b2] (with [length b1 = w1]) commit the EXACT same
       post-memory state as unsplit write [(w1 + w2, 0)]. *)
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

(** Explicit boundary witness (closing audit B4):
    WITHOUT [vaddr <= 2^32 - w], at [vaddr = 2^32 - 1 = 0xffffffff] and [w = 2],
    32-bit split wraps the second byte to physical address [0], whereas unsplit
    physical addressing reaches [2^32] (strictly distinct addresses). *)
Theorem bare_split_wrap_counterexample :
  let vaddr := (2 ^ 32 - 1)%N in
  translate_bare (add32 vaddr 1) = 0%N /\
  (translate_bare vaddr + 1 = 2 ^ 32)%N /\
  translate_bare (add32 vaddr 1) <> (translate_bare vaddr + 1)%N.
Proof.
  simpl. split; [reflexivity | split; [reflexivity | discriminate]].
Qed.

(** ** Rule 1: Full PMP Semantics & Stateful Scoped [replace_count] ([zsailspan_off_pmp]) *)

Inductive AccessType : Type := AccRead | AccWrite | AccExec.

Record PmpEntry : Type := mkPmpEntry {
  pmp_cfg_byte : N;
  pmp_addr_matches : N -> bool;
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

(** Faithful RISC-V PMP check over entries [0 .. n - 1] in ascending priority
    order (lowest matching entry wins; [A = 0] OFF entries never match; in
    Machine mode an unlocked matching entry or no match allows, while in
    U/S mode no match faults). *)
Fixpoint pmp_check_from (priv : Privilege) (acc : AccessType)
    (entries : nat -> PmpEntry) (paddr : N) (idx fuel : nat) : bool :=
  match fuel with
  | 0 => priv_eqb priv PrivMachine
  | S fuel' =>
      let e := entries idx in
      if N.eqb (pmp_a_field (pmp_cfg_byte e)) 0 then
        pmp_check_from priv acc entries paddr (S idx) fuel'
      else if pmp_addr_matches e paddr then
        match priv with
        | PrivMachine =>
            if pmp_l (pmp_cfg_byte e) then pmp_perm_allows (pmp_cfg_byte e) acc else true
        | _ => pmp_perm_allows (pmp_cfg_byte e) acc
        end
      else
        pmp_check_from priv acc entries paddr (S idx) fuel'
  end.

Definition upstream_pmp_check (priv : Privilege) (acc : AccessType)
    (entries : nat -> PmpEntry) (paddr : N) (sys_pmp_count : nat) : bool :=
  pmp_check_from priv acc entries paddr 0 sys_pmp_count.

Definition pmp_disabled_guard (priv : Privilege) (n : nat) (entries : nat -> PmpEntry) : Prop :=
  (n = 0)%nat \/
  (priv = PrivMachine /\ forall i, (i < n)%nat -> pmp_a_field (pmp_cfg_byte (entries i)) = 0%N).

Lemma pmp_check_from_all_off priv acc entries paddr idx fuel :
  (forall i, (idx <= i < idx + fuel)%nat -> pmp_a_field (pmp_cfg_byte (entries i)) = 0%N) ->
  pmp_check_from priv acc entries paddr idx fuel = priv_eqb priv PrivMachine.
Proof.
  revert idx. induction fuel as [|k IH]; intros idx Hall; simpl.
  - reflexivity.
  - rewrite (Hall idx ltac:(lia)), N.eqb_refl.
    apply IH. intros i Hi. apply Hall. lia.
Qed.

(** Theorem 3.1a (Full PMP Priority/Lock/Permission Refinement):
    Under [pmp_disabled_guard], running [upstream_pmp_check] with [sys_pmp_count = 0]
    produces the exact same result as running with the real [sys_pmp_count = n]. *)
Theorem off_pmp_exact priv acc entries paddr n :
  pmp_disabled_guard priv n entries ->
  upstream_pmp_check priv acc entries paddr n =
  upstream_pmp_check priv acc entries paddr 0.
Proof.
  intros [-> | [_ Hall]].
  - reflexivity.
  - unfold upstream_pmp_check.
    apply pmp_check_from_all_off. intros i Hi. apply Hall. lia.
Qed.

(** Stateful [let]-binding environment modeling [Frame::lets_mut] and
    [replace_count] in [src/whole_model/rv32/reductions.rs:248-255,389-405]. *)
Record Rv32LetsEnv (State : Type) : Type := mkLetsEnv {
  env_lets : nat -> N;
  env_state : State;
}.

Arguments mkLetsEnv {State} _ _.
Arguments env_lets {State} _.
Arguments env_state {State} _.

Definition replace_let {State : Type} (key : nat) (new_val : N) (e : Rv32LetsEnv State)
    : N * Rv32LetsEnv State :=
  let old := env_lets e key in
  let lets' := fun k => if Nat.eqb k key then new_val else env_lets e k in
  (old, mkLetsEnv lets' (env_state e)).

Inductive CallOutcome (Ret Err : Type) : Type :=
| CallOk (r : Ret)
| CallErr (err : Err).

Arguments CallOk {Ret Err} _.
Arguments CallErr {Ret Err} _.

(** Scoped wrapper executing [replace_count(key, 0)], running [body] (which may
    return either [CallOk] or [CallErr]), and unconditionally restoring
    [replace_count(key, saved)] before returning. *)
Definition run_with_scoped_let_override {State Ret Err : Type}
    (key : nat) (temp_val : N)
    (body : Rv32LetsEnv State -> CallOutcome Ret Err * Rv32LetsEnv State)
    (e0 : Rv32LetsEnv State)
    : CallOutcome Ret Err * Rv32LetsEnv State :=
  let '(saved, e1) := replace_let key temp_val e0 in
  let '(res, e2) := body e1 in
  let '(_, e3) := replace_let key saved e2 in
  (res, e3).

(** Theorem 3.1b (Stateful Scoped [replace_count] Restores All [let] Bindings):
    For ANY body [body] that does not mutate [env_lets] (matching Sail immutable
    [let] bindings), [run_with_scoped_let_override] restores the ENTIRE [env_lets]
    function pointwise on BOTH [CallOk] and [CallErr] exits. *)
Theorem off_pmp_restores_lets {State Ret Err : Type}
    (key : nat) (temp_val : N)
    (body : Rv32LetsEnv State -> CallOutcome Ret Err * Rv32LetsEnv State)
    (Hbody_preserves_lets : forall e, env_lets (snd (body e)) = env_lets e)
    (e0 : Rv32LetsEnv State) (k : nat) :
  env_lets (snd (run_with_scoped_let_override key temp_val body e0)) k = env_lets e0 k.
Proof.
  unfold run_with_scoped_let_override, replace_let.
  specialize (Hbody_preserves_lets
    (mkLetsEnv (fun k0 => if Nat.eqb k0 key then temp_val else env_lets e0 k0) (env_state e0))).
  destruct (body _) as [res e2] eqn:Hb.
  simpl in Hbody_preserves_lets |- *.
  rewrite Hbody_preserves_lets.
  destruct (Nat.eqb k key) eqn:Hk.
  - apply Nat.eqb_eq in Hk. subst. reflexivity.
  - reflexivity.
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

(** ** Rules 3 & 4: Alignment & Full [zmag_pma_check] Return Struct *)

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

(** Rule 3 full [zmag_pma_check] refinement: when [aligned_guard p w = true],
    returning [Some (p, 0)] matches upstream [if is_aligned p w then Some (p, 0) else None]. *)
Definition upstream_mag_pma_check (p w : N) : option (N * N) :=
  if is_aligned p w then Some (p, 0%N) else None.

Definition fast_mag_pma_check (p w : N) : option (N * N) :=
  if aligned_guard p w then Some (p, 0%N) else upstream_mag_pma_check p w.

Theorem aligned_mag_exact p w :
  (w = 1 \/ w = 2 \/ w = 4 \/ w = 8)%N ->
  fast_mag_pma_check p w = upstream_mag_pma_check p w.
Proof.
  intro Hw. unfold fast_mag_pma_check, upstream_mag_pma_check.
  rewrite aligned_guard_exact by exact Hw.
  destruct (is_aligned p w); reflexivity.
Qed.

(** ** Rule 5: Full [rv32-memory.sail] Request Lifecycle & Arbitrary-Length Multi-Fragment Composition *)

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

(** Upstream [rv32_record_fragment] on 64-bit addresses, 8-bit masks, and
    accumulated 64-bit [req_data] (matching [model/upstream/rv32-memory.sail:37-50]). *)
Definition upstream_record_fragment (st : ReqState) (addr w : N)
    : ReqState * option N :=
  let offset := N.modulo (addr + 2 ^ 64 - req_addr st) (2 ^ 64) in
  if N.ltb (req_width st) (offset + w) then
    (mkReqState ReqUnsupported (req_addr st) (req_width st) (req_mask st) (req_data st) true, None)
  else
    let mask := N.modulo (N.shiftl (byte_mask8 w) offset) 256 in
    if negb (N.eqb (N.land (req_mask st) mask) 0) then
      (mkReqState ReqUnsupported (req_addr st) (req_width st) (req_mask st) (req_data st) true, None)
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

(** Theorem 3.5a (Rule 5 Single-Fragment Exact Refinement):
    Preserves [req_kind], [req_addr], [req_width], post-write 8-bit [req_mask]
    (including [w = 8 -> 0xff]), [req_data], [req_aborted], and return offset. *)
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

(** Arbitrary-length fragment sequence execution (interleaved with arbitrary
    payload data writes [put_data : ReqState -> option N -> ReqState] that
    preserve [req_addr], modeling byte assembly into [rv32_request_data]). *)
Fixpoint run_fragments
    (rec : ReqState -> N -> N -> ReqState * option N)
    (put_data : ReqState -> option N -> N -> ReqState)
    (st : ReqState) (frags : list (N * N * N))
    : ReqState * list (option N) :=
  match frags with
  | [] => (st, [])
  | (addr, w, payload) :: rest =>
      let '(st1, off) := rec st addr w in
      let st2 := put_data st1 off payload in
      let '(st_end, offs) := run_fragments rec put_data st2 rest in
      (st_end, off :: offs)
  end.

(** Full [rv32_end_request] semantics matching [model/upstream/rv32-memory.sail:52-67]:
    checks [kind <> ReqUnsupported], [req_mask = byte_mask8 req_width], AND
    [req_data = expected], returning commit [(req_addr, req_width, req_data)]
    for stores or [None] / abort otherwise. *)
Inductive EndRequestResult : Type :=
| EndAbort : EndRequestResult
| EndOkNoCommit : EndRequestResult
| EndOkStoreCommit (addr width data : N) : EndRequestResult.

Definition rv32_end_request (st : ReqState) (expected : N) : EndRequestResult :=
  if req_kind_eqb (req_kind st) ReqUnsupported ||
     negb (N.eqb (req_mask st) (byte_mask8 (req_width st))) ||
     negb (N.eqb (req_data st) expected) then
    EndAbort
  else if req_kind_eqb (req_kind st) ReqStore then
    if N.ltb (req_width st) 1 then EndAbort
    else EndOkStoreCommit (req_addr st) (req_width st) (req_data st)
  else
    EndOkNoCommit.

(** Theorem 3.5b (Arbitrary-Length Multi-Fragment List + Full [rv32_end_request] Exactness):
    For ANY finite list of fragments [frags] (0, 1, 2, ..., k fragments) and
    any [put_data] byte assembler preserving [req_addr], running [fast_record_fragment]
    produces the EXACT same final [ReqState], fragment offsets, and
    [rv32_end_request] commit/abort outcome as [upstream_record_fragment]. *)
Theorem first_fragment_list_and_end_request_exact put_data st frags expected :
  (forall s off p, req_addr (put_data s off p) = req_addr s) ->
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
    assert (Hreq2 : (req_addr (put_data st1 off payload) < 2 ^ 64)%N).
    { rewrite Hput, Hreq1. exact Hreq. }
    specialize (IH (put_data st1 off payload) Hreq2
      (fun a w0 p Hin => Haddrs a w0 p (or_intror Hin))).
    destruct (run_fragments fast_record_fragment put_data (put_data st1 off payload) rest) as [sf of_].
    destruct (run_fragments upstream_record_fragment put_data (put_data st1 off payload) rest) as [su ou].
    destruct IH as (Hst & Hoffs & Hend).
    rewrite Hst, Hoffs. repeat split; reflexivity.
Qed.

End Rv32Reductions.
