From Stdlib Require Import List ZArith Lia.
From stdpp.bitvector Require Import definitions.
From SailStdpp Require Import Base State_lifting State_monad.
Require Import ebpf_xdp_types ebpf_xdp.
From Sailspan.production Require Import Ebpf.
From Sailspan Require Import CompactLoop.
Import ListNotations.

(* add64 r0,1; jne r0,5,-2. PC in the upstream executor counts
   instruction slots. 0 is a backedge, 2 is the fallthrough cutpoint. *)
Definition advance x := alu64_add x (sign_extend' 64 (Ox"00000001")).
Definition again x := jmp64_ne (advance x) (sign_extend' 64 (Ox"00000005")).

Lemma decode_increment : encdec_backwards (Ox"0000000100000007") =
  returnM (BPF_ADD64 (SRC_K,RegIdx 0,RegIdx 0,Ox"00000001")).
Proof. vm_compute. reflexivity. Qed.
Lemma decode_guard : encdec_backwards (Ox"00000005fffe0055") =
  returnM (BPF_JMP_CMP (JNE,SRC_K,RegIdx 0,RegIdx 0,subrange_vec_dec (Ox"00000005fffe0055") 31 16,Ox"00000005",JMP64)).
Proof. vm_compute. reflexivity. Qed.

(* The ISA reads the actual instruction PC, register value, register-read
   tracking mode and dirty mask. The rest of the state is universally quantified. *)
Definition projection regs :=
  (register_lookup PC regs, uint (register_lookup r0 regs),
   register_lookup host_endian regs, register_lookup ebpf_observe_gprs regs,
   uint (register_lookup ebpf_dirty_gprs regs), register_lookup xdp_packet regs).

Definition clean regs :=
  register_lookup host_endian regs = HostLittleEndian /\
  register_lookup ebpf_observe_gprs regs = true /\
  register_lookup ebpf_dirty_gprs regs = zeros 16.

Ltac read_inputs := repeat first [rewrite register_lookup_set |
  rewrite irrelevant_register_set by reflexivity |
  match goal with H : register_lookup ?k ?regs = _ |- _ => progress rewrite H end].
Ltac unfold_word literal decoded :=
  unfold execute_ebpf_word, canonicalize_insn_word;
  cbn -[encdec_backwards execute finish_jmp_cmp jmp64_ne alu64_add sign_extend' uint];
  read_inputs;
  match goal with |- context [if ?b then _ else _] =>
    assert (b = false) as Hdecode by (vm_compute; reflexivity); rewrite Hdecode end;
  match goal with |- context [encdec_backwards ?v] =>
    change (encdec_backwards v) with (encdec_backwards literal) end; rewrite decoded.
Ltac read_clean_operand :=
  do 2 (cbn -[finish_jmp_cmp jmp64_ne alu64_add sign_extend' uint]; read_inputs);
  match goal with |- context [if neq_vec ?a ?b then _ else _] =>
    assert (neq_vec a b = false) as Hclean by (vm_compute; reflexivity); rewrite Hclean end;
  cbn -[finish_jmp_cmp jmp64_ne alu64_add sign_extend' uint]; read_inputs.

Definition machine_state := sequential_state regstate.
Definition raw word (s : machine_state) cs :=
  liftState register_accessors (execute_ebpf_word word (zeros 64)) s cs.
Definition run_word word regs mem tags output cs :=
  let s := {| ss_regstate:=regs; ss_memstate:=mem; ss_tagstate:=tags; ss_output:=output |} in
  List.map (fun '(r,st,c) => (r,projection (ss_regstate st),c))
    (raw word s cs).

Theorem increment_cut regs x mem tags output cs :
  clean regs -> register_lookup PC regs = 0 -> register_lookup r0 regs = x ->
  run_word (Ox"0000000100000007") regs mem tags output cs =
  [(Value (Retire_Success tt),(1,uint (advance x),HostLittleEndian,true,0,
    register_lookup xdp_packet regs),cs)].
Proof.
  intros (Hhost & Hobs & Hdirty) Hpc Hreg.
  unfold run_word,raw,projection. unfold_word (Ox"0000000100000007") decode_increment.
  read_clean_operand. do 2 (cbn -[alu64_add sign_extend' uint]; read_inputs). reflexivity.
Qed.

Theorem branch_cut regs x mem tags output cs :
  clean regs -> register_lookup PC regs = 1 -> register_lookup r0 regs = x ->
  run_word (Ox"00000005fffe0055") regs mem tags output cs =
  [(Value (Retire_Success tt),((if jmp64_ne x (sign_extend' 64 (Ox"00000005")) then 0 else 2),
    uint x,HostLittleEndian,true,0,register_lookup xdp_packet regs),cs)].
Proof.
  intros (Hhost & Hobs & Hdirty) Hpc Hreg.
  unfold run_word,raw,projection. unfold_word (Ox"00000005fffe0055") decode_guard.
  read_clean_operand. unfold finish_jmp_cmp.
  match goal with |- context [if jmp64_ne ?a ?b then _ else _] =>
    change (jmp64_ne a b) with (jmp64_ne x (sign_extend' 64 (Ox"00000005"))) end.
  destruct (jmp64_ne x (sign_extend' 64 (Ox"00000005")));
    cbn -[uint]; read_inputs; reflexivity.
Qed.
Print Assumptions increment_cut.
Print Assumptions branch_cut.

Lemma advance_mod x :
  uint (advance x) = ((uint x + 1) mod Z.of_N (2^64))%Z.
Proof.
  change (Z.of_N (mword_to_N (alu64_add x (sign_extend' 64 (Ox"00000001")))) =
          ((uint x + 1) mod Z.of_N (2^64)))%Z.
  rewrite upstream_add64. unfold BlockSummary.calc, BlockSummary.narrow.
  rewrite N2Z.inj_mod, N2Z.inj_add. reflexivity.
Qed.

Fixpoint reference_visits k x :=
  match k with O => x | S j => advance (reference_visits j x) end.

Theorem register_template k x :
  uint (reference_visits k x) = additive (Z.of_N (2^64)) (uint x) 1 k.
Proof.
  induction k as [|k IH].
  - cbn [reference_visits]. unfold additive. rewrite Z.add_0_r.
    symmetry. apply Z.mod_small. pose proof (uint_range x ltac:(lia)). lia.
  - cbn [reference_visits]. rewrite advance_mod, IH, additive_next by lia. reflexivity.
Qed.
Print Assumptions register_template.

Lemma unsigned_inj {w} (x y : mword w) : uint x = uint y -> x = y.
Proof.
  unfold uint,MachineWord.MachineWord.word_to_N.
  rewrite !Z2N.id by apply bv_unsigned_in_range. apply bv_eq.
Qed.

Definition tracks (s : machine_state) pc x packet :=
  let regs := ss_regstate s in
  clean regs /\ register_lookup PC regs = pc /\ register_lookup r0 regs = x /\
  register_lookup xdp_packet regs = packet.

Lemma successor w s cs pc x packet :
  List.map (fun '(r,st,c) => (r,projection (ss_regstate st),c)) (raw w s cs) =
  [(Value (Retire_Success tt),(pc,uint x,HostLittleEndian,true,0,packet),cs)] ->
  exists t, raw w s cs = [(Value (Retire_Success tt),t,cs)] /\ tracks t pc x packet.
Proof.
  destruct (raw w s cs) as [|[[r t] c] tail]; [discriminate|].
  destruct tail as [|extra tail]; [|discriminate]. cbn [List.map].
  unfold projection. intro H. inversion H. subst r c.
  exists t. split; [reflexivity|]. unfold tracks,clean. repeat split; try assumption;
    apply unsigned_inj; assumption.
Qed.

Definition increment := (Ox"0000000100000007" : mword 64).
Definition branch := (Ox"00000005fffe0055" : mword 64).
Definition visit_words add_word branch_word (s t : machine_state) cs :=
  exists mid, raw add_word s cs = [(Value (Retire_Success tt),mid,cs)] /\
              raw branch_word mid cs = [(Value (Retire_Success tt),t,cs)].
Local Abbreviation visit := (visit_words increment branch).

Lemma iteration_exact s cs x packet :
  tracks s 0 x packet ->
  exists t, visit s t cs /\ tracks t (if again x then 0 else 2) (advance x) packet.
Proof.
  destruct s as [regs mem tags out]. intros (Hclean & Hpc & Hreg & Hp).
  pose proof (increment_cut regs x mem tags out cs Hclean Hpc Hreg) as Hi.
  cbn [ss_regstate] in Hp. unfold run_word in Hi. rewrite Hp in Hi.
  apply successor in Hi. destruct Hi as (mid & Hinc & Hmid).
  destruct mid as [mr mm mt mo]. destruct Hmid as (Hc & Hpc' & Hr & Hp').
  pose proof (branch_cut mr (advance x) mm mt mo cs Hc Hpc' Hr) as Hb.
  cbn [ss_regstate] in Hp'. unfold run_word in Hb. rewrite Hp' in Hb.
  apply successor in Hb. destruct Hb as (t & Hb & Ht).
  exists t. split; [eexists; split; [exact Hinc|exact Hb]|exact Ht].
Qed.

(* k counts completed backedges before the first fallthrough. No fuel is
   used. The packet in the exit state is the actual packet at the entry. *)
Inductive exits_for (add_word branch_word : mword 64) : nat -> machine_state -> ChoiceSource -> machine_state -> Prop :=
| fallthrough s t cs : visit_words add_word branch_word s t cs -> register_lookup PC (ss_regstate t) = 2 ->
    exits_for add_word branch_word 0 s cs t
| backedge k s b cs t : visit_words add_word branch_word s b cs -> register_lookup PC (ss_regstate b) = 0 ->
    exits_for add_word branch_word k b cs t -> exits_for add_word branch_word (S k) s cs t.
Local Abbreviation exits := (exits_for increment branch).

Lemma visit_functional s a b cs : visit s a cs -> visit s b cs -> a = b.
Proof.
  intros (m & Ha & Ht) (m' & Hb & Hu). assert (m=m') by congruence. subst m'. congruence.
Qed.

Definition header (x : mword 64) j : mword 64 := mword_of_int (additive (Z.of_N (2^64)) (uint x) 1 j).
Lemma header_eq x j : header x j = reference_visits j x.
Proof.
  apply unsigned_inj. rewrite register_template. unfold header, uint, mword_of_int.
  unfold MachineWord.MachineWord.word_to_N, MachineWord.MachineWord.Z_to_word.
  rewrite Z2N.id by apply bv_unsigned_in_range. change
    ((additive (Z.of_N (2^64)) (uint x) 1 j mod Z.of_N (2^64)) =
       additive (Z.of_N (2^64)) (uint x) 1 j)%Z.
  unfold additive. apply Z.mod_mod. discriminate.
Qed.

Theorem first_exit_template start base k s cs packet :
  tracks s 0 (header start base) packet ->
  ((exists t, exits k s cs t) <->
    (forall j, (base <= j < base+k)%nat -> again (header start j) = true) /\
    again (header start (base+k)%nat) = false) /\
  (forall t, exits k s cs t -> tracks t 2 (header start (S (base+k))) packet).
Proof.
  revert base s. induction k as [|k IH]; intros base s Hentry;
    destruct (iteration_exact s cs _ _ Hentry) as (b & Hvisit & Hb);
    assert (Hnext : advance (header start base) = header start (S base))
      by (rewrite !header_eq; reflexivity);
    rewrite Hnext in Hb; destruct (again (header start base)) eqn:Hg.
  - rewrite Nat.add_0_r. split.
    + split; [intros (t & H)|intros [_ H]; congruence].
      inversion H; subst. assert (t=b) by (eapply visit_functional; eassumption).
      subst t. destruct Hb as (_ & Hpc & _); congruence.
    + intros t H. inversion H; subst. assert (t=b) by (eapply visit_functional; eassumption).
      subst t. destruct Hb as (_ & Hpc & _); congruence.
  - rewrite Nat.add_0_r. split.
    + split; [intros; split; [intros; lia|exact Hg]|].
      intros _. exists b. constructor; [assumption|exact (proj1 (proj2 Hb))].
    + intros t H. inversion H; subst. assert (t=b) by (eapply visit_functional; eassumption).
      now subst t.
  - specialize (IH (S base) b Hb). destruct IH as [IHreach IHstate].
    replace (base+S k)%nat with (S base+k)%nat by lia. split.
    + split.
      * intros (t & H). inversion H; subst.
        match goal with Hother : visit s ?other cs |- _ =>
          assert (other=b) by (eapply visit_functional; [exact Hother|exact Hvisit]); subst other end.
        destruct (proj1 IHreach ltac:(eexists; eassumption)) as [Hprior Hlast].
        split; [|exact Hlast]. intros j Hj. destruct (Nat.eq_dec j base) as [->|Hne];
          [exact Hg|apply Hprior; lia].
      * intros [Hprior Hlast]. destruct (proj2 IHreach ltac:(split; [intros; apply Hprior; lia|exact Hlast])) as [t Ht].
        exists t. econstructor 2; [exact Hvisit|exact (proj1 (proj2 Hb))|exact Ht].
    + intros t H. inversion H; subst.
      match goal with Hother : visit s ?other cs |- _ =>
        assert (other=b) by (eapply visit_functional; [exact Hother|exact Hvisit]); subst other end.
      now apply IHstate.
  - split.
    + split; [intros [t H]|intros [Hp _]; specialize (Hp base ltac:(lia)); congruence].
      inversion H; subst.
      match goal with Hother : visit s ?other cs |- _ =>
        assert (other=b) by (eapply visit_functional; [exact Hother|exact Hvisit]); subst other end.
      destruct Hb as (_ & Hpc & _); congruence.
    + intros t H. inversion H; subst.
      match goal with Hother : visit s ?other cs |- _ =>
        assert (other=b) by (eapply visit_functional; [exact Hother|exact Hvisit]); subst other end.
      destruct Hb as (_ & Hpc & _); congruence.
Qed.
Print Assumptions first_exit_template.

Lemma guard_formula start j :
  again (header start j) = negb (Z.eqb (additive (Z.of_N (2^64)) (uint start) 1 (S j)) 5).
Proof.
  unfold again,jmp64_ne,neq_vec. f_equal.
  assert (H : uint (advance (header start j)) =
    additive (Z.of_N (2^64)) (uint start) 1 (S j)).
  { rewrite header_eq. apply (register_template (S j)). }
  destruct (eq_vec (advance (header start j)) (sign_extend' 64 (Ox"00000005"))) eqn:He.
  - apply eq_vec_true_iff in He. rewrite <- H, He. reflexivity.
  - symmetry. apply Z.eqb_neq. intro E. apply eq_vec_false_iff in He. apply He.
    apply unsigned_inj. rewrite H,E. reflexivity.
Qed.

Definition word_modulus : Z := 18446744073709551616.
Definition first_count (start : mword 64) : nat :=
  Z.to_nat (if uint start <=? 4 then 4 - uint start else word_modulus + 4 - uint start).

Lemma count_conditions start :
  (forall j, (j < first_count start)%nat -> again (header start j) = true) /\
  again (header start (first_count start)) = false.
Proof.
  pose proof (uint_range start ltac:(lia)) as Hrange.
  change (0 <= uint start <= word_modulus-1) in Hrange.
  unfold first_count. destruct (Z.leb_spec (uint start) 4) as [Hsmall|Hlarge];
    split; try intros j Hj; rewrite guard_formula; unfold additive;
    rewrite Nat2Z.inj_succ, Z.mul_1_r; change (Z.of_N (2^64)) with word_modulus;
    unfold word_modulus in *.
  - apply Bool.negb_true_iff, Z.eqb_neq. rewrite Z.mod_small by lia. lia.
  - rewrite Z2Nat.id by lia. replace (uint start + Z.succ (4-uint start)) with 5 by lia.
    reflexivity.
  - apply Bool.negb_true_iff, Z.eqb_neq.
    set (v := uint start + Z.succ (Z.of_nat j)) in *.
    destruct (Z_lt_ge_dec v 18446744073709551616).
    + rewrite Z.mod_small by (unfold v; lia). unfold v. lia.
    + replace v with ((v-18446744073709551616)+1*18446744073709551616) at 1 by ring.
      rewrite Z.mod_add by discriminate. rewrite Z.mod_small by (unfold v in *; lia).
      unfold v in *. lia.
  - rewrite Z2Nat.id by lia.
    replace (uint start + Z.succ (18446744073709551616+4-uint start)) with
      (5+1*18446744073709551616) by lia. reflexivity.
Qed.

Lemma total_fallthrough start s cs packet :
  tracks s 0 start packet ->
  exists t, exits (first_count start) s cs t /\
            tracks t 2 (header start (S (first_count start))) packet.
Proof.
  intro H. assert (He : tracks s 0 (header start 0) packet) by (rewrite header_eq; exact H).
  destruct (first_exit_template start 0 (first_count start) s cs packet He) as [Hiff Hstate].
  destruct (count_conditions start) as [Hprior Hlast].
  destruct (proj2 Hiff ltac:(split; [intros; apply Hprior; lia|exact Hlast])) as [t Ht].
  exists t. split; [exact Ht|now apply Hstate].
Qed.
Print Assumptions total_fallthrough.

Definition describes add_word branch_word : Prop :=
  (forall start base k s cs packet, tracks s 0 (header start base) packet ->
  ((exists t, exits_for add_word branch_word k s cs t) <->
    (forall j, (base <= j < base+k)%nat -> again (header start j) = true) /\
    again (header start (base+k)%nat) = false) /\
  (forall t, exits_for add_word branch_word k s cs t -> tracks t 2 (header start (S (base+k))) packet)) /\
  (forall start s cs packet, tracks s 0 start packet ->
    exists t, exits_for add_word branch_word (first_count start) s cs t /\
              tracks t 2 (header start (S (first_count start))) packet).
Theorem checked_loop : describes increment branch.
Proof. split; [exact first_exit_template|exact total_fallthrough]. Qed.
Print Assumptions checked_loop.

(* Each persisted numerical claim is a parameter of the proposition. *)
Definition parameters add_word branch_word delta stop bias modulus : Prop :=
  describes add_word branch_word /\
  (forall x, uint (advance x) = ((uint x + delta) mod modulus)%Z) /\
  (forall x, again x = negb (Z.eqb (uint (advance x)) stop)) /\
  (forall x, Z.of_nat (first_count x) = ((bias - uint x) mod modulus)%Z).

Theorem checked_parameters : parameters increment branch 1 5 4 (2^64).
Proof.
  split; [exact checked_loop|]. split; [exact advance_mod|]. split.
  - intro x. pose proof (guard_formula x 0) as H.
    rewrite header_eq, <- register_template in H. exact H.
  - intro x. pose proof (uint_range x ltac:(lia)) as Hrange.
    change (0 <= uint x <= word_modulus-1) in Hrange.
    change (Z.of_nat (first_count x) = (4-uint x) mod word_modulus).
    unfold first_count,word_modulus in *. destruct (Z.leb_spec (uint x) 4).
    + rewrite Z2Nat.id, Z.mod_small by lia. reflexivity.
    + rewrite Z2Nat.id by lia.
      replace (4-uint x) with ((18446744073709551616+4-uint x)+(-1)*18446744073709551616) by ring.
      rewrite Z.mod_add by discriminate. rewrite Z.mod_small by lia. reflexivity.
Qed.
Print Assumptions checked_parameters.
