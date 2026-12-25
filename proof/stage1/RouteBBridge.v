(** * Concrete Route-B Instantiation, Forced [SolverBranch] Explorer & Executable Witness ([RouteBBridge])

    This small instruction model exercises the following proof obligations.
    1. Concrete [route_b_arch : SailArch] using structured [Rv32Lets],
       PMP checks ([sys_pmp_count = 0] + 3-way [PmpMatch]), a modeled
       [MagResult] ([MagOk CannotSplit 0]), real byte-inserting fragment assembly
       ([insert_fragment_bytes]), and truncated store commit;
    2. Concrete [route_b_dispatcher : ThreeWayDispatcher] whose [TemplateSound]
       proof directly invokes [HashLookup.rust_hash_lookup_exact] AND all six
       rules of [Rv32Reductions] INCLUDING threading [env_lets env_after] into the
       post-state (the proof uses [off_pmp_restores_lets]);
    3. Concrete [RouteBExplorerStep] & [RouteBRun]:
       - Resolves satisfiable [OpBranch] nodes via [SolverBranch.decide_opt_step],
       - Determines each branch child's target PC from the checkpoint's boolean
         tag (NOT recomputing from parent's [rb_branch_cond]),
       - Assigns strictly increasing fresh node IDs, proving [NoDup] on all
         recorded node IDs ([route_b_run_unique_ids]) and [RouteBRun -> ForwardRun]
         ([route_b_run_to_forward_run]);
    4. Concrete non-vacuous 4-step executable witness ([route_b_concrete_4step_witness])
       traversing [OpHashLookup] -> [OpRv32BareLoad] -> dual-branch [OpBranch]
       -> [OpFinish 2] / [OpFinish 1], proving [B_P <-> O_P] and exhibiting both
       terminal outcomes.

    Zero custom axioms; compiles cleanly under Rocq 9.2 [Stdlib]. *)

From Stdlib Require Import List Bool Arith NArith Lia.
From SailspanStage1 Require Import
  SailStep
  LocalStep
  HashLookup
  SolverBranch
  Rv32Reductions
  ForwardForest.
Import ListNotations.
Import SailStep.
Import LocalStep.
Import HashLookup.
Import SolverBranch.
Import Rv32Reductions.
Import ForwardForest.

Module RouteBBridge.

(** ** 1. Concrete Route-B RV32+XDP State & Instruction Model *)

Inductive RouteBOp : Type :=
| OpHashLookup (key : N) (values_base : N) (skip_false : nat -> bool) (next_pc : N)
| OpRv32BareLoad
    (vaddr : N) (w1 w2 : nat)
    (frags : list (N * N * N))
    (expected_data : N)
    (next_pc : N)
| OpBranch (target_true target_false : N)
| OpFinish (action : N)
| OpFault (code off width : N)
| OpUnsupported (reason : N).

Definition is_branch_op (op : RouteBOp) : bool :=
  match op with
  | OpBranch _ _ => true
  | _ => false
  end.

(** Store memory commit coupled directly to [rv32_end_request] ([rv32-memory.sail:52-67]):
    - On [EndAbort] or [EndOkNoCommit], memory is UNCHANGED;
    - On [EndOkStoreCommit addr cw data], little-endian bytes derived from the
      committed truncated [data] are written (split across [split_at] in the
      reference path to exercise Rule 0, flat single write in the fast path). *)
Definition commit_store_ref (mem : N -> N) (split_at : nat) (end_res : EndRequestResult) : N -> N :=
  match end_res with
  | EndOkStoreCommit addr cw data =>
      let bs := encode_le_bytes (N.to_nat cw) data in
      let b1 := firstn split_at bs in
      let b2 := skipn split_at bs in
      write_bytes_phys
        (write_bytes_phys mem (translate_bare addr) b1)
        (translate_bare (add32 addr (N.of_nat (length b1)))) b2
  | EndAbort | EndOkNoCommit => mem
  end.

Definition commit_store_fast (mem : N -> N) (end_res : EndRequestResult) : N -> N :=
  match end_res with
  | EndOkStoreCommit addr cw data =>
      let bs := encode_le_bytes (N.to_nat cw) data in
      write_bytes_phys mem (translate_bare addr) bs
  | EndAbort | EndOkNoCommit => mem
  end.

Record RouteBState : Type := mkRouteBState {
  rb_pc : N;
  rb_priv : Privilege;
  rb_mstatus : N;
  rb_pmp_entries : nat -> PmpEntry;
  rb_pma_regions : list PmaRegion;
  rb_lets : Rv32Lets;
  rb_mem : N -> N;
  rb_map : MapState;
  rb_req : ReqState;
  rb_branch_cond : bool;
  rb_last_lookup : option N * HashAccessTrace;
  rb_last_bytes : list N;
  rb_last_mag : MagResult;
  rb_last_pma : option PmaRegion;
  rb_last_end_req : EndRequestResult;
}.

Definition rb_misaligned_policy (_ _ : N) : MagResult := MagErr 4%N.

Definition rb_set_pc (s : RouteBState) (nxt : N) : RouteBState :=
  mkRouteBState nxt (rb_priv s) (rb_mstatus s)
    (rb_pmp_entries s) (rb_pma_regions s) (rb_lets s)
    (rb_mem s) (rb_map s) (rb_req s) (rb_branch_cond s)
    (rb_last_lookup s) (rb_last_bytes s) (rb_last_mag s)
    (rb_last_pma s) (rb_last_end_req s).

(** Zero is the miss tag. A hit carries the successor of the physical slot,
    including slot zero. Both replay paths use exactly this encoding. *)
Definition lookup_payload (slot : option N) : N :=
  match slot with Some i => N.succ i | None => 0%N end.

Lemma lookup_payload_injective x y : lookup_payload x = lookup_payload y -> x = y.
Proof.
  destruct x as [i|], y as [j|]; cbn [lookup_payload]; intro H.
  - now apply N.succ_inj in H; subst.
  - now apply N.neq_succ_0 in H.
  - symmetry in H. now apply N.neq_succ_0 in H.
  - reflexivity.
Qed.

(** Upstream/reference concrete step for [RouteBOp]. *)
Definition rb_ref_step (prog : N -> RouteBOp) (s : RouteBState) (_ : unit)
    : StepResult RouteBState N N :=
  match prog (rb_pc s) with
  | OpHashLookup key values_base _ nxt =>
      let res := ref_hash_lookup (rb_map s) key values_base in
      let s' := mkRouteBState nxt (rb_priv s) (rb_mstatus s)
                  (rb_pmp_entries s) (rb_pma_regions s) (rb_lets s)
                  (rb_mem s) (rb_map s) (rb_req s) (rb_branch_cond s)
                  res (rb_last_bytes s) (rb_last_mag s) (rb_last_pma s)
                  (rb_last_end_req s) in
      let payload := lookup_payload (fst res) in
      StepNormal [mkOccurrence (mkSite (rb_pc s) 0 1) payload 0%N] s'
  | OpRv32BareLoad vaddr w1 w2 frags expected nxt =>
      let w := (w1 + w2)%nat in
      let pmp_ok := upstream_pmp_check (rb_priv s) AccRead (rb_pmp_entries s)
                      (translate_bare vaddr) (N.of_nat w) (N.to_nat (let_pmp_count (rb_lets s))) in
      let pma := matching_pma_region (rb_pma_regions s) (translate_bare vaddr) (N.of_nat w) in
      let mag := upstream_mag_pma_check rb_misaligned_policy (translate_bare vaddr) (N.of_nat w) in
      let bytes := read_bytes_v32 (rb_mem s) vaddr w1 ++
                   read_bytes_v32 (rb_mem s) (add32 vaddr (N.of_nat w1)) w2 in
      let '(req_end, _) := run_fragments upstream_record_fragment insert_fragment_bytes (rb_req s) frags in
      let end_res := rv32_end_request req_end expected in
      let mem' := commit_store_ref (rb_mem s) w1 end_res in
      if pmp_ok then
        let s' := mkRouteBState nxt (rb_priv s) (rb_mstatus s)
                    (rb_pmp_entries s) (rb_pma_regions s) (rb_lets s)
                    mem' (rb_map s) (finish_req req_end end_res) (rb_branch_cond s)
                    (rb_last_lookup s) bytes mag pma end_res in
        StepNormal [mkOccurrence (mkSite (rb_pc s) 0 2) (N.of_nat (length bytes)) 0%N] s'
      else
        StepFault [] 1%N vaddr (N.of_nat w) s
  | OpBranch tgt_t tgt_f =>
      let nxt := if rb_branch_cond s then tgt_t else tgt_f in
      StepNormal [] (rb_set_pc s nxt)
  | OpFinish act =>
      StepFinish [mkOccurrence (mkSite (rb_pc s) 0 3) act 0%N] act s
  | OpFault code off w =>
      StepFault [] code off w s
  | OpUnsupported r =>
      StepUnsupported r
  end.

Lemma rb_ref_step_preserves_lets prog s c :
  match rb_ref_step prog s c with
  | StepNormal _ s' => rb_lets s' = rb_lets s
  | StepFinish _ _ s' => rb_lets s' = rb_lets s
  | StepFault _ _ _ _ s' => rb_lets s' = rb_lets s
  | StepUnsupported _ => True
  end.
Proof.
  unfold rb_ref_step, rb_set_pc.
  destruct (prog (rb_pc s)); simpl; try reflexivity; try exact I.
  destruct (run_fragments _ _ _ _).
  destruct (upstream_pmp_check _ _ _ _ _ _); reflexivity.
Qed.

Definition route_b_arch
    (Input : Type) (legal : Input -> Prop) (init : Input -> RouteBState)
    (prog : N -> RouteBOp) : SailArch :=
  mkSailArch
    Input
    RouteBState
    unit
    N
    N
    Rv32Lets
    legal
    init
    rb_pc
    rb_lets
    (rb_ref_step prog)
    (rb_ref_step_preserves_lets prog).

(** ** 2. Route-B Fast-Path Compiled Step Using [HashLookup] & All 6 [Rv32Reductions] Rules *)

Definition rb_fast_guard (prog : N -> RouteBOp) (s : RouteBState) : Prop :=
  match prog (rb_pc s) with
  | OpHashLookup key values_base skip_false _ =>
      hash_ownership (rb_map s) /\
      (forall i, skip_false i = true -> hit_at (rb_map s) key i = false) /\
      (map_entries (rb_map s) <= 256)%nat /\
      (values_base + N.of_nat (map_entries (rb_map s)) * 8 < 2 ^ 64)%N
  | OpRv32BareLoad vaddr w1 w2 frags _ _ =>
      let w := (w1 + w2)%nat in
      (1 <= w2)%nat /\
      req_addr (rb_req s) = vaddr /\
      req_width (rb_req s) = N.of_nat w /\
      bare_guard vaddr (N.of_nat w) (rb_priv s) (rb_priv s) (rb_mstatus s) = true /\
      pmp_disabled_guard (rb_priv s) (N.to_nat (let_pmp_count (rb_lets s))) (rb_pmp_entries s) /\
      covered_guard (rb_pma_regions s) (translate_bare vaddr) (N.of_nat w) /\
      (N.of_nat w = 1 \/ N.of_nat w = 2 \/ N.of_nat w = 4 \/ N.of_nat w = 8)%N /\
      (req_addr (rb_req s) < 2 ^ 64)%N /\
      (forall a fw p, In (a, fw, p) frags -> (a < 2 ^ 64)%N)
  | _ => True
  end.

(** Route-B fast-path step: threads [env_lets env_after] from
    [run_with_scoped_pmp_zero] directly into the post-state [s'], so refinement
    must establish restoration of the original lets. The step couples
    memory writes directly to [rv32_end_request] ([EndOkStoreCommit]). *)
Definition rb_fast_step (prog : N -> RouteBOp) (s : RouteBState) (_ : unit)
    : StepResult RouteBState N N :=
  match prog (rb_pc s) with
  | OpHashLookup key values_base skip_false nxt =>
      let res := rust_hash_lookup (rb_map s) key skip_false values_base in
      let s' := mkRouteBState nxt (rb_priv s) (rb_mstatus s)
                  (rb_pmp_entries s) (rb_pma_regions s) (rb_lets s)
                  (rb_mem s) (rb_map s) (rb_req s) (rb_branch_cond s)
                  res (rb_last_bytes s) (rb_last_mag s) (rb_last_pma s)
                  (rb_last_end_req s) in
      let payload := lookup_payload (fst res) in
      StepNormal [mkOccurrence (mkSite (rb_pc s) 0 1) payload 0%N] s'
  | OpRv32BareLoad vaddr w1 w2 frags expected nxt =>
      let w := (w1 + w2)%nat in
      let pmp_body (e : Rv32LetsEnv unit) : CallOutcome bool unit * Rv32LetsEnv unit :=
        (CallOk (upstream_pmp_check (rb_priv s) AccRead (rb_pmp_entries s)
                   (translate_bare vaddr) (N.of_nat w)
                   (N.to_nat (let_pmp_count (env_lets e)))), e) in
      let '(pmp_res, env_after) :=
        run_with_scoped_pmp_zero pmp_body (mkLetsEnv (rb_lets s) tt) in
      let pmp_ok := match pmp_res with CallOk b => b | CallErr _ => false end in
      let pma := match rb_pma_regions s with r :: _ => Some r | [] => None end in
      let mag := fast_mag_pma_check rb_misaligned_policy (translate_bare vaddr) (N.of_nat w) in
      let bytes := read_bytes_phys (rb_mem s) (translate_bare vaddr) w in
      let '(req_end, _) := run_fragments fast_record_fragment insert_fragment_bytes (rb_req s) frags in
      let end_res := rv32_end_request req_end expected in
      let mem' := commit_store_fast (rb_mem s) end_res in
      if pmp_ok then
        let s' := mkRouteBState nxt (rb_priv s) (rb_mstatus s)
                    (rb_pmp_entries s) (rb_pma_regions s) (env_lets env_after)
                    mem' (rb_map s) (finish_req req_end end_res) (rb_branch_cond s)
                    (rb_last_lookup s) bytes mag pma end_res in
        StepNormal [mkOccurrence (mkSite (rb_pc s) 0 2) (N.of_nat (length bytes)) 0%N] s'
      else
        StepFault [] 1%N vaddr (N.of_nat w) s
  | OpBranch tgt_t tgt_f =>
      let nxt := if rb_branch_cond s then tgt_t else tgt_f in
      StepNormal [] (rb_set_pc s nxt)
  | OpFinish act =>
      StepFinish [mkOccurrence (mkSite (rb_pc s) 0 3) act 0%N] act s
  | OpFault code off w =>
      StepFault [] code off w s
  | OpUnsupported r =>
      StepUnsupported r
  end.

Lemma insert_fragment_bytes_preserves_addr_width st off w p :
  req_addr (insert_fragment_bytes st off w p) = req_addr st /\
  req_width (insert_fragment_bytes st off w p) = req_width st.
Proof.
  unfold insert_fragment_bytes; destruct off; simpl; split; reflexivity.
Qed.

Theorem rb_fast_step_refines_ref prog s c :
  rb_fast_guard prog s ->
  rb_fast_step prog s c = rb_ref_step prog s c.
Proof.
  intro Hg. unfold rb_fast_step, rb_ref_step, rb_fast_guard in *.
  destruct (prog (rb_pc s)) as
    [key values_base skip_false nxt
    |vaddr w1 w2 frags expected nxt
    |tgt_t tgt_f
    |act
    |code off w
    |r]; try reflexivity.
  - destruct Hg as (Hown & Hskip & Hcap & Hbase).
    rewrite (rust_hash_lookup_exact (rb_map s) key skip_false values_base Hown Hskip Hcap Hbase).
    reflexivity.
  - destruct Hg as (Hw2 & Hreq_a & Hreq_w & Hbare & Hpmp & Hpma & Halign & Hreq64 & Hfrags).
    pose proof (off_pmp_exact (rb_priv s) AccRead (rb_pmp_entries s)
                  (translate_bare vaddr) (N.of_nat (w1 + w2))
                  (N.to_nat (let_pmp_count (rb_lets s))) Hpmp) as Hpmp_eq.
    destruct (rb_pma_regions s) as [|r0 rs] eqn:Hpma_l; [contradiction|].
    pose proof (first_pma_exact r0 rs (translate_bare vaddr) (N.of_nat (w1 + w2)) Hpma) as (Hpma_eq & _ & _).
    pose proof (aligned_mag_exact rb_misaligned_policy (translate_bare vaddr) (N.of_nat (w1 + w2)) Halign) as Hmag_eq.
    pose proof (first_fragment_list_and_end_request_exact insert_fragment_bytes (rb_req s) frags expected
                  insert_fragment_bytes_preserves_addr Hreq64 Hfrags) as Hfrag_eq.
    pose proof (run_fragments_preserves_addr_width_up insert_fragment_bytes (rb_req s) frags
                  insert_fragment_bytes_preserves_addr_width) as Hup_aw.
    set (pmp_body := fun (e : Rv32LetsEnv unit) =>
      (CallOk (upstream_pmp_check (rb_priv s) AccRead (rb_pmp_entries s)
                 (translate_bare vaddr) (N.of_nat (w1 + w2))
                 (N.to_nat (let_pmp_count (env_lets e)))), e)).
    pose proof (off_pmp_restores_lets pmp_body (fun _ => eq_refl) (mkLetsEnv (rb_lets s) tt)) as Hlets_rest.
    destruct (run_with_scoped_pmp_zero pmp_body (mkLetsEnv (rb_lets s) tt)) as [pmp_res env_after] eqn:Hscoped.
    simpl in Hlets_rest.
    assert (Hpmp_res : pmp_res = CallOk (upstream_pmp_check (rb_priv s) AccRead (rb_pmp_entries s)
                                           (translate_bare vaddr) (N.of_nat (w1 + w2)) 0)).
    { unfold run_with_scoped_pmp_zero, replace_pmp_count, pmp_body in Hscoped; simpl in Hscoped.
      injection Hscoped as <- _. reflexivity. }
    cbv zeta. rewrite Hpmp_res, Hlets_rest, <- Hpmp_eq, Hpma_eq, Hmag_eq.
    destruct (run_fragments fast_record_fragment insert_fragment_bytes (rb_req s) frags) as [rf of_] eqn:Hrf_run.
    destruct (run_fragments upstream_record_fragment insert_fragment_bytes (rb_req s) frags) as [ru ou] eqn:Hru_run.
    simpl in Hup_aw.
    destruct Hfrag_eq as (Hrf & _ & _). rewrite Hrf.
    destruct Hup_aw as [Hru_a Hru_w].
    pose proof (bare_split_context_exact (rb_mem s) vaddr w1 w2 (rb_priv s) (rb_priv s)
                  (rb_mstatus s) (repeat 0%N w1) [] Hw2 Hbare (repeat_length 0%N w1)) as (_ & Hrd & _).
    rewrite <- Hrd.
    assert (Hmem_eq :
      commit_store_fast (rb_mem s) (rv32_end_request ru expected) =
      commit_store_ref (rb_mem s) w1 (rv32_end_request ru expected)).
    { destruct (rv32_end_request ru expected) as [| |addr cw data] eqn:Hend; [reflexivity | reflexivity|].
      assert (Hacw : addr = vaddr /\ cw = N.of_nat (w1 + w2)).
      { unfold rv32_end_request in Hend.
        destruct (_ || _ || _); [discriminate|].
        destruct (req_kind_eqb (req_kind ru) ReqStore); [|discriminate].
        destruct (N.ltb (req_width ru) 1); [discriminate|].
        injection Hend as <- <- _. split; congruence. }
      destruct Hacw as [-> ->].
      unfold commit_store_fast, commit_store_ref.
      set (bs := encode_le_bytes (N.to_nat (N.of_nat (w1 + w2))) data).
      assert (Hlen_bs : length bs = (w1 + w2)%nat)
        by (unfold bs; rewrite length_encode_le_bytes, Nat2N.id; reflexivity).
      assert (Hlen1 : length (firstn w1 bs) = w1)
        by (rewrite length_firstn; lia).
      rewrite Hlen1.
      pose proof (bare_split_context_exact (rb_mem s) vaddr w1 w2 (rb_priv s) (rb_priv s)
                    (rb_mstatus s) (firstn w1 bs) (skipn w1 bs) Hw2 Hbare Hlen1) as (_ & _ & Hwr).
      rewrite Hwr, firstn_skipn. reflexivity. }
    rewrite Hmem_eq. reflexivity.
Qed.

(** Request postcondition for every successful memory step. An aborted
    request stays invalid across further fragments, even if a later caller
    supplies the previously assembled data as its expected value. *)
Definition request_post (s t : RouteBState) : Prop :=
  (req_kind (rb_req s) = ReqUnsupported -> rb_last_end_req t = EndAbort) /\
  (rb_last_end_req t = EndAbort ->
    req_kind (rb_req t) = ReqUnsupported /\
    req_aborted (rb_req t) = true /\ rb_mem t = rb_mem s).

Theorem rb_request_post prog s a w1 w2 frags expected nxt ev t :
  prog (rb_pc s) = OpRv32BareLoad a w1 w2 frags expected nxt ->
  rb_ref_step prog s tt = StepNormal ev t ->
  request_post s t.
Proof.
  intros Hop Hstep. unfold rb_ref_step in Hstep. rewrite Hop in Hstep.
  pose proof (run_fragments_unsupported_stays_unsupported insert_fragment_bytes
    (rb_req s) frags ltac:(intros st [off|] w p; reflexivity)) as Hbad.
  destruct (run_fragments upstream_record_fragment insert_fragment_bytes (rb_req s) frags)
    as [req offs].
  destruct (upstream_pmp_check _ _ _ _ _ _) in Hstep; [|discriminate].
  injection Hstep as _ <-. unfold request_post.
  cbn [rb_last_end_req rb_req rb_mem]. split.
  - intro H. apply end_request_unsupported_aborts. exact (Hbad H).
  - intro H. rewrite H. destruct (finish_req_invalidates_kind req) as [Hk Ha].
    split; [exact Hk | split; [exact Ha | reflexivity]].
Qed.

Corollary rb_fast_request_post prog s a w1 w2 frags expected nxt ev t :
  rb_fast_guard prog s ->
  prog (rb_pc s) = OpRv32BareLoad a w1 w2 frags expected nxt ->
  rb_fast_step prog s tt = StepNormal ev t ->
  request_post s t.
Proof.
  intro Hg. rewrite (rb_fast_step_refines_ref prog s tt Hg).
  apply rb_request_post.
Qed.

Theorem rb_aborted_request_cannot_recommit s t u :
  request_post s t -> request_post t u -> rb_last_end_req t = EndAbort ->
  rb_last_end_req u = EndAbort /\ req_kind (rb_req u) = ReqUnsupported /\
  rb_mem u = rb_mem s.
Proof.
  intros [_ Ht] [Hbad Hu] Hab.
  destruct (Ht Hab) as (Hk & _ & Hmem).
  specialize (Hbad Hk). destruct (Hu Hbad) as (Hku & _ & Hmemu).
  split; [exact Hbad | split; [exact Hku | congruence]].
Qed.

Definition route_b_dispatcher
    (Input : Type) (legal : Input -> Prop) (init : Input -> RouteBState)
    (prog : N -> RouteBOp)
    (lets_key : Rv32Lets)
    (guard_dec : RouteBState -> bool)
    (Hguard_sound : forall s, guard_dec s = true -> rb_fast_guard prog s)
    (lets_dec : RouteBState -> bool)
    (Hlets_sound : forall s, lets_dec s = true -> rb_lets s = lets_key)
    (has_compiled_dec has_parent_dec parent_present_dec bindings_dec : RouteBState -> bool)
    : ThreeWayDispatcher (route_b_arch Input legal init prog) unit RouteBState.
Proof.
  refine (mkThreeWay
    (route_b_arch Input legal init prog)
    unit RouteBState
    AbiRv32Registers
    (fun _ => tt)
    (fun s => s)
    (mkCompiledRel (route_b_arch Input legal init prog) unit RouteBState tt lets_key (rb_fast_guard prog) (rb_fast_step prog))
    (mkCompiledRel (route_b_arch Input legal init prog) unit RouteBState tt lets_key (fun _ => True) (rb_ref_step prog))
    _ _
    has_compiled_dec
    has_parent_dec
    parent_present_dec
    guard_dec
    (fun s => guard_dec s && lets_dec s)
    lets_dec
    bindings_dec
    _ _).
  - intros s c _ _ Hg. apply rb_fast_step_refines_ref. exact Hg.
  - intros s c _ _ _. reflexivity.
  - intros s _ _ _ Hacc.
    apply Bool.andb_true_iff in Hacc as [Hg Hl].
    split; [reflexivity | split; [apply Hlets_sound; exact Hl | apply Hguard_sound; exact Hg]].
  - intros s _ Hl.
    split; [reflexivity | split; [apply Hlets_sound; exact Hl | exact I]].
Defined.

(** ** 3. Concrete [RouteBExplorerStep] & [RouteBRun] (Forcing [SolverBranch.decide_opt_step] + Unique Fresh Node IDs) *)

Section ConcreteRouteBRunner.

Variable Val : Type.
Variable prog : N -> RouteBOp.
Variable legal : Env Val -> Prop.
Variable init : Env Val -> RouteBState.
Let A := route_b_arch (Env Val) legal init prog.

Variable D_at : N -> ThreeWayDispatcher A unit RouteBState.
Variable RO : RuntimeOracle A.

(** Helper: assign strictly increasing fresh node IDs [nid, nid+1, ...] to
    tagged branch children from [SolverBranch.decide_opt_step].
    Crucially, each child's next PC is determined directly from its checkpoint
    boolean tag [b : bool] ([if b then tgt_t else tgt_f]), NOT recomputed from
    parent's [rb_branch_cond]! *)
Definition mk_branch_child_tagged
    (w : WorkItem A) (cid : nat) (b : bool) (cp : SolverCheckpoint Val)
    (tgt_t tgt_f : N) : WorkItem A :=
  mkWorkItem A
    cid
    (Some (wi_id A w))
    (fun u => cp_phi Val cp u = true)
    (S (wi_depth A w))
    (wi_events A w)
    (fun u => rb_set_pc (wi_state A w u) (if b then tgt_t else tgt_f)).

Fixpoint assign_branch_children
    (w : WorkItem A) (tgt_t tgt_f : N) (nid : nat)
    (bs : list (bool * SolverCheckpoint Val)) : list (WorkItem A) :=
  match bs with
  | [] => []
  | (b, cp) :: rest =>
      mk_branch_child_tagged w nid b cp tgt_t tgt_f ::
      assign_branch_children w tgt_t tgt_f (S nid) rest
  end.

Lemma assign_branch_children_in w tgt_t tgt_f nid bs w' :
  In w' (assign_branch_children w tgt_t tgt_f nid bs) ->
  exists cid b cp,
    (nid <= cid < nid + length bs)%nat /\
    In (b, cp) bs /\
    w' = mk_branch_child_tagged w cid b cp tgt_t tgt_f.
Proof.
  revert nid. induction bs as [|[b cp] rest IH]; intros nid Hin; simpl in Hin; [contradiction|].
  destruct Hin as [<- | Hrest].
  - exists nid, b, cp. simpl. split; [lia | split; [left; reflexivity | reflexivity]].
  - destruct (IH (S nid) Hrest) as (cid & b0 & cp0 & Hrng & Hin0 & Heq).
    exists cid, b0, cp0. simpl. split; [lia | split; [right; exact Hin0 | exact Heq]].
Qed.

Lemma assign_branch_children_of_in w tgt_t tgt_f nid bs b cp :
  In (b, cp) bs ->
  exists cid,
    In (mk_branch_child_tagged w cid b cp tgt_t tgt_f)
       (assign_branch_children w tgt_t tgt_f nid bs).
Proof.
  revert nid. induction bs as [|[b0 cp0] rest IH]; intros nid Hin; simpl in Hin; [contradiction|].
  destruct Hin as [Heq | Hrest].
  - injection Heq as -> ->. exists nid. left; reflexivity.
  - destruct (IH (S nid) Hrest) as [cid Hcid]. exists cid. right; exact Hcid.
Qed.

Lemma assign_branch_children_ids_nodup w tgt_t tgt_f nid bs :
  NoDup (map (fun nd => node_id A nd) (map (work_to_node A) (assign_branch_children w tgt_t tgt_f nid bs))) /\
  forall nd, In nd (map (work_to_node A) (assign_branch_children w tgt_t tgt_f nid bs)) ->
    (nid <= node_id A nd < nid + length bs)%nat.
Proof.
  revert nid. induction bs as [|[b cp] rest IH]; intro nid; simpl.
  - split; [constructor | intros nd []].
  - destruct (IH (S nid)) as [Hnd Hrng].
    split.
    + constructor; [|exact Hnd].
      intro Hin. apply in_map_iff in Hin as (nd & Heq & Hnd_in).
      pose proof (Hrng nd Hnd_in). lia.
    + intros nd [<- | Hrest]; simpl; [lia|].
      pose proof (Hrng nd Hrest). lia.
Qed.

Definition mk_unknown_pending
    (w : WorkItem A) (cp : SolverCheckpoint Val) : PendingFrontier A :=
  mkPendingFrontier A
    PendingUnknown
    (wi_id A w)
    (fun u => cp_phi Val cp u = true)
    (wi_depth A w)
    (wi_events A w)
    (wi_state A w).

(** Soundness + Coverage of [assign_branch_children] via Rust [SolverBranch.decide_opt_step]. *)
Theorem route_b_branch_expansion_sound_and_covers
    (O : SoundOracle Val) (cp : SolverCheckpoint Val)
    (w : WorkItem A) (tgt_t tgt_f : N) (nid : nat) :
  let g : Formula Val := fun u => rb_branch_cond (wi_state A w u) in
  (forall u, legal u -> (wi_guard A w u <-> cp_phi Val cp u = true)) ->
  CheckpointInv Val cp ->
  DependsBelow Val (cp_next_sym Val cp) g ->
  (forall u, legal u -> cp_phi Val cp u = true -> prog (rb_pc (wi_state A w u)) = OpBranch tgt_t tgt_f) ->
  (forall u, legal u -> cp_phi Val cp u = true ->
     dispatch_at A unit RouteBState D_at (wi_state A w u) tt <> OutcomeUnresolved A) ->
  (forall p u, In p (dec_pending Val (decide_opt_step Val O cp g)) ->
     legal u -> cp_phi Val p u = true -> ro_solver_unknown A RO w u) ->
  let dec := decide_opt_step Val O cp g in
  let next_work := assign_branch_children w tgt_t tgt_f nid (dec_active Val dec) in
  let new_pending := map (mk_unknown_pending w) (dec_pending Val dec) in
  ExpansionSound A unit RouteBState D_at RO w next_work [] new_pending /\
  ExpansionCovers A unit RouteBState D_at w next_work [] new_pending.
Proof.
  intros g Hwg Hinv Hdep Hbr Hdisp Hunk dec next_work new_pending.
  pose proof (decide_opt_step_preserves_inv Val O cp g Hinv Hdep) as [Hinv_a Hinv_p].
  split.
  - (* ExpansionSound *)
    split; [|split].
    + intros w' Hin.
      unfold next_work in Hin.
      apply assign_branch_children_in in Hin as (cid & b & c & _ & Hbc & ->).
      simpl. split; [reflexivity | split; [reflexivity|]].
      intros u Hleg Hcu.
      destruct (proj2 (Hinv_a b c Hbc) u Hcu) as [Hcpu Htag].
      unfold g in Htag.
      split; [apply (proj2 (Hwg u Hleg)); exact Hcpu|].
      exists tt, []. split; [|now rewrite app_nil_r].
      specialize (Hdisp u Hleg Hcpu).
      destruct (dispatch_at A unit RouteBState D_at (wi_state A w u) tt) as [res meta | res meta | ] eqn:Hd;
        [| |contradiction].
      * pose proof (dispatch_resolved_exact A unit RouteBState D_at _ tt res meta (or_introl Hd)) as Hres.
        exists meta; left. rewrite Hres in Hd. simpl in Hd. unfold rb_ref_step in Hd.
        rewrite (Hbr u Hleg Hcpu), Htag in Hd. exact Hd.
      * pose proof (dispatch_resolved_exact A unit RouteBState D_at _ tt res meta (or_intror Hd)) as Hres.
        exists meta; right. rewrite Hres in Hd. simpl in Hd. unfold rb_ref_step in Hd.
        rewrite (Hbr u Hleg Hcpu), Htag in Hd. exact Hd.
    + intros lf [].
    + intros pf Hin.
      unfold new_pending in Hin. apply in_map_iff in Hin as (p & <- & Hp).
      simpl. split; [reflexivity | split; [reflexivity|]].
      intros u Hleg Hpu.
      destruct (Hinv_p p Hp) as [Heqp _]. subst p.
      split; [apply (proj2 (Hwg u Hleg)); exact Hpu|].
      split; [reflexivity | split; [reflexivity | apply (Hunk cp u Hp Hleg Hpu)]].
  - (* ExpansionCovers *)
    intros u [] Hleg Hwgu.
    apply (proj1 (Hwg u Hleg)) in Hwgu.
    specialize (Hdisp u Hleg Hwgu).
    destruct (dispatch_at A unit RouteBState D_at (wi_state A w u) tt) as [res meta | res meta | ] eqn:Hd;
      [| |contradiction].
    + pose proof (dispatch_resolved_exact A unit RouteBState D_at _ tt res meta (or_introl Hd)) as Hres.
      rewrite Hres. simpl. unfold rb_ref_step. rewrite (Hbr u Hleg Hwgu).
      destruct (decide_opt_step_covers Val O cp g u Hwgu) as [(b & c & Hbc & Hcu & Htag) | (p & Hp & Hpu)].
      * left. unfold g in Htag.
        destruct (assign_branch_children_of_in w tgt_t tgt_f nid (dec_active Val dec) b c Hbc) as [cid Hcid].
        exists (mk_branch_child_tagged w cid b c tgt_t tgt_f).
        split; [exact Hcid | split; [exact Hcu | split; [simpl; rewrite Htag; reflexivity | simpl; now rewrite app_nil_r]]].
      * right. exists (mk_unknown_pending w p).
        split; [unfold new_pending; apply in_map; exact Hp | exact Hpu].
    + pose proof (dispatch_resolved_exact A unit RouteBState D_at _ tt res meta (or_intror Hd)) as Hres.
      rewrite Hres. simpl. unfold rb_ref_step. rewrite (Hbr u Hleg Hwgu).
      destruct (decide_opt_step_covers Val O cp g u Hwgu) as [(b & c & Hbc & Hcu & Htag) | (p & Hp & Hpu)].
      * left. unfold g in Htag.
        destruct (assign_branch_children_of_in w tgt_t tgt_f nid (dec_active Val dec) b c Hbc) as [cid Hcid].
        exists (mk_branch_child_tagged w cid b c tgt_t tgt_f).
        split; [exact Hcid | split; [exact Hcu | split; [simpl; rewrite Htag; reflexivity | simpl; now rewrite app_nil_r]]].
      * right. exists (mk_unknown_pending w p).
        split; [unfold new_pending; apply in_map; exact Hp | exact Hpu].
Qed.

(** Concrete Route-B Explorer Transition ([RouteBExplorerStep]):
    - [RBStepBranch] FORCES every resolved [OpBranch] node to expand via
      [SolverBranch.decide_opt_step] with distinct fresh IDs;
    - [RBStepSingleNormal] carries an explicit non-branch premise
      ([is_branch_op (prog (rb_pc ...)) = false]), so [OpBranch] CANNOT bypass
      [SolverBranch] through [RBStepSingleNormal] (Closing Round-3 B1);
    - [RBStepSingleFinish] / [RBStepSingleFault] / [RBStepSingleUnsupported]
      handle terminal and unsupported steps;
    - [RBStepNoRelation] handles unresolved dispatch ([OutcomeUnresolved]) by
      emitting [PendingNoRelation] (Closing Round-3 B2);
    - [RBStepDeferBudget] / [RBStepDeferTimeout] / [RBStepDeferUnresolvedPC]
      handle cause-witnessed runtime defers. *)
Inductive RouteBExplorerStep : (ExplorerState A * nat) -> (ExplorerState A * nat) -> Prop :=
| RBStepBranch pre w post leaves pending nodes nid (O : SoundOracle Val) cp tgt_t tgt_f :
    let g : Formula Val := fun u => rb_branch_cond (wi_state A w u) in
    let dec := decide_opt_step Val O cp g in
    let next_work := assign_branch_children w tgt_t tgt_f nid (dec_active Val dec) in
    let new_pending := map (mk_unknown_pending w) (dec_pending Val dec) in
    (forall u, legal u -> (wi_guard A w u <-> cp_phi Val cp u = true)) ->
    CheckpointInv Val cp ->
    DependsBelow Val (cp_next_sym Val cp) g ->
    (forall u, legal u -> cp_phi Val cp u = true -> prog (rb_pc (wi_state A w u)) = OpBranch tgt_t tgt_f) ->
    (forall u, legal u -> cp_phi Val cp u = true ->
       dispatch_at A unit RouteBState D_at (wi_state A w u) tt <> OutcomeUnresolved A) ->
    (forall p u, In p (dec_pending Val dec) ->
       legal u -> cp_phi Val p u = true -> ro_solver_unknown A RO w u) ->
    RouteBExplorerStep
      (mkExplorer A (pre ++ w :: post) leaves pending nodes, nid)
      (mkExplorer A (pre ++ next_work ++ post) (leaves ++ [])
         (pending ++ new_pending) (nodes ++ map (work_to_node A) next_work ++ []),
       (nid + length (dec_active Val dec))%nat)
| RBStepSingleNormal pre w post leaves pending nodes nid (ev_f : Env Val -> list (Occurrence N N)) (st_f : Env Val -> RouteBState) :
    (forall u, legal u -> wi_guard A w u ->
       is_branch_op (prog (rb_pc (wi_state A w u))) = false) ->
    (forall u, legal u -> wi_guard A w u ->
       ResolvedStep A unit RouteBState D_at (wi_state A w u) tt (StepNormal (ev_f u) (st_f u))) ->
    let child := mkWorkItem A nid (Some (wi_id A w)) (wi_guard A w) (S (wi_depth A w))
                   (fun u => wi_events A w u ++ ev_f u) st_f in
    RouteBExplorerStep
      (mkExplorer A (pre ++ w :: post) leaves pending nodes, nid)
      (mkExplorer A (pre ++ [child] ++ post) (leaves ++ [])
         (pending ++ []) (nodes ++ map (work_to_node A) [child] ++ []),
       S nid)
| RBStepSingleFinish pre w post leaves pending nodes nid
    (ev_f : Env Val -> list (Occurrence N N)) (act_f : Env Val -> N) (st_f : Env Val -> RouteBState) :
    (forall u, legal u -> wi_guard A w u ->
       ResolvedStep A unit RouteBState D_at (wi_state A w u) tt (StepFinish (ev_f u) (act_f u) (st_f u))) ->
    let lf := mkForestNode A nid (Some (wi_id A w)) (wi_guard A w) (S (wi_depth A w))
                (fun u => wi_events A w u ++ ev_f u) (fun u => OutFinish (act_f u)) st_f in
    RouteBExplorerStep
      (mkExplorer A (pre ++ w :: post) leaves pending nodes, nid)
      (mkExplorer A (pre ++ [] ++ post) (leaves ++ [lf])
         (pending ++ []) (nodes ++ map (work_to_node A) [] ++ [lf]),
       S nid)
| RBStepSingleFault pre w post leaves pending nodes nid
    (ev_f : Env Val -> list (Occurrence N N)) (code_f off_f w_f : Env Val -> N) (st_f : Env Val -> RouteBState) :
    (forall u, legal u -> wi_guard A w u ->
       ResolvedStep A unit RouteBState D_at (wi_state A w u) tt (StepFault (ev_f u) (code_f u) (off_f u) (w_f u) (st_f u))) ->
    let lf := mkForestNode A nid (Some (wi_id A w)) (wi_guard A w) (S (wi_depth A w))
                (fun u => wi_events A w u ++ ev_f u) (fun u => OutFault (code_f u) (off_f u) (w_f u)) st_f in
    RouteBExplorerStep
      (mkExplorer A (pre ++ w :: post) leaves pending nodes, nid)
      (mkExplorer A (pre ++ [] ++ post) (leaves ++ [lf])
         (pending ++ []) (nodes ++ map (work_to_node A) [] ++ [lf]),
       S nid)
| RBStepSingleUnsupported pre w post leaves pending nodes nid (r_f : Env Val -> N) :
    (forall u, legal u -> wi_guard A w u ->
       ResolvedStep A unit RouteBState D_at (wi_state A w u) tt (StepUnsupported (r_f u))) ->
    RouteBExplorerStep
      (mkExplorer A (pre ++ w :: post) leaves pending nodes, nid)
      (mkExplorer A (pre ++ [] ++ post) (leaves ++ [])
         (pending ++ [defer_work A PendingUnsupported w]) (nodes ++ map (work_to_node A) [] ++ []),
       nid)
| RBStepNoRelation pre w post leaves pending nodes nid :
    (forall u, legal u -> wi_guard A w u ->
       dispatch_at A unit RouteBState D_at (wi_state A w u) tt = OutcomeUnresolved A) ->
    RouteBExplorerStep
      (mkExplorer A (pre ++ w :: post) leaves pending nodes, nid)
      (mkExplorer A (pre ++ [] ++ post) (leaves ++ [])
         (pending ++ [defer_work A PendingNoRelation w]) (nodes ++ map (work_to_node A) [] ++ []),
       nid)
| RBStepDeferBudget pre w post leaves pending nodes nid :
    ro_budget_exceeded A RO w ->
    RouteBExplorerStep
      (mkExplorer A (pre ++ w :: post) leaves pending nodes, nid)
      (mkExplorer A (pre ++ post) leaves (pending ++ [defer_work A PendingBudget w]) nodes, nid)
| RBStepDeferTimeout pre w post leaves pending nodes nid :
    ro_timed_out A RO w ->
    RouteBExplorerStep
      (mkExplorer A (pre ++ w :: post) leaves pending nodes, nid)
      (mkExplorer A (pre ++ post) leaves (pending ++ [defer_work A PendingTimeout w]) nodes, nid)
| RBStepDeferUnresolvedPC pre w post leaves pending nodes nid :
    ro_pc_unresolved A RO w ->
    RouteBExplorerStep
      (mkExplorer A (pre ++ w :: post) leaves pending nodes, nid)
      (mkExplorer A (pre ++ post) leaves (pending ++ [defer_work A PendingUnresolvedPC w]) nodes, nid).

(** Theorem (Branch Steps MUST Use [SolverBranch.decide_opt_step] — Closing Round-3 B1):
    For any satisfiable [OpBranch] work item [w] with resolved dispatch and
    inactive runtime deferrals, EVERY valid [RouteBExplorerStep] from a
    singleton worklist [[w]] MUST be an [RBStepBranch] transition computed by
    [SolverBranch.decide_opt_step]. *)
Theorem route_b_branch_must_use_solver w leaves pending nodes nid st2 nid2 tgt_t tgt_f :
  (exists u0, legal u0 /\ wi_guard A w u0) ->
  (forall u, legal u -> wi_guard A w u -> prog (rb_pc (wi_state A w u)) = OpBranch tgt_t tgt_f) ->
  (forall u, legal u -> wi_guard A w u ->
     dispatch_at A unit RouteBState D_at (wi_state A w u) tt <> OutcomeUnresolved A) ->
  ~ ro_budget_exceeded A RO w ->
  ~ ro_timed_out A RO w ->
  ~ ro_pc_unresolved A RO w ->
  RouteBExplorerStep (mkExplorer A [w] leaves pending nodes, nid) (st2, nid2) ->
  exists (O : SoundOracle Val) (cp : SolverCheckpoint Val),
    let g : Formula Val := fun u => rb_branch_cond (wi_state A w u) in
    let dec := decide_opt_step Val O cp g in
    let next_work := assign_branch_children w tgt_t tgt_f nid (dec_active Val dec) in
    let new_pending := map (mk_unknown_pending w) (dec_pending Val dec) in
    (forall u, legal u -> (wi_guard A w u <-> cp_phi Val cp u = true)) /\
    CheckpointInv Val cp /\
    st2 = mkExplorer A next_work (leaves ++ []) (pending ++ new_pending)
            (nodes ++ map (work_to_node A) next_work ++ []) /\
    nid2 = (nid + length (dec_active Val dec))%nat.
Proof.
  intros (u0 & Hleg0 & Hwg0) Hbr Hdisp Hnb Hnt Hnp Hstep.
  assert (Hsingle : forall pre0 w0 post0, pre0 ++ w0 :: post0 = [w] -> pre0 = [] /\ w0 = w /\ post0 = []).
  { intros [|x xs] w0 post0 Heq; simpl in Heq.
    - injection Heq as -> ->. repeat split; reflexivity.
    - injection Heq as _ Htail. destruct xs; discriminate Htail. }
  inversion Hstep as
    [pre0 w0 post0 l0 p0 n0 nid0 O cp t1 t2 g dec nw np Hwg Hinv Hdep Hbr0 Hdisp0 Hunk
    |pre0 w0 post0 l0 p0 n0 nid0 ev_f st_f Hnbr Hres child
    |pre0 w0 post0 l0 p0 n0 nid0 ev_f act_f st_f Hres lf
    |pre0 w0 post0 l0 p0 n0 nid0 ev_f code_f off_f w_f st_f Hres lf
    |pre0 w0 post0 l0 p0 n0 nid0 r_f Hres
    |pre0 w0 post0 l0 p0 n0 nid0 Hunres
    |pre0 w0 post0 l0 p0 n0 nid0 Hbud
    |pre0 w0 post0 l0 p0 n0 nid0 Hto
    |pre0 w0 post0 l0 p0 n0 nid0 Hupc];
    subst;
    match goal with
    | H : _ ++ _ :: _ = [w] |- _ => destruct (Hsingle _ _ _ H) as (-> & -> & ->)
    end.
  - (* RBStepBranch *)
    assert (Hcp0 : cp_phi Val cp u0 = true) by (apply (proj1 (Hwg u0 Hleg0)); exact Hwg0).
    pose proof (Hbr u0 Hleg0 Hwg0) as Hb1.
    pose proof (Hbr0 u0 Hleg0 Hcp0) as Hb2.
    rewrite Hb1 in Hb2. injection Hb2 as <- <-.
    exists O, cp.
    split; [exact Hwg | split; [exact Hinv | split; [simpl; rewrite app_nil_r; reflexivity | reflexivity]]].
  - (* RBStepSingleNormal -> impossible: is_branch_op = true <> false *)
    exfalso. pose proof (Hnbr u0 Hleg0 Hwg0) as Hnb0.
    rewrite (Hbr u0 Hleg0 Hwg0) in Hnb0. discriminate.
  - (* RBStepSingleFinish -> impossible: OpBranch steps to StepNormal *)
    exfalso. pose proof (resolved_step_eq A unit RouteBState D_at _ tt _ (Hres u0 Hleg0 Hwg0)) as Heq.
    simpl in Heq; unfold rb_ref_step in Heq; rewrite (Hbr u0 Hleg0 Hwg0) in Heq; discriminate.
  - (* RBStepSingleFault -> impossible: OpBranch steps to StepNormal *)
    exfalso. pose proof (resolved_step_eq A unit RouteBState D_at _ tt _ (Hres u0 Hleg0 Hwg0)) as Heq.
    simpl in Heq; unfold rb_ref_step in Heq; rewrite (Hbr u0 Hleg0 Hwg0) in Heq; discriminate.
  - (* RBStepSingleUnsupported -> impossible: OpBranch steps to StepNormal *)
    exfalso. pose proof (resolved_step_eq A unit RouteBState D_at _ tt _ (Hres u0 Hleg0 Hwg0)) as Heq.
    simpl in Heq; unfold rb_ref_step in Heq; rewrite (Hbr u0 Hleg0 Hwg0) in Heq; discriminate.
  - (* RBStepNoRelation -> contradicts Hdisp *)
    exfalso. exact (Hdisp u0 Hleg0 Hwg0 (Hunres u0 Hleg0 Hwg0)).
  - (* RBStepDeferBudget -> contradicts Hnb *)
    contradiction.
  - (* RBStepDeferTimeout -> contradicts Hnt *)
    contradiction.
  - (* RBStepDeferUnresolvedPC -> contradicts Hnp *)
    contradiction.
Qed.

Inductive RouteBRun : (ExplorerState A * nat) -> (ExplorerState A * nat) -> Prop :=
| RBRunRefl s : RouteBRun s s
| RBRunStep s1 s2 s3 :
    RouteBExplorerStep s1 s2 ->
    RouteBRun s2 s3 ->
    RouteBRun s1 s3.

(** Theorem (Bridge Soundness: Every Concrete [RouteBRun] Is a Valid [ForwardRun]): *)
Lemma route_b_step_to_forward_step st1 nid1 st2 nid2 :
  RouteBExplorerStep (st1, nid1) (st2, nid2) ->
  ExplorerStep A unit RouteBState D_at RO st1 st2.
Proof.
  intro H.
  inversion H as
    [pre w post leaves pending nodes nid O cp tgt_t tgt_f g dec nw np Hwg Hinv Hdep Hbr Hdisp Hunk
    | | | | | | | |]; subst.
  - (* RBStepBranch *)
    destruct (route_b_branch_expansion_sound_and_covers O cp w tgt_t tgt_f nid1
                Hwg Hinv Hdep Hbr Hdisp Hunk) as [Hs Hc].
    eapply StepExpand; [exact Hs | exact Hc].
  - (* RBStepSingleNormal *)
    apply (StepExpand A unit RouteBState D_at RO pre w post leaves pending nodes [child] [] []).
    + split; [|split].
      * intros w' [<- | []]; simpl.
        split; [reflexivity | split; [reflexivity|]].
        intros u Hleg Hwg. split; [exact Hwg | exists tt, (ev_f u); split; [apply H1; assumption | reflexivity]].
      * intros lf [].
      * intros pf [].
    + intros u [] Hleg Hwg.
      destruct (H1 u Hleg Hwg) as (meta & [Hd | Hd]); rewrite Hd;
        (left; exists child; simpl; split; [left; reflexivity | split; [exact Hwg | split; reflexivity]]).
  - (* RBStepSingleFinish *)
    apply (StepExpand A unit RouteBState D_at RO pre w post leaves pending nodes [] [lf] []).
    + split; [|split].
      * intros w' [].
      * intros lf0 [<- | []]; simpl.
        split; [reflexivity | split; [reflexivity|]].
        intros u Hleg Hwg. split; [exact Hwg | left; exists tt, (ev_f u), (act_f u), (st_f u);
          split; [apply H0; assumption | split; [reflexivity | split; reflexivity]]].
      * intros pf [].
    + intros u [] Hleg Hwg.
      destruct (H0 u Hleg Hwg) as (meta & [Hd | Hd]); rewrite Hd;
        (left; exists lf; simpl; split; [left; reflexivity | split; [exact Hwg | split; [reflexivity | split; reflexivity]]]).
  - (* RBStepSingleFault *)
    apply (StepExpand A unit RouteBState D_at RO pre w post leaves pending nodes [] [lf] []).
    + split; [|split].
      * intros w' [].
      * intros lf0 [<- | []]; simpl.
        split; [reflexivity | split; [reflexivity|]].
        intros u Hleg Hwg. split; [exact Hwg | right; exists tt, (ev_f u), (code_f u), (off_f u), (w_f u), (st_f u);
          split; [apply H0; assumption | split; [reflexivity | split; reflexivity]]].
      * intros pf [].
    + intros u [] Hleg Hwg.
      destruct (H0 u Hleg Hwg) as (meta & [Hd | Hd]); rewrite Hd;
        (left; exists lf; simpl; split; [left; reflexivity | split; [exact Hwg | split; [reflexivity | split; reflexivity]]]).
  - (* RBStepSingleUnsupported *)
    apply (StepExpand A unit RouteBState D_at RO pre w post leaves pending nodes [] [] [defer_work A PendingUnsupported w]).
    + split; [|split].
      * intros w' [].
      * intros lf [].
      * intros pf [<- | []]; simpl.
        split; [reflexivity | split; [reflexivity|]].
        intros u Hleg Hwg. split; [exact Hwg | split; [reflexivity | split; [reflexivity|]]].
        exists tt, (r_f u).
        exact (resolved_step_eq A unit RouteBState D_at (wi_state A w u) tt _ (H0 u Hleg Hwg)).
    + intros u [] Hleg Hwg.
      destruct (H0 u Hleg Hwg) as (meta & [Hd | Hd]); rewrite Hd;
        (exists (defer_work A PendingUnsupported w); simpl; split; [left; reflexivity | split; [exact Hwg | reflexivity]]).
  - (* RBStepNoRelation *)
    apply (StepExpand A unit RouteBState D_at RO pre w post leaves pending nodes [] [] [defer_work A PendingNoRelation w]).
    + split; [|split].
      * intros w' [].
      * intros lf [].
      * intros pf [<- | []]; simpl.
        split; [reflexivity | split; [reflexivity|]].
        intros u Hleg Hwg. split; [exact Hwg | split; [reflexivity | split; [reflexivity|]]].
        exists tt. apply H0; assumption.
    + intros u [] Hleg Hwg.
      rewrite (H0 u Hleg Hwg).
      exists (defer_work A PendingNoRelation w); simpl; split; [left; reflexivity | split; [exact Hwg | reflexivity]].
  - apply StepDeferBudget; assumption.
  - apply StepDeferTimeout; assumption.
  - apply StepDeferUnresolvedPC; assumption.
Qed.

Theorem route_b_run_to_forward_run st1 nid1 st2 nid2 :
  RouteBRun (st1, nid1) (st2, nid2) ->
  ForwardRun A unit RouteBState D_at RO st1 st2.
Proof.
  intro H. remember (st1, nid1) as p1 eqn:Hp1. remember (st2, nid2) as p2 eqn:Hp2.
  revert st1 nid1 st2 nid2 Hp1 Hp2.
  induction H as [p | p1 p2 p3 Hstep _ IH]; intros st1 nid1 st2 nid2 Hp1 Hp2; subst.
  - injection Hp2 as <- _. constructor.
  - destruct p2 as [stm nidm].
    eapply RunStep; [eapply route_b_step_to_forward_step; exact Hstep | eapply IH; reflexivity].
Qed.

(** Theorem (Strict Node-ID Uniqueness [NoDup] & Monotonic Freshness — Closing B1):
    Every [RouteBRun] from [(init_explorer A, 1)] preserves strict uniqueness
    ([NoDup]) of all recorded [node_id]s across sibling branches and leaves. *)
Definition UniqueIdsBelow (st : ExplorerState A) (nid : nat) : Prop :=
  NoDup (map (node_id A) (exp_nodes A st)) /\
  forall nd, In nd (exp_nodes A st) -> (node_id A nd < nid)%nat.

Lemma nodup_app_disjoint {X : Type} (l1 l2 : list X) :
  NoDup l1 -> NoDup l2 -> (forall x, In x l1 -> ~ In x l2) -> NoDup (l1 ++ l2).
Proof.
  intros H1 H2 Hdisj. induction H1 as [|a xs Hnin Hnd IH]; simpl; [exact H2|].
  constructor.
  - intro Hin. apply in_app_or in Hin as [Hxs | Hl2]; [exact (Hnin Hxs) | exact (Hdisj a (or_introl eq_refl) Hl2)].
  - apply IH. intros x Hx. apply Hdisj. right; exact Hx.
Qed.

Lemma route_b_step_preserves_unique_ids st1 nid1 st2 nid2 :
  UniqueIdsBelow st1 nid1 ->
  RouteBExplorerStep (st1, nid1) (st2, nid2) ->
  UniqueIdsBelow st2 nid2.
Proof.
  intros [Hnd Hlt] Hstep. unfold UniqueIdsBelow in *.
  inversion Hstep; subst; simpl in *; try (split; assumption).
  - (* RBStepBranch *)
    rewrite app_nil_r, map_app.
    destruct (assign_branch_children_ids_nodup w tgt_t tgt_f nid1
                (dec_active Val (decide_opt_step Val O cp (fun u => rb_branch_cond (wi_state A w u)))))
      as [Hnd_new Hrng_new].
    split.
    + apply nodup_app_disjoint; [exact Hnd | exact Hnd_new|].
      intros x Hx1 Hx2.
      apply in_map_iff in Hx1 as (n1 & <- & Hn1).
      apply in_map_iff in Hx2 as (n2 & Heq & Hn2).
      pose proof (Hlt n1 Hn1). pose proof (Hrng_new n2 Hn2). lia.
    + intros nd Hin. apply in_app_or in Hin as [Hold | Hnew].
      * pose proof (Hlt nd Hold). lia.
      * pose proof (Hrng_new nd Hnew). unfold dec, g in *. lia.
  - (* RBStepSingleNormal *)
    rewrite map_app; simpl.
    split.
    + apply nodup_app_disjoint; [exact Hnd | constructor; [intro H; exact H | constructor]|].
      intros x Hx1 [Heq | []].
      apply in_map_iff in Hx1 as (n1 & <- & Hn1).
      pose proof (Hlt n1 Hn1). lia.
    + intros nd Hin. apply in_app_or in Hin as [Hold | [<- | []]]; simpl; [pose proof (Hlt nd Hold); lia | lia].
  - (* RBStepSingleFinish *)
    rewrite map_app; simpl.
    split.
    + apply nodup_app_disjoint; [exact Hnd | constructor; [intro H; exact H | constructor]|].
      intros x Hx1 [Heq | []].
      apply in_map_iff in Hx1 as (n1 & <- & Hn1).
      pose proof (Hlt n1 Hn1). lia.
    + intros nd Hin. apply in_app_or in Hin as [Hold | [<- | []]]; simpl; [pose proof (Hlt nd Hold); lia | lia].
  - (* RBStepSingleFault *)
    rewrite map_app; simpl.
    split.
    + apply nodup_app_disjoint; [exact Hnd | constructor; [intro H; exact H | constructor]|].
      intros x Hx1 [Heq | []].
      apply in_map_iff in Hx1 as (n1 & <- & Hn1).
      pose proof (Hlt n1 Hn1). lia.
    + intros nd Hin. apply in_app_or in Hin as [Hold | [<- | []]]; simpl; [pose proof (Hlt nd Hold); lia | lia].
  - (* RBStepSingleUnsupported *)
    rewrite app_nil_r; split; assumption.
  - (* RBStepNoRelation *)
    rewrite app_nil_r; split; assumption.
Qed.

Theorem route_b_run_unique_ids st nid :
  RouteBRun (init_explorer A, 1) (st, nid) ->
  UniqueIdsBelow st nid.
Proof.
  intro H.
  assert (Hinit : UniqueIdsBelow (init_explorer A) 1).
  { split; simpl; [constructor; [intro H0; exact H0 | constructor] | intros nd [<- | []]; simpl; lia]. }
  assert (Hgen : forall p1 p2, RouteBRun p1 p2 -> UniqueIdsBelow (fst p1) (snd p1) -> UniqueIdsBelow (fst p2) (snd p2)).
  { intros p1 p2 Hr. induction Hr as [p | [s1 n1] [s2 n2] [s3 n3] Hs _ IH]; intro Hu; [exact Hu|].
    apply IH. eapply route_b_step_preserves_unique_ids; eauto. }
  exact (Hgen (init_explorer A, 1) (st, nid) H Hinit).
Qed.

End ConcreteRouteBRunner.

(** ** 4. Concrete Non-Vacuous 4-Step Executable Witness (Closing B1 Non-Vacuity)

    Constructs a real 4-step program over [Env bool := nat -> bool]:
    - PC 0: [OpHashLookup] (1-entry map, key=42 hitting slot 0 -> PC 1);
    - PC 1: [OpRv32BareLoad] (vaddr=4096, w1=2, w2=2, 2 fragments -> PC 2);
    - PC 2: [OpBranch 3 4] (splits on [u 0 = true] via [SolverBranch.decide_opt_step]
            into TWO distinct sibling nodes with IDs 3 and 4);
    - PC 3: [OpFinish 2] (leaf ID 5);
    - PC 4: [OpFinish 1] (leaf ID 6). *)

Section ConcreteWitness.

Definition demo_lets : Rv32Lets := mkRv32Lets 0%N 0%N.

Definition demo_map : MapState :=
  mkMapState 1 (fun i => Nat.eqb i 0) (fun _ => 42%N) (fun _ => 7%N) (fun _ => 0%nat).

Definition demo_pma : list PmaRegion := [mkPmaRegion 0%N (2 ^ 32)%N].

Definition demo_req : ReqState := mkReqState ReqStore 4096%N 4%N 0%N 0%N false.

Definition demo_init (u : Env bool) : RouteBState :=
  mkRouteBState 0%N PrivMachine 0%N
    (fun _ => mkPmpEntry 0%N (fun _ _ => PmpNoMatch))
    demo_pma demo_lets (fun _ => 0%N) demo_map demo_req (u 0%nat)
    (None, AccessNone) [] (MagOk CannotSplit 0%N) None EndOkNoCommit.

Definition demo_frags : list (N * N * N) :=
  [(4096%N, 2%N, 513%N); (4098%N, 2%N, 1027%N)].

Definition demo_prog (pc : N) : RouteBOp :=
  if N.eqb pc 0 then OpHashLookup 42%N 1024%N (fun _ => false) 1%N
  else if N.eqb pc 1 then
    OpRv32BareLoad 4096%N 2 2 demo_frags 67305985%N 2%N
  else if N.eqb pc 2 then OpBranch 3%N 4%N
  else if N.eqb pc 3 then OpFinish 2%N
  else OpFinish 1%N.

Definition demo_arch : SailArch :=
  route_b_arch (Env bool) (fun _ => True) demo_init demo_prog.

Definition slot_zero_probe (present : bool) :=
  let m := mkMapState 1 (fun i => Nat.eqb i 0 && present)
              (fun _ => 42%N) (fun _ => 7%N) (fun _ => 0%nat) in
  let s := mkRouteBState 0%N PrivMachine 0%N
    (fun _ => mkPmpEntry 0%N (fun _ _ => PmpNoMatch))
    demo_pma demo_lets (fun _ => 0%N) m demo_req false
    (None, AccessNone) [] (MagOk CannotSplit 0%N) None EndOkNoCommit in
  match rb_ref_step demo_prog s tt with
  | StepNormal es t => Some (es, fst (rb_last_lookup t))
  | _ => None
  end.

Example key_42_slot_zero_distinct :
  option_map snd (slot_zero_probe true) = Some (Some 0%N) /\
  option_map snd (slot_zero_probe false) = Some None /\
  option_map fst (slot_zero_probe true) <> option_map fst (slot_zero_probe false).
Proof. vm_compute. repeat split. discriminate. Qed.

Definition demo_s1 (u : Env bool) : RouteBState :=
  mkRouteBState 1%N PrivMachine 0%N
    (fun _ => mkPmpEntry 0%N (fun _ _ => PmpNoMatch))
    demo_pma demo_lets (fun _ => 0%N) demo_map demo_req (u 0%nat)
    (Some 0%N, AccessValueAt 1024%N) [] (MagOk CannotSplit 0%N) None EndOkNoCommit.

Definition demo_s2 (u : Env bool) : RouteBState :=
  let '(req_end, _) := run_fragments upstream_record_fragment insert_fragment_bytes demo_req demo_frags in
  let end_res := rv32_end_request req_end 67305985%N in
  let mem' := commit_store_ref (fun _ => 0%N) 2 end_res in
  mkRouteBState 2%N PrivMachine 0%N
    (fun _ => mkPmpEntry 0%N (fun _ _ => PmpNoMatch))
    demo_pma demo_lets mem' demo_map (finish_req req_end end_res) (u 0%nat)
    (Some 0%N, AccessValueAt 1024%N) [0%N; 0%N; 0%N; 0%N]
    (MagOk CannotSplit 0%N) (Some (mkPmaRegion 0%N (2 ^ 32)%N))
    end_res.

Definition demo_lets_dec (s : RouteBState) : bool :=
  N.eqb (let_pmp_count (rb_lets s)) 0 && N.eqb (let_other (rb_lets s)) 0.

Lemma demo_lets_dec_sound s : demo_lets_dec s = true -> rb_lets s = demo_lets.
Proof.
  unfold demo_lets_dec, demo_lets. destruct (rb_lets s) as [c o]; simpl.
  rewrite Bool.andb_true_iff, !N.eqb_eq. intros [-> ->]. reflexivity.
Qed.

(** Decider for the concrete fast-path guard on [demo_prog]: checks the real
    guard conditions on [rb_pc = 0] ([OpHashLookup]), [rb_pc = 1] ([OpRv32BareLoad]),
    and [rb_pc >= 2] ([OpBranch]/[OpFinish]), so the 4-step witness takes
    [OutcomeSpecialized] (invoking [rb_fast_step] -> [HashLookup] & [Rv32Reductions])! *)
Definition demo_fast_guard_dec (s : RouteBState) : bool :=
  if N.eqb (rb_pc s) 0 then
    Nat.eqb (map_entries (rb_map s)) 1 &&
    Nat.eqb (map_owner (rb_map s) (map_keys (rb_map s) 0)) 0
  else if N.eqb (rb_pc s) 1 then
    N.eqb (req_addr (rb_req s)) 4096 &&
    N.eqb (req_width (rb_req s)) 4 &&
    priv_eqb (rb_priv s) PrivMachine &&
    N.eqb (bit_at (rb_mstatus s) 17) 0 &&
    N.eqb (let_pmp_count (rb_lets s)) 0 &&
    match rb_pma_regions s with
    | r :: _ => N.eqb (pma_base r) 0 && N.eqb (pma_size r) (2 ^ 32)
    | [] => false
    end
  else true.

Lemma demo_fast_guard_dec_sound s :
  demo_fast_guard_dec s = true -> rb_fast_guard demo_prog s.
Proof.
  unfold demo_fast_guard_dec, rb_fast_guard, demo_prog.
  destruct (N.eqb (rb_pc s) 0) eqn:H0.
  - rewrite Bool.andb_true_iff, !Nat.eqb_eq. intros [Hent Hown0].
    split; [intros i Hi _; assert (i = 0)%nat by lia; subst; exact Hown0|].
    split; [intros i H; discriminate|].
    split; lia.
  - destruct (N.eqb (rb_pc s) 1) eqn:H1; [|intros _; destruct (N.eqb (rb_pc s) 2); try exact I; destruct (N.eqb (rb_pc s) 3); exact I].
    rewrite !Bool.andb_true_iff.
    intros (((((Hra & Hrw) & Hpriv) & Hmstat) & Hpmp0) & Hpma).
    destruct (rb_priv s); try discriminate Hpriv.
    apply N.eqb_eq in Hra, Hrw, Hmstat, Hpmp0.
    split; [lia|].
    split; [exact Hra|].
    split; [exact Hrw|].
    split; [unfold bare_guard; rewrite Hmstat; reflexivity|].
    split; [left; rewrite Hpmp0; reflexivity|].
    split.
    + destruct (rb_pma_regions s) as [|r rs]; [discriminate Hpma|].
      rewrite Bool.andb_true_iff, !N.eqb_eq in Hpma. destruct Hpma as [Hb Hs].
      unfold covered_guard; simpl.
      split; [lia | split; [exact Hb | split; [exact Hs | split; [vm_compute; reflexivity | vm_compute; discriminate]]]].
    + split; [right; right; left; reflexivity|].
      split; [rewrite Hra; vm_compute; reflexivity|].
      intros a fw p [H | [H | []]]; injection H as <- <- <-; vm_compute; reflexivity.
Qed.

(** Completely closed, constructive, axiom-free [SoundOracle bool] (Closing Round-3 M2):
    probes the two constant boolean environments [fun _ => true] and
    [fun _ => false], returning [OracleSat] with a direct constructive witness
    and [OracleUnknown] otherwise. Zero classical axioms, zero parameters. *)
Definition demo_sat_oracle : SoundOracle bool.
Proof.
  refine (mkOracle bool
    (fun p =>
       if p (fun _ => true) then OracleSat
       else if p (fun _ => false) then OracleSat
       else OracleUnknown)
    _ _).
  - intros p H.
    destruct (p (fun _ => true)) eqn:Ht.
    + exists (fun _ => true); exact Ht.
    + destruct (p (fun _ => false)) eqn:Hf; [exists (fun _ => false); exact Hf | discriminate].
  - intros p H.
    destruct (p (fun _ => true)); [discriminate|].
    destruct (p (fun _ => false)); discriminate.
Defined.

Definition demo_ro : RuntimeOracle demo_arch :=
  mkRuntimeOracle demo_arch (fun _ => False) (fun _ => False) (fun _ => False) (fun _ _ => False).

Lemma demo_frags_end_abort :
  rv32_end_request (fst (run_fragments upstream_record_fragment insert_fragment_bytes demo_req demo_frags)) 0%N = EndAbort.
Proof. vm_compute. reflexivity. Qed.

Lemma demo_frags_end_commit :
  rv32_end_request (fst (run_fragments upstream_record_fragment insert_fragment_bytes demo_req demo_frags)) 67305985%N =
  EndOkStoreCommit 4096%N 4%N 67305985%N.
Proof. vm_compute. reflexivity. Qed.

(** Regression Probe (Closing Round-3 B3 — Aborted RV32 Store Preserves Memory):
    Changing expected data to mismatched [0%N] causes BOTH [rb_ref_step] and
    [rb_fast_step] to produce [EndAbort] while leaving memory at [4096] (and
    every address) strictly equal to the initial [0%N]. *)
Theorem rb_aborted_store_preserves_memory (u : Env bool) :
  let prog_abort (pc : N) :=
    if N.eqb pc 1 then OpRv32BareLoad 4096%N 2 2 demo_frags 0%N 2%N
    else demo_prog pc in
  rb_fast_guard prog_abort (demo_s1 u) /\
  exists ev s',
    rb_ref_step prog_abort (demo_s1 u) tt = StepNormal ev s' /\
    rb_fast_step prog_abort (demo_s1 u) tt = StepNormal ev s' /\
    rb_last_end_req s' = EndAbort /\
    rb_mem s' 4096%N = 0%N /\
    (forall a, rb_mem s' a = rb_mem (demo_s1 u) a).
Proof.
  intro prog_abort.
  assert (Hg : rb_fast_guard prog_abort (demo_s1 u)).
  { unfold rb_fast_guard, prog_abort, demo_s1, demo_req, demo_lets, demo_pma; simpl.
    split; [lia|].
    split; [reflexivity|].
    split; [reflexivity|].
    split; [vm_compute; reflexivity|].
    split; [left; reflexivity|].
    split; [unfold covered_guard; simpl; repeat split; try lia; try (vm_compute; reflexivity); vm_compute; discriminate|].
    split; [right; right; left; reflexivity|].
    split; [vm_compute; reflexivity|].
    intros a fw p [H | [H | []]]; injection H as <- <- <-; vm_compute; reflexivity. }
  split; [exact Hg|].
  pose proof (rb_fast_step_refines_ref prog_abort (demo_s1 u) tt Hg) as Href.
  pose proof demo_frags_end_abort as Hab.
  unfold rb_ref_step, prog_abort in Href |- *.
  cbn [rb_pc rb_priv rb_mstatus rb_pmp_entries rb_pma_regions rb_lets rb_mem rb_map rb_req rb_branch_cond
       rb_last_lookup rb_last_bytes rb_last_mag rb_last_pma rb_last_end_req demo_s1] in Href |- *.
  change (N.eqb 1 1) with true in Href |- *. cbv iota in Href |- *.
  destruct (run_fragments upstream_record_fragment insert_fragment_bytes demo_req demo_frags)
    as [req_end offs] eqn:Hfr.
  simpl in Hab. rewrite Hab in Href |- *.
  change (upstream_pmp_check PrivMachine AccRead (fun _ : nat => mkPmpEntry 0 (fun _ _ : N => PmpNoMatch))
            (translate_bare 4096) (N.of_nat (2 + 2)) (N.to_nat (let_pmp_count demo_lets)))
    with true in Href |- *.
  cbv iota in Href |- *.
  eexists _, _. split; [reflexivity|].
  split; [exact Href|].
  simpl. repeat split; reflexivity.
Qed.

(** Both guards hold in the two-step stale-store counterexample. *)
Definition retry_prog (pc : N) :=
  if N.eqb pc 0 then OpRv32BareLoad 4096 2 2 demo_frags 0 1
  else OpRv32BareLoad 4096 2 2 [] 67305985 2.

Definition retry_aborts
    (stepfn : (N -> RouteBOp) -> RouteBState -> unit -> StepResult RouteBState N N)
    (s : RouteBState) : Prop :=
  match stepfn retry_prog s tt with
  | StepNormal _ t =>
      rb_last_end_req t = EndAbort /\ req_aborted (rb_req t) = true /\
      rb_mem t = rb_mem s /\
      match stepfn retry_prog t tt with
      | StepNormal _ u => rb_last_end_req u = EndAbort /\ rb_mem u = rb_mem s
      | _ => False
      end
  | _ => False
  end.

Example rb_rejects_stale_store (u : Env bool) :
  rb_fast_guard retry_prog (demo_init u) /\
  (match rb_ref_step retry_prog (demo_init u) tt with
   | StepNormal _ t => rb_fast_guard retry_prog t
   | _ => False end) /\
  retry_aborts rb_ref_step (demo_init u) /\
  retry_aborts rb_fast_step (demo_init u).
Proof.
  pose proof (demo_fast_guard_dec_sound (demo_s1 u) eq_refl) as H.
  change (rb_fast_guard demo_prog (demo_s1 u)) in H.
  split; [exact H|]. split.
  - cbn [rb_fast_guard demo_prog demo_s1 rb_pc] in H.
    destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & _).
    do 8 (split; [assumption|]). intros a w p [].
  - vm_compute. repeat split; reflexivity.
Qed.

(** Regression Probe (Closing Round-3 B3 — Committed Store Writes Little-Endian Truncated Bytes): *)
Theorem rb_committed_store_writes_truncated_bytes (u : Env bool) :
  rb_last_end_req (demo_s2 u) = EndOkStoreCommit 4096%N 4%N 67305985%N /\
  rb_mem (demo_s2 u) 4096%N = 1%N /\
  rb_mem (demo_s2 u) 4097%N = 2%N /\
  rb_mem (demo_s2 u) 4098%N = 3%N /\
  rb_mem (demo_s2 u) 4099%N = 4%N.
Proof.
  pose proof demo_frags_end_commit as Hcm.
  unfold demo_s2.
  destruct (run_fragments upstream_record_fragment insert_fragment_bytes demo_req demo_frags)
    as [req_end offs] eqn:Hfr.
  simpl in Hcm. rewrite Hcm. simpl. vm_compute. repeat split; reflexivity.
Qed.

(** Regression Probe (Closing Round-3 B1 — [OpBranch] Cannot Bypass [SolverBranch] via [RBStepSingleNormal]): *)
Theorem route_b_demo_branch_cannot_single_normal :
  ~ (forall u : Env bool, True -> True ->
       is_branch_op (demo_prog (rb_pc (demo_s2 u))) = false).
Proof.
  intro H.
  specialize (H (fun _ => true) I I).
  unfold demo_s2 in H.
  destruct (run_fragments upstream_record_fragment insert_fragment_bytes demo_req demo_frags).
  simpl in H. discriminate.
Qed.

(** Regression Probe (Closing Round-3 B2 — Missing Relation Emits [PendingNoRelation]):
    With [has_compiled = false] and inactive runtime deferrals, the concrete
    explorer cleanly takes [RBStepNoRelation], terminating with [exp_work = []],
    [PendingNoRelation], valid causes, and [NoDup] node IDs. *)
Theorem route_b_no_relation_emits_pending :
  let D_unres (_ : N) :=
    route_b_dispatcher (Env bool) (fun _ => True) demo_init demo_prog demo_lets
      demo_fast_guard_dec demo_fast_guard_dec_sound
      demo_lets_dec demo_lets_dec_sound
      (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => true) in
  exists st nid,
    RouteBRun bool demo_prog (fun _ => True) demo_init D_unres demo_ro
      (init_explorer demo_arch, 1) (st, nid) /\
    exp_work demo_arch st = [] /\
    exp_pending demo_arch st = [defer_work demo_arch PendingNoRelation (root_work demo_arch)] /\
    PendingCausesValid demo_arch unit RouteBState D_unres demo_ro st /\
    NoDup (map (node_id demo_arch) (exp_nodes demo_arch st)).
Proof.
  intro D_unres.
  set (st1 := mkExplorer demo_arch [] [] [defer_work demo_arch PendingNoRelation (root_work demo_arch)]
                [work_to_node demo_arch (root_work demo_arch)]).
  assert (Hrun : RouteBRun bool demo_prog (fun _ => True) demo_init D_unres demo_ro
                   (init_explorer demo_arch, 1) (st1, 1)).
  { eapply RBRunStep.
    - change (init_explorer demo_arch)
        with (mkExplorer demo_arch ([] ++ root_work demo_arch :: []) [] []
                [work_to_node demo_arch (root_work demo_arch)]).
      eapply (RBStepNoRelation bool demo_prog (fun _ => True) demo_init D_unres demo_ro
                [] (root_work demo_arch) [] [] [] [work_to_node demo_arch (root_work demo_arch)] 1).
      intros u _ _. reflexivity.
    - cbn [app map]. apply RBRunRefl. }
  exists st1, 1%nat.
  split; [exact Hrun|].
  split; [reflexivity|].
  split; [reflexivity|].
  split.
  - apply (forward_pending_cause_sound demo_arch unit RouteBState D_unres demo_ro st1).
    eapply route_b_run_to_forward_run; exact Hrun.
  - exact (proj1 (route_b_run_unique_ids bool demo_prog (fun _ => True) demo_init D_unres demo_ro st1 1 Hrun)).
Qed.

(** Theorem (Completely Closed, Parameter-Free 4-Step End-to-End Witness — Closing B1 & M2):
    Uses the constructive axiom-free [demo_sat_oracle] (ZERO parameters, ZERO
    classical axioms) to execute:
    - PC 0 ([OpHashLookup] via [OutcomeSpecialized] -> [HashLookup]),
    - PC 1 ([OpRv32BareLoad] via [OutcomeSpecialized] -> [Rv32Reductions] Rules 0–5),
    - PC 2 ([OpBranch 3 4] via [RBStepBranch] -> [SolverBranch.decide_opt_step]),
    - PC 3 ([OpFinish 2]) and PC 4 ([OpFinish 1]),
    proving [exp_work = []], [exp_pending = []], strict [NoDup] on all 7 node IDs
    ([0..6]), AND both distinct terminal leaves ([OutFinish 2] and [OutFinish 1]). *)
Theorem route_b_concrete_4step_witness :
  let D_at (_ : N) :=
    route_b_dispatcher (Env bool) (fun _ => True) demo_init demo_prog demo_lets
      demo_fast_guard_dec demo_fast_guard_dec_sound
      demo_lets_dec demo_lets_dec_sound
      (fun _ => true) (fun _ => true) (fun _ => false) (fun _ => true) in
  exists st nid,
    RouteBRun bool demo_prog (fun _ => True) demo_init D_at demo_ro (init_explorer demo_arch, 1) (st, nid) /\
    exp_work demo_arch st = [] /\
    exp_pending demo_arch st = [] /\
    NoDup (map (node_id demo_arch) (exp_nodes demo_arch st)) /\
    (exists lf, In lf (exp_leaves demo_arch st) /\
       node_guard demo_arch lf (fun _ => true) /\
       node_outcome demo_arch lf (fun _ => true) = OutFinish 2%N) /\
    (exists lf, In lf (exp_leaves demo_arch st) /\
       node_guard demo_arch lf (fun _ => false) /\
       node_outcome demo_arch lf (fun _ => false) = OutFinish 1%N).
Proof.
  intro D_at.
  assert (Hspec_ok : forall s,
    demo_fast_guard_dec s = true -> rb_lets s = demo_lets ->
    ResolvedStep demo_arch unit RouteBState D_at s tt (rb_ref_step demo_prog s tt)).
  { intros s Hg Hl. exists (mkDispatchMeta true true false). left.
    unfold dispatch_at, run_three_way, D_at, route_b_dispatcher; simpl.
    unfold demo_lets_dec; rewrite Hg, Hl; simpl.
    f_equal. apply rb_fast_step_refines_ref. apply demo_fast_guard_dec_sound. exact Hg. }
  (* Step 0: PC 0 OpHashLookup -> w1 (id 1) *)
  set (ev0 := fun (_ : Env bool) => [mkOccurrence (mkSite 0%N 0 1) 1%N 0%N]).
  assert (Hnbr0 : forall u, True -> wi_guard demo_arch (root_work demo_arch) u ->
    is_branch_op (demo_prog (rb_pc (wi_state demo_arch (root_work demo_arch) u))) = false)
    by (intros u _ _; reflexivity).
  assert (Hstep0 : forall u, True -> wi_guard demo_arch (root_work demo_arch) u ->
    ResolvedStep demo_arch unit RouteBState D_at (wi_state demo_arch (root_work demo_arch) u) tt
      (StepNormal (ev0 u) (demo_s1 u))).
  { intros u _ _.
    change (StepNormal (ev0 u) (demo_s1 u)) with (rb_ref_step demo_prog (demo_init u) tt).
    apply Hspec_ok; reflexivity. }
  (* Step 1: PC 1 OpRv32BareLoad -> w2 (id 2) *)
  set (w1 := mkWorkItem demo_arch 1 (Some 0) (fun _ => True) 1 (fun u => [] ++ ev0 u) demo_s1).
  set (ev1 := fun (_ : Env bool) => [mkOccurrence (mkSite 1%N 0 2) 4%N 0%N]).
  assert (Hnbr1 : forall u, True -> wi_guard demo_arch w1 u ->
    is_branch_op (demo_prog (rb_pc (wi_state demo_arch w1 u))) = false)
    by (intros u _ _; reflexivity).
  assert (Hstep1 : forall u, True -> wi_guard demo_arch w1 u ->
    ResolvedStep demo_arch unit RouteBState D_at (wi_state demo_arch w1 u) tt
      (StepNormal (ev1 u) (demo_s2 u))).
  { intros u _ _.
    assert (Href1 : rb_ref_step demo_prog (demo_s1 u) tt = StepNormal (ev1 u) (demo_s2 u)).
    { unfold rb_ref_step, demo_prog, demo_s1, demo_s2, ev1; simpl.
      destruct (run_fragments upstream_record_fragment insert_fragment_bytes demo_req demo_frags) as [req_end offs].
      reflexivity. }
    rewrite <- Href1. apply Hspec_ok; reflexivity. }
  (* Step 2: PC 2 OpBranch 3 4 via SolverBranch.decide_opt_step + closed demo_sat_oracle -> w3, w4 *)
  set (w2 := mkWorkItem demo_arch 2 (Some 1) (fun _ => True) 2 (fun u => wi_events demo_arch w1 u ++ ev1 u) demo_s2).
  set (cp2 := mkCheckpoint bool (fun _ => true) true 1).
  set (g2 := fun u : Env bool => rb_branch_cond (wi_state demo_arch w2 u)).
  assert (Hdec2 : decide_opt_step bool demo_sat_oracle cp2 g2 =
    DecResolved bool [(true, child_true bool cp2 g2 true); (false, child_false bool cp2 g2 true)]).
  { unfold decide_opt_step, demo_sat_oracle, cp2, g2, conj_f, neg_f; simpl.
    unfold demo_s2.
    destruct (run_fragments upstream_record_fragment insert_fragment_bytes demo_req demo_frags); simpl.
    reflexivity. }
  set (w3 := mk_branch_child_tagged bool demo_prog (fun _ => True) demo_init w2 3 true (child_true bool cp2 g2 true) 3%N 4%N).
  set (w4 := mk_branch_child_tagged bool demo_prog (fun _ => True) demo_init w2 4 false (child_false bool cp2 g2 true) 3%N 4%N).
  (* Step 3: PC 3 OpFinish 2 -> lf5 (id 5) *)
  set (ev3 := fun (_ : Env bool) => [mkOccurrence (mkSite 3%N 0 3) 2%N 0%N]).
  assert (Hstep3 : forall u, True -> wi_guard demo_arch w3 u ->
    ResolvedStep demo_arch unit RouteBState D_at (wi_state demo_arch w3 u) tt
      (StepFinish (ev3 u) 2%N (wi_state demo_arch w3 u))).
  { intros u _ _.
    assert (Href3 : rb_ref_step demo_prog (wi_state demo_arch w3 u) tt =
                    StepFinish (ev3 u) 2%N (wi_state demo_arch w3 u)).
    { unfold rb_ref_step, demo_prog, w3, mk_branch_child_tagged, rb_set_pc; simpl. reflexivity. }
    rewrite <- Href3. apply Hspec_ok.
    - unfold demo_fast_guard_dec, w3, mk_branch_child_tagged, rb_set_pc; simpl. reflexivity.
    - unfold w3, mk_branch_child_tagged, rb_set_pc, w2, demo_s2; simpl.
      destruct (run_fragments upstream_record_fragment insert_fragment_bytes demo_req demo_frags); reflexivity. }
  (* Step 4: PC 4 OpFinish 1 -> lf6 (id 6) *)
  set (ev4 := fun (_ : Env bool) => [mkOccurrence (mkSite 4%N 0 3) 1%N 0%N]).
  assert (Hstep4 : forall u, True -> wi_guard demo_arch w4 u ->
    ResolvedStep demo_arch unit RouteBState D_at (wi_state demo_arch w4 u) tt
      (StepFinish (ev4 u) 1%N (wi_state demo_arch w4 u))).
  { intros u _ _.
    assert (Href4 : rb_ref_step demo_prog (wi_state demo_arch w4 u) tt =
                    StepFinish (ev4 u) 1%N (wi_state demo_arch w4 u)).
    { unfold rb_ref_step, demo_prog, w4, mk_branch_child_tagged, rb_set_pc; simpl. reflexivity. }
    rewrite <- Href4. apply Hspec_ok.
    - unfold demo_fast_guard_dec, w4, mk_branch_child_tagged, rb_set_pc; simpl. reflexivity.
    - unfold w4, mk_branch_child_tagged, rb_set_pc, w2, demo_s2; simpl.
      destruct (run_fragments upstream_record_fragment insert_fragment_bytes demo_req demo_frags); reflexivity. }
  set (lf5 := mkForestNode demo_arch 5 (Some 3) (wi_guard demo_arch w3) 4
                (fun u => wi_events demo_arch w3 u ++ ev3 u) (fun _ => OutFinish 2%N) (wi_state demo_arch w3)).
  set (lf6 := mkForestNode demo_arch 6 (Some 4) (wi_guard demo_arch w4) 4
                (fun u => wi_events demo_arch w4 u ++ ev4 u) (fun _ => OutFinish 1%N) (wi_state demo_arch w4)).
  set (nodes0 := [work_to_node demo_arch (root_work demo_arch)]).
  set (nodes1 := nodes0 ++ [work_to_node demo_arch w1]).
  set (nodes2 := nodes1 ++ [work_to_node demo_arch w2]).
  set (nodes3 := nodes2 ++ [work_to_node demo_arch w3; work_to_node demo_arch w4]).
  set (nodes4 := nodes3 ++ [lf5]).
  set (nodes5 := nodes4 ++ [lf6]).
  assert (Hrun : RouteBRun bool demo_prog (fun _ => True) demo_init D_at demo_ro
    (init_explorer demo_arch, 1)
    (mkExplorer demo_arch [] [lf5; lf6] [] nodes5, 7)).
  { (* Step 0 *)
    eapply RBRunStep.
    - change (init_explorer demo_arch)
        with (mkExplorer demo_arch ([] ++ root_work demo_arch :: []) [] [] nodes0).
      eapply (RBStepSingleNormal bool demo_prog (fun _ => True) demo_init D_at demo_ro
                [] (root_work demo_arch) [] [] [] nodes0 1 ev0 demo_s1 Hnbr0 Hstep0).
    - cbn [app map].
      (* Step 1 *)
      eapply RBRunStep.
      + change [w1] with ([] ++ w1 :: []).
        eapply (RBStepSingleNormal bool demo_prog (fun _ => True) demo_init D_at demo_ro
                  [] w1 [] [] [] nodes1 2 ev1 demo_s2 Hnbr1 Hstep1).
      + cbn [app map].
        (* Step 2: RBStepBranch *)
        eapply RBRunStep.
        * change [w2] with ([] ++ w2 :: []).
          pose proof (RBStepBranch bool demo_prog (fun _ => True) demo_init D_at demo_ro
            [] w2 [] [] [] nodes2 3 demo_sat_oracle cp2 3%N 4%N) as Hbr_step.
          cbv zeta in Hbr_step.
          change (route_b_arch (Env bool) (fun _ : Env bool => True) demo_init demo_prog) with demo_arch in Hbr_step.
          unfold g2 in Hdec2.
          rewrite Hdec2 in Hbr_step. cbn [dec_active dec_pending assign_branch_children app map length] in Hbr_step.
          apply Hbr_step.
          -- intros u _; simpl; split; [intros _; reflexivity | intros _; exact I].
          -- split; [intros _; exists (fun _ => true); reflexivity | intros e1 e2 _; reflexivity].
          -- intros e1 e2 Hagree. unfold cp2 in Hagree; cbn [cp_next_sym] in Hagree.
             unfold g2, w2, demo_s2; cbn [wi_state rb_branch_cond].
             destruct (run_fragments upstream_record_fragment insert_fragment_bytes demo_req demo_frags).
             cbn [rb_branch_cond]. exact (Hagree 0%nat ltac:(lia)).
          -- intros u _ _. unfold w2, demo_s2; cbn [wi_state rb_pc].
             destruct (run_fragments upstream_record_fragment insert_fragment_bytes demo_req demo_frags); reflexivity.
          -- intros u _ _.
             assert (Hok : ResolvedStep demo_arch unit RouteBState D_at (wi_state demo_arch w2 u) tt (rb_ref_step demo_prog (wi_state demo_arch w2 u) tt)).
             { apply Hspec_ok; unfold demo_fast_guard_dec, w2, demo_s2; cbn [wi_state rb_pc rb_lets];
               destruct (run_fragments upstream_record_fragment insert_fragment_bytes demo_req demo_frags); reflexivity. }
             destruct Hok as (m & [H | H]); rewrite H; discriminate.
          -- intros p u Hp; contradiction.
        * cbn [app map].
          (* Step 3: PC 3 OpFinish 2 *)
          eapply RBRunStep.
          -- change [w3; w4] with ([] ++ w3 :: [w4]).
             eapply (RBStepSingleFinish bool demo_prog (fun _ => True) demo_init D_at demo_ro
                       [] w3 [w4] [] [] nodes3 5 ev3 (fun _ => 2%N) (wi_state demo_arch w3) Hstep3).
          -- cbn [app map].
             (* Step 4: PC 4 OpFinish 1 *)
             eapply RBRunStep.
             ++ change [w4] with ([] ++ w4 :: []).
                eapply (RBStepSingleFinish bool demo_prog (fun _ => True) demo_init D_at demo_ro
                          [] w4 [] [lf5] [] nodes4 6 ev4 (fun _ => 1%N) (wi_state demo_arch w4) Hstep4).
             ++ cbn [app map]. apply RBRunRefl. }
  exists (mkExplorer demo_arch [] [lf5; lf6] [] nodes5), 7%nat.
  split; [exact Hrun|].
  split; [reflexivity|].
  split; [reflexivity|].
  split; [exact (proj1 (route_b_run_unique_ids bool demo_prog (fun _ => True) demo_init D_at demo_ro _ _ Hrun))|].
  split.
  - exists lf5. split; [left; reflexivity|].
    cbn [node_guard node_outcome lf5 wi_guard w3 mk_branch_child_tagged child_true cp_phi].
    unfold conj_f, g2, w2, demo_s2; cbn [wi_state rb_branch_cond].
    destruct (run_fragments upstream_record_fragment insert_fragment_bytes demo_req demo_frags); cbn [rb_branch_cond].
    split; reflexivity.
  - exists lf6. split; [right; left; reflexivity|].
    cbn [node_guard node_outcome lf6 wi_guard w4 mk_branch_child_tagged child_false cp_phi].
    unfold conj_f, neg_f, g2, w2, demo_s2; cbn [wi_state rb_branch_cond].
    destruct (run_fragments upstream_record_fragment insert_fragment_bytes demo_req demo_frags); cbn [rb_branch_cond].
    split; reflexivity.
Qed.

End ConcreteWitness.

End RouteBBridge.
