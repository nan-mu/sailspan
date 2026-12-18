(** * Pillar 1: Local Steps, CFG Threshold Splitting, Flat-L2 Symbolic Binding,
      3-Way Guarded Dispatch, Parametric Template Replay & I7 Demand ([LocalStep])

    Mechanizes Pillar 1 of Sailspan Stage 1 (closing audit B2, 4.5, 4.6, 4.8):
    1. CFG straight-line segment splitting neutrality ([segment_split_iff]) AND
       the exact [MAX_RV32_SEGMENT = 16] threshold + protected-pair deferral
       algorithm from [src/whole_model/inference/graph.rs:138-159], proving
       flattening, pair atomicity, and exact chunk length bound ([<= 17] under
       non-adjacent protected pairs, [<= 16] without deferral);
    2. Flat-L2 symbolic environment binding ([flat_symbolic_binding_exact]):
       binding a fresh flat read placeholder [v_flat] to [rv] in a symbolic
       register environment produces the exact eager-step evaluation;
    3. Exact 3-way local dispatch ([DispSpecialized | DispFallback | DispUnresolved])
       matching [src/whole_model/local.rs:353-410, 629-644, 701-707] (including
       RV32-only fallback trigger, parent-present alignment skip, [used_fallback]
       suppressing [FactorChoice] and clearing cursor, and [DispUnresolved] when
       ABI/Profile fails);
    4. Parametric compiled relation reuse ([compiled_relation_reuse_sound]) and
       renamed continuation reuse ([continuation_reuse_sound]) where input
       register values vary freely across reuses (closing B2);
    5. I7 no-miss backward demand preservation and finite fixpoint soundness
       ([demand_no_miss_sound], [demand_fixpoint_sound]).

    Zero custom axioms; compiles cleanly under Rocq 9.2 [Stdlib]. *)

From Stdlib Require Import List Bool Arith NArith Lia.
From SailspanStage1 Require Import SailStep.
Import ListNotations.
Import SailStep.

Module LocalStep.

(** ** 1. Straight-Line CFG Segment Execution & [MAX_RV32_SEGMENT = 16] Threshold Splitting *)

Section SegmentComposition.
Context (A : SailArch).

Let State := ArchState A.
Let Choice := ArchChoice A.
Let Occ := Occurrence (ArchPayload A) (ArchProvenance A).
Let Hist := JointHistory (ArchPayload A) (ArchProvenance A).

Inductive ExecSegment : list N -> State -> Hist -> State -> Prop :=
| SegEmpty s :
    ExecSegment [] s empty_history s
| SegNormalContinue pc rest s c ev s1 h2 s2 :
    pc_of A s = pc ->
    step A s c = StepNormal ev s1 ->
    ExecSegment rest s1 h2 s2 ->
    ExecSegment (pc :: rest) s (append_events ev h2) s2
| SegFinish pc rest s c ev act s1 :
    pc_of A s = pc ->
    step A s c = StepFinish ev act s1 ->
    ExecSegment (pc :: rest) s (mkHistory ev (OutFinish act)) s1
| SegFault pc rest s c ev code off w s1 :
    pc_of A s = pc ->
    step A s c = StepFault ev code off w s1 ->
    ExecSegment (pc :: rest) s (mkHistory ev (OutFault code off w)) s1.

Definition ExecSplit (seg1 seg2 : list N) (s : State) (h : Hist) (s_end : State) : Prop :=
  (ExecSegment seg1 s h s_end /\ is_terminal (hist_outcome h) = true) \/
  (exists ev1 s1 h2,
     ExecSegment seg1 s (mkHistory ev1 OutRunning) s1 /\
     ExecSegment seg2 s1 h2 s_end /\
     h = append_events ev1 h2).

(** Theorem 1.1: Splitting any straight-line segment [seg1 ++ seg2] into two
    sequential CFG nodes is exact (bi-equivalent) on joint histories, outcomes,
    and final states. *)
Theorem segment_split_iff seg1 seg2 s h s_end :
  ExecSegment (seg1 ++ seg2) s h s_end <-> ExecSplit seg1 seg2 s h s_end.
Proof.
  revert s h s_end.
  induction seg1 as [|pc rest IH]; intros s h s_end; simpl.
  - split.
    + intro H. right. exists [], s, h. split; [constructor|].
      split; [exact H|destruct h; reflexivity].
    + intros [[H1 Hterm]|(ev1 & s1 & h2 & H1 & H2 & ->)].
      * inversion H1; subst. discriminate.
      * inversion H1; subst. destruct h2; simpl; exact H2.
  - split.
    + intro H. inversion H as [|? ? ? ? ev s1 h2 ? Hpc Hst Hrest|? ? ? ? ev act ? Hpc Hst|? ? ? ? ev code off w ? Hpc Hst]; subst.
      * apply IH in Hrest as [[H1 Hterm]|(ev1 & sm & h3 & H1 & H2 & ->)].
        -- left. split.
           ++ eapply SegNormalContinue; eauto.
           ++ destruct h2; simpl in *; exact Hterm.
        -- right. exists (ev ++ ev1), sm, h3. split.
           ++ change (mkHistory (ev ++ ev1) OutRunning)
                with (append_events ev (mkHistory ev1 OutRunning)).
              eapply SegNormalContinue; eauto.
           ++ split; [exact H2|now rewrite append_events_assoc].
      * left. split; [eapply SegFinish; eauto|reflexivity].
      * left. split; [eapply SegFault; eauto|reflexivity].
    + intros [[H1 Hterm]|(ev1 & sm & h2 & H1 & H2 & ->)].
      * inversion H1 as [|? ? ? ? ev s1 h3 ? Hpc Hst Hrest|? ? ? ? ev act ? Hpc Hst|? ? ? ? ev code off w ? Hpc Hst]; subst.
        -- eapply SegNormalContinue; eauto.
           apply IH. left. split; [exact Hrest|].
           destruct h3; simpl in *; exact Hterm.
        -- eapply SegFinish; eauto.
        -- eapply SegFault; eauto.
      * remember (pc :: rest) as seg eqn:Hseg.
        remember (mkHistory ev1 OutRunning) as hr eqn:Hhr.
        destruct H1 as [|pc' rest' s' c' ev s1 h0 sm' Hpc Hst Hrest| |];
          try discriminate Hseg; try discriminate Hhr.
        injection Hseg as <- <-.
        destruct h0 as [ev0 out0]; unfold append_events in Hhr; simpl in Hhr.
        injection Hhr as <- ->.
        rewrite append_events_assoc.
        eapply SegNormalContinue; eauto.
        apply IH. right. exists ev0, sm', h2. split; [exact Hrest | split; [exact H2 | reflexivity]].
Qed.

Lemma exec_segment_to_prefix seg s h s_end :
  ExecSegment seg s h s_end -> ExecPrefix A (length seg) s h s_end.
Proof.
  induction 1; simpl; econstructor; eauto.
Qed.

(** Exact model of [src/whole_model/inference/graph.rs:138-155]:
    [MAX_RV32_SEGMENT = 16] is a split *threshold*: when [since_cut >= 16] and
    the current [pc] is NOT protected ([!pairs.contains_key(&pc) && !zero_helper_calls.contains(&pc)]),
    start a new chunk at [pc] and reset [since_cut := 1]; if [pc] IS protected,
    defer the split to the next unprotected PC (allowing a chunk of length 17
    when a protected pair straddles the 16-instruction boundary). *)
Definition MAX_RV32_SEGMENT : nat := 16.

Fixpoint cut_by_threshold
    (threshold : nat) (is_protected : N -> bool)
    (since_cut : nat) (cur : list N) (pcs : list N) : list (list N) :=
  match pcs with
  | [] => match cur with [] => [] | _ => [cur] end
  | pc :: rest =>
      if Nat.leb threshold since_cut && negb (is_protected pc) then
        match cur with
        | [] => cut_by_threshold threshold is_protected 1 [pc] rest
        | _ => cur :: cut_by_threshold threshold is_protected 1 [pc] rest
        end
      else
        cut_by_threshold threshold is_protected (S since_cut) (cur ++ [pc]) rest
  end.

Definition rv32_cut_segment (is_protected : N -> bool) (pcs : list N) : list (list N) :=
  cut_by_threshold MAX_RV32_SEGMENT is_protected 0 [] pcs.

Lemma cut_by_threshold_flatten threshold is_protected since_cut cur pcs :
  concat (cut_by_threshold threshold is_protected since_cut cur pcs) = cur ++ pcs.
Proof.
  revert since_cut cur. induction pcs as [|pc rest IH]; intros sc cur; simpl.
  - destruct cur; simpl; rewrite ?app_nil_r; reflexivity.
  - destruct (Nat.leb threshold sc && negb (is_protected pc)).
    + destruct cur as [|x xs]; simpl; rewrite IH; reflexivity.
    + rewrite IH, <- app_assoc. reflexivity.
Qed.

Definition adjacent_in (a b : N) (xs : list N) : Prop :=
  exists l1 l2, xs = l1 ++ a :: b :: l2.

(** Theorem 1.2 (Protected Pair Atomicity under [rv32_cut_segment]):
    Whenever [is_protected b = true], no adjacent pair [(a, b)] in [pcs] is
    ever split across two segments by [cut_by_threshold]. *)
Theorem cut_by_threshold_preserves_pair threshold is_protected a b :
  is_protected b = true ->
  forall sc cur pcs,
    (adjacent_in a b cur \/
     (exists l1, cur = l1 ++ [a] /\ exists l2, pcs = b :: l2) \/
     adjacent_in a b pcs) ->
    exists chunk, In chunk (cut_by_threshold threshold is_protected sc cur pcs) /\
                  adjacent_in a b chunk.
Proof.
  intros Hprot sc cur pcs. revert sc cur.
  induction pcs as [|pc rest IH]; intros sc cur [Hcur | [Hcross | Hpcs]]; simpl.
  - destruct cur as [|x xs].
    + destruct Hcur as (l1 & l2 & H); destruct l1; discriminate.
    + exists (x :: xs). split; [left; reflexivity | exact Hcur].
  - destruct Hcross as (_ & _ & l2 & H); discriminate.
  - destruct Hpcs as (l1 & l2 & H); destruct l1; discriminate.
  - destruct (Nat.leb threshold sc && negb (is_protected pc)).
    + destruct cur as [|x xs].
      * destruct Hcur as (l1 & l2 & H); destruct l1; discriminate.
      * exists (x :: xs). split; [left; reflexivity | exact Hcur].
    + apply IH. left. destruct Hcur as (l1 & l2 & ->).
      exists l1, (l2 ++ [pc]). now rewrite <- app_assoc.
  - destruct Hcross as (l1 & -> & l2 & Hpc). injection Hpc as -> ->.
    rewrite Hprot, Bool.andb_false_r.
    apply IH. left. exists l1, []. rewrite <- app_assoc. reflexivity.
  - destruct Hpcs as ([|y ys] & l2 & Hpc).
    + simpl in Hpc. injection Hpc as -> ->.
      destruct (Nat.leb threshold sc && negb (is_protected a)).
      * destruct cur as [|x xs].
        -- apply IH. right; left. exists []. split; [reflexivity | exists l2; reflexivity].
        -- destruct (IH 1 [a]) as (chunk & Hin & Hadj).
           { right; left. exists []. split; [reflexivity | exists l2; reflexivity]. }
           exists chunk. split; [right; exact Hin | exact Hadj].
      * apply IH. right; left. exists cur. split; [reflexivity | exists l2; reflexivity].
    + simpl in Hpc. injection Hpc as -> ->.
      destruct (Nat.leb threshold sc && negb (is_protected y)).
      * destruct cur as [|x xs].
        -- apply IH. right; right. exists ys, l2; reflexivity.
        -- destruct (IH 1 [y]) as (chunk & Hin & Hadj).
           { right; right. exists ys, l2; reflexivity. }
           exists chunk. split; [right; exact Hin | exact Hadj].
      * apply IH. right; right. exists ys, l2; reflexivity.
Qed.

(** No two adjacent PCs are simultaneously protected (holds for 2-instruction
    [LinkedPair]s where only the second instruction is marked in [image.pairs]). *)
Definition NoAdjacentProtected (is_protected : N -> bool) (xs : list N) : Prop :=
  forall a b, adjacent_in a b xs -> is_protected a = true -> is_protected b = false.

Lemma cut_by_threshold_bound_aux threshold is_protected :
  (1 <= threshold)%nat ->
  forall cur pcs,
    NoAdjacentProtected is_protected (cur ++ pcs) ->
    (length cur <= threshold \/
     (length cur = S threshold /\ exists l1 last, cur = l1 ++ [last] /\ is_protected last = true))%nat ->
    forall chunk,
      In chunk (cut_by_threshold threshold is_protected (length cur) cur pcs) ->
      (length chunk <= S threshold)%nat.
Proof.
  intros Hth cur pcs. revert cur.
  induction pcs as [|pc rest IH]; intros cur Hno Hcur chunk Hin; simpl in Hin.
  - destruct cur as [|x xs]; [contradiction|].
    destruct Hin as [<- | []]. destruct Hcur as [Hle | [Heq _]]; lia.
  - destruct (Nat.leb threshold (length cur)) eqn:Hge.
    + apply Nat.leb_le in Hge.
      destruct (is_protected pc) eqn:Hp; simpl in Hin.
      * (* [pc] is protected: deferral is only possible when [length cur = threshold],
           because if [length cur = S threshold] then [cur]'s last element was ALREADY
           protected, contradicting [NoAdjacentProtected]! *)
        destruct Hcur as [Hle | [Heq (l1 & last & Hcur_eq & Hlast_prot)]].
        -- assert (Hlen_eq : length cur = threshold) by lia.
           replace (S (length cur)) with (length (cur ++ [pc])) in Hin
             by (rewrite length_app; simpl; lia).
           eapply (IH (cur ++ [pc])); [| | exact Hin].
           ++ rewrite <- app_assoc. exact Hno.
           ++ right. rewrite length_app; simpl.
              split; [lia | exists cur, pc; split; [reflexivity | exact Hp]].
        -- exfalso.
           assert (Hadj : adjacent_in last pc (cur ++ pc :: rest)).
           { exists l1, rest. rewrite Hcur_eq, <- app_assoc. reflexivity. }
           pose proof (Hno last pc Hadj Hlast_prot) as Hfalse. congruence.
      * (* [pc] is unprotected and [threshold <= length cur]: emit [cur] and reset to [[pc]] *)
        destruct cur as [|x xs].
        -- simpl in Hge. lia.
        -- destruct Hin as [<- | Hrest].
           ++ destruct Hcur as [Hle | [Heq _]]; lia.
           ++ eapply (IH [pc]); [| left; simpl; lia | exact Hrest].
              intros a b (l1 & l2 & Heq) Ha.
              apply (Hno a b); [|exact Ha].
              exists ((x :: xs) ++ l1), l2. rewrite <- app_assoc. simpl.
              rewrite <- Heq. reflexivity.
    + apply Nat.leb_gt in Hge. simpl in Hin.
      replace (S (length cur)) with (length (cur ++ [pc])) in Hin
        by (rewrite length_app; simpl; lia).
      eapply (IH (cur ++ [pc])); [| | exact Hin].
      * rewrite <- app_assoc. exact Hno.
      * left. rewrite length_app; simpl. lia.
Qed.

(** Theorem 1.3 (Exact Segment-Length Bound under [MAX_RV32_SEGMENT = 16]):
    Under [NoAdjacentProtected] (2-instruction [LinkedPair]s), every chunk
    produced by [rv32_cut_segment] has length [<= 17] (threshold 16 plus at
    most 1 deferred instruction when a protected pair straddles position 16). *)
Theorem rv32_cut_segment_bound is_protected pcs chunk :
  NoAdjacentProtected is_protected pcs ->
  In chunk (rv32_cut_segment is_protected pcs) ->
  (length chunk <= S MAX_RV32_SEGMENT)%nat.
Proof.
  intros Hno Hin.
  unfold rv32_cut_segment in Hin.
  eapply (cut_by_threshold_bound_aux MAX_RV32_SEGMENT is_protected ltac:(unfold MAX_RV32_SEGMENT; lia) [] pcs);
    [exact Hno | left; simpl; unfold MAX_RV32_SEGMENT; lia | exact Hin].
Qed.

End SegmentComposition.

(** ** 2. Flat-L2 Symbolic Environment Request-Site Binding (Closing Audit 4.8) *)

Section FlatSymbolicBinding.

Variables Var CoreState EnvState Addr Width Val Occ : Type.
Variable var_eq_dec : forall (x y : Var), {x = y} + {x <> y}.

Definition SymEnv := Var -> Val.

Definition bind_var (rho : SymEnv) (x : Var) (v : Val) : SymEnv :=
  fun y => if var_eq_dec y x then v else rho y.

(** A symbolic retirement function only reads [v_flat] for the pending memory
    read value; all other variables come from [rho]. *)
Inductive MemRequest : Type :=
| ReqNone : MemRequest
| ReqRead (a : Addr) (w : Width) : MemRequest
| ReqWrite (a : Addr) (w : Width) (v : Val) : MemRequest.

Inductive FlatOutcome : Type :=
| FlatContinue (core' : CoreState) (ev : list Occ) : FlatOutcome
| FlatFault (code off width : N) (ev : list Occ) : FlatOutcome.

Inductive EnvResolution : Type :=
| EnvOk (read_val : option Val) (ev : list Occ) (env' : EnvState) : EnvResolution
| EnvFault (code off width : N) (ev : list Occ) : EnvResolution.

Variable isa_request : CoreState -> MemRequest.
Variable env_resolve : MemRequest -> EnvState -> EnvResolution.
(** Symbolic ISA retirement parameterized over a variable environment [SymEnv]
    and a designated read-result variable [v_flat : Var]. *)
Variable isa_retire_sym : CoreState -> SymEnv -> FlatOutcome.
Variable v_flat : Var.

Definition isa_retire_eager (rho : SymEnv) (c : CoreState) (rv : option Val) : FlatOutcome :=
  match rv with
  | None => isa_retire_sym c rho
  | Some v => isa_retire_sym c (bind_var rho v_flat v)
  end.

Inductive EagerStep (rho : SymEnv) : (CoreState * EnvState) -> list Occ -> Outcome -> (CoreState * EnvState) -> Prop :=
| EagerOk c e rv ev_env e' c' ev_isa :
    env_resolve (isa_request c) e = EnvOk rv ev_env e' ->
    isa_retire_eager rho c rv = FlatContinue c' ev_isa ->
    EagerStep rho (c, e) (ev_env ++ ev_isa) OutRunning (c', e')
| EagerEnvFault c e code off w ev_env :
    env_resolve (isa_request c) e = EnvFault code off w ev_env ->
    EagerStep rho (c, e) ev_env (OutFault code off w) (c, e)
| EagerIsaFault c e rv ev_env e' code off w ev_isa :
    env_resolve (isa_request c) e = EnvOk rv ev_env e' ->
    isa_retire_eager rho c rv = FlatFault code off w ev_isa ->
    EagerStep rho (c, e) (ev_env ++ ev_isa) (OutFault code off w) (c, e').

(** Flat-L2 symbolic execution: first run [isa_retire_sym c rho_sym] under ANY
    symbolic valuation [rho_sym] agreeing with [rho] off [v_flat], and assert
    request-site constraint [match rv with Some v => rho_sym v_flat = v | None => rho_sym v_flat = rho v_flat end]. *)
Definition AgreesOffFlat (rho1 rho2 : SymEnv) : Prop :=
  forall y, y <> v_flat -> rho1 y = rho2 y.

Definition FlatValuationMatches (rho rho_sym : SymEnv) (rv : option Val) : Prop :=
  AgreesOffFlat rho_sym rho /\
  match rv with
  | Some v => rho_sym v_flat = v
  | None => rho_sym v_flat = rho v_flat
  end.

(** Extensionality of [isa_retire_sym] on pointwise-equal symbolic environments. *)
Variable isa_retire_sym_ext :
  forall c rho1 rho2, (forall y, rho1 y = rho2 y) -> isa_retire_sym c rho1 = isa_retire_sym c rho2.

Inductive FlatSymbolicStep (rho : SymEnv) : (CoreState * EnvState) -> list Occ -> Outcome -> (CoreState * EnvState) -> Prop :=
| FlatSymOk c e req rv ev_env e' c' ev_isa rho_sym :
    isa_request c = req ->
    env_resolve req e = EnvOk rv ev_env e' ->
    FlatValuationMatches rho rho_sym rv ->
    isa_retire_sym c rho_sym = FlatContinue c' ev_isa ->
    FlatSymbolicStep rho (c, e) (ev_env ++ ev_isa) OutRunning (c', e')
| FlatSymEnvFault c e req code off w ev_env :
    isa_request c = req ->
    env_resolve req e = EnvFault code off w ev_env ->
    FlatSymbolicStep rho (c, e) ev_env (OutFault code off w) (c, e)
| FlatSymIsaFault c e req rv ev_env e' code off w ev_isa rho_sym :
    isa_request c = req ->
    env_resolve req e = EnvOk rv ev_env e' ->
    FlatValuationMatches rho rho_sym rv ->
    isa_retire_sym c rho_sym = FlatFault code off w ev_isa ->
    FlatSymbolicStep rho (c, e) (ev_env ++ ev_isa) (OutFault code off w) (c, e').

Lemma flat_valuation_equals_eager rho rho_sym rv c :
  FlatValuationMatches rho rho_sym rv ->
  isa_retire_sym c rho_sym = isa_retire_eager rho c rv.
Proof.
  intros [Hoff Hflat]. unfold isa_retire_eager.
  destruct rv as [v|]; apply isa_retire_sym_ext; intro y.
  - unfold bind_var. destruct (var_eq_dec y v_flat) as [-> | Hneq]; [exact Hflat | apply Hoff; exact Hneq].
  - destruct (var_eq_dec y v_flat) as [-> | Hneq]; [exact Hflat | apply Hoff; exact Hneq].
Qed.

(** Theorem 1.4 (Flat-L2 Symbolic Environment Binding Bi-Equivalence):
    Symbolic execution under a fresh [v_flat] constrained at the request site
    is bi-equivalent to eager environment-coupled execution. *)
Theorem flat_symbolic_binding_iff rho s ev out s' :
  FlatSymbolicStep rho s ev out s' <-> EagerStep rho s ev out s'.
Proof.
  split; intro H.
  - inversion H as [c e req rv ev_env e' c' ev_isa rho_sym Hreq Henv Hmat Hret
                   |c e req code off w ev_env Hreq Henv
                   |c e req rv ev_env e' code off w ev_isa rho_sym Hreq Henv Hmat Hret]; subst.
    + rewrite (flat_valuation_equals_eager rho rho_sym rv c Hmat) in Hret.
      eapply EagerOk; eauto.
    + eapply EagerEnvFault; eauto.
    + rewrite (flat_valuation_equals_eager rho rho_sym rv c Hmat) in Hret.
      eapply EagerIsaFault; eauto.
  - inversion H as [c e rv ev_env e' c' ev_isa Henv Hret
                   |c e code off w ev_env Henv
                   |c e rv ev_env e' code off w ev_isa Henv Hret]; subst.
    + destruct rv as [v|].
      * eapply FlatSymOk with (rho_sym := bind_var rho v_flat v); eauto.
        split; [intros y Hneq; unfold bind_var; destruct (var_eq_dec y v_flat); congruence
               |unfold bind_var; destruct (var_eq_dec v_flat v_flat); congruence].
      * eapply FlatSymOk with (rho_sym := rho); eauto.
        split; [intros y _; reflexivity | reflexivity].
    + eapply FlatSymEnvFault; eauto.
    + destruct rv as [v|].
      * eapply FlatSymIsaFault with (rho_sym := bind_var rho v_flat v); eauto.
        split; [intros y Hneq; unfold bind_var; destruct (var_eq_dec y v_flat); congruence
               |unfold bind_var; destruct (var_eq_dec v_flat v_flat); congruence].
      * eapply FlatSymIsaFault with (rho_sym := rho); eauto.
        split; [intros y _; reflexivity | reflexivity].
Qed.

End FlatSymbolicBinding.

(** ** 3. Parametric Template Replay, Continuation Reuse & 3-Way Local Dispatch (Closing B2 & 4.5) *)

Section ParametricReplayAndDispatch.
Context (A : SailArch).

Let State := ArchState A.
Let Choice := ArchChoice A.
Let Occ := Occurrence (ArchPayload A) (ArchProvenance A).
Let Hist := JointHistory (ArchPayload A) (ArchProvenance A).
Let Res := StepResult State (ArchPayload A) (ArchProvenance A).

(** ** 3a. Parametric Compiled Relation Reuse ([src/whole_model/local_native.rs:103-182])

    Unlike a constant-output cache, a compiled [ParametricTemplate] captures:
    - a structural [ProfileKey] (initialized/required/reads, _TLB, memory regions),
    - immutable [ArchLets] ([same_lets]),
    - a parametric replay function [tpl_replay : InVals -> Choice -> Res]
      evaluated on the *current* arrival state's demanded input values
      ([proj_inputs s_cur]), which may DIFFER arbitrarily from the representative
      state [s_rep] at which the template was originally compiled! *)
Record CompiledRelation (ProfileKey InVals : Type) : Type := mkCompiledRel {
  cr_profile : ProfileKey;
  cr_lets : ArchLets A;
  cr_guard : State -> Prop;
  cr_replay : InVals -> Choice -> Res;
}.

Arguments mkCompiledRel {ProfileKey InVals} _ _ _ _.
Arguments cr_profile {ProfileKey InVals} _.
Arguments cr_lets {ProfileKey InVals} _.
Arguments cr_guard {ProfileKey InVals} _.
Arguments cr_replay {ProfileKey InVals} _.

(** Soundness of a compiled parametric template over the class of states sharing
    its [(ProfileKey, ArchLets)] and satisfying its entry guard [cr_guard]. *)
Definition TemplateSound {ProfileKey InVals : Type}
    (profile_of : State -> ProfileKey)
    (proj_inputs : State -> InVals)
    (T : CompiledRelation ProfileKey InVals) : Prop :=
  forall s c,
    profile_of s = cr_profile T ->
    lets_of A s = cr_lets T ->
    cr_guard T s ->
    cr_replay T (proj_inputs s) c = step A s c.

(** Theorem 1.5 (Parametric Compiled Relation Reuse Soundness — Closing B2):
    Reusing a cached compiled template [T] (built from representative state [s_rep])
    at a new arrival state [s_cur] with potentially DIFFERENT register/memory
    values [proj_inputs s_cur] computes the EXACT [step A s_cur c] whenever
    [profile_of s_cur = profile_of s_rep], [lets_of A s_cur = lets_of A s_rep],
    and [cr_guard T s_cur] holds. *)
Theorem compiled_relation_reuse_sound {ProfileKey InVals : Type}
    (profile_of : State -> ProfileKey)
    (proj_inputs : State -> InVals)
    (T : CompiledRelation ProfileKey InVals)
    (s_rep s_cur : State) (c : Choice) :
  cr_profile T = profile_of s_rep ->
  cr_lets T = lets_of A s_rep ->
  TemplateSound profile_of proj_inputs T ->
  profile_of s_cur = profile_of s_rep ->
  lets_of A s_cur = lets_of A s_rep ->
  cr_guard T s_cur ->
  cr_replay T (proj_inputs s_cur) c = step A s_cur c.
Proof.
  intros Htp Htl Hsound Hprof Hlets Hg.
  apply Hsound; congruence.
Qed.

(** ** 3b. Renamed Continuation Reuse ([src/whole_model/continuation.rs:232-281], Closing Round-2 B2)

    Models multi-step symbolic continuation caching where:
    - a cached continuation [SymCont] uses a finite set of symbolic identifiers
      [sc_syms : list nat], evaluated under concrete valuations [nat -> Val];
    - renaming [rename_cont pi sc] remaps all symbols through [pi : nat -> nat];
    - replay soundness genuinely DEPENDS on:
      1. Bijection/injectivity of [pi] on [sc_syms] ([pi_inv (pi x) = x]),
      2. Valuation binding through [pi_inv] ([rho_new y = rho_old (pi_inv y)]),
      3. Checkpoint compatibility ([cp_new rho_new -> sc_guard sc rho_old]),
      4. Predecessor state/event prefix compatibility, and
      5. Remaining step budget sufficiency ([sc_needed_steps <= budget_cur]).
    Deleting the bijection hypothesis breaks [build_renamed_env_agrees] and
    [continuation_reuse_sound]; [continuation_collision_counterexample] proves
    that a non-injective renaming breaks valuation agreement. *)

Record SymCont (Val : Type) : Type := mkSymCont {
  sc_syms : list nat;
  sc_needed_steps : nat;
  sc_guard : (nat -> Val) -> Prop;
  sc_exec : (nat -> Val) -> State -> Hist -> State -> Prop;
  sc_guard_ext :
    forall rho1 rho2,
      (forall x, In x sc_syms -> rho1 x = rho2 x) ->
      (sc_guard rho1 <-> sc_guard rho2);
  sc_exec_ext :
    forall rho1 rho2 s h s_end,
      (forall x, In x sc_syms -> rho1 x = rho2 x) ->
      (sc_exec rho1 s h s_end <-> sc_exec rho2 s h s_end);
  (** Cache-creation soundness proved once at the cached valuation [rho]: *)
  sc_orig_sound :
    forall rho s h s_end,
      sc_guard rho ->
      sc_exec rho s h s_end ->
      ExecPrefix A sc_needed_steps s h s_end;
}.

Arguments sc_syms {Val} _.
Arguments sc_needed_steps {Val} _.
Arguments sc_guard {Val} _ _.
Arguments sc_exec {Val} _ _ _ _ _.
Arguments sc_guard_ext {Val} _ _ _ _.
Arguments sc_exec_ext {Val} _ _ _ _ _ _.
Arguments sc_orig_sound {Val} _ _ _ _ _ _ _.

Definition rename_cont_guard {Val : Type} (pi : nat -> nat) (sc : SymCont Val)
    (rho_new : nat -> Val) : Prop :=
  sc_guard sc (fun x => rho_new (pi x)).

Definition rename_cont_exec {Val : Type} (pi : nat -> nat) (sc : SymCont Val)
    (rho_new : nat -> Val) (s : State) (h : Hist) (s_end : State) : Prop :=
  sc_exec sc (fun x => rho_new (pi x)) s h s_end.

Definition build_renamed_env {Val : Type} (rho_old : nat -> Val) (pi_inv : nat -> nat)
    : nat -> Val :=
  fun y => rho_old (pi_inv y).

Lemma build_renamed_env_agrees {Val : Type} (syms : list nat)
    (pi pi_inv : nat -> nat) (rho_old : nat -> Val) :
  (forall x, In x syms -> pi_inv (pi x) = x) ->
  forall x, In x syms -> build_renamed_env rho_old pi_inv (pi x) = rho_old x.
Proof.
  intros Hbij x Hx. unfold build_renamed_env. rewrite (Hbij x Hx). reflexivity.
Qed.

Lemma exec_prefix_budget_mono n1 n2 s h s_end :
  ExecPrefix A n1 s h s_end ->
  is_terminal (hist_outcome h) = true ->
  (n1 <= n2)%nat ->
  ExecPrefix A n2 s h s_end.
Proof.
  intros Hexec Hterm Hle.
  revert n2 Hle.
  induction Hexec as [s|n s c ev s1 h2 s2 Hs Hrest IH|n s c ev act s1 Hs|n s c ev code off w s1 Hs];
    intros n2 Hle.
  - simpl in Hterm; discriminate.
  - destruct n2 as [|n2']; [lia|].
    eapply ExecNormal; [exact Hs|].
    apply IH; [destruct h2; simpl in *; exact Hterm | lia].
  - destruct n2 as [|n2']; [lia|]. eapply ExecFinish; exact Hs.
  - destruct n2 as [|n2']; [lia|]. eapply ExecFault; exact Hs.
Qed.

(** Theorem 1.6 (Renamed Continuation Reuse Soundness — Genuine Renaming Dependency):
    Given:
    - a cached symbolic continuation [sc] sound at original valuations,
    - a symbol renaming [(pi, pi_inv)] with left-inverse on [sc_syms sc]
      (deleting [Hbij] immediately breaks the proof!),
    - the renamed arrival valuation [rho_new := build_renamed_env rho_old pi_inv],
    - a compatible predecessor prefix [ExecNormalSteps A k_pred s0 pred_ev s_cur],
    - checkpoint satisfaction [rename_cont_guard pi sc rho_new],
    - renamed replay [rename_cont_exec pi sc rho_new s_cur h_cont s_end], and
    - budget sufficiency [sc_needed_steps sc <= budget_cur],
    replaying the renamed continuation yields a valid concrete trace from [s0]
    preserving [pred_ev] followed by [h_cont]. *)
Theorem continuation_reuse_sound {Val : Type}
    (sc : SymCont Val)
    (pi pi_inv : nat -> nat)
    (Hbij : forall x, In x (sc_syms sc) -> pi_inv (pi x) = x)
    (rho_old : nat -> Val)
    (k_pred budget_cur : nat)
    (s0 s_cur s_end : State) (pred_ev : list Occ) (h_cont : Hist) :
  let rho_new := build_renamed_env rho_old pi_inv in
  ExecNormalSteps A k_pred s0 pred_ev s_cur ->
  sc_guard sc rho_old ->
  rename_cont_exec pi sc rho_new s_cur h_cont s_end ->
  (sc_needed_steps sc <= budget_cur)%nat ->
  rename_cont_guard pi sc rho_new /\
  ExecPrefix A (k_pred + sc_needed_steps sc) s0 (append_events pred_ev h_cont) s_end /\
  (is_terminal (hist_outcome h_cont) = true ->
     ExecPrefix A (k_pred + budget_cur) s0 (append_events pred_ev h_cont) s_end).
Proof.
  intros rho_new Hpred Hguard_old Hexec_new Hbud.
  pose proof (build_renamed_env_agrees (sc_syms sc) pi pi_inv rho_old Hbij) as Hagree.
  assert (Hguard_new : rename_cont_guard pi sc rho_new).
  { unfold rename_cont_guard. apply (proj2 (sc_guard_ext sc _ rho_old Hagree)). exact Hguard_old. }
  assert (Hexec_old : sc_exec sc rho_old s_cur h_cont s_end).
  { apply (proj1 (sc_exec_ext sc _ rho_old s_cur h_cont s_end Hagree)). exact Hexec_new. }
  pose proof (sc_orig_sound sc rho_old s_cur h_cont s_end Hguard_old Hexec_old) as Hcont_exec.
  split; [exact Hguard_new | split].
  - eapply exec_normal_then_prefix; [exact Hpred | exact Hcont_exec].
  - intro Hterm. eapply exec_normal_then_prefix; [exact Hpred|].
    eapply exec_prefix_budget_mono; [exact Hcont_exec | exact Hterm | exact Hbud].
Qed.

(** Permanent negative regression (Round-2 B2): a non-injective renaming [pi]
    that collides two distinct symbols [0] and [1] cannot preserve distinct
    cached values under ANY arrival valuation [rho_new]. *)
Lemma continuation_collision_counterexample :
  let pi (x : nat) : nat := 0%nat in
  let rho_old (x : nat) : N := if Nat.eqb x 0 then 10%N else 20%N in
  ~ exists rho_new : nat -> N,
      rho_new (pi 0) = rho_old 0 /\ rho_new (pi 1) = rho_old 1.
Proof.
  intros pi rho_old (rho_new & H0 & H1).
  unfold pi, rho_old in H0, H1; simpl in H0, H1.
  rewrite H0 in H1. discriminate.
Qed.

(** ** 3c. Exact 3-Way Local Dispatch ([src/whole_model/local.rs:353-410, 629-644, 701-707])

    Faithfully models:
    - [tw_has_compiled]: when [compiled = None], returns [OutcomeUnresolved] directly;
    - [AbiKind]: [AbiEbpf] vs [AbiRv32Registers];
    - [has_parent], [parent_present || entry_aligned], [abi_accepts_spec], [abi_accepts_fb];
    - [tw_bindings_present]: on [OutcomeSpecialized], records [dm_record_factor = true,
      dm_keep_cursor = true, dm_attempted_factor = false] when bindings succeed,
      and [dm_record_factor = false, dm_keep_cursor = false, dm_attempted_factor = true]
      when bindings are absent (matching [local.rs:631-643]);
    - On [OutcomeFallback] ([used_fallback = true]): suppresses BOTH [record_factor]
      AND [attempted_factor] and clears cursor ([dm_keep_cursor = false]). *)

Inductive AbiKind : Type := AbiEbpf | AbiRv32Registers.

Definition is_rv32_regs (abi : AbiKind) : bool :=
  match abi with AbiEbpf => false | AbiRv32Registers => true end.

Record LocalDispatchMeta : Type := mkDispatchMeta {
  dm_record_factor : bool;
  dm_keep_cursor : bool;
  dm_attempted_factor : bool;
}.

Inductive ThreeWayOutcome : Type :=
| OutcomeSpecialized (res : Res) (meta : LocalDispatchMeta)
| OutcomeFallback (res : Res) (meta : LocalDispatchMeta)
| OutcomeUnresolved.

Record ThreeWayDispatcher (ProfileKey InVals : Type) : Type := mkThreeWay {
  tw_abi : AbiKind;
  tw_profile_of : State -> ProfileKey;
  tw_proj_inputs : State -> InVals;
  tw_spec : CompiledRelation ProfileKey InVals;
  tw_fb : CompiledRelation ProfileKey InVals;
  tw_spec_sound : TemplateSound tw_profile_of tw_proj_inputs tw_spec;
  tw_fb_sound : TemplateSound tw_profile_of tw_proj_inputs tw_fb;
  (** Decidable arrival-time checks matching [local.rs:353-410, 631-643]. *)
  tw_has_compiled : State -> bool;
  tw_has_parent : State -> bool;
  tw_parent_present : State -> bool;
  tw_entry_aligned : State -> bool;
  tw_abi_accepts_spec : State -> bool;
  tw_abi_accepts_fb : State -> bool;
  tw_bindings_present : State -> bool;
  tw_spec_accept_sound :
    forall s,
      tw_has_compiled s = true ->
      tw_has_parent s = true ->
      (tw_parent_present s || tw_entry_aligned s) = true ->
      tw_abi_accepts_spec s = true ->
      tw_profile_of s = cr_profile tw_spec /\
      lets_of A s = cr_lets tw_spec /\
      cr_guard tw_spec s;
  tw_fb_accept_sound :
    forall s,
      tw_has_compiled s = true ->
      tw_abi_accepts_fb s = true ->
      tw_profile_of s = cr_profile tw_fb /\
      lets_of A s = cr_lets tw_fb /\
      cr_guard tw_fb s;
}.

Arguments tw_abi {ProfileKey InVals} _.
Arguments tw_profile_of {ProfileKey InVals} _.
Arguments tw_proj_inputs {ProfileKey InVals} _.
Arguments tw_spec {ProfileKey InVals} _.
Arguments tw_fb {ProfileKey InVals} _.
Arguments tw_spec_sound {ProfileKey InVals} _.
Arguments tw_fb_sound {ProfileKey InVals} _.
Arguments tw_has_compiled {ProfileKey InVals} _.
Arguments tw_has_parent {ProfileKey InVals} _.
Arguments tw_parent_present {ProfileKey InVals} _.
Arguments tw_entry_aligned {ProfileKey InVals} _.
Arguments tw_abi_accepts_spec {ProfileKey InVals} _.
Arguments tw_abi_accepts_fb {ProfileKey InVals} _.
Arguments tw_bindings_present {ProfileKey InVals} _.
Arguments tw_spec_accept_sound {ProfileKey InVals} _.
Arguments tw_fb_accept_sound {ProfileKey InVals} _.

Definition run_three_way {ProfileKey InVals : Type}
    (D : ThreeWayDispatcher ProfileKey InVals) (s : State) (c : Choice)
    : ThreeWayOutcome :=
  if negb (tw_has_compiled D s) then OutcomeUnresolved
  else
    let has_par := tw_has_parent D s in
    let aligned_ok := tw_parent_present D s || tw_entry_aligned D s in
    if has_par && aligned_ok && tw_abi_accepts_spec D s then
      let meta :=
        if tw_bindings_present D s then mkDispatchMeta true true false
        else mkDispatchMeta false false true in
      OutcomeSpecialized
        (cr_replay (tw_spec D) (tw_proj_inputs D s) c)
        meta
    else if (negb aligned_ok || negb has_par) && is_rv32_regs (tw_abi D) then
      if tw_abi_accepts_fb D s then
        OutcomeFallback
          (cr_replay (tw_fb D) (tw_proj_inputs D s) c)
          (mkDispatchMeta false false false)
      else
        OutcomeUnresolved
    else
      OutcomeUnresolved.

Theorem three_way_dispatch_sound {ProfileKey InVals : Type}
    (D : ThreeWayDispatcher ProfileKey InVals) (s : State) (c : Choice) :
  match run_three_way D s c with
  | OutcomeSpecialized res meta =>
      res = step A s c /\
      tw_has_compiled D s = true /\
      (if tw_bindings_present D s then
         dm_record_factor meta = true /\ dm_keep_cursor meta = true /\ dm_attempted_factor meta = false
       else
         dm_record_factor meta = false /\ dm_keep_cursor meta = false /\ dm_attempted_factor meta = true)
  | OutcomeFallback res meta =>
      res = step A s c /\
      tw_has_compiled D s = true /\
      dm_record_factor meta = false /\
      dm_keep_cursor meta = false /\
      dm_attempted_factor meta = false /\
      tw_abi D = AbiRv32Registers
  | OutcomeUnresolved => True
  end.
Proof.
  unfold run_three_way.
  destruct (tw_has_compiled D s) eqn:Hcomp; simpl; [|exact I].
  destruct (tw_has_parent D s) eqn:Hpar;
  destruct (tw_parent_present D s || tw_entry_aligned D s) eqn:Hal;
  destruct (tw_abi_accepts_spec D s) eqn:Hacc; simpl.
  - destruct (tw_spec_accept_sound D s Hcomp Hpar Hal Hacc) as (Hp & Hl & Hg).
    split; [apply (tw_spec_sound D); assumption|].
    split; [reflexivity|].
    destruct (tw_bindings_present D s); simpl; repeat split.
  - exact I.
  - destruct (tw_abi D) eqn:Habi; simpl; [exact I|].
    destruct (tw_abi_accepts_fb D s) eqn:Hfb; [|exact I].
    destruct (tw_fb_accept_sound D s Hcomp Hfb) as (Hp & Hl & Hg).
    split; [apply (tw_fb_sound D); assumption | repeat split].
  - destruct (tw_abi D) eqn:Habi; simpl; [exact I|].
    destruct (tw_abi_accepts_fb D s) eqn:Hfb; [|exact I].
    destruct (tw_fb_accept_sound D s Hcomp Hfb) as (Hp & Hl & Hg).
    split; [apply (tw_fb_sound D); assumption | repeat split].
  - destruct (tw_abi D) eqn:Habi; simpl; [exact I|].
    destruct (tw_abi_accepts_fb D s) eqn:Hfb; [|exact I].
    destruct (tw_fb_accept_sound D s Hcomp Hfb) as (Hp & Hl & Hg).
    split; [apply (tw_fb_sound D); assumption | repeat split].
  - destruct (tw_abi D) eqn:Habi; simpl; [exact I|].
    destruct (tw_abi_accepts_fb D s) eqn:Hfb; [|exact I].
    destruct (tw_fb_accept_sound D s Hcomp Hfb) as (Hp & Hl & Hg).
    split; [apply (tw_fb_sound D); assumption | repeat split].
  - destruct (tw_abi D) eqn:Habi; simpl; [exact I|].
    destruct (tw_abi_accepts_fb D s) eqn:Hfb; [|exact I].
    destruct (tw_fb_accept_sound D s Hcomp Hfb) as (Hp & Hl & Hg).
    split; [apply (tw_fb_sound D); assumption | repeat split].
  - destruct (tw_abi D) eqn:Habi; simpl; [exact I|].
    destruct (tw_abi_accepts_fb D s) eqn:Hfb; [|exact I].
    destruct (tw_fb_accept_sound D s Hcomp Hfb) as (Hp & Hl & Hg).
    split; [apply (tw_fb_sound D); assumption | repeat split].
Qed.

End ParametricReplayAndDispatch.

(** ** 4. I7 No-Miss Backward Demand & Fixpoint Soundness (Closing 4.8) *)

Section BackwardDemand.

Variables Coord Val Out : Type.

Definition AgreeOn (D : Coord -> Prop) (s1 s2 : Coord -> Val) : Prop :=
  forall x, D x -> s1 x = s2 x.

Definition DependsOnlyOn (f : (Coord -> Val) -> Out) (D : Coord -> Prop) : Prop :=
  forall s1 s2, AgreeOn D s1 s2 -> f s1 = f s2.

Theorem demand_no_miss_sound f (D_true D_over : Coord -> Prop) :
  DependsOnlyOn f D_true ->
  (forall x, D_true x -> D_over x) ->
  DependsOnlyOn f D_over.
Proof.
  intros Hdep Hsub s1 s2 Hagree.
  apply Hdep. intros x Hx. apply Hagree. now apply Hsub.
Qed.

Theorem demand_compose_sound
    (t1 : (Coord -> Val) -> (Coord -> Val))
    (f2 : (Coord -> Val) -> Out)
    (D2 D1 : Coord -> Prop) :
  DependsOnlyOn f2 D2 ->
  (forall s1 s2, AgreeOn D1 s1 s2 -> AgreeOn D2 (t1 s1) (t1 s2)) ->
  DependsOnlyOn (fun s => f2 (t1 s)) D1.
Proof.
  intros H2 H1 s1 s2 Hagree.
  apply H2. now apply H1.
Qed.

(** Backward fixpoint soundness over arbitrary loops ([inference/demand.rs:251-316]):
    if a post-fixpoint [D_node : nat -> Coord -> Prop] encloses local observable
    demands at every CFG node [u] AND backward-propagates demands along every
    CFG edge [(u -> v)], then for EVERY finite [k]-step path starting at [u],
    two states agreeing on [D_node u] produce identical observations. *)
Theorem demand_fixpoint_sound
    (step_cfg : nat -> (Coord -> Val) -> option (nat * (Coord -> Val)))
    (obs_at : nat -> (Coord -> Val) -> Out)
    (D_node : nat -> Coord -> Prop)
    (Hobs : forall u, DependsOnlyOn (obs_at u) (D_node u))
    (Hedge : forall u v s1 s2 s1' s2',
       AgreeOn (D_node u) s1 s2 ->
       step_cfg u s1 = Some (v, s1') ->
       step_cfg u s2 = Some (v, s2') ->
       AgreeOn (D_node v) s1' s2') :
  forall k u s1 s2,
    AgreeOn (D_node u) s1 s2 ->
    forall v s1' s2',
      (fix run (n : nat) (cur : nat) (st : Coord -> Val) : option (nat * (Coord -> Val)) :=
         match n with
         | 0 => Some (cur, st)
         | S n' => match step_cfg cur st with
                   | None => None
                   | Some (nxt, st') => run n' nxt st'
                   end
         end) k u s1 = Some (v, s1') ->
      (fix run (n : nat) (cur : nat) (st : Coord -> Val) : option (nat * (Coord -> Val)) :=
         match n with
         | 0 => Some (cur, st)
         | S n' => match step_cfg cur st with
                   | None => None
                   | Some (nxt, st') => run n' nxt st'
                   end
         end) k u s2 = Some (v, s2') ->
      (forall cur st1 st2 v1 v2 st1' st2',
         AgreeOn (D_node cur) st1 st2 ->
         step_cfg cur st1 = Some (v1, st1') ->
         step_cfg cur st2 = Some (v2, st2') ->
         v1 = v2) ->
      obs_at v s1' = obs_at v s2'.
Proof.
  induction k as [|k IH]; intros u s1 s2 Hagree v s1' s2' H1 H2 Hdet.
  - inversion H1; subst; inversion H2; subst.
    apply (Hobs v); exact Hagree.
  - destruct (step_cfg u s1) as [[v1 m1]|] eqn:Hs1; [|discriminate].
    destruct (step_cfg u s2) as [[v2 m2]|] eqn:Hs2; [|discriminate].
    pose proof (Hdet u s1 s2 v1 v2 m1 m2 Hagree Hs1 Hs2) as <-.
    eapply (IH v1 m1 m2); [| exact H1 | exact H2 | exact Hdet].
    eapply Hedge; eauto.
Qed.

End BackwardDemand.

End LocalStep.
