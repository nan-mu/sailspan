(** * Pillar 1: Local Step, CFG Cutpoints, Flat-L2 Request Binding, Guarded Specialization & I7 Demand

    Mechanizes Pillar 1 of Sailspan Stage 1 (aligned with Dots #1646 & #1650):
    1. CFG straight-line segment splitting / leader refinement neutrality
       ([inference/graph.rs:131-159], preserving [LinkedPair] atomicity, exact
       path/event order, and early finish/fault prefixes);
    2. Flat-L2 request-site binding bi-equivalence ([xdp/runtime.rs] +
       [rv32/runtime.rs], matching Gitea Wiki "平展访存与请求点绑定的双向等价");
    3. Guarded block-entry specialization ([aligned_regs], [clean_dirty_mask],
       [parent]-chain, [Profile] + [same_lets]) with lazy unspecialized
       single-step fallback ([local_native/compile.rs], [local.rs:349-404]);
    4. I7 no-miss backward demand preservation ([inference/demand.rs]).

    Zero custom axioms; compiles cleanly under Rocq 9.2 [Stdlib]. *)

From Stdlib Require Import List Bool Arith NArith Lia.
From SailspanStage1 Require Import SailStep.
Import ListNotations.
Import SailStep.

Module LocalStep.

(** ** 1. Straight-Line CFG Segment Execution & Leader Refinement Neutrality *)

Section SegmentComposition.
Context (A : SailArch).

Let State := ArchState A.
Let Choice := ArchChoice A.
Let Occ := Occurrence (ArchPayload A) (ArchProvenance A).
Let Hist := JointHistory (ArchPayload A) (ArchProvenance A).

(** Execute a concrete straight-line segment of PCs [pcs] starting at state [s].
    Each step must match the expected PC in [pcs]; execution stops immediately
    on finish, fault, or control transfer outside the next sequential PC. *)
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

(** Sequential composition of two split segments [seg1] and [seg2]:
    either [seg1] halts early (finish/fault), or [seg1] completes running into
    intermediate state [s1] from which [seg2] continues. *)
Definition ExecSplit (seg1 seg2 : list N) (s : State) (h : Hist) (s_end : State) : Prop :=
  (ExecSegment seg1 s h s_end /\ is_terminal (hist_outcome h) = true) \/
  (exists ev1 s1 h2,
     ExecSegment seg1 s (mkHistory ev1 OutRunning) s1 /\
     ExecSegment seg2 s1 h2 s_end /\
     h = append_events ev1 h2).

(** Theorem 1.1: Splitting any straight-line segment [seg1 ++ seg2] into two
    sequential CFG nodes is exact (bi-equivalent) on joint histories, outcomes,
    and final states. Covers [MAX_RV32_SEGMENT = 16] leader refinement in
    [src/whole_model/inference/graph.rs:131-159]. *)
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
        apply IH. right. exists ev0, sm', h2. repeat split; assumption.
Qed.

(** Every segment execution corresponds to a bounded [ExecPrefix] of length
    [length seg]. *)
Lemma exec_segment_to_prefix seg s h s_end :
  ExecSegment seg s h s_end -> ExecPrefix A (length seg) s h s_end.
Proof.
  induction 1; simpl; econstructor; eauto.
Qed.

(** Linked-pair atomicity: if a cutpoint predicate [is_leader] never marks the
    second PC of any paired instruction ([LinkedPair] / [zero_helper_calls]),
    no adjacent pair [(pc1, pc2)] in a straight-line segment is split across
    two distinct segments. *)
Fixpoint split_by_leaders (is_leader : N -> bool) (cur : list N) (pcs : list N)
    : list (list N) :=
  match pcs with
  | [] => match cur with [] => [] | _ => [cur] end
  | pc :: rest =>
      if is_leader pc then
        match cur with
        | [] => split_by_leaders is_leader [pc] rest
        | _ => cur :: split_by_leaders is_leader [pc] rest
        end
      else
        split_by_leaders is_leader (cur ++ [pc]) rest
  end.

Lemma split_by_leaders_flatten is_leader cur pcs :
  concat (split_by_leaders is_leader cur pcs) = cur ++ pcs.
Proof.
  revert cur. induction pcs as [|pc rest IH]; intro cur; simpl.
  - destruct cur; simpl; rewrite ?app_nil_r; reflexivity.
  - destruct (is_leader pc).
    + destruct cur as [|x xs]; simpl.
      * rewrite IH. reflexivity.
      * rewrite IH. simpl. reflexivity.
    + rewrite IH, <- app_assoc. reflexivity.
Qed.

(** Adjacent elements stay in the same chunk whenever the second element is
    not a leader. *)
Definition adjacent_in (a b : N) (xs : list N) : Prop :=
  exists l1 l2, xs = l1 ++ a :: b :: l2.

Lemma split_by_leaders_preserves_pair is_leader a b :
  is_leader b = false ->
  forall cur pcs,
    (adjacent_in a b cur \/
     (exists l1, cur = l1 ++ [a] /\ exists l2, pcs = b :: l2) \/
     adjacent_in a b pcs) ->
    exists chunk, In chunk (split_by_leaders is_leader cur pcs) /\ adjacent_in a b chunk.
Proof.
  intros Hnb cur pcs. revert cur.
  induction pcs as [|pc rest IH]; intros cur [Hcur|[Hcross|Hpcs]]; simpl.
  - destruct cur as [|x xs].
    + destruct Hcur as (l1 & l2 & H); destruct l1; discriminate.
    + exists (x :: xs). split; [left; reflexivity|exact Hcur].
  - destruct Hcross as (_ & _ & l2 & H); discriminate.
  - destruct Hpcs as (l1 & l2 & H); destruct l1; discriminate.
  - destruct (is_leader pc) eqn:Hpc.
    + destruct cur as [|x xs].
      * destruct Hcur as (l1 & l2 & H); destruct l1; discriminate.
      * exists (x :: xs). split; [left; reflexivity|exact Hcur].
    + apply IH. left. destruct Hcur as (l1 & l2 & ->).
      exists l1, (l2 ++ [pc]). now rewrite <- app_assoc.
  - destruct Hcross as (l1 & -> & l2 & Hpc). injection Hpc as -> ->.
    rewrite Hnb. apply IH. left. exists l1, [].
    rewrite <- app_assoc. reflexivity.
  - destruct Hpcs as ([|y ys] & l2 & Hpc).
    + simpl in Hpc. injection Hpc as -> ->.
      destruct (is_leader a).
      * destruct cur as [|x xs].
        -- apply IH. right; left. exists []. split; [reflexivity|exists l2; reflexivity].
        -- destruct (IH [a]) as (chunk & Hin & Hadj).
           { right; left. exists []. split; [reflexivity|exists l2; reflexivity]. }
           exists chunk. split; [right; exact Hin|exact Hadj].
      * apply IH. right; left. exists cur. split; [reflexivity|exists l2; reflexivity].
    + simpl in Hpc. injection Hpc as -> ->.
      destruct (is_leader y).
      * destruct cur as [|x xs].
        -- apply IH. right; right. exists ys, l2; reflexivity.
        -- destruct (IH [y]) as (chunk & Hin & Hadj).
           { right; right. exists ys, l2; reflexivity. }
           exists chunk. split; [right; exact Hin|exact Hadj].
      * apply IH. right; right. exists ys, l2; reflexivity.
Qed.

End SegmentComposition.

(** ** 2. Flat-L2 Request-Site Binding Bi-Equivalence *)

Section FlatRequestBinding.

Variables CoreState EnvState Addr Width Val Occ : Type.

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

(** Flat-L2 architecture decomposition:
    1. Pure ISA decoding/address phase emits a [MemRequest] from [CoreState],
       without inspecting [EnvState];
    2. Shared XDP environment resolves the [MemRequest] against [EnvState] at
       the defining request site ([xdp/runtime.rs]);
    3. ISA retirement phase consumes the bound read value (for reads) or commit
       acknowledgement (for writes) and updates [CoreState]. *)
Variable isa_request : CoreState -> MemRequest.
Variable env_resolve : MemRequest -> EnvState -> EnvResolution.
Variable isa_retire : CoreState -> option Val -> FlatOutcome.

(** Eager environment-coupled single-step semantics (reference model). *)
Inductive EagerStep : (CoreState * EnvState) -> list Occ -> Outcome -> (CoreState * EnvState) -> Prop :=
| EagerOk c e rv ev_env e' c' ev_isa :
    env_resolve (isa_request c) e = EnvOk rv ev_env e' ->
    isa_retire c rv = FlatContinue c' ev_isa ->
    EagerStep (c, e) (ev_env ++ ev_isa) OutRunning (c', e')
| EagerEnvFault c e code off w ev_env :
    env_resolve (isa_request c) e = EnvFault code off w ev_env ->
    EagerStep (c, e) ev_env (OutFault code off w) (c, e)
| EagerIsaFault c e rv ev_env e' code off w ev_isa :
    env_resolve (isa_request c) e = EnvOk rv ev_env e' ->
    isa_retire c rv = FlatFault code off w ev_isa ->
    EagerStep (c, e) (ev_env ++ ev_isa) (OutFault code off w) (c, e').

(** Flat-L2 decoupled semantics: first run ISA symbolically with an
    unconstrained flat placeholder value [v_flat], then bind [v_flat] at the
    defining request site via [env_resolve] (modeling [DefineConst] at request
    point in [local_native/replay.rs] + [xdp/runtime.rs]). *)
Inductive FlatBoundStep : (CoreState * EnvState) -> list Occ -> Outcome -> (CoreState * EnvState) -> Prop :=
| FlatBoundOk c e req rv ev_env e' c' ev_isa :
    isa_request c = req ->
    (exists v_flat, v_flat = rv /\ isa_retire c v_flat = FlatContinue c' ev_isa) ->
    env_resolve req e = EnvOk rv ev_env e' ->
    FlatBoundStep (c, e) (ev_env ++ ev_isa) OutRunning (c', e')
| FlatBoundEnvFault c e req code off w ev_env :
    isa_request c = req ->
    env_resolve req e = EnvFault code off w ev_env ->
    FlatBoundStep (c, e) ev_env (OutFault code off w) (c, e)
| FlatBoundIsaFault c e req rv ev_env e' code off w ev_isa :
    isa_request c = req ->
    (exists v_flat, v_flat = rv /\ isa_retire c v_flat = FlatFault code off w ev_isa) ->
    env_resolve req e = EnvOk rv ev_env e' ->
    FlatBoundStep (c, e) (ev_env ++ ev_isa) (OutFault code off w) (c, e').

(** Theorem 1.2: Flat-L2 execution with request-site binding is bi-equivalent
    to eager environment-coupled execution, preserving values, store commits,
    event order, and exact fault prefixes. *)
Theorem flat_request_binding_iff s ev out s' :
  FlatBoundStep s ev out s' <-> EagerStep s ev out s'.
Proof.
  split; intro H.
  - inversion H as [c e req rv ev_env e' c' ev_isa Hreq Hret Henv
                   |c e req code off w ev_env Hreq Henv
                   |c e req rv ev_env e' code off w ev_isa Hreq Hret Henv]; subst.
    + destruct Hret as (v_flat & -> & Hret). eapply EagerOk; eauto.
    + eapply EagerEnvFault; eauto.
    + destruct Hret as (v_flat & -> & Hret). eapply EagerIsaFault; eauto.
  - inversion H as [c e rv ev_env e' c' ev_isa Henv Hret
                   |c e code off w ev_env Henv
                   |c e rv ev_env e' code off w ev_isa Henv Hret]; subst.
    + eapply FlatBoundOk; eauto.
    + eapply FlatBoundEnvFault; eauto.
    + eapply FlatBoundIsaFault; eauto.
Qed.

End FlatRequestBinding.

(** ** 3. Guarded Block-Entry Specialization & Lazy Unspecialized Fallback *)

Section GuardedSpecialization.
Context (A : SailArch).

Let State := ArchState A.
Let Choice := ArchChoice A.
Let Res := StepResult State (ArchPayload A) (ArchProvenance A).

(** A local compiled step relation with an explicit entry precondition
    ([rel_guard] modeling [aligned_regs], [clean_dirty_mask], [parent]-chain,
    and [Profile]/[same_lets] checks). *)
Record GuardedStepRelation : Type := mkGuardedRel {
  rel_guard : State -> Prop;
  rel_guard_dec : State -> bool;
  rel_guard_dec_sound : forall s, rel_guard_dec s = true -> rel_guard s;
  rel_step : State -> Choice -> Res;
  rel_sound_under_guard : forall s c, rel_guard s -> rel_step s c = step A s c;
}.

(** Unspecialized single-step fallback ([NativeRelation::compile] cached in
    [Bodies.fallback], carrying no entry restriction and injecting no spurious
    [FactorChoice] into block [factors]). *)
Record FallbackSingleStep : Type := mkFallback {
  fb_step : State -> Choice -> Res;
  fb_exact : forall s c, fb_step s c = step A s c;
}.

Definition dispatch_guarded_or_fallback
    (R : GuardedStepRelation) (F : FallbackSingleStep)
    (s : State) (c : Choice) : Res :=
  if rel_guard_dec R s then rel_step R s c else fb_step F s c.

(** Theorem 1.3: Guarded block-entry specialization with lazy unspecialized
    single-step fallback is unconditionally exact for every concrete state
    (whether the entry guard holds, fails, or is conservatively undecided by
    the solver). *)
Theorem guarded_or_fallback_exact (R : GuardedStepRelation) (F : FallbackSingleStep) s c :
  dispatch_guarded_or_fallback R F s c = step A s c.
Proof.
  unfold dispatch_guarded_or_fallback.
  destruct (rel_guard_dec R s) eqn:Hg.
  - apply (rel_sound_under_guard R s c).
    now apply (rel_guard_dec_sound R).
  - apply (fb_exact F).
Qed.

(** Arrival-time specialization check composition: combining [aligned_regs],
    [clean_dirty_mask], [parent]-continuity, and [Profile]/[same_lets] via
    Boolean conjunction is sound whenever each individual decider is sound. *)
Lemma combined_guard_dec_sound
    (P1 P2 P3 P4 : State -> Prop)
    (d1 d2 d3 d4 : State -> bool)
    (H1 : forall s, d1 s = true -> P1 s)
    (H2 : forall s, d2 s = true -> P2 s)
    (H3 : forall s, d3 s = true -> P3 s)
    (H4 : forall s, d4 s = true -> P4 s)
    s :
  (d1 s && d2 s && d3 s && d4 s = true) ->
  P1 s /\ P2 s /\ P3 s /\ P4 s.
Proof.
  rewrite !Bool.andb_true_iff.
  intros [[[Hd1 Hd2] Hd3] Hd4].
  repeat split; auto.
Qed.

End GuardedSpecialization.

(** ** 4. I7 No-Miss Backward Demand Soundness *)

Section BackwardDemand.

Variables Coord Val Out : Type.

Definition AgreeOn (D : Coord -> Prop) (s1 s2 : Coord -> Val) : Prop :=
  forall x, D x -> s1 x = s2 x.

Definition DependsOnlyOn (f : (Coord -> Val) -> Out) (D : Coord -> Prop) : Prop :=
  forall s1 s2, AgreeOn D s1 s2 -> f s1 = f s2.

(** Theorem 1.4 (I7 No-Miss Demand): Any over-approximation [D_over] of the
    true dependency set [D_true] preserves exact evaluation (minimality is NOT
    required for Stage 1 soundness or completeness). *)
Theorem demand_no_miss_sound f (D_true D_over : Coord -> Prop) :
  DependsOnlyOn f D_true ->
  (forall x, D_true x -> D_over x) ->
  DependsOnlyOn f D_over.
Proof.
  intros Hdep Hsub s1 s2 Hagree.
  apply Hdep. intros x Hx. apply Hagree. now apply Hsub.
Qed.

(** Composition of sound backward demands across two consecutive steps. *)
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

End BackwardDemand.

End LocalStep.
