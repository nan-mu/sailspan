(** * Pillar 3: Forest Scope Ownership, Observation Tree Decoding, Widening & Targets ([ObservationDecode])

    Mechanizes Pillar 3 of Sailspan Stage 1 (aligned with Dots #1646 & #1650):
    1. [ForestScope] ownership & [matching_cases] foreign-forest rejection
       ([src/whole_model/inference/forest.rs]);
    2. Observation tree decoding [B_P] with predecessor-chain preservation,
       occurrence indexing by [(ObservationSite, history)], and invariance
       under leaf-list permutation;
    3. Static [sites::register] abstract-word widening over-approximation AND
       exact [changed |= word.definition.is_some()] fixed-point soundness
       ([src/whole_model/inference/sites.rs], Dots #1650 Q2.6 & audit fix);
    4. Dynamic indirect jump ([auipc-jalr], [exit.target = None]) validation
       via resolved post-arrival [xdp_pc], native exit disposition, and
       preserved observation history ([src/whole_model/inference/history.rs]);
    5. Conservative [Targets::collect] pending attachment to all structurally
       reachable [ObservationSite]s and fallback to [unclassified] whenever
       the CFG is open/incomplete.

    Zero custom axioms; compiles cleanly under Rocq 9.2 [Stdlib]. *)

From Stdlib Require Import List Bool Arith NArith Lia.
From SailspanStage1 Require Import SailStep LocalStep ForwardForest.
Import ListNotations.
Import SailStep.
Import LocalStep.
Import ForwardForest.

Module ObservationDecode.

(** ** 1. Forest Scope Ownership ([ForestScope] & [matching_cases]) *)

Record ScopedCase (Payload : Type) : Type := mkScopedCase {
  case_scope : nat;
  case_leaf_id : nat;
  case_payload : Payload;
}.

Arguments mkScopedCase {Payload} _ _ _.
Arguments case_scope {Payload} _.
Arguments case_leaf_id {Payload} _.
Arguments case_payload {Payload} _.

Definition matching_cases {P : Type} (scope : nat) (cases : list (ScopedCase P))
    : list (ScopedCase P) :=
  filter (fun c => Nat.eqb (case_scope c) scope) cases.

(** Theorem 3.1 (Forest Scope Ownership):
    [matching_cases scope cases] accepts a case iff it belongs to [cases] and
    has [case_scope = scope]; foreign forest references are always rejected. *)
Theorem scope_ownership_sound {P : Type} scope (cases : list (ScopedCase P)) c :
  In c (matching_cases scope cases) <-> In c cases /\ case_scope c = scope.
Proof.
  unfold matching_cases.
  rewrite filter_In, Nat.eqb_eq. reflexivity.
Qed.

Corollary foreign_scope_rejected {P : Type} scope1 scope2 (cases : list (ScopedCase P)) c :
  scope1 <> scope2 ->
  case_scope c = scope2 ->
  ~ In c (matching_cases scope1 cases).
Proof.
  intros Hneq Hsc Hin.
  apply scope_ownership_sound in Hin as [_ Heq].
  congruence.
Qed.

(** ** 2. Occurrence Indexing by [(ObservationSite, history)] & Tree Decoding [B_P] *)

Section Decoding.
Context (A : SailArch).

Let Input := ArchInput A.
Let State := ArchState A.
Let Occ := Occurrence (ArchPayload A) (ArchProvenance A).
Let Hist := JointHistory (ArchPayload A) (ArchProvenance A).

(** Indexed occurrence record coupling an occurrence with its exact preceding
    occurrence list (modeling occurrence indexing by [(site, history)]). *)
Record IndexedOcc : Type := mkIndexedOcc {
  iocc_prefix : list Occ;
  iocc_occ : Occ;
}.

Fixpoint index_events (prefix : list Occ) (ev : list Occ) : list IndexedOcc :=
  match ev with
  | [] => []
  | o :: rest => mkIndexedOcc prefix o :: index_events (prefix ++ [o]) rest
  end.

Lemma index_events_map_occ prefix ev :
  map iocc_occ (index_events prefix ev) = ev.
Proof.
  revert prefix. induction ev as [|o rest IH]; intro prefix; simpl.
  - reflexivity.
  - f_equal. apply IH.
Qed.

Lemma index_events_prefix_sound prefix ev :
  forall io, In io (index_events prefix ev) ->
    exists mid post, prefix ++ ev = iocc_prefix io ++ iocc_occ io :: post /\
                     iocc_prefix io = prefix ++ mid.
Proof.
  revert prefix. induction ev as [|o rest IH]; intros prefix io Hin; simpl in Hin.
  - contradiction.
  - destruct Hin as [<- | Hin]; simpl.
    + exists [], rest. split; [reflexivity | now rewrite app_nil_r].
    + destruct (IH (prefix ++ [o]) io Hin) as (mid & post & Heq & Hpre).
      exists (o :: mid), post. split.
      * rewrite <- app_assoc in Heq. exact Heq.
      * rewrite Hpre, <- app_assoc. reflexivity.
Qed.

(** Theorem 3.2 (Occurrence Indexing Reconstructs Exact Event Order):
    Indexing an event trace from [[] ] preserves every occurrence's site,
    payload, provenance, and exact relative order. *)
Theorem occurrence_index_reconstructs_events ev :
  map iocc_occ (index_events [] ev) = ev.
Proof.
  apply index_events_map_occ.
Qed.

(** Filtering indexed occurrences for a specific static [ObservationSite]. *)
Definition site_indexed_occurrences (site : ObservationSite) (ev : list Occ)
    : list IndexedOcc :=
  filter (fun io => site_eqb (occ_site (iocc_occ io)) site) (index_events [] ev).

Lemma site_indexed_occurrences_sound site ev io :
  In io (site_indexed_occurrences site ev) ->
  occ_site (iocc_occ io) = site /\
  exists post, ev = iocc_prefix io ++ iocc_occ io :: post.
Proof.
  unfold site_indexed_occurrences.
  rewrite filter_In, site_eqb_eq.
  intros [Hin Hsite].
  split; [exact Hsite|].
  destruct (index_events_prefix_sound [] ev io Hin) as (_ & post & Heq & _).
  exists post. exact Heq.
Qed.

(** Decoded Stage-1 observable behavior [B_P] extracted from an [ExplorerState]
    (representing the terminal cases of the observation forest). *)
Definition B_P (st : ExplorerState A) (u : Input) (h : Hist) : Prop :=
  legal_input A u /\
  exists lf,
    In lf (exp_leaves A st) /\
    node_guard A lf u /\
    mkHistory (node_events A lf u) (node_outcome A lf u) = h.

(** Theorem 3.3 (Leaf-Order Independence):
    Because relative event order is carried by each leaf's predecessor-built
    [node_events], reordering [exp_leaves] leaves [B_P] completely unchanged. *)
Theorem decode_order_invariant st1 st2 u h :
  (forall lf, In lf (exp_leaves A st1) <-> In lf (exp_leaves A st2)) ->
  B_P st1 u h <-> B_P st2 u h.
Proof.
  intro Heq. unfold B_P.
  split; intros [Hleg (lf & Hlf & Hg & Hh)];
    split; try exact Hleg; exists lf; repeat split; try assumption;
    now apply Heq.
Qed.

(** Theorem 3.4 (Predecessor-Chain Monotonicity on Decoded Leaves):
    Every non-root leaf witnessing [B_P st u h] has its parent recorded in
    [exp_nodes st] with an implied path constraint and an exact event prefix. *)
Theorem decode_preserves_parent_prefix
    (R_at : N -> GuardedStepRelation A) (F_fb : FallbackSingleStep A)
    st lf pid u :
  ForwardRun A R_at F_fb (init_explorer A) st ->
  In lf (exp_leaves A st) ->
  node_parent A lf = Some pid ->
  legal_input A u ->
  node_guard A lf u ->
  exists p,
    In p (exp_nodes A st) /\
    node_id A p = pid /\
    node_depth A lf = S (node_depth A p) /\
    node_guard A p u /\
    exists ev_step, node_events A lf u = node_events A p u ++ ev_step.
Proof.
  intros Hrun Hlf Hpar Hleg Hg.
  destruct (forward_invariants A R_at F_fb st Hrun) as (_ & _ & Hlin & Hpc & _).
  pose proof (Hlin lf Hlf) as Hnd.
  destruct (Hpc lf pid Hnd Hpar) as (p & Hp & Hid & Hdep & Hext).
  destruct (Hext u Hleg Hg) as (Hpg & ev_step & Hev).
  exists p. repeat split; try assumption. exists ev_step; exact Hev.
Qed.

End Decoding.

(** ** 3. Static [sites::register] Widening & [definition] Drop Propagation *)

(** Abstract register word matching [src/whole_model/inference/sites.rs]:
    - [aw_values = Some vs]: exact finite candidate values ([|vs| <= cap]);
    - [aw_values = None]: widened Top (all concrete values admitted);
    - [aw_def]: optional exact defining expression attached to the word. *)
Record AbstractWord : Type := mkAbstractWord {
  aw_values : option (list N);
  aw_def : option N;
}.

Definition gamma_word (w : AbstractWord) (v : N) : Prop :=
  match aw_values w with
  | None => True
  | Some vs => In v vs
  end.

Definition mem_N (x : N) (xs : list N) : bool :=
  existsb (N.eqb x) xs.

Lemma mem_N_true x xs : mem_N x xs = true <-> In x xs.
Proof.
  unfold mem_N. rewrite existsb_exists.
  split.
  - intros (y & Hy & Heq). apply N.eqb_eq in Heq. subst. exact Hy.
  - intro Hin. exists x. split; [exact Hin | apply N.eqb_refl].
Qed.

Fixpoint dedup_add (xs acc : list N) : list N * bool :=
  match xs with
  | [] => (acc, false)
  | x :: rest =>
      if mem_N x acc then dedup_add rest acc
      else
        let '(acc', _) := dedup_add rest (x :: acc) in
        (acc', true)
  end.

Lemma dedup_add_preserves xs acc v :
  In v acc \/ In v xs -> In v (fst (dedup_add xs acc)).
Proof.
  revert acc. induction xs as [|x rest IH]; intros acc [Hacc | Hxs]; simpl.
  - exact Hacc.
  - contradiction.
  - destruct (mem_N x acc) eqn:Hm.
    + apply IH. left. exact Hacc.
    + specialize (IH (x :: acc) (or_introl (or_intror Hacc))).
      destruct (dedup_add rest (x :: acc)) as [acc' ch]; exact IH.
  - destruct Hxs as [-> | Hrest].
    + destruct (mem_N v acc) eqn:Hm.
      * apply mem_N_true in Hm. apply IH. left. exact Hm.
      * specialize (IH (v :: acc) (or_introl (or_introl eq_refl))).
        destruct (dedup_add rest (v :: acc)) as [acc' ch]; exact IH.
    + destruct (mem_N x acc) eqn:Hm.
      * apply IH. right. exact Hrest.
      * specialize (IH (x :: acc) (or_intror Hrest)).
        destruct (dedup_add rest (x :: acc)) as [acc' ch]; exact IH.
Qed.

Lemma dedup_add_unchanged xs acc :
  snd (dedup_add xs acc) = false -> fst (dedup_add xs acc) = acc.
Proof.
  revert acc. induction xs as [|x rest IH]; intro acc; simpl.
  - reflexivity.
  - destruct (mem_N x acc).
    + apply IH.
    + destruct (dedup_add rest (x :: acc)) as [acc' ch]; simpl. intro H; discriminate.
Qed.

Definition option_eqb_N (a b : option N) : bool :=
  match a, b with
  | None, None => true
  | Some x, Some y => N.eqb x y
  | _, _ => false
  end.

Lemma option_eqb_N_eq a b : option_eqb_N a b = true <-> a = b.
Proof.
  destruct a as [x|], b as [y|]; simpl; split; intro H;
    try reflexivity; try discriminate.
  - apply N.eqb_eq in H; congruence.
  - injection H as ->; apply N.eqb_refl.
Qed.

Definition is_some_N (o : option N) : bool :=
  match o with Some _ => true | None => false end.

(** Exact model of [sites::register] edge join with cap [MAX_EXACT_PER_EDGE = 8]
    and Dots #1650 fix [changed |= word.definition.is_some()] on definition drop. *)
Definition join_word (w1 w2 : AbstractWord) (cap : nat) : AbstractWord * bool :=
  match aw_values w1, aw_values w2 with
  | None, _ =>
      let def_changed := is_some_N (aw_def w1) in
      (mkAbstractWord None None, def_changed)
  | Some _, None =>
      (mkAbstractWord None None, true)
  | Some vs1, Some vs2 =>
      let '(merged, vals_changed) := dedup_add vs2 vs1 in
      if Nat.ltb cap (length merged) then
        (* Widening to Top drops exact [definition]; [changed] is unconditionally [true]
           because [aw_values] changed from [Some _] to [None]. *)
        (mkAbstractWord None None, true)
      else
        let new_def :=
          if option_eqb_N (aw_def w1) (aw_def w2) then aw_def w1 else None in
        let def_changed :=
          negb (option_eqb_N (aw_def w1) new_def) in
        (mkAbstractWord (Some merged) new_def, vals_changed || def_changed)
  end.

(** Theorem 3.5 (Static Widening Over-Approximation):
    Joining/widening two abstract words at any cap (including [cap = 8]) never
    drops any concrete candidate value from either input. *)
Theorem sites_widening_overapproximates w1 w2 cap v :
  (gamma_word w1 v \/ gamma_word w2 v) ->
  gamma_word (fst (join_word w1 w2 cap)) v.
Proof.
  unfold join_word, gamma_word.
  destruct (aw_values w1) as [vs1|] eqn:Hv1;
  destruct (aw_values w2) as [vs2|] eqn:Hv2; simpl; intros [H1 | H2]; try exact I.
  - destruct (dedup_add vs2 vs1) as [merged ch] eqn:Hd.
    destruct (Nat.ltb cap (length merged)); simpl; [exact I|].
    pose proof (dedup_add_preserves vs2 vs1 v (or_introl H1)) as Hmem.
    rewrite Hd in Hmem. exact Hmem.
  - destruct (dedup_add vs2 vs1) as [merged ch] eqn:Hd.
    destruct (Nat.ltb cap (length merged)); simpl; [exact I|].
    pose proof (dedup_add_preserves vs2 vs1 v (or_intror H2)) as Hmem.
    rewrite Hd in Hmem. exact Hmem.
Qed.

(** Theorem 3.6 (Fixed-Point [changed] Flag Soundness — Dots #1650 Audit Fix):
    Whenever [join_word w1 w2 cap] reports [changed = false], the resulting
    [AbstractWord] (BOTH [aw_values] AND [aw_def]) is strictly equal to [w1].
    In particular, dropping [aw_def] from [Some _] to [None] ALWAYS forces
    [changed = true], preventing premature worklist termination. *)
Theorem sites_widening_change_flag_sound w1 w2 cap :
  snd (join_word w1 w2 cap) = false ->
  fst (join_word w1 w2 cap) = w1.
Proof.
  destruct w1 as [v1 d1], w2 as [v2 d2].
  unfold join_word; simpl.
  destruct v1 as [vs1|]; destruct v2 as [vs2|]; simpl.
  - destruct (dedup_add vs2 vs1) as [merged ch] eqn:Hd.
    destruct (Nat.ltb cap (length merged)); simpl; [intro H; discriminate|].
    rewrite Bool.orb_false_iff, Bool.negb_false_iff, option_eqb_N_eq.
    intros [Hch Hdef].
    pose proof (dedup_add_unchanged vs2 vs1) as Hunch.
    rewrite Hd in Hunch; simpl in Hunch.
    rewrite (Hunch Hch), <- Hdef. reflexivity.
  - intro H; discriminate.
  - destruct d1; simpl; [intro H; discriminate | reflexivity].
  - destruct d1; simpl; [intro H; discriminate | reflexivity].
Qed.

(** ** 4. Dynamic Indirect Jump Validation ([auipc-jalr], [exit.target = None]) *)

(** Arrival state snapshot inspected by [history.rs] when a CFG exit has
    [exit.target = None] (symbolic indirect jump). *)
Record IndirectJumpArrival (Payload Provenance : Type) : Type := mkIndirectArrival {
  ij_static_target : option N;
  ij_post_xdp_pc : option N;
  ij_disposition : N;          (* [0] = normal native exit; non-zero = fault/finish *)
  ij_hist_before : list (Occurrence Payload Provenance);
  ij_hist_after : list (Occurrence Payload Provenance);
}.

Arguments ij_static_target {Payload Provenance} _.
Arguments ij_post_xdp_pc {Payload Provenance} _.
Arguments ij_disposition {Payload Provenance} _.
Arguments ij_hist_before {Payload Provenance} _.
Arguments ij_hist_after {Payload Provenance} _.

Definition validate_indirect_jump {P R : Type}
    (arr : IndirectJumpArrival P R) (expected_pc : N) : Prop :=
  ij_static_target arr = None /\
  ij_post_xdp_pc arr = Some expected_pc /\
  ij_disposition arr = 0%N /\
  ij_hist_after arr = ij_hist_before arr.

(** Theorem 3.7 (Dynamic Indirect Jump Validation Soundness):
    If [validate_indirect_jump arr expected_pc] holds, then the concrete target
    PC is uniquely [expected_pc], the exit disposition is normal ([0]), and
    the observation history across the indirect jump is preserved verbatim. *)
Theorem dynamic_indirect_jump_sound {P R : Type}
    (arr : IndirectJumpArrival P R) expected_pc resolved_pc :
  validate_indirect_jump arr expected_pc ->
  ij_post_xdp_pc arr = Some resolved_pc ->
  resolved_pc = expected_pc /\
  ij_disposition arr = 0%N /\
  ij_hist_after arr = ij_hist_before arr.
Proof.
  intros (_ & Hpc & Hdisp & Hhist) Hres.
  rewrite Hpc in Hres. injection Hres as ->.
  auto.
Qed.

(** ** 5. Conservative [Targets::collect] Pending Attachment *)

Section TargetsCollect.
Context (A : SailArch).

Let State := ArchState A.
Let Occ := Occurrence (ArchPayload A) (ArchProvenance A).
Let Hist := JointHistory (ArchPayload A) (ArchProvenance A).

(** Static CFG reachability relation [cfg_reaches pc site] plus a boolean flag
    [cfg_open] recording whether any CFG node/edge is unresolved/incomplete. *)
Variable cfg_open : bool.
Variable cfg_reaches : N -> ObservationSite -> bool.

(** Attachment predicate modeling [Targets::collect] in [inference/targets.rs]:
    when [cfg_open = true], every pending frontier attaches to every site via
    [unclassified]; otherwise it attaches to every structurally reachable site. *)
Definition pending_attached_to_site (pf : PendingFrontier A) (u : ArchInput A) (site : ObservationSite) : bool :=
  if cfg_open then true
  else cfg_reaches (pc_of A (pend_state A pf u)) site.

(** Structural soundness hypothesis of closed static CFG reachability:
    when [cfg_open = false], any observation occurrence emitted along a finite
    concrete execution from state [s] has its [occ_site] marked reachable from
    [pc_of A s]. *)
Definition ClosedCfgOverapproximates : Prop :=
  cfg_open = false ->
  forall n s h s_end occ,
    ExecPrefix A n s h s_end ->
    In occ (hist_events h) ->
    cfg_reaches (pc_of A s) (occ_site occ) = true.

(** Theorem 3.8 (Conservative Pending Attachment):
    Under [ClosedCfgOverapproximates], for EVERY [PendingFrontier pf] and EVERY
    concrete execution continuing from [pend_state pf u] that emits an
    occurrence [occ], [pending_attached_to_site] is guaranteed to return [true]
    (either via [cfg_reaches] or via [cfg_open = true] / [unclassified]). *)
Theorem targets_collect_conservative :
  ClosedCfgOverapproximates ->
  forall pf u n h_rem s_end occ,
    ExecPrefix A n (pend_state A pf u) h_rem s_end ->
    In occ (hist_events h_rem) ->
    pending_attached_to_site pf u (occ_site occ) = true.
Proof.
  intros Hcfg pf u n h_rem s_end occ Hexec Hocc.
  unfold pending_attached_to_site.
  destruct cfg_open eqn:Hopen.
  - reflexivity.
  - eapply Hcfg; eauto.
Qed.

(** Corollary 3.9: If no pending frontier in [exp_pending st] attaches to [site]
    on input [u] (and [cfg_open = false]), then NO retained pending frontier
    can reach a concrete occurrence at [site] from its saved state. *)
Corollary unattached_site_has_no_pending_future st u site :
  ClosedCfgOverapproximates ->
  (forall pf, In pf (exp_pending A st) ->
     pend_guard A pf u ->
     pending_attached_to_site pf u site = false) ->
  forall pf n h_rem s_end occ,
    In pf (exp_pending A st) ->
    pend_guard A pf u ->
    ExecPrefix A n (pend_state A pf u) h_rem s_end ->
    In occ (hist_events h_rem) ->
    occ_site occ <> site.
Proof.
  intros Hcfg Hnone pf n h_rem s_end occ Hpf Hg Hexec Hocc Heq.
  pose proof (targets_collect_conservative Hcfg pf u n h_rem s_end occ Hexec Hocc) as Ht.
  rewrite Heq in Ht.
  rewrite (Hnone pf Hpf Hg) in Ht.
  discriminate.
Qed.

End TargetsCollect.

End ObservationDecode.
