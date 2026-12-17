(** * Stage 1 Parameterized Architectural Semantics ([SailStep])

    Defines the architecture-parameterized concrete transition system shared by
    both eBPF and RV32 under Sailspan Route B, together with:
    - Joint observable histories (occurrences, payloads, provenance, relative
      order, and terminal/fault/running outcome coupled in one witness),
    - Finite-prefix and complete concrete native execution semantics [O_P(u)],
    - Non-vacuous bounded termination ([TerminatingOn u] requiring both
      existence of a terminal trace within [bound] steps and termination of
      all executions of length [>= bound]),
    - Concrete eBPF and RV32 state-schema instantiations.

    Zero custom axioms; compiles cleanly under Rocq 9.2 [Stdlib]. *)

From Stdlib Require Import List Bool Arith NArith ZArith Lia.
Import ListNotations.

Module SailStep.

(** Static observation coordinate corresponding to [ObservationKey] in
    [src/whole_model/observation.rs]. *)
Record ObservationSite : Type := mkSite {
  site_pc : N;
  site_ordinal : nat;
  site_kind : N;
}.

Definition site_eqb (a b : ObservationSite) : bool :=
  N.eqb (site_pc a) (site_pc b) &&
  Nat.eqb (site_ordinal a) (site_ordinal b) &&
  N.eqb (site_kind a) (site_kind b).

Lemma site_eqb_eq a b : site_eqb a b = true <-> a = b.
Proof.
  destruct a as [pa oa ka], b as [pb ob kb].
  unfold site_eqb; simpl.
  rewrite !Bool.andb_true_iff, !N.eqb_eq, Nat.eqb_eq.
  split.
  - intros [[-> ->] ->]. reflexivity.
  - intro H; inversion H; auto.
Qed.

Lemma site_eq_dec (a b : ObservationSite) : {a = b} + {a <> b}.
Proof.
  destruct (site_eqb a b) eqn:Heq.
  - left. now apply site_eqb_eq.
  - right. intro H. apply site_eqb_eq in H. congruence.
Defined.

(** Terminal or running execution outcome. *)
Inductive Outcome : Type :=
| OutRunning : Outcome
| OutFinish (action : N) : Outcome
| OutFault (code offset width : N) : Outcome.

Definition is_terminal (o : Outcome) : bool :=
  match o with
  | OutRunning => false
  | OutFinish _ => true
  | OutFault _ _ _ => true
  end.

(** A single observable occurrence couples its static site, payload value,
    and provenance witness in one record (never independent per-field witnesses). *)
Record Occurrence (Payload Provenance : Type) : Type := mkOccurrence {
  occ_site : ObservationSite;
  occ_payload : Payload;
  occ_provenance : Provenance;
}.

Arguments mkOccurrence {Payload Provenance} _ _ _.
Arguments occ_site {Payload Provenance} _.
Arguments occ_payload {Payload Provenance} _.
Arguments occ_provenance {Payload Provenance} _.

(** Joint observable history along a single concrete execution path. *)
Record JointHistory (Payload Provenance : Type) : Type := mkHistory {
  hist_events : list (Occurrence Payload Provenance);
  hist_outcome : Outcome;
}.

Arguments mkHistory {Payload Provenance} _ _.
Arguments hist_events {Payload Provenance} _.
Arguments hist_outcome {Payload Provenance} _.

Definition empty_history {Payload Provenance : Type} : JointHistory Payload Provenance :=
  mkHistory [] OutRunning.

Definition append_events {Payload Provenance : Type}
    (ev : list (Occurrence Payload Provenance))
    (h : JointHistory Payload Provenance)
    : JointHistory Payload Provenance :=
  mkHistory (ev ++ hist_events h) (hist_outcome h).

Lemma append_events_nil {P R : Type} (h : JointHistory P R) :
  append_events [] h = h.
Proof. destruct h; reflexivity. Qed.

Lemma append_events_assoc {P R : Type}
    (e1 e2 : list (Occurrence P R)) (h : JointHistory P R) :
  append_events (e1 ++ e2) h = append_events e1 (append_events e2 h).
Proof. destruct h; unfold append_events; simpl. now rewrite app_assoc. Qed.

(** Outcome of executing a single concrete Sail + XDP environment step. *)
Inductive StepResult (State Payload Provenance : Type) : Type :=
| StepNormal (ev : list (Occurrence Payload Provenance)) (next : State)
| StepFinish (ev : list (Occurrence Payload Provenance)) (action : N) (final_state : State)
| StepFault (ev : list (Occurrence Payload Provenance)) (code offset width : N) (committed : State)
| StepUnsupported (reason : N).

Arguments StepNormal {State Payload Provenance} _ _.
Arguments StepFinish {State Payload Provenance} _ _ _.
Arguments StepFault {State Payload Provenance} _ _ _ _ _.
Arguments StepUnsupported {State Payload Provenance} _.

(** Parameterized architectural interface covering both eBPF and RV32. *)
Record SailArch : Type := mkSailArch {
  ArchInput : Type;
  ArchState : Type;
  ArchChoice : Type;
  ArchPayload : Type;
  ArchProvenance : Type;
  ArchLets : Type;
  legal_input : ArchInput -> Prop;
  init_state : ArchInput -> ArchState;
  pc_of : ArchState -> N;
  lets_of : ArchState -> ArchLets;
  step : ArchState -> ArchChoice -> StepResult ArchState ArchPayload ArchProvenance;
  (** Immutable Sail [let] bindings (e.g., [sys_pmp_count]) never change across
      any concrete step. *)
  step_preserves_lets :
    forall s c,
      match step s c with
      | StepNormal _ s' => lets_of s' = lets_of s
      | StepFinish _ _ s' => lets_of s' = lets_of s
      | StepFault _ _ _ _ s' => lets_of s' = lets_of s
      | StepUnsupported _ => True
      end;
}.

Section Semantics.
Context (A : SailArch).

Let Input := ArchInput A.
Let State := ArchState A.
Let Choice := ArchChoice A.
Let Occ := Occurrence (ArchPayload A) (ArchProvenance A).
Let Hist := JointHistory (ArchPayload A) (ArchProvenance A).

(** Multi-step concrete execution trace of at most [n] steps from state [s].
    Captures exact ordered events, final state, and whether the execution
    terminated normally, faulted (preserving the exact pre-fault event prefix),
    or is still running after [n] steps. [StepUnsupported] never produces a
    terminal [ExecPrefix] trace. *)
Inductive ExecPrefix : nat -> State -> Hist -> State -> Prop :=
| ExecZero s :
    ExecPrefix 0 s empty_history s
| ExecNormal n s c ev s1 h2 s2 :
    step A s c = StepNormal ev s1 ->
    ExecPrefix n s1 h2 s2 ->
    ExecPrefix (S n) s (append_events ev h2) s2
| ExecFinish n s c ev act s1 :
    step A s c = StepFinish ev act s1 ->
    ExecPrefix (S n) s (mkHistory ev (OutFinish act)) s1
| ExecFault n s c ev code off w s1 :
    step A s c = StepFault ev code off w s1 ->
    ExecPrefix (S n) s (mkHistory ev (OutFault code off w)) s1.

(** [ExecNormalSteps k s ev s'] executes *exactly* [k] normal steps (never halting
    early) and ends still running, used for straight-line segment composition. *)
Inductive ExecNormalSteps : nat -> State -> list Occ -> State -> Prop :=
| NormalZero s :
    ExecNormalSteps 0 s [] s
| NormalStep k s c ev1 s1 ev2 s2 :
    step A s c = StepNormal ev1 s1 ->
    ExecNormalSteps k s1 ev2 s2 ->
    ExecNormalSteps (S k) s (ev1 ++ ev2) s2.

Lemma exec_normal_steps_trans k1 k2 s0 e1 s1 e2 s2 :
  ExecNormalSteps k1 s0 e1 s1 ->
  ExecNormalSteps k2 s1 e2 s2 ->
  ExecNormalSteps (k1 + k2) s0 (e1 ++ e2) s2.
Proof.
  intros H1 H2. induction H1.
  - simpl. exact H2.
  - simpl. rewrite <- app_assoc. econstructor; eauto.
Qed.

Lemma exec_normal_then_prefix k n s0 e1 s1 h2 s2 :
  ExecNormalSteps k s0 e1 s1 ->
  ExecPrefix n s1 h2 s2 ->
  ExecPrefix (k + n) s0 (append_events e1 h2) s2.
Proof.
  intros H1 H2. induction H1.
  - destruct h2; simpl; exact H2.
  - simpl. rewrite append_events_assoc. econstructor; eauto.
Qed.

Lemma exec_prefix_preserves_lets n s h s' :
  ExecPrefix n s h s' -> lets_of A s' = lets_of A s.
Proof.
  induction 1 as [s|n s c ev s1 h2 s2 Hs _ IH|n s c ev act s1 Hs|n s c ev code off w s1 Hs].
  - reflexivity.
  - pose proof (step_preserves_lets A s c) as Hl. rewrite Hs in Hl.
    now rewrite IH, Hl.
  - pose proof (step_preserves_lets A s c) as Hl. rewrite Hs in Hl. exact Hl.
  - pose proof (step_preserves_lets A s c) as Hl. rewrite Hs in Hl. exact Hl.
Qed.

(** Finite-prefix observable semantics from legal input [u]. *)
Definition NativePrefix (u : Input) (n : nat) (h : Hist) (s_end : State) : Prop :=
  legal_input A u /\ ExecPrefix n (init_state A u) h s_end.

(** Complete observable history [O_P(u)]: a terminal (finish or fault) joint
    history reachable in finitely many steps from legal input [u]. *)
Definition O_P (u : Input) (h : Hist) : Prop :=
  exists n s_end, NativePrefix u n h s_end /\ is_terminal (hist_outcome h) = true.

(** Non-vacuous bounded termination on legal input [u]:
    1. At least one supported terminal execution exists within [bound] steps
       (ruling out stuck / always-[StepUnsupported] vacuous satisfaction), AND
    2. Every concrete execution of length [>= bound] has already terminated. *)
Definition TerminatingOn (u : Input) : Prop :=
  exists bound : nat,
    (exists n h s_end,
       (n <= bound)%nat /\
       ExecPrefix n (init_state A u) h s_end /\
       is_terminal (hist_outcome h) = true) /\
    (forall n h s_end,
       ExecPrefix n (init_state A u) h s_end ->
       (bound <= n)%nat ->
       is_terminal (hist_outcome h) = true).

(** Non-vacuity lemma: [TerminatingOn u] on a legal input [u] guarantees that
    [O_P u] is non-empty (closing the stuck-initial-state vacuity counterexample). *)
Lemma terminating_implies_has_terminal u :
  legal_input A u ->
  TerminatingOn u ->
  exists h, O_P u h.
Proof.
  intros Hleg (bound & (n & h & s_end & _ & Hexec & Hterm) & _).
  exists h, n, s_end. split; [split; assumption | exact Hterm].
Qed.

(** Unsupported step predicate: if a state reaches [StepUnsupported],
    the inference engine must retain it as an unresolved [PendingUnsupported]
    frontier rather than silently dropping it or classifying it as a fault. *)
Definition HitsUnsupported (s : State) : Prop :=
  exists c r, step A s c = StepUnsupported r.

End Semantics.

(** ** Concrete Architecture Schema Instantiations (eBPF and RV32) *)

Record XdpMemory : Type := mkXdpMemory {
  xdp_packet : N -> N;
  xdp_len : N;
  xdp_ctx_extra : N -> N;
  xdp_stack : N -> N;
  xdp_stack_init : N -> bool;
  xdp_map_values : N -> N;
  xdp_map_keys : N -> N;
  xdp_map_present : N -> bool;
  xdp_rodata : N -> N;
  xdp_last_map_ptr : N;
  xdp_last_map_key : N;
}.

Record EbpfState : Type := mkEbpfState {
  ebpf_pc : N;
  ebpf_regs : nat -> N;
  ebpf_mem : XdpMemory;
}.

Record Rv32Hardware : Type := mkRv32Hardware {
  rv_cur_privilege : N;
  rv_mstatus_bits : N;
  rv_pmpcfg_n : nat -> N;
  rv_pma_base : N;
  rv_pma_size : N;
  rv_sys_pmp_count : N;
}.

Record Rv32State : Type := mkRv32State {
  rv_pc : N;
  rv_gprs : nat -> N;
  rv_dirty_gprs : N;
  rv_dirty_stack_top : N;
  rv_request_addr : N;
  rv_request_width : N;
  rv_request_mask : N;
  rv_hw : Rv32Hardware;
  rv_mem : XdpMemory;
}.

Definition rv32_lets (s : Rv32State) : N := rv_sys_pmp_count (rv_hw s).

End SailStep.
