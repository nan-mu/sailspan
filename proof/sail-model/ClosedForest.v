(** A Stage 1 worklist for a closed, deterministic image. Keep the complete
    arrival state as the replay input. No solver or cache is assumed sound. *)
From Stdlib Require Import List NArith.
From SailspanStage1 Require Import SailStep LocalStep ForwardForest.
From SailspanModel Require Import XdpSail SailArchBridge.
Import ListNotations SailStep LocalStep ForwardForest.

Section Build.
Context {T C : Type} (p : Image T C).
Local Abbreviation A := (fixed_arch p).
Local Abbreviation Result := (StepResult T Marker Source).

Definition direct_template :=
  mkCompiledRel A unit T tt (parameters p) (fun _ => True) (step A).

Definition direct_dispatch (abi : AbiKind) (_ : N) : ThreeWayDispatcher A unit T.
Proof.
  refine (mkThreeWay A unit T abi (fun _ => tt) (fun s => s)
    direct_template direct_template _ _
    (fun _ => true) (fun _ => true) (fun _ => false) (fun _ => true)
    (fun _ => true) (fun _ => true) (fun _ => true) _ _).
  - intros s c _ _ _. reflexivity.
  - intros s c _ _ _. reflexivity.
  - intros. repeat split.
  - intros. repeat split.
Defined.

Definition no_deferrals :=
  mkRuntimeOracle A (fun _ => False) (fun _ => False) (fun _ => False) (fun _ _ => False).

Variable abi : AbiKind.
Lemma direct_exact s :
  dispatch_at A unit T (direct_dispatch abi) s tt =
  OutcomeSpecialized A (fire p s) (mkDispatchMeta true true false).
Proof. reflexivity. Qed.

Lemma direct_resolved s res :
  fire p s = res -> ResolvedStep A unit T (direct_dispatch abi) s tt res.
Proof. intros <-. eexists. left. apply direct_exact. Qed.

Definition emitted (r : Result) :=
  match r with
  | StepNormal es _ | StepFinish es _ _ | StepFault es _ _ _ _ => es
  | StepUnsupported _ => []
  end.
Definition successor s (r : Result) :=
  match r with
  | StepNormal _ t | StepFinish _ _ t | StepFault _ _ _ _ t => t
  | StepUnsupported _ => s
  end.
Definition outcome (r : Result) :=
  match r with
  | StepFinish _ a _ => OutFinish a
  | StepFault _ k i n _ => OutFault k i n
  | _ => OutRunning
  end.

(* Each child keeps the full input guard. States, events and outcomes are
   functions of that input, even when two packets take the same PC path. *)
Definition cumulative w m :=
  wi_events A w m ++ emitted (fire p (wi_state A w m)).
Definition next_state w m :=
  successor (wi_state A w m) (fire p (wi_state A w m)).
Definition descend w :=
  mkWorkItem A (S (wi_id A w)) (Some (wi_id A w)) (wi_guard A w)
    (S (wi_depth A w)) (cumulative w) (next_state w).
Definition last_node w :=
  mkForestNode A (S (wi_id A w)) (Some (wi_id A w)) (wi_guard A w)
    (S (wi_depth A w)) (cumulative w)
    (fun m => outcome (fire p (wi_state A w m))) (next_state w).
Definition remaining w k :=
  forall m, legal_input A m -> wi_guard A w m ->
    supported (fire p) k (wi_state A w m) = true.

Lemma normal_expansion w k : remaining w (S k) ->
  ExpansionSound A unit T (direct_dispatch abi) no_deferrals w [descend w] [] [] /\
  ExpansionCovers A unit T (direct_dispatch abi) w [descend w] [] [] /\
  remaining (descend w) k.
Proof.
  intro H. split.
  - split; [|split; intros x F; contradiction].
    intros x [<-|[]]. split; [reflexivity|]. split; [reflexivity|].
    intros m L G. split; [exact G|].
    specialize (H m L G). cbn [supported] in H.
    destruct (fire p (wi_state A w m)) as [es t| | |] eqn:F; try discriminate.
    exists tt, es. cbn [descend wi_state wi_events].
    unfold next_state, cumulative. rewrite F. split; [apply direct_resolved, F|reflexivity].
  - split.
    + intros m [] L G. specialize (H m L G). cbn [supported] in H.
      rewrite direct_exact.
      destruct (fire p (wi_state A w m)) as [es t| | |] eqn:F; try discriminate.
      left. exists (descend w). split; [now left|]. split; [exact G|].
      cbn [descend wi_state wi_events]. unfold next_state, cumulative.
      rewrite F. split; reflexivity.
    + intros m L G. specialize (H m L G). cbn [supported] in H.
      cbn [descend wi_state]. unfold next_state.
      destruct (fire p (wi_state A w m)); try discriminate. exact H.
Qed.

Lemma terminal_expansion w : remaining w 0 ->
  ExpansionSound A unit T (direct_dispatch abi) no_deferrals w [] [last_node w] [] /\
  ExpansionCovers A unit T (direct_dispatch abi) w [] [last_node w] [].
Proof.
  intro H. split.
  - split; [intros x F; contradiction|]. split; [|intros x F; contradiction].
    intros x [<-|[]]. split; [reflexivity|]. split; [reflexivity|].
    intros m L G. split; [exact G|].
    specialize (H m L G). cbn [supported] in H.
    cbn [last_node node_events node_outcome node_state]. unfold next_state, cumulative.
    destruct (fire p (wi_state A w m)) as [|es a t|es f i n t|] eqn:F; try discriminate.
    + left. exists tt, es, a, t. split; [apply direct_resolved, F|]. repeat split.
    + right. exists tt, es, f, i, n, t. split; [apply direct_resolved, F|]. repeat split.
  - intros m [] L G. specialize (H m L G). cbn [supported] in H.
    rewrite direct_exact. destruct (fire p (wi_state A w m)) eqn:F; try discriminate;
      left; exists (last_node w); split; [now left| |now left|]; split; try exact G;
      cbn [last_node node_events node_outcome node_state]; unfold next_state, cumulative;
      rewrite F; repeat split.
Qed.

Fixpoint explore (n : nat) w nodes :=
  match n with
  | O => mkExplorer A [] [last_node w] [] (nodes ++ [last_node w])
  | S k => explore k (descend w) (nodes ++ [work_to_node A (descend w)])
  end.

Lemma explore_run n w nodes : remaining w n ->
  ForwardRun A unit T (direct_dispatch abi) no_deferrals
    (mkExplorer A [w] [] [] nodes) (explore n w nodes).
Proof.
  revert w nodes. induction n as [|n IH]; intros w nodes H.
  - destruct (terminal_expansion w H) as [Sound Covers].
    eapply RunStep.
    + exact (StepExpand A unit T (direct_dispatch abi) no_deferrals
              [] w [] [] [] nodes [] [last_node w] [] Sound Covers).
    + apply RunRefl.
  - destruct (normal_expansion w n H) as [Sound [Covers Next]].
    eapply RunStep.
    + exact (StepExpand A unit T (direct_dispatch abi) no_deferrals
              [] w [] [] [] nodes [descend w] [] [] Sound Covers).
    + apply IH, Next.
Qed.

Lemma explore_shape n w nodes :
  let st := explore n w nodes in
  exp_work A st = [] /\ exp_pending A st = [] /\
  exists lf, exp_leaves A st = [lf] /\ node_guard A lf = wi_guard A w.
Proof.
  revert w nodes. induction n as [|n IH]; intros w nodes.
  - split; [reflexivity|]. split; [reflexivity|]. exists (last_node w). split; reflexivity.
  - exact (IH (descend w) (nodes ++ [work_to_node A (descend w)])).
Qed.
End Build.

Section Closed.
Context {T C : Type} (p : ClosedImage T C).
Local Abbreviation A := (sail_arch p).
Definition closed_forest :=
  explore (artifact p) (normal_steps p) (root_work A) [work_to_node A (root_work A)].

Theorem closed_forward_run abi :
  ForwardRun A unit T (direct_dispatch (artifact p) abi) (no_deferrals (artifact p))
    (init_explorer A) closed_forest.
Proof. apply explore_run. intros m L _. exact (all_steps_supported p m L). Qed.

Theorem closed_forest_shape :
  exp_work A closed_forest = [] /\ exp_pending A closed_forest = [] /\
  exists lf, exp_leaves A closed_forest = [lf] /\ node_guard A lf = legal_input A.
Proof.
  exact (explore_shape (artifact p) (normal_steps p) (root_work A)
           [work_to_node A (root_work A)]).
Qed.
End Closed.
