From Stdlib Require Import List Bool Arith.
From Sailspan.abstraction Require Import Execution Locals Forest Frontier Projection Observation Explore.
Import ListNotations.

(* Two histories can agree on all registers, all memory and the entire
   control route. The external choice still constrains the next event. *)
Module Choice.
Inductive pc := Request | Finish.
Inductive event := Ask (b : bool) | Reply (b value : bool).
Inductive location := Register | Byte | External.

Definition K : signature :=
  {| input := bool; site := pc; direction := bool;
     registers := bool; memory := bool; environment := bool;
     action := event; observation := event;
     result := bool; fault := unit; undefined := unit |}.

Definition initial (x : bool) : store K := @Store K x true false.
Definition chosen_store (x b : bool) : store K := @Store K x true b.
Definition C : contract K :=
  @Contract K (fun _ => True) Request (fun x d => d = initial x)
    (fun _ f => Some (operation f)).

Definition fetch (d : store K) l : bool :=
  match l with Register => regs d | Byte => mem d | External => world d end.
Definition commit (d : store K) (b : bool) : store K := Store (regs d) (mem d) b.

Definition request : primitive K bool bool bool :=
  @Primitive K bool bool bool (fun _ _ _ => True) (fun _ _ _ => None)
    (fun _ _ w => Ask w) (fun _ _ _ => @At K Finish) (fun _ _ w => w).

Definition stop (b x : bool) : outcome K :=
  if b then @Returned K x else @Faulted K tt.

(* The guard pins the witness to the current world. A query about Ask
   must include the branch that will fault. *)
Definition finish : primitive K bool bool bool :=
  @Primitive K bool bool bool (fun _ a w => w = hd false a) (fun _ _ _ => None)
    (fun _ a w => Reply w (nth 1 a false))
    (fun _ a w => Stopped (stop w (nth 1 a false))) (fun _ _ w => w).

Definition P : @program K location bool bool bool :=
  fun p => match p with
  | Request => [([],request)]
  | Finish => [([read External; combine andb (read Register) (read Byte)],finish)]
  end.
Definition N := native fetch commit P.
Definition E := interpret fetch commit false (compile P).

Definition ask (x b : bool) : frame K :=
  @Frame K Request (initial x) None (Ask b) (State (@At K Finish) (chosen_store x b)).
Definition reply (x b : bool) : frame K :=
  @Frame K Finish (chosen_store x b) None (Reply b x)
    (State (Stopped (stop b x)) (chosen_store x b)).
Definition path x b := [ask x b; reply x b].

Lemma ask_step x b : N x (ask x b).
Proof.
  exists [], request, b. simpl. auto.
Qed.
Lemma reply_step x b : N x (reply x b).
Proof.
  exists [read External; combine andb (read Register) (read Byte)], finish, b.
  destruct x; simpl; auto.
Qed.

Lemma ask_only x f :
  source f = State (@At K Request) (initial x) -> N x f ->
  exists b, f = ask x b.
Proof.
  destruct f as [p d dir op t]. intros He. inversion He; subst.
  intros (es & body & w & [H|[]] & Hg & Hd & Ho & Ht).
  inversion H; subst. simpl in *. subst. exists w. reflexivity.
Qed.

Lemma reply_only x b f :
  source f = State (@At K Finish) (chosen_store x b) -> N x f -> f = reply x b.
Proof.
  destruct f as [p d dir op t]. intros He. inversion He; subst.
  intros (es & body & w & [H|[]] & Hg & Hd & Ho & Ht).
  inversion H; subst. simpl in *. subst. destruct x; reflexivity.
Qed.

Lemma path_exec x b : exec C N x (path x b) (after (reply x b)).
Proof.
  exists (source (ask x b)). split; [repeat split|].
  constructor; [apply ask_step|]. change (run N x (source (reply x b)) [reply x b] (after (reply x b))).
  constructor; [apply reply_step|constructor].
Qed.

Theorem all_paths x h answer d :
  exec C N x h (State (Stopped answer) d) ->
  exists b, h = path x b /\ answer = stop b x /\ d = chosen_store x b.
Proof.
  intros ([pos init] & [_ [Hp Hi]] & Hr). simpl in Hp, Hi. subst pos init.
  inversion Hr as [|f tail t Hf Htail Hsrc]; subst.
  destruct (ask_only x f (ltac:(unfold source; now rewrite Hsrc,H)) Hf) as (b & ->).
  inversion Htail as [|g rest u Hg Hrest Hnext]; subst.
  pose proof (reply_only x b g (ltac:(unfold source; f_equal; congruence)) Hg) as ->.
  inversion Hrest; subst. exists b. auto.
Qed.

Theorem complete_behavior x os answer d :
  denotes C E x os answer d <->
  exists b, os = [Ask b; Reply b x] /\ answer = stop b x /\ d = chosen_store x b.
Proof.
  unfold E. rewrite finite_exact. split.
  - intros (h & Hr & <-). apply all_paths in Hr as (b & -> & -> & ->).
    exists b. auto.
  - intros (b & -> & -> & ->). exists (path x b). split; [apply path_exec|reflexivity].
Qed.

(* Both real arcs survive the projection which erases the world. *)
Example same_control_and_storage x :
  route [ask x false] = route [ask x true] /\
  regs (data (after (ask x false))) = regs (before (reply x true)) /\
  mem (data (after (ask x false))) = mem (before (reply x true)) /\
  N x (ask x false) /\ N x (reply x true) /\
  world (data (after (ask x false))) <> world (before (reply x true)).
Proof. repeat split; [apply ask_step|apply reply_step|discriminate]. Qed.

Example splice_is_spurious x answer d :
  ~ denotes C E x [Ask false; Reply true x] answer d.
Proof.
  rewrite complete_behavior. intros ([] & He & _); discriminate.
Qed.

Definition asks (p : pc) (_ : event) := p = Request.
Definition first_leaf : leaf K := @Leaf K [] (Request,None).

Example both_requests x b :
  query C E x asks first_leaf [ask x b] (after (ask x b)) (Ask b).
Proof.
  unfold E. apply compiled_query_exact. split; [|reflexivity]. split.
  - exists (source (ask x b)). split; [repeat split|].
    constructor; [apply ask_step|constructor].
  - exists [], (ask x b). repeat split.
Qed.

Example success_only_loses_a_request x :
  query C E x asks first_leaf [ask x false] (after (ask x false)) (Ask false) /\
  forall v d os, ~ denotes C E x (Ask false :: os) (Returned v) d.
Proof.
  split; [apply both_requests|]. intros v d os H.
  apply complete_behavior in H as ([] & He & Hout & _); discriminate.
Qed.
End Choice.

Module SearchExamples.
Import Choice.

(* One checked result does not cover an unresolved alternative. *)
Definition inspect (f : frame K) : bool :=
  match operation f with Ask b => b | Reply _ _ => true end.
Definition partial : plan K bool :=
  @Plan K bool inspect (fun _ _ _ _ => True)
    (fun _ _ _ q => if q then Checked else Wait SolverUnknown).

Lemma justified_partial x : justified C N E partial x.
Proof.
  constructor.
  - intros. exact I.
  - intros h f _ He. simpl in He. destruct (inspect f); discriminate.
  - intros. apply local_exact.
Qed.

Example checked_branch x :
  confirmed C E partial x 2 [Ask true; Reply true x] (@Returned K x) (chosen_store x true).
Proof.
  exists (path x true). split; [|now apply log_exact].
  change (known C E partial x 2 ([ask x true] ++ [reply x true]) (after (reply x true))).
  apply take; [|simpl; auto|exact I|reflexivity|apply local_exact; apply reply_step].
  change (known C E partial x 2 ([] ++ [ask x true]) (after (ask x true))).
  apply take; [constructor; repeat split|simpl; auto|exact I|reflexivity|].
  apply local_exact. apply ask_step.
Qed.

Example missing_branch x :
  gap C N E partial x 2 (path x false) /\
  ~ known C E partial x 2 (path x false) (after (reply x false)).
Proof.
  assert (H : gap C N E partial x 2 (path x false)).
  { exists [], (ask x false), [reply x false], (Outstanding false SolverUnknown).
    split; [reflexivity|]. split; [apply ask_step|]. split.
    - apply unresolved; [constructor; repeat split|simpl; auto|exact I|reflexivity].
    - right. now exists SolverUnknown. }
  split; [assumption|]. exact (gap_excludes_known _ _ _ _ _ _ _ H _).
Qed.

Example budget_keeps_request x :
  found C E partial x 1 asks first_leaf [ask x true] (after (ask x true)) (Ask true) /\
  pending C E partial x 1 [ask x true] (after (ask x true)) Exhausted.
Proof.
  assert (H : known C E partial x 1 ([] ++ [ask x true]) (after (ask x true))).
  { apply take; [constructor; repeat split|simpl; auto|exact I|reflexivity|].
    apply local_exact. apply ask_step. }
  split.
  - split; [assumption|]. exists [], (ask x true). repeat split.
  - apply limit; [assumption|reflexivity].
Qed.

(* A pure control loop can keep taking either direction to the same site.
   Its finite prefixes have no stop, for every exploration budget. *)
Definition back (x d : bool) : frame K :=
  @Frame K Request (initial x) (Some d) (Ask x) (State (@At K Request) (initial x)).
Definition spin : relation K := fun x f => exists d, f = back x d.
Definition all : plan K unit :=
  @Plan K unit (fun _ => tt) (fun _ _ _ _ => True) (fun _ _ _ _ => Checked).

Lemma spin_ok x : justified C spin spin all x.
Proof. constructor; intros; simpl in *; try discriminate; tauto. Qed.

Lemma looping x : diverges spin x (source (back x true)).
Proof.
  cofix IH. apply forever.
  - now exists true.
  - exact IH.
Qed.

Example direction_matters x :
  after (back x true) = after (back x false) /\
  route [back x true] <> route [back x false] /\
  exec C spin x [back x true] (after (back x false)) /\
  exec C spin x [back x false] (after (back x false)).
Proof.
  split; [reflexivity|]. split; [discriminate|]. split.
  - exists (source (back x true)). split; [repeat split|].
    constructor; [now exists true|constructor].
  - exists (source (back x false)). split; [repeat split|].
    constructor; [now exists false|constructor].
Qed.

Example always_pending x fuel :
  exists h s cause, pending C spin all x fuel h s cause.
Proof.
  eapply (divergence_pending C spin spin all x fuel (spin_ok x));
    [|apply looping]. repeat split.
Qed.

Example no_loop_exit x os answer d : ~ behavior C spin x os answer d.
Proof.
  intros (h & Hr & _). destruct h using rev_ind.
  - apply exec_nil in Hr. destruct Hr as [_ [He _]]. discriminate.
  - apply exec_snoc in Hr as (_ & [b ->] & He). discriminate.
Qed.
End SearchExamples.

(* Pointwise ranges cannot reconstruct the original joint relation. *)
Module Marginals.
Definition same (x y : bool) := y = x.
Definition opposite (x y : bool) := y = negb x.
Definition forget_input (R : bool -> bool -> Prop) y := exists x, R x y.

Example identical_output_ranges y :
  forget_input same y <-> forget_input opposite y.
Proof.
  split; intros _.
  - exists (negb y). unfold opposite. now rewrite negb_involutive.
  - now exists y.
Qed.

Example insufficient : ~ sufficient (fun _ => True) (fun _ => tt) same.
Proof.
  intros H. specialize (H true false I I eq_refl true).
  unfold same in H. intuition discriminate.
Qed.

Example different_pair : same false false /\ ~ opposite false false.
Proof. split; [reflexivity|discriminate]. Qed.
End Marginals.

Print Assumptions Choice.complete_behavior.
Print Assumptions Choice.splice_is_spurious.
Print Assumptions Choice.success_only_loses_a_request.
Print Assumptions SearchExamples.checked_branch.
Print Assumptions SearchExamples.missing_branch.
Print Assumptions SearchExamples.budget_keeps_request.
Print Assumptions SearchExamples.always_pending.
Print Assumptions SearchExamples.no_loop_exit.
Print Assumptions Marginals.insufficient.

Module Computation.
Import Choice.

Definition roots (x : bool) := [source (ask x false)].
Definition test (p : pc) (_ : @clause K location bool bool bool)
    (args : list bool) (w : bool) :=
  match p with
  | Request => true
  | Finish => Bool.eqb w (hd false args)
  end.
Definition edges x := expand fetch commit false P x [false;true] test.

Lemma roots_exact x s : In s (roots x) <-> root C x s.
Proof.
  destruct s as [p d]. split.
  - intros [He|[]]. inversion He; subst. repeat split.
  - intros [_ [Hp Hd]]. simpl in *. subst. now left.
Qed.

Lemma edges_exact x s f : In f (edges x s) <-> s = source f /\ N x f.
Proof.
  apply expand_exact.
  - destruct w; simpl; auto.
  - intros [] c [<-|[]] args w; simpl; [tauto|apply Bool.eqb_true_iff].
Qed.

(* One step sees both possible requests. Both are still live. *)
Example one_step x :
  frontier (roots x) (edges x) 1 =
    [([ask x false],after (ask x false)); ([ask x true],after (ask x true))] /\
  outcomes C x (roots x) (edges x) 1 = [].
Proof. destruct x; vm_compute; auto. Qed.

Example two_steps x :
  frontier (roots x) (edges x) 2 = [] /\
  outcomes C x (roots x) (edges x) 2 =
    [([Ask false; Reply false x], stop false x, chosen_store x false);
     ([Ask true; Reply true x], stop true x, chosen_store x true)].
Proof. destruct x; vm_compute; auto. Qed.

Theorem computed_exact x os a d :
  In (os,a,d) (outcomes C x (roots x) (edges x) 2) <-> behavior C N x os a d.
Proof.
  apply finite_behavior; [apply roots_exact|apply edges_exact|apply two_steps].
Qed.

(* Recover the event from the state, independently of the operation
   stored in the frame. Alternatives are guarded by the committed reply. *)
Definition alternative (b : bool) : candidate K :=
  @Candidate K
    (fun _ f => Bool.eqb (world (data (after f))) b)
    (fun _ f => match origin f with
                | Request => Ask b
                | Finish => Reply b (andb (regs (before f)) (mem (before f)))
                end).
Definition bank (_ : pc) := [alternative false; alternative true].

Lemma event_rules x : faithful C N bank x.
Proof.
  constructor.
  - intros [p d dir op t] (es & body & w & Hin & Hg & Hd & Ho & Ht) c Hc He.
    destruct p; destruct Hin as [Hin|[]]; inversion Hin; subst;
      simpl in *; subst; destruct Hc as [<-|[<-|[]]]; simpl in *;
      (destruct w || destruct (world d)); simpl in *; congruence.
  - intros f Hf o Ho. unfold bank. destruct (world (data (after f))) eqn:Hw.
    + exists (alternative true). split; [simpl; auto|]. simpl. now rewrite Hw.
    + exists (alternative false). split; [simpl; auto|]. simpl. now rewrite Hw.
  - intros f Hf. unfold active, bank. simpl.
    destruct (world (data (after f))); simpl; auto.
Qed.

Theorem realized_behavior x os a d :
  (exists h, row C E x h (State (Stopped a) d) /\ @events K bank x h = os) <->
  behavior C N x os a d.
Proof. apply extracted_observations. apply event_rules. Qed.
End Computation.

Print Assumptions Computation.computed_exact.
Print Assumptions Computation.realized_behavior.
