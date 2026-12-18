From Stdlib Require Import List Bool Arith Permutation.
From Sailspan.abstraction Require Import Execution Locals Forest Explore Frontier Projection Witnesses.
From Sailspan.input Require Import Trie Build Finite Query Extension Compiled Fresh.
Import ListNotations Choice Computation.

Definition choice_eq : decisions K.
Proof.
  constructor; unfold equality, key; intros; repeat decide equality.
Defined.

Definition start_at x := source (ask x false).
Definition request_only (p : pc) (_ : event) :=
  match p with Request => true | Finish => false end.
Definition model x n := compute choice_eq x (roots x) (edges x) n.
Definition requests x n := hits choice_eq C request_only (model x n) (start_at x) first_leaf.
Definition read_world (_ : input K) (s : state K) := world (data s).

Example one_shared_reference :
  references choice_eq C request_only (model true 2) (start_at true) = [first_leaf] /\
  requests true 2 =
    [([ask true false],after (ask true false),Ask false);
     ([ask true true],after (ask true true),Ask true)].
Proof. vm_compute. auto. Qed.

Example both_inputs :
  inputs choice_eq read_world (model true 2) (start_at true) (address first_leaf) Finish =
    [([ask true false],chosen_store true false,false);
     ([ask true true],chosen_store true true,true)].
Proof. vm_compute. reflexivity. Qed.

Example computed_query x r h t o :
  (exists s, In (h,t,o) (hits choice_eq C request_only (model x 2) s r)) <->
  query C N x (@target K request_only) r h t o.
Proof. apply complete_query; [apply roots_exact|apply edges_exact|apply two_steps]. Qed.

Example computed_binding x s k h f t o :
  In (h ++ [f],t,o) (hits choice_eq C request_only (model x 2) s (Leaf k (mark f))) <->
  length h < 2 /\ t = after f /\ observe C x f = Some o /\ request_only (origin f) o = true /\
  exists es op args w, In (es,op) (P (origin f)) /\
    In (h,before f,args) (inputs choice_eq (read_args fetch false (es,op)) (model x 2)
      s k (origin f)) /\ guard op x args w /\ chosen f = branch op x args w /\
    operation f = emit op x args w /\
    after f = State (destination op x args w) (commit (before f) (update op x args w)).
Proof.
  apply (hit_binding choice_eq C fetch commit false P x (roots x) [false;true] test 2).
  - apply roots_exact.
  - destruct w; simpl; auto.
  - intros [] c [<-|[]] args w; simpl; [tauto|apply Bool.eqb_true_iff].
Qed.

Example computed_extensions x s k p h d i :
  In (h,d,i) (inputs choice_eq read_world (model x 2) s k p) ->
  exists tail a v,
    In (tail,a,v) (completions choice_eq (model x 2) s h (State (At p) d)) /\
    run N x (State (At p) d) tail (State (Stopped a) v) /\
    run N x s (h ++ tail) (State (Stopped a) v).
Proof.
  apply (checked_extension C N x (roots x) (edges x) 2
           (roots_exact x) (edges_exact x) choice_eq read_world).
  - apply two_steps.
  - destruct x; vm_compute; reflexivity.
Qed.

Example fault_is_a_completion :
  requests true 1 = requests true 2 /\
  completions choice_eq (model true 1) (start_at true) [ask true false] (after (ask true false)) = [] /\
  completions choice_eq (model true 2) (start_at true) [ask true false] (after (ask true false)) =
    [([reply true false],@Faulted K tt,chosen_store true false)] /\
  completions choice_eq (model true 2) (start_at true) [ask true false] (after (ask true true)) = [].
Proof. vm_compute. repeat split. Qed.

Example reversed_choices :
  let reversed := compute choice_eq true (roots true) (expand fetch commit false P true [true;false] test) 2 in
  hits choice_eq C request_only reversed (start_at true) first_leaf = rev (requests true 2) /\
  references choice_eq C request_only reversed (start_at true) = [first_leaf].
Proof. vm_compute. auto. Qed.

(* Equal control and even equal complete intermediate states cannot
   justify inventing an unrecorded combination in a sparse sample. *)
Module Sparse.
Definition enter (b : bool) := @Frame K Request (initial true) None (Ask b)
  (State (@At K Finish) (initial true)).
Definition leave (b : bool) := @Frame K Finish (initial true) None (Reply b true)
  (State (Stopped (stop b true)) (initial true)).
Definition pair_path b := (start_at true,[enter b; leave b]).
Definition sparse := build choice_eq true [pair_path false;pair_path true;pair_path false].
Definition k := route [enter true;leave true].
Example parent_slots :
  after (enter false) = source (leave true) /\
  get (key_eq choice_eq) k (nodes sparse) = [Via 0 (leave true);Via 1 (leave false)] /\
  recover choice_eq sparse k = [pair_path true;pair_path false] /\
  ~ In (start_at true,[enter false;leave true]) (recover choice_eq sparse k).
Proof. vm_compute. repeat split. intuition discriminate. Qed.
End Sparse.

Module Limits.
Definition reg (s : state K) := regs (data s).
Definition read_reg (_ : input K) := reg.

Example wrong_input :
  local_input C N [] reg true /\
  inputs choice_eq read_reg (model false 2) (start_at false) [] Request =
    [([],initial false,false)] /\
  inputs choice_eq read_reg (model false 2) (start_at true) [] Request = [].
Proof.
  split; [|vm_compute; auto]. exists true,(start_at true).
  split; [constructor; repeat split|reflexivity].
Qed.

Example stopped_or_wrong_site :
  local_input C N (route (path true true)) reg true /\
  inputs choice_eq read_reg (model true 2) (start_at true) (route (path true true)) Finish = [] /\
  inputs choice_eq read_reg (model true 2) (start_at true) (address first_leaf) Request = [].
Proof.
  split; [|vm_compute; auto]. exists true,(after (reply true true)).
  split; [|reflexivity]. apply cell_realized. exists (path true true).
  rewrite replay_exact, forward_exact. split; [apply path_exec|reflexivity].
Qed.

Example repeated_source :
  let es := [@read location bool Register;read Register] in
  let bad := [@read nat bool 0;read 0] in
  map (nth_error (sources es)) (sources bad) = map (@Some location) (sources es) /\
  (forall rho default, map (evaluate (valuation rho default (sources es))) bad =
                       map (evaluate rho) es) /\
  ~ NoDup (sources bad) /\ sources (number_all 0 es) = [0;1].
Proof. simpl. repeat split. intros H. inversion H; simpl in *; tauto. Qed.

Definition stuck : relation K := fun _ _ => False.
Definition none (_ : state K) : list (frame K) := [].
Example live_dead_end :
  frontier (roots true) none 1 = [] /\
  dead_ends (roots true) none 1 = [([],start_at true)] /\
  (forall s f, In f (none s) <-> s = source f /\ stuck true f) /\
  inputs choice_eq read_reg (compute choice_eq true (roots true) none 1)
         (start_at true) [] Request = [([],initial true,true)] /\
  completions choice_eq (compute choice_eq true (roots true) none 1)
         (start_at true) [] (start_at true) = [] /\ ~ progress C stuck true.
Proof.
  split; [reflexivity|]. split; [reflexivity|]. split; [unfold none, stuck; simpl; tauto|].
  split; [reflexivity|]. split; [reflexivity|]. intros H.
  destruct (H [] Request (initial true) (ltac:(apply exec_nil; repeat split))) as (f & _ & Hf).
  exact Hf.
Qed.

(* Empty work lists cannot compensate for an omitted choice. Conversely,
   accepting a disabled guard introduces an impossible reply. *)
Definition omit := expand fetch commit false P true [true] test.
Definition unchecked := expand fetch commit false P true [false;true] (fun _ _ _ _ => true).
Example omitted_choice :
  frontier (roots true) omit 2 = [] /\ dead_ends (roots true) omit 2 = [] /\
  exec C N true (path true false) (after (reply true false)) /\
  ~ In ([ask true false],after (ask true false),Ask false)
       (hits choice_eq C request_only (compute choice_eq true (roots true) omit 2)
             (start_at true) first_leaf).
Proof.
  split; [reflexivity|]. split; [reflexivity|]. split; [apply path_exec|].
  vm_compute. intuition discriminate.
Qed.

Example missing_guard :
  let f := @Frame K Finish (chosen_store true false) None (Reply true true)
                   (after (reply true true)) in
  In (start_at true,[ask true false;f])
    (recover choice_eq (compute choice_eq true (roots true) unchecked 2) (route (path true true))) /\
  ~ N true f.
Proof.
  split; [vm_compute; auto|].
  intros H. apply (reply_only true false) in H; [discriminate|reflexivity].
Qed.
End Limits.

Module ManyRoots.
Definition both := @Contract K (fun _ => True) Request
  (fun _ d => d = initial false \/ d = initial true) (observe C).
Definition starts := [start_at false;start_at true].
Definition finish_from (d : store K) := @Frame K Request d None (Ask true)
  (State (Stopped (@Returned K true)) d).
Definition one : relation K := fun _ f => exists d, f = finish_from d.
Definition next (s : state K) :=
  match position s with At Request => [finish_from (data s)] | _ => [] end.
Definition tree2 := compute choice_eq true starts next 1.

Lemma entry_exact s : In s starts <-> root both true s.
Proof.
  destruct s as [p d]. split.
  - intros [He|[He|[]]]; inversion He; subst; unfold root; simpl; auto.
  - intros [_ [He Hd]]. simpl in *. subst. destruct Hd as [->| ->]; simpl; auto.
Qed.

Lemma step_exact s f : In f (next s) <-> s = source f /\ one true f.
Proof.
  split.
  - destruct s as [[[]|a] d]; simpl; try contradiction.
    intros [<-|[]]. split; [reflexivity|now exists d].
  - intros (-> & d & ->). now left.
Qed.

Definition input_event := @Contract K (legal both) Request (initialize both)
  (fun x _ => Some (Ask x)).

Example identical_state_distinct_inputs x :
  let T := compute choice_eq x starts next 1 in
  inputs choice_eq (fun y _ => y) T (start_at false) [] Request = [([],initial false,x)] /\
  hits choice_eq input_event request_only T (start_at false) first_leaf =
    [([finish_from (initial false)],after (finish_from (initial false)),Ask x)].
Proof. destruct x; vm_compute; auto. Qed.

Example ambiguous_empty_prefix :
  exec both one true [] (start_at false) /\
  exec both one true [finish_from (initial true)] (after (finish_from (initial true))) /\
  ~ run one true (start_at false) [finish_from (initial true)] (after (finish_from (initial true))) /\
  frontier starts next 1 = [] /\
  completions choice_eq tree2 (start_at false) [] (start_at true) = [] /\
  (forall b, completions choice_eq tree2 (start_at b) [] (start_at b) =
    [([finish_from (initial b)],@Returned K true,initial b)]).
Proof.
  split; [apply exec_nil, entry_exact; now left|]. split.
  - exists (start_at true). split; [apply entry_exact; now right; left|].
    apply Execution.one_step. split; [reflexivity|]. split; [now exists (initial true)|reflexivity].
  - split; [rewrite Execution.one_step; intros [He _]; discriminate|].
    split; [reflexivity|]. split; [reflexivity|]. destruct b; vm_compute; reflexivity.
Qed.

Example both_exact s h t tail a d :
  In (tail,a,d) (completions choice_eq tree2 s h t) <->
  root both true s /\ run one true s h t /\ run one true t tail (State (Stopped a) d).
Proof. apply complete_suffixes; [apply entry_exact|apply step_exact|reflexivity]. Qed.
End ManyRoots.

Module Directions.
Import SearchExamples.
Definition left_turn := back true false.
Definition right_turn := back true true.
Definition turns := build choice_eq true
  [(start_at true,[left_turn;left_turn]);(start_at true,[right_turn])].
Definition silent := @Contract K (legal C) Request (initialize C) (fun _ _ => None).
Example repeated_site :
  after left_turn = after right_turn /\
  length (routes choice_eq turns) = 4 /\
  length (references choice_eq C request_only turns (start_at true)) = 3 /\
  references choice_eq silent request_only turns (start_at true) = [] /\
  completions choice_eq turns (start_at true) [] (start_at true) = [].
Proof. vm_compute. repeat split. Qed.
End Directions.
