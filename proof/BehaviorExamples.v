From Stdlib Require Import Bool List.
From Sailspan Require Import BehaviorComparison BehaviorDecision BehaviorTrees
  BehaviorDivergence BehaviorReplay.
Import ListNotations.

(* One input bit and a shared strategy that returns a constant bit to a
   helper. Neither the checker nor the tree semantics assumes determinism. *)
Definition input := (bool * bool)%type.
Inductive event := Read (b : bool) | Write (b : bool) | Reply (b : bool).
Inductive fault := Bounds | Permission.
Definition obs := observation event bool fault.
Definition source := tree input obs.

Definition event_eq (a b : event) : {a = b} + {a <> b}.
Proof. decide equality; apply Bool.bool_dec. Defined.
Definition end_eq (a b : ending bool fault) : {a = b} + {a <> b}.
Proof. decide equality; decide equality. Defined.
Definition obs_eq (a b : obs) : {a = b} + {a <> b}.
Proof. decide equality; [apply end_eq|apply list_eq_dec, event_eq]. Defined.
Definition token_eq (a b : event + ending bool fault) : {a = b} + {a <> b}.
Proof. decide equality; [apply event_eq|apply end_eq]. Defined.

Definition inputs : list input := [(false,false); (false,true); (true,false); (true,true)].
Lemma all_inputs (C : input -> bool) x : C x = true -> In x inputs.
Proof. destruct x as [[] []]; simpl; auto. Qed.

Definition yes (_ : input) := true.
Definition search C := enumerate C inputs (all_inputs C).
Definition check {C} (solve : backend C) (a b : source) :=
  decide solve obs_eq (runs a) (runs b) (extract a) (extract b)
    (Some (tree_certificate C a)) (Some (tree_certificate C b)).
Definition compare := check (search yes).
Definition either (a b : source) := Fork yes a yes b.
Definition only (o : obs) : source := Leaf (fun _ => o).
Definition ok es v : obs := observe es (Returned v).
Definition zero := ok [] false.
Definition one := ok [] true.
Definition both := either (only zero) (only one).

Example different_partitions :
  compare (Leaf (fun x => ok [] (fst x)))
    (Fork (@fst bool bool) (only one) (fun x => negb (fst x)) (only zero)) = Equivalent.
Proof. reflexivity. Qed.

(* Reordering and duplicating alternatives changes no behavior. In fact
   an unequal pair of feasible samples exists at this very input. *)
Example unequal_samples_are_insufficient :
  let other := either (only one) both in
  compare both other = Equivalent /\
  runs both (false,false) (Some zero) /\ runs other (false,false) (Some one) /\ zero <> one.
Proof. simpl. repeat split; auto; discriminate. Qed.

Example reverse_inclusion_matters :
  compare (only zero) both = Different Right (false,false) one [zero].
Proof. reflexivity. Qed.

(* Each event position has the same range. No single target execution
   supports the source's pair of observations. *)
Definition pair a b := ok [Read a; Write b] false.
Definition diagonal := either (only (pair false false)) (only (pair true true)).
Definition crossed := either (only (pair false true)) (only (pair true false)).
Definition marginal (t : source) x i :=
  map (fun o => nth_error (events o) i) (outputs (extract t) x).

Example equal_marginals x i e :
  In e (marginal diagonal x i) <-> In e (marginal crossed x i).
Proof. destruct i as [|[|i]]; simpl; tauto. Qed.

Example joint_observations_differ :
  compare diagonal crossed =
    Different Left (false,false) (pair false false) [pair false true; pair true false] /\
  divergence token_eq (pair false false) (pair false true) = Some 1 /\
  divergence token_eq (pair false false) (pair true false) = Some 0.
Proof. repeat split; reflexivity. Qed.

(* Even retaining the complete event list separately from the ending
   destroys their correlation. *)
Definition correlated := either (only (ok [Read false] false)) (only (ok [Read true] true)).
Definition swapped := either (only (ok [Read false] true)) (only (ok [Read true] false)).
Example separate_projections_fail x v :
  let l := outputs (extract correlated) x in
  let r := outputs (extract swapped) x in
  map events l = map events r /\
  (In v (map last_state l) <-> In v (map last_state r)) /\
  compare correlated swapped =
    Different Left (false,false) (ok [Read false] false)
      [ok [Read false] true; ok [Read true] false].
Proof. simpl. split; [reflexivity|]. split; [tauto|reflexivity]. Qed.

Definition helper : source := Leaf (fun x => ok [Reply (snd x)] false).
Definition flipped : source := Leaf (fun x => ok [Reply (negb (snd x))] false).
Example forgetting_the_world z :
  ((exists x, runs helper x z) <-> (exists x, runs flipped x z)) /\
  compare helper flipped =
    Different Left (false,false) (ok [Reply false] false) [ok [Reply true] false].
Proof.
  split; [|reflexivity]. split; intros ([p w] & Hz); exists (p, negb w);
    simpl in *; now rewrite ?negb_involutive.
Qed.

Definition stopped es f : obs := observe es (Faulted f).
Example fault_and_prefix :
  let o := stopped [Read false] Bounds in
  let r := ok [Read false] false in
  compare (only o) (only r) = Different Left (false,false) o [r] /\
  divergence token_eq o r = Some 1 /\
  divergence token_eq o (stopped [Read false] Permission) = Some 1 /\
  divergence token_eq o (stopped [] Bounds) = Some 0 /\
  divergence token_eq o (stopped [Read false; Read false] Bounds) = Some 1 /\
  divergence token_eq (ok [Read false; Write true] true) (ok [Write true; Read false] true) = Some 0.
Proof. repeat split; reflexivity. Qed.

(* Input coverage alone tolerates a missing outcome or a fabricated one.
   Neither can be certified against the independent tree semantics. *)
Example missing_choice :
  covered yes (extract (only zero)) /\
  ~ certificate yes (runs both) (extract (only zero)).
Proof.
  split; [intros x Hx; reflexivity|]. intro H.
  pose proof (accounted _ _ _ H (false,false) (Some one) eq_refl
    (or_intror (conj eq_refl eq_refl))) as Hbad.
  destruct Hbad as [(r & Hr)|(p & [<-|[]] & _ & He)]; discriminate.
Qed.

Example invented_choice : ~ certificate yes (runs (only zero)) (extract both).
Proof.
  intro H. pose proof (supported _ _ _ H (false,false) (guarded yes (fun _ => one))
    eq_refl (or_intror (or_introl eq_refl)) eq_refl) as He. discriminate.
Qed.

Example unchecked_summary :
  decide (search yes) obs_eq (runs both) (runs (only zero))
    (extract (only zero)) (extract (only zero)) None (Some (tree_certificate yes (only zero))) =
  Unknown (NoCertificate Left).
Proof. reflexivity. Qed.

Definition partial : source := Fork (@fst bool bool) (only zero) (@fst bool bool) (only zero).
Example uncovered_input :
  compare partial partial = Unknown (CoverageGap Left (false,false) MissingGuard) /\
  check (search (@fst bool bool)) partial partial = Equivalent.
Proof. split; reflexivity. Qed.

Definition unfinished why : source :=
  Fork yes (only zero) (fun x => negb (fst x)) (Cut why (fun _ z => z = None)).
Example pending_even_with_an_exit why :
  compare (only zero) (unfinished why) = Unknown (CoverageGap Right (false,false) (Pending why)) /\
  check (search (@fst bool bool)) (only zero) (unfinished why) = Equivalent.
Proof. split; reflexivity. Qed.

Example empty_domain :
  check (search (fun _ => false)) both both = Unknown EmptyContract.
Proof. reflexivity. Qed.

(* All preconditions and the left residual succeed. The right residual
   holds exactly when the first input bit is false. *)
Definition extra := Fork yes (only zero) (fun x => negb (fst x)) (only one).
Definition interrupt (r : failure) : backend yes := fun q =>
  if q (false,false) && negb (q (true,true)) then Deferred r else search yes q.
Example solver_failure r :
  check (interrupt r) (only zero) extra = Unknown (QueryFailure (Residual Right) (Unsolved r)).
Proof. reflexivity. Qed.

Definition wrong_model : backend yes := fun q =>
  if q (false,false) then Candidate (true,true) else search yes q.
Example rejected_residual_model :
  check wrong_model (only zero) extra = Unknown (QueryFailure (Residual Right) (BadModel (true,true))).
Proof. reflexivity. Qed.

Example rejected_illegal_input :
  check (C := @fst bool bool) (fun _ => Candidate (false,true)) both both =
    Unknown (QueryFailure Domain (BadModel (false,true))).
Proof. reflexivity. Qed.

Definition verify (a b : source) :=
  replay obs_eq (runs a) (runs b) (extract a) (extract b)
    (Some (tree_certificate yes a)) (Some (tree_certificate yes b)).

Example replay_checks_all_opponents :
  let validate := verify diagonal crossed (false,false) (pair false false) in
  validate [pair true false; pair false true; pair true false] = true /\
  validate [pair true false] = false /\
  validate [pair true false; pair false true; zero] = false.
Proof. repeat split; reflexivity. Qed.

Example replay_checks_input_and_output :
  verify extra (only zero) (false,false) one [zero] = true /\
  verify extra (only zero) (true,false) one [zero] = false /\
  verify extra (only zero) (false,false) zero [zero] = false /\
  verify (only one) (unfinished BudgetExhausted) (false,false) one [zero] = false.
Proof. repeat split; reflexivity. Qed.
