From Sailspan.replay Require Import Observation.
Import ListNotations.
Set Implicit Arguments.

Definition model : semantics nat (nat * nat) :=
  Semantics (fun op xs => op + hd 0 xs)
            (fun tag xs => Nat.eqb tag (hd 0 xs))
            (fun tag xs => (tag, hd 0 xs)).
Definition state := visit nat (nat * nat).
Definition answer := result nat (nat * nat).
Definition start (x : nat) : state := At 0 [x] [].
Definition input : arm := Arm 0 (Resume 0) [] [0].
Definition row := Formula 1 [input].
Definition entry := Profile row None.
Definition root (_ : state) := entry.
Definition offer_at (pc : nat) (p : profile) (edges : list arm) (_ : state) :=
  Some (Stored pc p edges).
Definition unit_branch (x : nat) := Arm x (Resume 1) [Guard x [0]] [0].
Definition plus (v : nat) := Arm 0 (Finish Returned)
  [Emit 4 [0]; Define v 1 [0]; Emit 5 [v]] [v].
Definition fork : program := fun site =>
  match site with
  | 0 => [unit_branch 0; unit_branch 1]
  | 1 => [plus 3]
  | _ => []
  end.
Definition swapped (a : state) :=
  match pc a with
  | 0 => offer_at 0 entry [unit_branch 1; unit_branch 0] a
  | _ => offer_at 1 entry [plus 9] a
  end.
Definition replay := selected model 0 fork root swapped.
Definition walk := explore (fun _ : state => All).
Definition after (x : nat) : state := arrive (start x) (Step x (Resume 1) [] [x]) 1.
Definition returned (x : nat) : answer :=
  Ended Returned (extend (after x) (Step 0 (Finish Returned) [(4,x);(5,S x)] [S x])).

Example actual_hits :
  hit fork root swapped (start 1) = swapped (start 1) /\
  hit fork root swapped (after 1) = swapped (after 1) /\
  walk 2 replay (start 1) = [returned 1] /\
  walk 2 replay (start 0) = [returned 0].
Proof. repeat split; reflexivity. Qed.

Example cut_after_jump :
  walk 1 replay (start 1) = [Open Steps (after 1)] /\
  walk 0 replay (start 0) = [Open Steps (start 0)].
Proof. split; reflexivity. Qed.

Example gap_and_unknown :
  walk 8 replay (start 2) = [Open Stalled (start 2)] /\
  explore (fun _ => Postpone) 8 replay (start 1) = [Open Solver (start 1)].
Proof. split; reflexivity. Qed.

Example drop_arm_even_if_disabled :
  hit fork root (offer_at 0 entry [unit_branch 0]) (start 0) = None.
Proof. reflexivity. Qed.

Example false_guard_at_same_target :
  let g := Arm 1 (Resume 1) [Guard 0 [0]] [0] in
  hit fork root (offer_at 0 entry [unit_branch 0;g]) (start 0) = None /\
  length (enabled model 0 [0] [unit_branch 0;g]) = 2 /\
  length (replay (start 0)) = 1.
Proof. repeat split; reflexivity. Qed.

Example unchecked_directions :
  let g := Arm 0 (Resume 1) [Guard 1 [0]] [0] in
  hit fork root (offer_at 0 entry [unit_branch 0;g]) (start 1) = None.
Proof. reflexivity. Qed.

Example wrong_destination :
  accepts 1 (unit_branch 0) (Arm 0 (Resume 2) [Guard 0 [0]] [0]) = false /\
  accepts 1 (plus 3) (Arm 0 (Finish (Fault 8)) (body (plus 9)) [9]) = false.
Proof. split; reflexivity. Qed.

Example earlier_effect :
  let fewer := Arm 0 (Finish Returned) [Define 9 1 [0]; Emit 5 [9]] [9] in
  hit fork root (offer_at 1 entry [fewer]) (after 1) = None /\
  execute model 0 [1] fewer = Some (Step 0 (Finish Returned) [(5,2)] [2]) /\
  replay (after 1) = [Step 0 (Finish Returned) [(4,1);(5,2)] [2]].
Proof. repeat split; reflexivity. Qed.

Example captured_slot :
  accepts 1 (plus 3) (plus 0) = false /\
  accepts 1 (plus 3) (Arm 0 (Finish Returned) (body (plus 9)) [0]) = false /\
  accepts 1 (Arm 0 (Resume 1) [] [3]) (Arm 0 (Resume 1) [] [3]) = false.
Proof. repeat split; reflexivity. Qed.

Example separate_gates :
  let local := Profile row (Some row) in
  let modified := Profile row (Some (Formula 1 [Arm 0 (Resume 0) [] []])) in
  hit fork root (offer_at 1 entry (fork 0)) (start 1) = None /\
  hit fork root (offer_at 0 local (fork 0)) (start 1) = None /\
  hit fork (fun _ => local) (offer_at 0 modified (fork 0)) (start 1) = None /\
  hit fork root (offer_at 0 (Profile (Formula 1 []) None) (fork 0)) (start 1) = None.
Proof. repeat split; reflexivity. Qed.

(** The binding must be shared. The projection on current states alone
    hides the connection with the original argument. *)
Definition direct (x : bool) := if x then 1 else 0.
Definition flipped (x : bool) := direct (negb x).
Example projected_input :
  (forall v, (exists x, direct x = v) <-> (exists x, flipped x = v)) /\
  replay (after (direct false)) <> replay (after (flipped false)).
Proof.
  split; [|discriminate].
  intros v. split; intros [x H]; exists (negb x); unfold flipped in *;
    now rewrite ?negb_involutive.
Qed.

(** A prefix with another origin must stay attached even when all live
    values, both profiles and the current site are literally equal. *)
Definition join (tag : nat) : state :=
  At 1 [1] [(0,Step tag (Resume 1) [(3,tag)] [1])].
Example different_pasts :
  replay (join 0) = replay (join 1) /\
  walk 1 replay (join 0) <> walk 1 replay (join 1).
Proof. split; [reflexivity|discriminate]. Qed.

Definition emitted := Arm 0 (Finish (Fault 4)) [Emit 3 [0]] [0].
Definition mix : program := fun _ => [emitted;input].
Definition forget (_ : state) : option proposal := None.
Definition back := Step (V:=nat) (E:=nat * nat) 0 (Resume 0) [] [1].
Definition retry := arrive (start 1) back 0.
Definition crash : answer := Ended (Fault 4)
  (extend (start 1) (Step 0 (Finish (Fault 4)) [(3,1)] [1])).

Example fork_refused :
  explore (fun _ => Limit 1) 5 (selected model 0 mix root forget) (start 1) =
  [crash;Open Capacity retry].
Proof. reflexivity. Qed.

Example count_equal_alternatives :
  complete 1 [input;input] [input] = false /\
  explore (fun _ => Limit 1) 2
          (selected model 0 (fun _ => [input;input]) root forget) (start 1) =
  [Open Capacity retry;Open Capacity retry] /\
  charge true 1 2 = 1 /\ charge true 2 2 = 1 /\ charge true 2 1 = 2.
Proof. repeat split; reflexivity. Qed.

Definition loop : program := fun _ => [input].
Definition fresh (_ : state) := Some (Stored 0 entry [input]).
Definition self := selected model 0 loop root fresh.

Example loop_does_not_return n (h : history nat (nat * nat)) :
  walk n self (At 0 [1] h) = [Open Steps (At 0 [1] (repeat (0,back) n ++ h))].
Proof.
  induction n as [|n IH] in h |- *; [reflexivity|].
  change (walk n self (At 0 [1] ((0,back)::h)) ++ [] =
          [Open Steps (At 0 [1] (((0,back)::repeat (0,back) n) ++ h))]).
  now rewrite app_nil_r, IH, repeat_cons, <- app_assoc.
Qed.

Example no_fake_termination t h : ~behavior model 0 loop (start 1) t h.
Proof.
  intros [n N].
  pose proof (enough_depth root fresh N (le_n n)) as F.
  change (In (Ended t h) (walk n self (At 0 [1] []))) in F.
  rewrite loop_does_not_return in F. destruct F as [F|[]]. discriminate.
Qed.

(** When expansion of two different visits competes for the last slot,
    which one gets it can depend on dispatch order. *)
Definition split_arm (d next : nat) := Arm d (Resume next) [] [0].
Definition split_pair (next : nat) := [split_arm 0 next; split_arm 1 next].
Definition two_levels : program := fun s =>
  match s with 0 => split_pair 1 | 1 => split_pair 2 | _ => [plus 3] end.
Definition ad : @advisor nat (nat * nat) := (root,forget).
Definition task (a : state) := ((a,true),ad).
Definition child (a : state) d j : state :=
  arrive a (Step d (Resume j) [] [1]) j.
Definition sibling d := child (start 1) d 1.
Definition pending d why : list answer :=
  [Open why (child (sibling d) 0 2); Open why (child (sibling d) 1 2)].
Definition exposed i j := pending j Capacity ++ pending i Steps.

Lemma choose_siblings i j :
  Permutation [sibling 0;sibling 1] [sibling i;sibling j] ->
  schedule model 0 two_levels [task (start 1);task (sibling i);task (sibling j)]
           3 [Open Steps (start 1)] 1 (exposed i j).
Proof.
  intro D. eapply dispatch with (next:=2)
      (ys:=[Open Steps (sibling i);Open Steps (sibling j)]).
  - change 2 with (charge true 3 2).
    refine (@replace_visit _ _ model 0 two_levels (start 1,true) ad 3 _ [] _ _ _).
    + reflexivity.
    + exact (Permutation_map (Open Steps) D).
  - eapply dispatch with (next:=1) (ys:=Open Steps (sibling j)::pending i Steps).
    + refine (@replace_visit _ _ model 0 two_levels (sibling i,true) ad 2 _
                             [Open Steps (sibling j)] _ _ _).
      * reflexivity.
      * apply Permutation_sym. apply Permutation_cons_append.
    + eapply dispatch with (next:=1) (ys:=exposed i j); [|constructor].
      refine (@replace_visit _ _ model 0 two_levels (sibling j,true) ad 1 _
                               (pending i Steps) _ _ _); reflexivity.
Qed.

Example priority_changes_the_frontier :
  schedule model 0 two_levels [task (start 1);task (sibling 0);task (sibling 1)]
           3 [Open Steps (start 1)] 1 (exposed 0 1) /\
  schedule model 0 two_levels [task (start 1);task (sibling 1);task (sibling 0)]
           3 [Open Steps (start 1)] 1 (exposed 1 0) /\
  ~Permutation (exposed 0 1) (exposed 1 0).
Proof.
  split; [apply choose_siblings; reflexivity|]. split; [apply choose_siblings, perm_swap|].
  intro H. assert (I : In (Open Capacity (child (sibling 1) 0 2)) (exposed 1 0)).
  { apply (in_both _ H). now left. }
  destruct I as [I|[I|[I|[I|[]]]]]; discriminate.
Qed.

Definition reverse_ad : @advisor nat (nat * nat) :=
  (root,fun a => Some (Stored (pc a) entry (rev (two_levels (pc a))))).
Definition alternate (a : state) := ((a,true), reverse_ad).

Example change_retained_offers :
  schedule model 0 two_levels
           [task (start 1);alternate (sibling 0);alternate (sibling 1)]
           3 [Open Steps (start 1)] 1 (exposed 0 1).
Proof.
  eapply schedule_reuse; [|exact (proj1 priority_changes_the_frontier)]. reflexivity.
Qed.

Definition bind (_ : unit) (u : list nat) := u = [0] \/ u = [1].
Definition both (_ : unit) := [[0];[1]].
Definition one (_ : unit) := [[0]].
Definition joint (_ : unit) (t : terminal) (h : history nat (nat * nat)) :=
  (t,transcript h).
Definition rows init_choices :=
  expression model 0 fork 0 entry init_choices joint root swapped tt (fun _ => All) 2.

Example both_initial_states :
  presents bind both tt /\
  rows both = [(Returned,[(4,0);(5,1)]); (Returned,[(4,1);(5,2)])].
Proof.
  split; [|reflexivity]. intro u. unfold bind, both. simpl. intuition congruence.
Qed.

Lemma complete_example :
  closed (forest model 0 fork 0 entry both root swapped tt (fun _ => All) 2).
Proof.
  intros d b. change (~In (Open d b) [returned 0;returned 1]).
  intros [H|[H|[]]]; discriminate.
Qed.

Example missing_binding :
  ~presents bind one tt /\
  raw model 0 fork 0 entry bind joint tt (Returned,[(4,1);(5,2)]) /\
  ~In (Returned,[(4,1);(5,2)]) (rows one).
Proof.
  split.
  - intros H. destruct (proj2 (H [1]) (or_intror eq_refl)) as [E|[]]. discriminate.
  - split.
    + apply (@expression_exact _ _ _ _ model 0 fork 0 entry bind both joint root swapped tt
               (fun _ => All) 2 (proj1 both_initial_states) complete_example).
      now right; left.
    + change (~In (Returned,[(4,1);(5,2)]) [(Returned,[(4,0);(5,1)])]). intros [H|[]]. discriminate.
Qed.

Example no_cartesian_product :
  ~raw model 0 fork 0 entry bind joint tt (Returned,[(4,0);(5,2)]).
Proof.
  rewrite <- (@expression_exact _ _ _ _ model 0 fork 0 entry bind both joint root swapped tt
               (fun _ => All) 2 (proj1 both_initial_states) complete_example).
  change (~In (Returned,[(4,0);(5,2)]) (rows both)).
  rewrite (proj2 both_initial_states). intros [H|[H|[]]]; discriminate.
Qed.

Example empty_boot :
  closed (forest model 0 fork 0 entry (fun _ => []) root swapped tt (fun _ => All) 2) /\
  rows (fun _ => []) = [].
Proof. split; [intros d a H; exact H|reflexivity]. Qed.
