From Stdlib Require Import List Bool PeanoNat.
From Continuation Require Import Semantics Sharing Finite Subtree.
Import ListNotations.

Definition sig := Build_signature bool nat bool bool bool bool bool bool.
Definition mem (b : bool) : state sig := @State sig b false false.
Definition start : point sig := @Point sig 0 (mem false).
Definition fork (b : bool) : point sig := @Point sig 1 (mem b).
Definition join (b : bool) : point sig := @Point sig 2 (mem b).
Definition done (b : bool) : point sig := @Point sig 3 (mem b).

Definition first (d : bool) : edge sig := @Edge sig d 1.
Definition enter (d : bool) : edge sig := @Edge sig d 2.
Definition leave : edge sig := @Edge sig false 3.
Definition again := enter false.
Definition route d := Via [first d] (enter d).
Definition left := route false.
Definition right := route true.
Definition revisit := Via [first false; enter false] again.
Definition quiet := Via [first false; enter false] (enter true).

(* The first step chooses a bit nondeterministically. On entry into 2
   the two arms associate opposite observations with the same input.
   A return to 2 preserves the state. Leaving reads the entire interface. *)
Definition choices_at (x : input sig) (p : point sig) (e : edge sig)
  : list (witness sig * trace sig * state sig) :=
  let d := arm e in
  let s := current p in
  match pc p, target e with
  | 0, 1 => [(d, [d; false], mem false); (d, [d; true], mem true)]
  | 1, 2 => [(d, [xorb d x], s)]
  | 2, 2 => [(d, [if d then false else x], s)]
  | 2, 3 => [(d, [x; data s; world s; bindings s], s)]
  | _, _ => []
  end.

Definition toy : @generator sig :=
  @Build_generator sig [(false, start); (true, start)] choices_at
    (fun _ p => Nat.eqb (pc p) 3).
Definition M := model toy.

Definition state_eq : equality (state sig).
Proof. unfold equality. decide equality; simpl; decide equality. Defined.
Definition pair_eq : equality (input sig * state sig).
Proof. unfold equality. decide equality; [apply state_eq|simpl; decide equality]. Defined.
Definition local_eq : equality (state sig * trace sig * state sig).
Proof.
  unfold equality. decide equality; [apply state_eq|].
  decide equality; [apply list_eq_dec; exact bool_dec|apply state_eq].
Defined.

Definition check := compatible toy pair_eq Nat.eq_dec local_eq.
Definition answers := evaluate toy pair_eq Nat.eq_dec local_eq.
Definition path d x b : prefix sig :=
  @Prefix sig x (fork b) [d; b] [xorb d x] (mem b).
Definition out (x b : bool) : trace sig := [x; b; false; false].

Example different_arms : arm (incoming left) <> arm (incoming right).
Proof. discriminate. Qed.

Example matching_keys : same_key (key_of M left) (key_of M right).
Proof.
  apply (compatible_spec toy pair_eq Nat.eq_dec local_eq). vm_compute. reflexivity.
Qed.

Example matching_loop_key : same_key (key_of M left) (key_of M revisit).
Proof.
  apply (compatible_spec toy pair_eq Nat.eq_dec local_eq). vm_compute. reflexivity.
Qed.

(* A different loop arm has the same reachable pairs but never emits true.
   The empty-word view of the local output distinguishes these subtrees. *)
Example local_output_matters :
  (forall x s, global (key_of M left) x s <-> global (key_of M quiet) x s) /\
  check left quiet = false /\
  ~ same_layer (expand M (key_of M left) []) (expand M (key_of M quiet) []).
Proof.
  split.
  - intros x s. unfold M. rewrite <- !index_spec. reflexivity.
  - split; [reflexivity|]. intros [_ H].
    specialize (H (mem false) [true] (mem false)).
    change (output (key_of M left) (mem false) [true] (mem false) <->
            output (key_of M quiet) (mem false) [true] (mem false)) in H.
    unfold M in H. rewrite <- !local_spec in H.
    assert (I : In (mem false, [true], mem false) (map local (prefixes toy left)))
      by (right; right; now left).
    apply H in I. vm_compute in I. intuition congruence.
Qed.

Example hidden_choices_differ :
  (exists l, transition M false (fork false) (incoming left) l [false] (mem false)) /\
  (exists l, transition M true (fork false) (incoming right) l [false] (mem false)) /\
  ~ (exists l, transition M false (fork false) (incoming left) l [false] (mem false) /\
               transition M true (fork false) (incoming right) l [false] (mem false)).
Proof.
  split; [exists false; now left|]. split; [exists true; now left|].
  intros (l & [H|[]] & [K|[]]). inversion H; inversion K; congruence.
Qed.

Lemma path_arrives d x b : arrives M (route d) (path d x b).
Proof.
  apply prefixes_spec. destruct d, x, b; vm_compute; tauto.
Qed.

Definition sample := Both (Follow leave Read)
                          (Follow again (Both Read (Follow leave Read))).

Example one_tree_two_views :
  let both := answers left right sample in
  In ([leave], (path false false false, (out false false, done false))) (fst both) /\
  In ([leave], (path true false false, (out false false, done false))) (snd both) /\
  In ([again], (path true false false, ([false], join false))) (snd both) /\
  In ([again; leave], (path false false false, (false :: out false false, done false)))
     (fst both).
Proof. vm_compute. repeat split; repeat (first [now left | right]). Qed.

Example history_matters :
  let a := path false false false in
  let b := path true false false in
  index a = index b /\ earlier a <> earlier b /\ emitted a <> emitted b /\
  shared M left right left a [leave] (out false false) (done false) /\
  shared M left right right b [leave] (out false false) (done false) /\
  ~ shared M left right right a [leave] (out false false) (done false).
Proof.
  cbv zeta. rewrite !shared_iff_direct by exact matching_keys.
  unfold direct, M. rewrite <- !prefixes_spec, <- !explore_spec.
  vm_compute. intuition congruence.
Qed.

(* An unsound join preserves the entire earlier observation and both
   local states, but can take the original input from another arrival. *)
Definition product (a : arrival sig) b w t q :=
  (exists b', arrives M a b' /\ before b' = before b /\
              earlier b' = earlier b /\ emitted b' = emitted b /\
              boundary b' = boundary b) /\
  rows (expand M (key_of M a) w) (original b) (boundary b) t q.

Definition mixed : prefix sig :=
  @Prefix sig false (fork false) [false; false] [true] (mem false).

Example product_is_spurious :
  product left mixed [leave] (out false false) (done false) /\
  ~ shared M left right left mixed [leave] (out false false) (done false) /\
  ~ reaches M false [first false; enter false; leave]
      ([false; false] ++ [true] ++ out false false) (done false).
Proof.
  split.
  - split.
    + exists (path false true false). split; [apply path_arrives|].
      repeat split.
    + apply expand_spec. split.
      * exists (path false false false). split; [apply path_arrives|auto].
      * apply explore_spec. now left.
  - split.
    + intros [_ [A _]]. apply prefixes_spec in A. vm_compute in A. intuition congruence.
    + intros (p & E & R). apply explore_spec in R.
      destruct E as [H|[H|[]]]; inversion H; subst; vm_compute in R; intuition congruence.
Qed.

(* Even with the input fixed, choosing a suffix for another possible
   state at this very same history changes the observed bit. *)
Example state_must_match :
  arrives M left (path false false false) /\
  rows (expand M (key_of M left) [leave]) false (mem true) (out false true) (done true) /\
  ~ direct M left (path false false false) [leave] (out false true) (done true).
Proof.
  split; [apply path_arrives|]. split.
  - apply expand_spec. split.
    + exists (path false false true). split; [apply path_arrives|auto].
    + apply explore_spec. now left.
  - intros [_ R]. apply explore_spec in R. vm_compute in R. intuition congruence.
Qed.

Example environment_and_aliases_matter :
  run M false (join false) [leave] (out false false) (done false) /\
  (forall s : state sig, world s = true \/ bindings s = true ->
    forall q, ~ run M false (@Point sig 2 s) [leave] (out false false) q).
Proof.
  split; [apply explore_spec; now left|].
  intros [b w a] H q R. apply explore_spec in R. destruct R as [E|[]].
  inversion E; subst. simpl in H. intuition discriminate.
Qed.

Lemma repeat_loop n x b :
  explore toy x (join b) (repeat again n) = [(repeat x n, join b)].
Proof.
  induction n as [|n IH]; [reflexivity|].
  change (map (fun '(v, q) => ([x] ++ v, q))
              (explore toy x (join b) (repeat again n)) ++ [] = [(repeat x (S n), join b)]).
  now rewrite IH.
Qed.

Example loop_prefix_not_completion n x b :
  shared M left revisit revisit
    (@Prefix sig x (join b) ([false; b] ++ [x]) [x] (mem b))
    (repeat again n) (repeat x n) (join b) /\
  forall t q, ~ completed M left revisit revisit
    (@Prefix sig x (join b) ([false; b] ++ [x]) [x] (mem b)) (repeat again n) t q.
Proof.
  split.
  - apply (shared_iff_direct M _ _ matching_loop_key). split; [auto|].
    split.
    + apply prefixes_spec. destruct x, b; vm_compute; tauto.
    + apply explore_spec.
      change (In (repeat x n, join b) (explore toy x (join b) (repeat again n))).
      rewrite repeat_loop. now left.
  - intros t q C. apply (completed_exact M _ _ _ _ _ _ _ matching_loop_key) in C.
    destruct C as [_ [[_ R] T]]. apply explore_spec in R.
    change (In (t, q) (explore toy x (join b) (repeat again n))) in R.
    rewrite repeat_loop in R. destruct R as [H|[]]. inversion H; subst. discriminate.
Qed.

Example exit_after_loops n x b :
  completed M left right left (path false x b)
    (repeat again n ++ [leave]) (repeat x n ++ out x b) (done b).
Proof.
  apply (completed_exact M _ _ _ _ _ _ _ matching_keys).
  split; [auto|]. split; [|reflexivity]. split; [apply path_arrives|].
  apply run_app. exists (join b), (repeat x n), (out x b).
  split.
  - apply explore_spec.
    change (In (repeat x n, join b) (explore toy x (join b) (repeat again n))).
    rewrite repeat_loop. now left.
  - split; [apply explore_spec; now left|reflexivity].
Qed.
