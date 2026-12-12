From Stdlib Require Import List Arith Lia Permutation.
From Sailspan.abstraction Require Import Execution Forest Explore Frontier.
From Sailspan.input Require Import Trie Build Finite Query.
Import ListNotations.

Section Suffixes.
Context {K : signature} (D : decisions K).

Definition all_paths (T : tree K) s := flat_map (histories D T s) (routes D T).

Lemma paths_spec x xs s h :
  In h (all_paths (build D x xs) s) <->
  In (s,h) (recover D (build D x xs) (route h)).
Proof.
  unfold all_paths. rewrite in_flat_map. split.
  - intros (k & _ & Hin). apply histories_exact in Hin.
    pose proof Hin as H. apply recover_exact in H as [_ ->]. assumption.
  - intros Hin. exists (route h). rewrite routes_exact, histories_exact.
    split; [now exists s,h|assumption].
Qed.

Definition tails (s : state K) (h full : list (frame K)) :=
  if list_eq_dec (frame_eq D) (firstn (length h) full) h then
    match finish_at s full with
    | State (Stopped a) d => [(skipn (length h) full,a,d)]
    | State (At _) _ => []
    end
  else [].

Lemma tails_exact s h full suffix a d :
  In (suffix,a,d) (tails s h full) <->
  full = h ++ suffix /\ finish_at s full = State (Stopped a) d.
Proof.
  unfold tails. split.
  - destruct (list_eq_dec _ _ _) as [He|]; [|contradiction].
    destruct (finish_at s full) as [[p|out] v]; [contradiction|].
    intros [H|[]]. inversion H; subst. split; [|reflexivity].
    pose proof (firstn_skipn (length h) full) as Hsplit. now rewrite He in Hsplit.
  - intros [-> Ht]. rewrite Ht, firstn_app, skipn_app, Nat.sub_diag, firstn_all,
      skipn_all, app_nil_r. simpl. destruct (list_eq_dec _ h h); [now left|contradiction].
Qed.

(* The endpoint check also applies when h is empty and several initial
   stores are allowed. A matching route or observation is insufficient. *)
Definition completions (T : tree K) s h t :=
  if state_eq D (finish_at s h) t then flat_map (tails s h) (all_paths T s) else [].

Theorem completions_spec x xs s h t suffix a d :
  In (suffix,a,d) (completions (build D x xs) s h t) <->
  finish_at s h = t /\ In (s,h ++ suffix) (recover D (build D x xs) (route (h ++ suffix))) /\
  finish_at s (h ++ suffix) = State (Stopped a) d.
Proof.
  unfold completions. destruct (state_eq D _ _) as [He|He]; [|simpl; tauto].
  rewrite in_flat_map. split.
  - intros (full & Hin & H). apply tails_exact in H as [-> Ht].
    now rewrite <- paths_spec.
  - intros (_ & Hin & Ht). exists (h ++ suffix). now rewrite paths_spec, tails_exact.
Qed.

Theorem completions_reorder x xs ys (H : forall e, In e xs <-> In e ys) s h t :
  Permutation (completions (build D x xs) s h t) (completions (build D x ys) s h t).
Proof.
  unfold completions. destruct (state_eq D _ _); [|reflexivity].
  apply Permutation_flat_map. unfold all_paths.
  transitivity (flat_map (histories D (build D x xs) s) (routes D (build D x ys))).
  - now apply Permutation_flat_map, routes_reorder.
  - induction (routes D (build D x ys)) as [|k ks IH]; [reflexivity|].
    cbn [flat_map]. apply Permutation_app; [now apply histories_reorder|assumption].
Qed.
End Suffixes.

Section Bounded.
Context {K : signature} (C : contract K) (N : relation K) (x : input K) (fuel : nat).

(* Take the next step from this state. Never infer a matching intermediate
   state from an existential execution of the concatenated history. *)
Theorem bounded_progress
    (bound : forall h t, exec C N x h t -> length h <= fuel)
    (live : progress C N x) s h t (Hs : root C x s) (Hr : run N x s h t) :
  exists suffix a d, run N x t suffix (State (Stopped a) d) /\
    run N x s (h ++ suffix) (State (Stopped a) d).
Proof.
  remember (fuel - length h) as n eqn:He. revert h t Hr He.
  induction n as [n IH] using lt_wf_ind. intros h [[p|a] d] Hr He.
  - destruct (live h p d (ex_intro _ s (conj Hs Hr))) as (f & Hsrc & Hf).
    rewrite <- Hsrc in Hr |- *.
    assert (Hnext : run N x s (h ++ [f]) (after f)).
    { apply run_append. exists (source f). rewrite one_step. auto. }
    pose proof (bound _ _ (ex_intro _ s (conj Hs Hnext))) as Hlen.
    assert (Hlt : fuel - length (h ++ [f]) < n) by (rewrite length_app in *; simpl in *; lia).
    destruct (IH _ Hlt _ _ Hnext eq_refl) as (tail & a & v & Htail & Hfull).
    exists (f :: tail), a, v. split; [now constructor|now rewrite <- app_assoc in Hfull].
  - exists [],a,d. rewrite app_nil_r. split; [constructor|assumption].
Qed.

Theorem from_this_state {B : Type} (E : relation K) (A : plan K B)
    (J : justified C N E A x) (done : closed C E A x fuel) (live : progress C N x)
    s h t (Hs : root C x s) (Hr : run N x s h t) :
  exists suffix a d, run N x t suffix (State (Stopped a) d) /\
    run N x s (h ++ suffix) (State (Stopped a) d) /\
    known C E A x fuel (h ++ suffix) (State (Stopped a) d).
Proof.
  pose proof (closed_exact C N E A x fuel J done) as Hclosed.
  assert (Hbound : forall p u, exec C N x p u -> length p <= fuel).
  { intros p u H. apply Hclosed in H. now apply known_bound in H. }
  destruct (bounded_progress Hbound live s h t Hs Hr) as (tail & a & d & Ht & Hfull).
  exists tail,a,d. split; [assumption|]. split; [assumption|].
  apply Hclosed. now exists s.
Qed.
End Bounded.

Section Enumerated.
Context {K : signature} (D : decisions K) (C : contract K) (N : relation K)
  (x : input K) (roots : list (state K)) (edges : state K -> list (frame K))
  (fuel : nat) (entries : forall s, In s roots <-> root C x s)
  (steps : forall s f, In f (edges s) <-> s = source f /\ N x f).
Let T := compute D x roots edges fuel.

Theorem completions_exact s h t suffix a d :
  In (suffix,a,d) (completions D T s h t) <->
  root C x s /\ run N x s h t /\ run N x t suffix (State (Stopped a) d) /\
  length (h ++ suffix) <= fuel.
Proof.
  unfold T, compute. rewrite completions_spec,
    (tree_exact D C N x roots edges fuel entries steps), run_append.
  split.
  - intros [He (Hs & (m & Hp & Htail) & _ & Hlen)].
    rewrite (finish_run _ _ _ _ _ Hp) in He. now subst.
  - intros (Hs & Hp & Htail & Hlen). rewrite (finish_run _ _ _ _ _ Hp).
    split; [reflexivity|]. split; [assumption|]. split; [now exists t|auto].
Qed.

Theorem complete_suffixes (done : frontier roots edges fuel = []) s h t suffix a d :
  In (suffix,a,d) (completions D T s h t) <->
  root C x s /\ run N x s h t /\ run N x t suffix (State (Stopped a) d).
Proof.
  rewrite completions_exact. split; [tauto|]. intros (Hs & Hp & Htail).
  split; [assumption|]. split; [assumption|]. split; [assumption|].
  apply (complete_bound C N x roots edges fuel entries steps done _ (State (Stopped a) d)).
  exists s. split; [assumption|]. apply run_append. now exists t.
Qed.

Theorem every_input_extends {I : Type} (read : input K -> state K -> I)
    (done : frontier roots edges fuel = []) (live : progress C N x)
    s k p h d i (Hin : In (h,d,i) (inputs D read T s k p)) :
  exists suffix a v,
    In (suffix,a,v) (completions D T s h (State (At p) d)) /\
    run N x (State (At p) d) suffix (State (Stopped a) v) /\
    run N x s (h ++ suffix) (State (Stopped a) v).
Proof.
  apply (inputs_exact D C N x roots edges fuel entries steps) in Hin as (Hs & Hp & _).
  destruct (bounded_progress C N x fuel (complete_bound C N x roots edges fuel entries steps done)
    live _ _ _ Hs Hp) as (tail & a & v & Hr & Hfull).
  exists tail,a,v. rewrite (complete_suffixes done). auto.
Qed.
End Enumerated.

(* Discharge progress by a finite computation as well. A missing edge at
   a live state and a stopped state are different cases. *)
Section DeadEnds.
Context {K : signature} (C : contract K) (N : relation K)
  (x : input K) (roots : list (state K)) (edges : state K -> list (frame K))
  (fuel : nat) (entries : forall s, In s roots <-> root C x s)
  (steps : forall s f, In f (edges s) <-> s = source f /\ N x f).

Definition dead_ends :=
  filter (fun r =>
    match position (snd r) with
    | Stopped _ => false
    | At _ => match edges (snd r) with [] => true | _ => false end
    end) (explore roots edges fuel).

Theorem dead_ends_exact h p d :
  In (h,State (At p) d) dead_ends <->
  exec C N x h (State (At p) d) /\ length h <= fuel /\
  ~ exists f, source f = State (At p) d /\ N x f.
Proof.
  unfold dead_ends. rewrite filter_In, (explore_exact C N x roots edges entries steps). simpl.
  split.
  - intros [[Hr Hl] Htest]. split; [assumption|]. split; [assumption|].
    intros (f & He & Hf).
    assert (Hin : In f (edges (State (At p) d))) by (apply steps; auto).
    destruct (edges (State (At p) d)); [contradiction|discriminate].
  - intros (Hr & Hl & Hnone). split; [auto|].
    destruct (edges (State (At p) d)) as [|f fs] eqn:He; [reflexivity|].
    exfalso. apply Hnone. exists f.
    assert (Hin : In f (edges (State (At p) d))) by (rewrite He; now left).
    apply steps in Hin. intuition congruence.
Qed.

Theorem progress_check (done : frontier roots edges fuel = []) :
  dead_ends = [] <-> progress C N x.
Proof.
  split.
  - intros Hempty h p d Hr.
    destruct (edges (State (At p) d)) as [|f fs] eqn:He.
    + exfalso. assert (Hin : In (h,State (At p) d) dead_ends).
      { apply dead_ends_exact. split; [assumption|]. split.
        - now apply (complete_bound C N x roots edges fuel entries steps done h (State (At p) d)).
        - intros (f & Hs & Hf).
          assert (H : In f (edges (State (At p) d))) by (apply steps; auto).
          rewrite He in H. contradiction. }
      rewrite Hempty in Hin. contradiction.
    + exists f. assert (Hin : In f (edges (State (At p) d))) by (rewrite He; now left).
      apply steps in Hin. intuition congruence.
  - intros Hlive. destruct dead_ends as [|[h [pos d]] rest] eqn:He; [reflexivity|].
    assert (Hin : In (h,State pos d) dead_ends) by (rewrite He; now left).
    destruct pos as [p|a].
    + apply dead_ends_exact in Hin as (Hr & _ & Hnone). exfalso. now apply Hnone, (Hlive h).
    + apply filter_In in Hin as [_ Hfalse]. discriminate.
Qed.

Corollary checked_extension (D : decisions K) {I : Type} (read : input K -> state K -> I)
    (done : frontier roots edges fuel = []) (clear : dead_ends = []) s k p h d i :
  let T := compute D x roots edges fuel in
  In (h,d,i) (inputs D read T s k p) ->
  exists suffix a v, In (suffix,a,v) (completions D T s h (State (At p) d)) /\
    run N x (State (At p) d) suffix (State (Stopped a) v) /\
    run N x s (h ++ suffix) (State (Stopped a) v).
Proof.
  exact (every_input_extends D C N x roots edges fuel entries steps read done
          (proj1 (progress_check done) clear) s k p h d i).
Qed.
End DeadEnds.
