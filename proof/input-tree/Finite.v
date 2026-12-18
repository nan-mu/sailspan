From Stdlib Require Import List Arith Lia Permutation.
From Sailspan.abstraction Require Import Execution Forest Explore.
From Sailspan.input Require Import Trie Build.
Import ListNotations.

Section Enumeration.
Context {K : signature}.

(* Pair each walk with its actual start before combining the roots. *)
Definition samples (roots : list (state K)) edges fuel : list (sample K) :=
  flat_map (fun s => map (fun r => (s,fst r)) (walk edges fuel s)) roots.

Fixpoint finish_at (s : state K) (h : list (frame K)) :=
  match h with [] => s | f :: rest => finish_at (after f) rest end.

Lemma finish_run (N : relation K) x s h t :
  run N x s h t -> finish_at s h = t.
Proof. intros Hr. induction Hr; [reflexivity|assumption]. Qed.

Context (D : decisions K) (C : contract K) (N : relation K) (x : input K)
        (roots : list (state K)) (edges : state K -> list (frame K)) (fuel : nat).

Definition compute := build D x (samples roots edges fuel).

Hypothesis entries : forall s, In s roots <-> root C x s.
Hypothesis steps : forall s f, In f (edges s) <-> s = source f /\ N x f.

Theorem samples_exact s h :
  In (s,h) (samples roots edges fuel) <->
  root C x s /\ run N x s h (finish_at s h) /\ length h <= fuel.
Proof.
  unfold samples. rewrite in_flat_map. split.
  - intros (u & Hu & Hm). apply in_map_iff in Hm as ([p t] & He & Hin).
    inversion He; subst. apply entries in Hu.
    apply (walk_exact N x edges steps) in Hin as [Hr Hlen].
    rewrite (finish_run _ _ _ _ _ Hr). auto.
  - intros (Hs & Hr & Hlen). exists s. rewrite entries. split; [assumption|].
    apply in_map_iff. exists (h,finish_at s h). split; [reflexivity|].
    now apply (walk_exact N x edges steps).
Qed.

Theorem tree_exact k s h t :
  In (s,h) (recover D compute k) /\ finish_at s h = t <->
  root C x s /\ run N x s h t /\ route h = k /\ length h <= fuel.
Proof.
  unfold compute. rewrite recover_exact. split.
  - intros [[(tail & Hin) Hk] <-].
    apply samples_exact in Hin as (Hs & Hr & Hlen).
    apply run_append in Hr as (u & Hp & _).
    rewrite (finish_run _ _ _ _ _ Hp). rewrite length_app in Hlen.
    split; [assumption|]. split; [assumption|]. split; [assumption|lia].
  - intros (Hs & Hr & Hk & Hlen). rewrite (finish_run _ _ _ _ _ Hr).
    split; [split; [|assumption]|reflexivity].
    exists []. rewrite app_nil_r, samples_exact, (finish_run _ _ _ _ _ Hr). auto.
Qed.

Lemma complete_bound (done : frontier roots edges fuel = []) h t :
  exec C N x h t -> length h <= fuel.
Proof.
  rewrite <- (empty_frontier_exact C N x roots edges entries steps fuel done),
          (explore_exact C N x roots edges entries steps). tauto.
Qed.

Theorem complete_tree (done : frontier roots edges fuel = []) k s h t :
  In (s,h) (recover D compute k) /\ finish_at s h = t <->
  root C x s /\ run N x s h t /\ route h = k.
Proof.
  rewrite tree_exact. split; [tauto|]. intros (Hs & Hr & Hk).
  split; [assumption|]. split; [assumption|]. split; [assumption|].
  apply (complete_bound done h t). now exists s.
Qed.

(* The relational table from Forest is a consequence of decoding. *)
Corollary complete_cell (done : frontier roots edges fuel = []) k t :
  (exists s h, In (s,h) (recover D compute k) /\ finish_at s h = t) <->
  cell C N x k t.
Proof.
  rewrite cell_realized. split.
  - intros (s & h & H). apply (complete_tree done) in H as (Hs & Hr & Hk).
    exists h. rewrite replay_exact, forward_exact. split; [now exists s|assumption].
  - intros (h & H). rewrite replay_exact, forward_exact in H.
    destruct H as [(s & Hs & Hr) Hk]. exists s,h. now apply complete_tree.
Qed.
End Enumeration.

Section Ordering.
Context {K : signature} (D : decisions K) (x : input K).

Theorem routes_reorder xs ys (H : forall e, In e xs <-> In e ys) :
  Permutation (routes D (build D x xs)) (routes D (build D x ys)).
Proof.
  apply NoDup_Permutation; try apply NoDup_nodup. intros k.
  rewrite !routes_exact. split; intros (s & h & Hin); exists s,h.
  - exact (Permutation_in _ (reorder D x xs ys H k) Hin).
  - exact (Permutation_in _ (Permutation_sym (reorder D x xs ys H k)) Hin).
Qed.

(* Different enumeration orders, or even repeated roots and repeated
   candidate edges, yield the same decoded buckets. *)
Theorem enumeration_invariant C N roots roots' edges edges' fuel
    (E : forall s, In s roots <-> root C x s)
    (E' : forall s, In s roots' <-> root C x s)
    (S : forall s f, In f (edges s) <-> s = source f /\ N x f)
    (S' : forall s f, In f (edges' s) <-> s = source f /\ N x f) k :
  Permutation (recover D (compute D x roots edges fuel) k)
              (recover D (compute D x roots' edges' fuel) k).
Proof.
  apply reorder. intros [s h].
  rewrite (samples_exact C N x roots edges fuel E S),
          (samples_exact C N x roots' edges' fuel E' S'). reflexivity.
Qed.
End Ordering.
