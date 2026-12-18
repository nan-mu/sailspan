(** Derive safe bounds without pairwise tests of guards. Each bucket is one
    static tree pair and one rank. Elements are positions in the projected
    words for possible local prefix cases. *)
From Stdlib Require Import Arith List Lia.
From Sailspan.commutation Require Import Occurrences Visits Cuts Families Spans.
Import ListNotations.

Definition window (xs : list nat) : nat * nat :=
  match xs with
  | [] => (0,0)
  | x :: ys => (fold_right Nat.min x ys, fold_right Nat.max x ys)
  end.

Lemma inside xs n : In n xs -> fst (window xs) <= n <= snd (window xs).
Proof.
  destruct xs as [|x t]; [inversion 1|].
  unfold window. simpl. induction t as [|a t IH].
  - simpl. intuition lia.
  - simpl. intro H. destruct H as [E|[E|H]].
    + specialize (IH (or_introl E)). lia.
    + lia.
    + specialize (IH (or_intror H)). lia.
Qed.

Lemma window_sorted xs : fst (window xs) <= snd (window xs).
Proof.
  destruct xs as [|x t]; [trivial|].
  pose proof (inside (x::t) x (or_introl eq_refl)). lia.
Qed.

Definition bucket := (visit * list nat)%type.
Definition covers (bs : list bucket) u v :=
  forall p, seen u p -> exists xs,
    In (p,xs) bs /\ In (pos u p) xs /\ In (pos v p) xs.
Definition windows (bs : list bucket) := map (fun b => window (snd b)) bs.

Theorem recovered_bounds bs u v :
  covers bs u v -> bounds (windows bs) u v.
Proof.
  intros C p P. destruct (C p P) as [xs [I [U V]]].
  exists (fst (window xs)), (snd (window xs)). split.
  - apply in_map_iff. exists (p,xs). simpl. rewrite <- surjective_pairing. tauto.
  - now split; apply inside.
Qed.

Lemma windows_sorted bs i j : In (i,j) (windows bs) -> i <= j.
Proof.
  intro H. apply in_map_iff in H. destruct H as [b [E _]].
  pose proof (window_sorted (snd b)) as R. now rewrite E in R.
Qed.

Theorem sound_sweep bs u v n :
  agree u v -> covers bs u v ->
  latest (S n) (windows bs) <= n -> cut u v (S n).
Proof.
  intros A C H. apply (clamped _ _ _ (S n) A (recovered_bounds _ _ _ C)).
  apply filter_In. split.
  - apply in_seq. lia.
  - exact (proj1 (sweep n _ (windows_sorted bs)) H).
Qed.

(** For a legal input a rank can be absent altogether. If it occurs,
    each enabled case appears in the original catalog. The converse is
    unnecessary for soundness and may lose cuts. *)
Example broad_bucket :
  windows [((0,0),[2;1;0;2]); ((1,0), [4;4])] = [(0,2);(4,4)] /\
  select 5 [(0,2);(4,4)] = [0;3;4;5].
Proof. split; reflexivity. Qed.

Example uncovered_case :
  let bs := [((0,0),[0]); ((1,0),[1])] in
  latest 1 (windows bs) = 0 /\ ~ cut [0;1] [1;0] 1 /\
  ~ covers bs [0;1] [1;0].
Proof.
  simpl. repeat split; try reflexivity.
  - intro H. specialize (H 0). discriminate.
  - intro H. destruct (H (0,0) ltac:(vm_compute; lia)) as [xs [I [A B]]].
    simpl in I. destruct I as [E|[E|[]]]; inversion E; subst. vm_compute in B. intuition discriminate.
Qed.
