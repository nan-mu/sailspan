(** Use upper bounds on pairs of positions. For any occurrence, the two
    projections need not end at the same depth, and unrelated branches may
    contribute to the bounds. No step chooses a witness independently. *)
From Stdlib Require Import Arith List Lia.
From Sailspan.commutation Require Import Traces Occurrences Memory Events Replay Visits Bridge Cuts Families.
Import ListNotations.

Definition covers_both (spans : list (nat * nat)) i j :=
  exists lo hi, In (lo,hi) spans /\ lo <= i <= hi /\ lo <= j <= hi.

Definition bounds spans u v := forall p, seen u p ->
  covers_both spans (pos u p) (pos v p).

Lemma exact_bound ranges u v :
  contains ranges u v ->
  bounds (map (fun r => (Nat.min (fst r) (snd r), Nat.max (fst r) (snd r))) ranges) u v.
Proof.
  intros C p P. specialize (C p P).
  exists (Nat.min (pos u p) (pos v p)), (Nat.max (pos u p) (pos v p)).
  split; [|lia]. apply in_map_iff. exists (pos u p, pos v p). split; auto.
Qed.

Theorem clamped spans u v bound :
  agree u v -> bounds spans u v ->
  forall n, In n (select bound spans) -> cut u v n.
Proof.
  intros A H n N. apply (proj2 (cut_exact u v n A)).
  apply filter_In in N as [_ F]. rewrite admissible_exact in F.
  intros p P. destruct (H p P) as [l [h [I [X Y]]]].
  specialize (F l h I). lia.
Qed.

(** It suffices to retain the largest endpoint for each starting
    position. This fold computes the certificate in the other direction:
    a cut n is permitted if every span starting strictly earlier ends
    strictly earlier. *)
Fixpoint latest (n : nat) (spans : list (nat * nat)) :=
  match spans with
  | [] => 0
  | (lo,hi) :: t => if lo <? n then Nat.max hi (latest n t) else latest n t
  end.

Lemma latest_exact n spans :
  latest (S n) spans <= n <->
  forall i j, In (i,j) spans -> i <= n -> j <= n.
Proof.
  induction spans as [|[x y] t IH].
  - simpl. split; [tauto|intros; lia].
  - simpl. destruct (x <? S n) eqn:B.
    + apply Nat.ltb_lt in B. rewrite Nat.max_lub_iff, IH. split.
      * intros [Y T] i j [E|I] L; [inversion E; lia|now apply (T i j)].
      * intro F. split; [apply (F x y); auto; lia|].
        intros i j H. apply F. now right.
    + apply Nat.ltb_ge in B. rewrite IH. split.
      * intros T i j [E|I] L; [inversion E; lia|now apply (T i j)].
      * intros F i j H. apply F. now right.
Qed.

Theorem sweep n spans :
  (forall i j, In (i,j) spans -> i <= j) ->
  (latest (S n) spans <= n <-> admissible spans (S n) = true).
Proof.
  intro H. rewrite latest_exact, admissible_exact. split.
  - intros X i j I. specialize (X i j I). specialize (H i j I). lia.
  - intros X i j I. specialize (X i j I). lia.
Qed.

(** All families share the same legal input, execution and external state.
    Missing evidence at even one of these interfaces leaves an obligation. *)
Theorem uniform_replay {X Env} (C : X -> Prop) (external : @contract Env)
    policy (u v : X -> list nat) (f g : X -> visit -> event)
    tag (cover : nat -> list (nat * nat)) (bound : nat -> nat) :
  (forall x, C x -> agree (u x) (v x)) ->
  (forall x p, C x -> seen (u x) p -> f x p = g x p) ->
  (forall x, C x -> between tag (license policy (f x)) (u x) (v x)) ->
  (forall x b, C x ->
    bounds (cover b) (project tag b (u x)) (project tag b (v x))) ->
  (forall x b, C x ->
    local_check (license policy (f x)) (project tag b (u x)) (project tag b (v x))
      (select (bound b) (cover b))) ->
  forall x s t, C x ->
    replay external s (event_word (u x) (f x)) t <->
    replay external s (event_word (v x) (g x)) t.
Proof.
  intros A P B R L x s t H.
  apply (family_replay external policy _ _ _ _ tag (fun b => select (bound b) (cover b))).
  - now apply A.
  - intros. now apply P.
  - now apply B.
  - intro b. apply clamped.
    + apply filtered_agree, A, H.
    + apply R, H.
  - intro b. apply L, H.
Qed.
