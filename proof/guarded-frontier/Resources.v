(** Sufficient budgets for a complete, finite expansion. The number of
    visits and the number of additional branch slots are separate. *)
From Stdlib Require Import List Arith Lia.
From Sailspan.frontier Require Import Frontier Progress.
Import ListNotations.
Set Implicit Arguments.

Fixpoint sum_by {X : Type} (f : X -> nat) (l : list X) :=
  match l with [] => 0 | x::xs => f x + sum_by f xs end.

Lemma sum_by_app {X} (f : X -> nat) a b :
  sum_by f (a ++ b) = sum_by f a + sum_by f b.
Proof. induction a; simpl; lia. Qed.
Lemma sum_mapped {X Y} (f : Y -> nat) (g : X -> Y) a :
  sum_by f (map g a) = sum_by (fun x => f (g x)) a.
Proof. induction a; simpl; congruence. Qed.

Section Resources.
Context {N A : Type}.
Variable next : N -> option (list N).
Variable result : N -> A.

Fixpoint cost (fork : bool) (d : nat) (n : N) : nat :=
  let unit := if fork then 0 else 1 in
  match d, next n with
  | S k, Some (c :: cs) =>
      (if fork then length cs else 1) + sum_by (cost fork k) (c :: cs)
  | _, _ => unit
  end.
Definition charge fork (j : @Job N) :=
  cost fork (remaining j) (current j).
Definition total fork := sum_by (charge fork).

Lemma terminal_cost j :
  next (current j) = None -> forall fork, charge fork j = if fork then 0 else 1.
Proof.
  intros E b. unfold charge. destruct (remaining j); cbn [cost]; now rewrite ?E.
Qed.

Lemma fork_cost j d c cs :
  remaining j = S d -> next (current j) = Some (c :: cs) ->
  forall fork, charge fork j = (if fork then length cs else 1)
    + total fork (spawn j (c :: cs)).
Proof.
  intros D E b. unfold total, spawn. rewrite sum_mapped.
  unfold charge. cbn [child remaining current]. rewrite D. cbn [cost]. now rewrite E.
Qed.

Lemma split_finite j d c cs :
  remaining j = S d -> next (current j) = Some (c :: cs) ->
  finite next j -> forall x, In x (spawn j (c :: cs)) -> finite next x.
Proof.
  intros D E B x I. unfold finite in *. rewrite D, bounded_unfold, E in B.
  apply in_map_iff in I as [y [<- I]]. simpl. rewrite D. now apply B.
Qed.

Lemma schedule_sufficient fuel spare q :
  (forall j, In j q -> finite next j) ->
  total false q <= fuel -> total true q <= spare ->
  complete (schedule next result fuel spare q).
Proof.
  revert spare q. induction fuel as [|k IH]; intros spare q F W P.
  - destruct q as [|j q]; [intros u I; contradiction|].
    change (cost false (remaining j) (current j) + total false q <= 0) in W.
    destruct (remaining j); cbn [cost] in W; try lia.
    destruct (next (current j)) as [[|c cs]|]; lia.
  - destruct q as [|j q]; [intros u I; contradiction|].
    assert (B : finite next j) by (apply F; now left).
    assert (T : forall x, In x q -> finite next x) by (intros; apply F; now right).
    change (charge false j + total false q <= S k) in W.
    change (charge true j + total true q <= spare) in P.
    cbn [schedule]. destruct (next (current j)) as [[|c cs]|] eqn:E.
    + unfold finite in B. now rewrite bounded_unfold, E in B.
    + destruct (remaining j) as [|d] eqn:D.
      * unfold finite in B. now rewrite D, bounded_unfold, E in B.
      * rewrite (fork_cost j D E true) in P.
        rewrite (fork_cost j D E false) in W.
        assert ((length cs <=? spare) = true) as V by (apply Nat.leb_le; lia).
        rewrite V. apply IH.
        -- intros x X. apply in_app_iff in X as [X|X]; [now apply T|].
           eapply split_finite; eauto.
        -- unfold total in *. rewrite sum_by_app. lia.
        -- unfold total in *. rewrite sum_by_app. lia.
    + rewrite (terminal_cost j E false) in W.
      intros u [U|I].
      * unfold seal in U. rewrite E in U. discriminate.
      * eapply (IH spare q T); [lia|lia|exact I].
Qed.

Theorem finite_complete n d fuel spare :
  bounded next d n -> cost false d n <= fuel -> cost true d n <= spare ->
  let es := schedule next result fuel spare [job d [] n] in
    complete es /\ forall w a, In (Known w a) es <-> Run next result n w a.
Proof.
  intros B W P es. assert (C : complete es).
  { apply schedule_sufficient.
    - intros j [<-|I]; [exact B|contradiction].
    - unfold total. simpl. unfold charge. simpl. lia.
    - unfold total. simpl. unfold charge. simpl. lia. }
  split; [exact C|]. intros w a. now apply closed_exact.
Qed.
End Resources.
