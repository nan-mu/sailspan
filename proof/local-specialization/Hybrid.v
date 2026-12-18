From Stdlib Require Import List Bool PeanoNat.
From Sailspan.Local Require Import Expressions Machine LocalCompiler.
Import ListNotations.
Set Implicit Arguments.

Section Check.
  Context {K V : Type}.
  Variable eqV : forall a b : V, {a = b} + {a <> b}.

  Definition accepts (p : K -> option V) (s : K -> V) (ks : list K) :=
    forallb (fun k =>
      match p k with
      | None => true
      | Some v => if eqV (s k) v then true else false
      end) ks.

  Lemma accepts_iff p s ks : accepts p s ks = true <-> fits p s ks.
  Proof.
    unfold accepts. rewrite forallb_forall. split.
    - intros H k v Hk E. specialize (H k Hk). rewrite E in H.
      destruct (eqV (s k) v); congruence.
    - intros H k Hk. destruct (p k) eqn:E; [|reflexivity].
      specialize (H k v Hk E). destruct (eqV (s k) v); congruence.
  Qed.
End Check.

Inductive transfer_to (P R F : Type) :=
| Next (pc : P)
| Return (value : R)
| Fault (reason : F).
Arguments Next {P R F} _.
Arguments Return {P R F} _.
Arguments Fault {P R F} _.

Inductive ending (P R F : Type) :=
| Success (value : R)
| Failed (reason : F)
| Unresolved (pc : P)
| Cutoff (pc : P).
Arguments Success {P R F} _.
Arguments Failed {P R F} _.
Arguments Unresolved {P R F} _.
Arguments Cutoff {P R F} _.

Section Whole.
  Context {K V E P R F : Type}.
  Variable eqK : forall a b : K, {a = b} + {a <> b}.
  Variable eqV : forall a b : V, {a = b} + {a <> b}.
  Local Abbreviation T := (transfer_to P R F).
  Local Abbreviation C := (command K V E T).
  Local Abbreviation O := (outcome K V E T).
  Local Abbreviation S := (K -> V).
  Local Abbreviation Steps := (P -> C -> S -> list O).

  Variable image : P -> option C.
  (* None requests live execution. Some permits precomputation at this PC.
     The choice of profile is unconstrained and made before a visit. *)
  Variable profile : P -> option (K -> option V).

  Definition live : Steps := fun _ c s => [execute eqK c s].

  Definition hybrid : Steps :=
    fun pc c s =>
      match profile pc with
      | None => live pc c s
      | Some p =>
          if accepts eqV p s (reads eqK c)
          then interpret eqK s s (prepare eqK c p)
          else live pc c s
      end.

  Theorem hybrid_step pc c s : hybrid pc c s = live pc c s.
  Proof.
    unfold hybrid. destruct (profile pc) as [p|]; [|reflexivity].
    destruct (accepts eqV p s (reads eqK c)) eqn:H; [|reflexivity].
    apply prepared_exact. now apply (accepts_iff eqV).
  Qed.

  (* The final store is explicit even at a zero-length cutoff. The log
     retains the full direction results, including state and prior events. *)
  Local Abbreviation Log := (list (P * O) * S * ending P R F)%type.

  Definition prepend (pc : P) (o : O) (r : Log) : Log :=
    let '(l, s, status) := r in ((pc,o) :: l, s, status).

  Fixpoint histories (step : Steps) (fuel : nat) (pc : P) (s : S) : list Log :=
    match fuel with
    | 0 => [([], s, Cutoff pc)]
    | Datatypes.S n =>
        match image pc with
        | None => [([], s, Unresolved pc)]
        | Some c =>
            flat_map (fun o =>
              map (prepend pc o)
                (match destination o with
                 | Next q => histories step n q (after o)
                 | Return v => [([], after o, Success v)]
                 | Fault f => [([], after o, Failed f)]
                 end)) (step pc c s)
        end
    end.

  Theorem hybrid_history fuel pc s :
    histories hybrid fuel pc s = histories live fuel pc s.
  Proof.
    revert pc s. induction fuel as [|n IH]; intros pc s; [reflexivity|].
    cbn [histories]. destruct (image pc) as [c|]; [|reflexivity].
    rewrite hybrid_step. cbn [live flat_map].
    destruct (destination (execute eqK c s)); [now rewrite IH|reflexivity|reflexivity].
  Qed.

  Theorem unique_history fuel pc s :
    exists r, histories hybrid fuel pc s = [r].
  Proof.
    rewrite hybrid_history. revert pc s.
    induction fuel as [|n IH]; intros pc s; [now eexists|].
    cbn [histories]. destruct (image pc) as [c|]; [|now eexists].
    cbn [live flat_map].
    destruct (destination (execute eqK c s)) as [q|v|f]; try now eexists.
    destruct (IH q (after (execute eqK c s))) as [r Hr].
    rewrite Hr. now eexists.
  Qed.

  Theorem length_bound fuel pc s l t status :
    In (l,t,status) (histories hybrid fuel pc s) -> length l <= fuel.
  Proof.
    rewrite hybrid_history. revert pc s l t status.
    induction fuel as [|n IH]; intros pc s l t status H.
    - destruct H as [H|[]]. now inversion H.
    - cbn [histories] in H. destruct (image pc) as [c|].
      + apply in_flat_map in H as [o [_ Hin]].
        apply in_map_iff in Hin as [[[log last] halt] [He Hi]].
        inversion He; subst. simpl. apply le_n_S.
        destruct (destination o) as [q|v|f].
        * eapply IH. exact Hi.
        * destruct Hi as [Hi|[]]. inversion Hi. apply Nat.le_0_l.
        * destruct Hi as [Hi|[]]. inversion Hi. apply Nat.le_0_l.
      + destruct H as [H|[]]. inversion H. apply Nat.le_0_l.
  Qed.

  Definition terminal (z : ending P R F) : Prop :=
    match z with
    | Success _ | Failed _ => True
    | _ => False
    end.

  Lemma persists fuel extra pc s l last z :
    terminal z ->
    In (l,last,z) (histories live fuel pc s) ->
    In (l,last,z) (histories live (fuel + extra) pc s).
  Proof.
    revert pc s l last z. induction fuel as [|n IH]; intros pc s l last z Ht H.
    - destruct H as [H|[]]. inversion H. subst. exact (False_rect _ Ht).
    - cbn [Nat.add histories] in H |- *.
      destruct (image pc) as [c|]; [|assumption].
      apply in_flat_map in H as [o [Ho H]].
      apply in_map_iff in H as [[[l' last'] z'] [He H]].
      apply in_flat_map. exists o. split; [exact Ho|].
      apply in_map_iff. exists (l',last',z'). split; [assumption|].
      destruct (destination o); try assumption.
      eapply IH; [|exact H]. inversion He; subst. exact Ht.
  Qed.

  Theorem terminal_persists fuel extra pc s l last z :
    terminal z ->
    In (l,last,z) (histories hybrid fuel pc s) ->
    In (l,last,z) (histories hybrid (fuel + extra) pc s).
  Proof. rewrite !hybrid_history. apply persists. Qed.

  (* This predicate distinguishes productive unbounded execution from
     getting stuck at a missing instruction or a single budget cutoff. *)
  Definition unbounded (step : Steps) pc s :=
    forall fuel, exists l t q, In (l,t,Cutoff q) (histories step fuel pc s).

  Theorem unbounded_exact pc s :
    unbounded hybrid pc s <-> unbounded live pc s.
  Proof.
    unfold unbounded.
    split; intros H n; destruct (H n) as [l [t [q Hq]]];
      exists l,t,q; rewrite ?hybrid_history in *; assumption.
  Qed.

  Context {X Y : Type}.
  Variable start : X -> P -> S -> Prop.
  Variable observe : Log -> Y.

  Definition behavior (step : Steps) (fuel : nat) (x : X) (y : Y) :=
    exists pc s r, start x pc s /\ In r (histories step fuel pc s) /\ observe r = y.

  Theorem behavior_exact fuel x y :
    behavior hybrid fuel x y <-> behavior live fuel x y.
  Proof.
    unfold behavior. split; intros [pc [s [r [Hs [Hr Ho]]]]];
      exists pc, s, r; rewrite ?hybrid_history in *; auto.
  Qed.
  (* The unindexed finite behavior excludes cutoffs and missing code. *)
  Definition completed (step : Steps) x y :=
    exists n pc s l t z,
      start x pc s /\ In (l,t,z) (histories step n pc s) /\
      terminal z /\ observe (l,t,z) = y.

  Theorem completed_exact x y : completed hybrid x y <-> completed live x y.
  Proof.
    unfold completed. split;
      intros [n [pc [s [l [t [z [Hs [Hr [Ht Ho]]]]]]]]];
      exists n,pc,s,l,t,z; rewrite ?hybrid_history in *; auto.
  Qed.

  Theorem all_finite x y :
    (exists n, behavior hybrid n x y) <-> (exists n, behavior live n x y).
  Proof.
    split; intros [n H]; exists n; apply (behavior_exact n x y); assumption.
  Qed.
End Whole.
