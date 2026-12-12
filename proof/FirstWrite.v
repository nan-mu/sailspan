From Stdlib Require Import Arith Lia Bool.

(* One visit to a loop with A and C before the branch, B on the backedge,
   and a packet write on the default edge. Each block can fault; its result
   carries the state actually committed at that point. *)
Inductive outcome (S E : Type) :=
| ok (s : S)
| failed (reason : E) (committed : S).
Arguments ok {S E}.
Arguments failed {S E}.

Section FirstWrite.
Context {S E Args : Type}.
Variables A C B : S -> outcome S E.
Variable guard : S -> bool.
Variable arguments : S -> Args.
Variable write : Args -> S -> outcome S E.

Inductive destination :=
| again (head : S)
| delivered (params : Args) (after : S)
| fault (reason : E) (committed : S).

Definition visit (s : S) :=
  match A s with
  | failed e t => fault e t
  | ok a =>
      match C a with
      | failed e t => fault e t
      | ok c =>
          if guard c then
            match B c with ok b => again b | failed e t => fault e t end
          else
            match write (arguments c) c with
            | ok t => delivered (arguments c) t
            | failed e t => fault e t
            end
      end
  end.

Definition back (s t : S) : Prop :=
  exists a c, A s = ok a /\ C a = ok c /\ guard c = true /\ B c = ok t.
Definition first_here (s : S) (p : Args) (t : S) : Prop :=
  exists a c, A s = ok a /\ C a = ok c /\ guard c = false /\
              p = arguments c /\ write p c = ok t.

Lemma again_spec s t : visit s = again t <-> back s t.
Proof.
  split.
  - unfold visit. destruct (A s) as [a|] eqn:Ha; try discriminate.
    destruct (C a) as [c|] eqn:Hc; try discriminate.
    destruct (guard c) eqn:Hg.
    + destruct (B c) eqn:Hb; inversion 1; subst; now exists a,c.
    + destruct (write (arguments c) c); discriminate.
  - intros (a & c & Ha & Hc & Hg & Hb). unfold visit.
    now rewrite Ha,Hc,Hg,Hb.
Qed.

Lemma write_spec s p t : visit s = delivered p t <-> first_here s p t.
Proof.
  split.
  - unfold visit. destruct (A s) as [a|] eqn:Ha; try discriminate.
    destruct (C a) as [c|] eqn:Hc; try discriminate.
    destruct (guard c) eqn:Hg.
    + destruct (B c); discriminate.
    + destruct (write (arguments c) c) eqn:Hw; inversion 1; subst; now exists a,c.
  - intros (a & c & Ha & Hc & Hg & -> & Hw). unfold visit.
    now rewrite Ha,Hc,Hg,Hw.
Qed.

(* Exactly k successful B executions. Each induction step establishes the
   entry state for the next A; zero iterations still execute A and C. *)
Inductive first_after : nat -> S -> Args -> S -> Prop :=
| at_header s p t : first_here s p t -> first_after 0 s p t
| through_body k s b p t :
    back s b -> first_after k b p t -> first_after (Datatypes.S k) s p t.

Fixpoint nth_head (k : nat) (s : S) : option S :=
  match k with
  | 0 => Some s
  | Datatypes.S j =>
      match visit s with again b => nth_head j b | _ => None end
  end.

Theorem first_write_exact k s p t :
  first_after k s p t <->
  exists head, nth_head k s = Some head /\ first_here head p t.
Proof.
  split.
  - induction 1 as [s p t H|k s b p t Hin Htail IH].
    + now exists s.
    + destruct IH as (h & Hh & Hw). exists h. simpl.
      rewrite (proj2 (again_spec _ _) Hin). auto.
  - revert s. induction k as [|k IH]; intros s (h & Hh & Hw).
    + simpl in Hh. inversion Hh; subst. now constructor.
    + simpl in Hh. destruct (visit s) as [b| |] eqn:Hv; try discriminate.
      eapply through_body with (b:=b); [exact (proj1 (again_spec _ _) Hv)|]. apply IH. now exists h.
Qed.

(* Fuel exhaustion has a separate result. Only a certificate of strict
   progress justifies a universal finite bound. The last visit may fault. *)
Fixpoint execute (fuel : nat) (s : S) : option (nat * destination) :=
  match fuel with
  | 0 => None
  | Datatypes.S f =>
      match visit s with
      | again b => option_map (fun '(k,d) => (Datatypes.S k,d)) (execute f b)
      | terminal => Some (0,terminal)
      end
  end.

Theorem execute_write_iff fuel s k p t :
  execute fuel s = Some (k, delivered p t) <-> k < fuel /\ first_after k s p t.
Proof.
  revert s k. induction fuel as [|f IH]; intros s k.
  - split; [discriminate|lia].
  - simpl. destruct (visit s) as [b|args post|e post] eqn:Hv.
    + split.
      * destruct (execute f b) as [[j d]|] eqn:Hr; simpl; try discriminate.
        intros He; inversion He; subst. apply IH in Hr as [Hlt Hrun].
        split; [lia|]. eapply through_body with (b:=b); [exact (proj1 (again_spec _ _) Hv)|exact Hrun].
      * intros [Hlt Hrun]. inversion Hrun as [s' p' t' Hw|j s' b' p' t' Hb Hrest]; subst.
        -- apply write_spec in Hw. congruence.
        -- apply again_spec in Hb. rewrite Hv in Hb. inversion Hb; subst.
           assert (Hj : j < f) by lia.
           rewrite (proj2 (IH _ _) (conj Hj Hrest)). reflexivity.
    + split.
      * inversion 1; subst. split; [lia|constructor; now apply write_spec].
      * intros [_ Hrun]. inversion Hrun as [s' p' t' Hw|j s' b' p' t' Hb Hrest]; subst.
        -- apply write_spec in Hw. congruence.
        -- apply again_spec in Hb. congruence.
    + split; [discriminate|]. intros [_ Hrun]. inversion Hrun; subst.
      * match goal with H : first_here _ _ _ |- _ => apply write_spec in H end. congruence.
      * match goal with H : back _ _ |- _ => apply again_spec in H end. congruence.
Qed.

Theorem finite_by_rank (I : S -> Prop) (rank : S -> nat)
    (step : forall s b, I s -> back s b -> I b /\ rank b < rank s) :
  forall fuel s, I s -> rank s < fuel -> exists k d, execute fuel s = Some (k,d).
Proof.
  induction fuel as [|f IH]; intros s HI Hlt; [lia|].
  simpl. destruct (visit s) as [b|p t|e t] eqn:Hv; try (do 2 eexists; reflexivity).
  apply again_spec in Hv. destruct (step s b HI Hv) as [Hb Hdec].
  assert (Hf : rank b < f) by lia.
  destruct (IH b Hb Hf) as (k & d & Hrun). rewrite Hrun. do 2 eexists; reflexivity.
Qed.
End FirstWrite.

Print Assumptions first_write_exact.
Print Assumptions execute_write_iff.
Print Assumptions finite_by_rank.
