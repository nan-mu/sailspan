From Stdlib Require Import List.
Import ListNotations.

(* X binds the common entry data and external-world strategy. Both sides
   evaluate every guard and every output at exactly that x. O is a complete
   logical observation, e.g. [observation] below. A fault retains its prefix.
   Physical PCs, path identifiers and private layout need no correspondence. *)
Inductive ending (Value Fault : Type) :=
| Returned (v : Value)
| Faulted (f : Fault).
Arguments Returned {Value Fault}.
Arguments Faulted {Value Fault}.

Record observation (Event Value Fault : Type) := observe {
  events : list Event;
  last_state : ending Value Fault
}.
Arguments observe {Event Value Fault}.
Arguments events {Event Value Fault}.
Arguments last_state {Event Value Fault}.

Record path (X O : Type) := guarded {
  guard : X -> bool;
  output : X -> O
}.
Arguments guarded {X O}.
Arguments guard {X O}.
Arguments output {X O}.

Inductive obligation :=
| UnresolvedPath | BudgetExhausted | UnsupportedEffect | UnverifiedSummary.

Record summary (X O : Type) := summarize {
  paths : list (path X O);
  pending : X -> option obligation
}.
Arguments summarize {X O}.
Arguments paths {X O}.
Arguments pending {X O}.

(* Some o is a complete execution. None represents any possible execution
   outside the finite observation model (including divergence). A producer
   must account for such executions even when another run returns normally. *)
Definition program (X O : Type) := X -> option O -> Prop.

Section Semantics.
Context {X O : Type}.

Definition outputs (s : summary X O) (x : X) : list O :=
  map (fun p => output p x) (filter (fun p => guard p x) (paths s)).

Lemma outputs_spec s x (o : O) :
  In o (outputs s x) <->
  exists p : path X O, In p (paths s) /\ guard p x = true /\ output p x = o.
Proof.
  unfold outputs. rewrite in_map_iff. split.
  - intros (p & He & Hin). apply filter_In in Hin. exists p. tauto.
  - intros (p & Hin & Hg & He). exists p. split; [exact He|].
    apply filter_In. now split.
Qed.

(* Guard coverage is a domain check. The second field of [certificate]
   below separately accounts for ALL nondeterministic alternatives. *)
Inductive gap := MissingGuard | Pending (why : obligation).

Definition obstruction (s : summary X O) (x : X) : option gap :=
  match pending s x, outputs s x with
  | Some why, _ => Some (Pending why)
  | None, [] => Some MissingGuard
  | None, _ :: _ => None
  end.

Lemma clear_iff (s : summary X O) x :
  obstruction s x = None <-> pending s x = None /\ outputs s x <> [].
Proof.
  unfold obstruction. destruct (pending s x), (outputs s x); intuition congruence.
Qed.

Variable C : X -> bool.

Record certificate (P : program X O) (s : summary X O) : Prop := {
  supported : forall x p, C x = true -> In p (paths s) ->
    guard p x = true -> P x (Some (output p x));
  accounted : forall x z, C x = true -> P x z ->
    (exists why, pending s x = Some why) \/
    exists p, In p (paths s) /\ guard p x = true /\ z = Some (output p x)
}.

Definition covered (s : summary X O) :=
  forall x, C x = true -> obstruction s x = None.

Lemma exact_at P s (cert : certificate P s) x
    (legal : C x = true) (ok : obstruction s x = None) z :
  P x z <-> exists o, z = Some o /\ In o (outputs s x).
Proof.
  split.
  - intro H. destruct (accounted _ _ cert x z legal H) as
      [(why & Hu)|(p & Hin & Hg & ->)].
    + apply clear_iff in ok. destruct ok as [Hnone _]. congruence.
    + exists (output p x). split; [reflexivity|].
      apply outputs_spec. exists p. auto.
  - intros (o & -> & Hin). apply outputs_spec in Hin.
    destruct Hin as (p & Hp & Hg & <-). now apply (supported _ _ cert).
Qed.

Lemma exact_outputs P s (cert : certificate P s) (ok : covered s) x
    (legal : C x = true) z :
  P x z <-> exists o, z = Some o /\ In o (outputs s x).
Proof. exact (exact_at P s cert x legal (ok x legal) z). Qed.

Lemma exact_member P s (cert : certificate P s) x
    (legal : C x = true) (ok : obstruction s x = None) o :
  In o (outputs s x) <-> P x (Some o).
Proof.
  rewrite (exact_at P s cert x legal ok). split.
  - intro Hin. exists o. auto.
  - intros (v & He & Hv). now injection He as ->.
Qed.

Lemma all_complete P s (cert : certificate P s) (ok : covered s) :
  forall x, C x = true -> (exists o, P x (Some o)) /\ ~ P x None.
Proof.
  intros x Hx. split.
  - destruct (proj1 (clear_iff s x) (ok x Hx)) as [_ Hne].
    destruct (outputs s x) as [|o os] eqn:Ho; [contradiction|].
    exists o. apply (exact_outputs _ _ cert ok x Hx). exists o.
    rewrite Ho. simpl. auto.
  - rewrite (exact_outputs _ _ cert ok x Hx). intros (? & H & _). discriminate.
Qed.

Definition includes (P Q : program X O) :=
  forall x, C x = true -> forall z, P x z -> Q x z.

Definition same_behavior (P Q : program X O) :=
  forall x, C x = true -> forall z, P x z <-> Q x z.

Variable eqO : forall a b : O, {a = b} + {a <> b}.

(* Search for a source observation outside the entire enabled target set.
   List order only determines which witness to return. *)
Definition residual (s t : summary X O) (x : X) : option O :=
  let ys := outputs t x in
  find (fun o => if in_dec eqO o ys then false else true) (outputs s x).

Lemma residual_hit s t x o :
  residual s t x = Some o -> In o (outputs s x) /\ ~ In o (outputs t x).
Proof.
  unfold residual. intro H. apply find_some in H. destruct H as [Hin Hout].
  destruct (in_dec eqO o (outputs t x)); [discriminate|auto].
Qed.

Lemma residual_clear s t x :
  residual s t x = None <-> incl (outputs s x) (outputs t x).
Proof.
  split.
  - unfold residual. intros H o Hin.
    pose proof (find_none _ _ H o Hin) as Hout.
    cbv beta in Hout.
    destruct (in_dec eqO o (outputs t x)); [assumption|discriminate].
  - intro H. destruct (residual s t x) as [o|] eqn:Hr; [|reflexivity].
    destruct (residual_hit _ _ _ _ Hr) as [Hin Hout]. now exfalso; apply Hout, H.
Qed.

Theorem guarded_residual s t :
  (exists x o, C x = true /\ residual s t x = Some o) <->
  exists x p, C x = true /\ In p (paths s) /\ guard p x = true /\
    ~ exists q, In q (paths t) /\ guard q x = true /\ output q x = output p x.
Proof.
  split.
  - intros (x & o & Hx & H). apply residual_hit in H.
    destruct H as [Hin Hout]. rewrite outputs_spec in Hin, Hout.
    destruct Hin as (p & Hp & Hg & <-). exists x, p. auto.
  - intros (x & p & Hx & Hp & Hg & Hout).
    destruct (residual s t x) as [o|] eqn:Hr; [exists x, o; auto|].
    apply residual_clear in Hr. exfalso. apply Hout, outputs_spec, Hr, outputs_spec.
    exists p. auto.
Qed.

Theorem residual_inclusion P Q s t
    (cs : certificate P s) (ct : certificate Q t) (hs : covered s) (ht : covered t) :
  (forall x, C x = true -> residual s t x = None) <-> includes P Q.
Proof.
  split.
  - intros H x Hx z Hz. apply (exact_outputs _ _ cs hs x Hx) in Hz.
    destruct Hz as (o & -> & Hin). apply (exact_outputs _ _ ct ht x Hx).
    exists o. split; [reflexivity|]. now apply (proj1 (residual_clear _ _ _) (H x Hx)).
  - intros H x Hx. apply residual_clear. intros o Hin.
    specialize (H x Hx (Some o)). rewrite (exact_outputs _ _ cs hs x Hx),
      (exact_outputs _ _ ct ht x Hx) in H.
    destruct (H (ex_intro _ o (conj eq_refl Hin))) as (y & He & Hy).
    now injection He as ->.
Qed.

Theorem both_residuals P Q s t
    (cs : certificate P s) (ct : certificate Q t) (hs : covered s) (ht : covered t) :
  ((forall x, C x = true -> residual s t x = None) /\
   (forall x, C x = true -> residual t s x = None)) <-> same_behavior P Q.
Proof.
  rewrite (residual_inclusion _ _ _ _ cs ct hs ht),
    (residual_inclusion _ _ _ _ ct cs ht hs).
  unfold includes, same_behavior. firstorder.
Qed.

(* A counterexample reports every possible opposing observation at x.
   Two unequal samples alone cannot refute nondeterministic equivalence. *)
Definition witness (P Q : program X O) x o (ys : list O) :=
  C x = true /\ P x (Some o) /\ ~ Q x (Some o) /\ ys <> [] /\
  forall y, In y ys <-> Q x (Some y).

Theorem residual_witness P Q s t
    (cs : certificate P s) (ct : certificate Q t) (hs : covered s) (ht : covered t)
    x o (Hx : C x = true) :
  residual s t x = Some o -> witness P Q x o (outputs t x).
Proof.
  intro H. apply residual_hit in H. destruct H as [Hin Hout].
  pose proof (exact_member _ _ ct x Hx (ht x Hx)) as Htarget.
  unfold witness. split; [assumption|]. split.
  - now apply (exact_member _ _ cs x Hx (hs x Hx)).
  - rewrite <- Htarget. split; [assumption|]. split; [|assumption].
    now apply (proj1 (clear_iff t x) (ht x Hx)).
Qed.
End Semantics.

Print Assumptions guarded_residual.
Print Assumptions both_residuals.
Print Assumptions residual_witness.
