From Stdlib Require Import List.
Import ListNotations.
Set Implicit Arguments.

(* The state is an assignment to logical locations. Operations have typed
   inputs and results and may only inspect the operands in their syntax. *)
Inductive term (K V : Type) : Type -> Type :=
| Literal {A} (a : A) : term K V A
| Read (k : K) : term K V V
| Apply {A B} (f : term K V (A -> B)) (x : term K V A) : term K V B.

Arguments Literal {K V A} _.
Arguments Read {K V} _.
Arguments Apply {K V A B} _ _.

Section Language.
  Context {K V : Type}.
  Local Abbreviation T := (term K V).

  Fixpoint eval (s : K -> V) {A} (e : T A) : A :=
    match e in term _ _ B return B with
    | Literal a => a
    | Read k => s k
    | Apply f x => (eval s f) (eval s x)
    end.

  Fixpoint uses {A} (e : T A) : list K :=
    match e with
    | Literal _ => []
    | Read k => [k]
    | Apply f x => uses f ++ uses x
    end.

  (* All reads of a substituted term refer to the original entry. *)
  Fixpoint plug (m : K -> T V) {A} (e : T A) : T A :=
    match e in term _ _ B return T B with
    | Literal a => Literal a
    | Read k => m k
    | Apply f x => Apply (plug m f) (plug m x)
    end.

  Definition agrees (input : K -> V) (m : K -> T V) (s : K -> V) (ks : list K) :=
    forall k, In k ks -> eval input (m k) = s k.

  Lemma agree_app input m s a b :
    agrees input m s (a ++ b) <->
    agrees input m s a /\ agrees input m s b.
  Proof.
    unfold agrees. split.
    - intro H. split; intros k Hk; apply H, in_or_app; auto.
    - intros [Ha Hb] k Hk. apply in_app_or in Hk. destruct Hk; auto.
  Qed.

  Theorem plug_correct {A} (e : T A) input m s :
    agrees input m s (uses e) -> eval input (plug m e) = eval s e.
  Proof.
    induction e; simpl; intro H.
    - reflexivity.
    - apply H. now left.
    - apply agree_app in H as [Hf Hx]. now rewrite (IHe1 Hf), (IHe2 Hx).
  Qed.

  Definition specialize (p : K -> option V) (k : K) : T V :=
    match p k with
    | Some value => Literal value
    | None => Read k
    end.

  Definition fits (p : K -> option V) (s : K -> V) (ks : list K) :=
    forall k value, In k ks -> p k = Some value -> s k = value.

  Theorem specialize_correct p s ks :
    fits p s ks <-> agrees s (specialize p) s ks.
  Proof.
    split.
    - intros H k Hk. unfold specialize. destruct (p k) eqn:E; simpl.
      + symmetry. now apply (H k v).
      + reflexivity.
    - intros H k v Hk E. specialize (H k Hk).
      unfold specialize in H. rewrite E in H. symmetry. exact H.
  Qed.

  Variable eqK : forall k l : K, {k = l} + {k <> l}.

  Definition write {A} (s : K -> A) (k : K) (v : A) (l : K) : A :=
    if eqK k l then v else s l.

  Lemma agree_write input m s k (e : T V) ks :
    agrees input m s (uses e ++ remove eqK k ks) ->
    agrees input (write m k (plug m e)) (write s k (eval s e)) ks.
  Proof.
    intros H l Hl. apply agree_app in H as [Ha Hb]. unfold write.
    destruct (eqK k l) as [->|Hne].
    - now apply plug_correct.
    - apply Hb. now apply in_in_remove.
  Qed.
End Language.
