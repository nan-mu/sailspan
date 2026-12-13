(** A scoped deterministic computation with intermediate tests and
    observations. A false test cuts this alternative. In particular an
    observation already emitted before an unsuccessful test survives. *)
From Stdlib Require Import List Arith Bool.
From Sailspan.extensions Require Export Extension.
Import ListNotations.
Set Implicit Arguments.

Definition links := list (name * name).
Definition diagonal (xs : list name) : links := map (fun x => (x,x)) xs.
Definition matched (G : links) := Forall2 (fun x y => In (x,y) G).

Inductive instruction :=
| Define (destination operation : nat) (args : list name)
| Guard (test : nat) (args : list name)
| Emit (action : nat) (args : list name).
Definition code := list instruction.

(** The certificate lists exactly which slots may be read at a point.
    The same name on the two sides is allowed only when explicitly paired. *)
Inductive aligned : links -> code -> code -> links -> Prop :=
| done G : aligned G [] [] G
| define G i j op xs ys p q D :
    ~In i (map fst G) -> ~In j (map snd G) -> matched G xs ys ->
    aligned ((i,j)::G) p q D ->
    aligned G (Define i op xs::p) (Define j op ys::q) D
| guard G t xs ys p q D : matched G xs ys -> aligned G p q D ->
    aligned G (Guard t xs::p) (Guard t ys::q) D
| emit G k xs ys p q D : matched G xs ys -> aligned G p q D ->
    aligned G (Emit k xs::p) (Emit k ys::q) D.

Lemma alignment_length G p q D : aligned G p q D -> length p = length q.
Proof. intros H; induction H; simpl; congruence. Qed.

Lemma alignment_extends G p q D : aligned G p q D ->
  forall z, In z G -> In z D.
Proof. intros H; induction H; intros z I; auto. apply IHaligned. now right. Qed.

Theorem any_cut G p q D : aligned G p q D ->
  forall n, exists A, aligned G (firstn n p) (firstn n q) A.
Proof.
  intros H; induction H; intros [|n]; simpl; try (eexists; apply done).
  - destruct (IHaligned n) as [A HA]. exists A. now apply define.
  - destruct (IHaligned n) as [A HA]. exists A. now apply guard.
  - destruct (IHaligned n) as [A HA]. exists A. now apply emit.
Qed.

Record semantics (V E : Type) := Semantics {
    eval : nat -> list V -> V;
    test : nat -> list V -> bool;
    observe : nat -> list V -> E
}.

Section Meaning.
Context {V E : Type}.
Definition paired (G : links) (v u : @env V) :=
  forall x y, In (x,y) G -> v x = u y.

Lemma paired_diag xs (v u : @env V) :
  paired (diagonal xs) v u <-> agrees xs v u.
Proof.
  split.
  - intros A i I. apply A. unfold diagonal. now apply in_map with (f:=fun i => (i,i)).
  - intros A x y I. apply in_map_iff in I as [i [H I]]. inversion H; subst. now apply A.
Qed.

Lemma paired_args G v u xs ys :
  matched G xs ys -> paired G v u -> map v xs = map u ys.
Proof.
  intros A P; induction A; simpl; auto. f_equal; auto.
Qed.

Lemma paired_new G i j z v u :
  ~ In i (map fst G) -> ~ In j (map snd G) -> paired G v u ->
  paired ((i,j)::G) (assign v i z) (assign u j z).
Proof.
  intros I J P x y [H|H].
  - inversion H; subst. now rewrite !assign_here.
  - pose proof (in_map fst _ _ H) as X. pose proof (in_map snd _ _ H) as Y.
    simpl in X,Y.
    rewrite <- (assign_elsewhere v i z _ I x X).
    rewrite <- (assign_elsewhere u j z _ J y Y). now apply P.
Qed.

Variable M : semantics V E.
Fixpoint run (p : code) (v : @env V) : list E * option env :=
  match p with
  | [] => ([], Some v)
  | Define i k xs::tl => run tl (assign v i (eval M k (map v xs)))
  | Guard k xs::tl =>
      if test M k (map v xs) then run tl v else ([], None)
  | Emit k xs::tl =>
      let '(w,r) := run tl v in (observe M k (map v xs) :: w, r)
  end.

Definition related (G : links) (a b : option (@env V)) :=
  match a,b with
  | Some v,Some u => paired G v u
  | None,None => True
  | _,_ => False
  end.

Theorem run_exact G p q D : aligned G p q D -> forall v u, paired G v u ->
  fst (run p v) = fst (run q u) /\
  related D (snd (run p v)) (snd (run q u)).
Proof.
  intro A. induction A; intros v u P; simpl.
  - now split.
  - rewrite (paired_args H1 P). apply IHA. now apply paired_new.
  - rewrite (paired_args H P). destruct (test M t (map u ys)); auto.
    split; [reflexivity|exact I].
  - rewrite (paired_args H P).
    specialize (IHA _ _ P). destruct (run p v), (run q u). simpl in *.
    destruct IHA as [L R]. now subst.
Qed.

Corollary observed_prefix G p q D v u : aligned G p q D ->
  paired G v u -> forall n,
    fst (run (firstn n p) v) = fst (run (firstn n q) u).
Proof.
  intros A P n. destruct (any_cut A n) as [T H]. exact (proj1 (run_exact H P)).
Qed.

Lemma append_success p q v w u : run p v = (w, Some u) ->
  run (p ++ q) v = (w ++ fst (run q u), snd (run q u)).
Proof.
  induction p as [|[i k xs|k xs|k xs] tl IH] in v,w |- *; simpl; intros H.
  - inversion H; subst. now destruct (run q u).
  - now apply IH.
  - destruct (test M k (map v xs)); [now apply IH|discriminate].
  - destruct (run tl v) as [w' r] eqn:R. inversion H; subst.
    now rewrite (IH _ _ R).
Qed.

Lemma append_blocked p q v w : run p v = (w,None) ->
  run (p ++ q) v = (w,None).
Proof.
  induction p as [|[i k xs|k xs|k xs] tl IH] in v,w |- *; simpl; intros H.
  - discriminate.
  - now apply IH.
  - destruct (test M k (map v xs)); [now apply IH|exact H].
  - destruct (run tl v) as [w' r] eqn:R. inversion H; subst.
    now rewrite (IH _ _ R).
Qed.
End Meaning.
