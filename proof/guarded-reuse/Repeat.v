(** A repeated guard block over unchanged inputs neither admits nor
    removes assignments. Every repeated observation still occurs. *)
From Stdlib Require Import List Arith.
From Sailspan.reuse Require Export Alignment.
Import ListNotations.
Set Implicit Arguments.

Definition copy_of (X : list name) (p q : code) :=
  exists D, check (diagonal X) p q = Some D.

Section Repetition.
Context {V E : Type} (M : semantics V E).

Lemma frame_left G p q D : aligned G p q D -> forall v w u,
  run M p v = (w,Some u) -> agrees (map fst G) v u.
Proof.
  intro A. induction A; intros v w u R; simpl in R.
  - inversion R; subst. red; easy.
  - eapply agree_trans.
    + exact (assign_elsewhere v i (eval M op (map v xs)) _ H).
    + intros x I. apply (IHA _ _ _ R). now right.
  - destruct (test M t (map v xs)); [eapply IHA; eauto|discriminate].
  - destruct (run M p v) as [w' r] eqn:Hrun. inversion R; subst.
    eapply IHA; eauto.
Qed.

Lemma diagonal_fst X : map fst (diagonal X) = X.
Proof. unfold diagonal. rewrite map_map. apply map_id. Qed.

Lemma repeat_once X p q v w u v' :
  copy_of X p q -> run M p v = (w,Some u) -> agrees X v v' ->
  exists u', run M q v' = (w,Some u') /\ agrees X v u'.
Proof.
  intros [D C] R A. apply check_sound in C.
  pose proof (frame_left C _ R) as F. rewrite diagonal_fst in F.
  apply paired_diag in A.
  destruct (run_exact M C A) as [W P].
  rewrite R in W,P. destruct (run M q v') as [w' [u'|]]; simpl in *; [|contradiction].
  subst. exists u'. split; [easy|]. eapply agree_trans; [exact F|].
  apply paired_diag. intros a b H. apply P. now apply (alignment_extends C).
Qed.

Lemma repeat_many X p qs v w u :
  run M p v = (w,Some u) -> Forall (copy_of X p) qs ->
  forall a, agrees X v a ->
  exists b, run M (concat qs) a = (concat (repeat w (length qs)),Some b)
    /\ agrees X v b.
Proof.
  intros P Q. induction Q; intros a A.
  - exists a; auto.
  - destruct (repeat_once H P A) as [t [S T]].
    destruct (IHQ t T) as [b [R B]].
    exists b. split; [|exact B]. simpl. rewrite (append_success M x (concat l) a S),R.
    reflexivity.
Qed.

Theorem repeated_word X p qs v w u :
  run M p v = (w,Some u) -> Forall (copy_of X p) qs ->
  exists b, run M (p ++ concat qs) v =
    (concat (repeat w (S (length qs))), Some b).
Proof.
  intros P Q. destruct qs as [|q qs].
  - exists u. simpl. now rewrite !app_nil_r.
  - pose proof (Forall_inv Q) as [D C]. apply check_sound in C.
    pose proof (frame_left C _ P) as F. rewrite diagonal_fst in F.
    destruct (repeat_many P Q F) as [b [R _]]. exists b.
    rewrite (append_success M p (concat (q::qs)) v P), R. reflexivity.
Qed.

Definition enabled p v := exists w u, run M p v = (w,Some u).

Theorem no_new_filter X p qs : Forall (copy_of X p) qs ->
  forall v, enabled (p ++ concat qs) v <-> enabled p v.
Proof.
  intros H v. split.
  - intros [a [b B]]. destruct (run M p v) as [w [u|]] eqn:R.
    + now exists w,u.
    + rewrite (append_blocked M p (concat qs) v R) in B. discriminate.
  - intros [w [u R]]. destruct (repeated_word v R H) as [b B]. eexists; exists b; exact B.
Qed.

Theorem under_any_contract X p qs (C : @env V -> Prop) :
  Forall (copy_of X p) qs ->
  ((exists v, C v /\ enabled (p ++ concat qs) v) <-> exists v, C v /\ enabled p v).
Proof.
  intro H. split; intros [v [A P]]; exists v; split; auto;
    now rewrite (no_new_filter H) in *.
Qed.
End Repetition.
