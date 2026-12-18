From Stdlib Require Import List.
From Sailspan.Quantifiers Require Import Paths Renaming.
From Sailspan.Enums Require Import Registry Prefix Types Tuples Copies.

(* All private operands of a path are interpreted in the same tuple.
   A rejection is represented by absence of a word. The quantifier
   below covers the guard as well as the event list and terminal. *)
Definition single {X E R} (p : path X E R) (x : X) :=
  forall u v, run p x u = run p x v.

Section Typed.
Context {X E R U L : Type}
        (bindings0 : defs X U L)
        (guard0 : term X U L bool)
        (events0 : list (term X U L E))
        (terminal0 : term X U L R).
Definition program := Path U L bindings0 guard0 events0 terminal0.
Definition relocate {V : Type} (D : V = U) := rename program (cast D).

Lemma relocated_run {V : Type} (D : V = U) (x : X) (v : V) :
  run (relocate D) x v = run program x (cast D v).
Proof. apply run_rename. Qed.

Lemma relocated_joint {V : Type} (D : V = U) (x : X) (w : word E R) :
  joint (relocate D) x w <-> joint program x w.
Proof. apply joint_rename. exact (onto D). Qed.

Theorem independent_copies {V W : Type} (B : V = U) (C : W = U) (x : X) :
  (forall (u : V) (v : W), run (relocate B) x u = run (relocate C) x v)
  <-> single program x.
Proof.
  split.
  - intros H u v. destruct (onto B u) as [s <-], (onto C v) as [t <-].
    now rewrite <- (relocated_run B), <- (relocated_run C).
  - intros H u v. rewrite !relocated_run. apply H.
Qed.
End Typed.

(* Instantiate the transports with the actual type traversal. The only
   success premises are well-formed source operands and a checked load.
   There is no requirement on the result of a behavioral comparison. *)
Section Checked.
Context {a : nat} {d : declarations} {block : list sort} {gs : list shape}
        (parsed : source a d block = Some gs).
Context {X E R L : Type}
        (ds : defs X (tuple gs) L)
        (g : term X (tuple gs) L bool)
        (es : list (term X (tuple gs) L E))
        (z : term X (tuple gs) L R).

Theorem checked_path b t u :
  load b d t = Some u ->
  exists hs (D : tuple hs = tuple gs),
    image b d u block = Some hs /\
    inhabited (tuple hs) /\
    (forall x v, run (relocate ds g es z D) x v =
                 run (program ds g es z) x (cast D v)) /\
    (forall x w, joint (relocate ds g es z D) x w <-> joint (program ds g es z) x w).
Proof.
  intro H. destruct (loaded _ _ _ _ H) as [_ B].
  pose proof (copy_domain parsed _ _ B) as I.
  exists (map (retag b) gs), (copy_type parsed _ _ _ B I). split; [exact I|].
  split.
  - rewrite retag_tuple. apply (nonempty a d block gs);
      [eapply recorded_consistent; exact B|assumption].
  - split; [apply relocated_run|apply relocated_joint].
Qed.

Theorem checked_determinacy b c t u v :
  b <> c -> load b d t = Some u -> load c d u = Some v ->
  exists hs js (B : tuple hs = tuple gs) (C : tuple js = tuple gs),
    image b d v block = Some hs /\ image c d v block = Some js /\
    (forall k n, In (k,n) d ->
       exists i j, i <> j /\ slot b d v k = Some i /\ slot c d v k = Some j) /\
    inhabited (tuple gs) /\
    (forall x, (forall (s : tuple hs) (r : tuple js),
        run (relocate ds g es z B) x s = run (relocate ds g es z C) x r)
        <-> single (program ds g es z) x).
Proof.
  intros N P Q. destruct (copy_pair parsed _ _ _ _ _ N P Q) as [I [J [G K]]].
  exists (map (retag b) gs), (map (retag c) gs),
    (retag_tuple b gs), (retag_tuple c gs).
  split; [assumption|]. split; [assumption|]. split; [assumption|].
  split; [assumption|]. apply independent_copies.
Qed.
End Checked.

Section Inclusion.
Context {X E R : Type} (C : X -> Prop) (left right : path X E R).

Definition residual (p q : path X E R) :=
  exists x w, C x /\ joint p x w /\ ~joint q x w.

Theorem residual_preserved {A B : Type}
    (L : A = choices left) (M : B = choices right) :
  residual (rename left (cast L)) (rename right (cast M)) <-> residual left right.
Proof.
  unfold residual. setoid_rewrite (joint_rename left _ (onto L)).
  setoid_rewrite (joint_rename right _ (onto M)). reflexivity.
Qed.
End Inclusion.
