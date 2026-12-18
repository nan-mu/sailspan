From Stdlib Require Import List.
From Sailspan.Quantifiers Require Import Paths.

(* A renamed private tuple v gives the old names the values read by r v.
   The transformation traverses syntax, including every definition body.
   Neither the common input nor a local slot can be captured. *)
Section Rename.
Context {X U V : Type} (r : V -> U).

Fixpoint rename_term {L A} (t : term X U L A) : term X V L A :=
  match t with
  | Input => Input
  | Private => App (Const r) Private
  | Locals => Locals
  | Const a => Const a
  | App f a => App (rename_term f) (rename_term a)
  end.

Lemma eval_rename {L A} x v l (t : term X U L A) :
  eval x v l (rename_term t) = eval x (r v) l t.
Proof. induction t; simpl; congruence. Qed.

Fixpoint rename_defs {L} (d : defs X U L) : defs X V L :=
  match d with
  | Empty => Empty
  | Bind ds t => Bind (rename_defs ds) (rename_term t)
  end.

Lemma execute_rename {L} x v (d : defs X U L) :
  execute x v (rename_defs d) = execute x (r v) d.
Proof.
  induction d as [|L A ds IH t]; simpl; [reflexivity|].
  now rewrite IH, eval_rename.
Qed.

Lemma equations_rename {L} x v (d : defs X U L) l :
  equations x v (rename_defs d) l <-> equations x (r v) d l.
Proof. now rewrite !equations_exact, execute_rename. Qed.
End Rename.

Section Paths.
Context {X E R : Type} (p : path X E R) {V : Type} (r : V -> choices p).

Definition rename : path X E R :=
  Path V (scope p) (rename_defs r (bindings p)) (rename_term r (guard p))
    (map (rename_term r) (events p)) (rename_term r (terminal p)).

Theorem run_rename x (v : V) : run rename x v = run p x (r v).
Proof.
  unfold run, emit. cbn [rename bindings guard events terminal].
  rewrite execute_rename, !eval_rename, map_map.
  destruct (eval x (r v) (execute x (r v) (bindings p)) (guard p)); [|reflexivity].
  f_equal. f_equal. apply map_ext. intro t. apply eval_rename.
Qed.

(* A permutation of one tuple type suffices. Surjectivity also permits
   padding with unused coordinates provided they can be populated. *)
Theorem joint_rename (onto : forall u, exists v, r v = u) x w :
  joint rename x w <-> joint p x w.
Proof.
  rewrite !joint_exact. split.
  - intros (v & H). exists (r v). now rewrite <- run_rename.
  - intros (u & H). destruct (onto u) as (v & <-).
    exists v. now rewrite run_rename.
Qed.
End Paths.

Corollary alpha_rename {X E R} (p : path X E R)
    (r inv : choices p -> choices p) (undo : forall u, r (inv u) = u) x w :
  joint (rename p r) x w <-> joint p x w.
Proof. apply joint_rename. intro u. now exists (inv u). Qed.
