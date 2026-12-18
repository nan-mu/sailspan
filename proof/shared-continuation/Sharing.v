From Stdlib Require Import List.
From Continuation Require Import Semantics.
Import ListNotations.

Section Sharing.
Context {S : signature} (M : machine S).

Definition local_relation := state S -> trace S -> state S -> Prop.
Record key := Key {
  node : source S;
  global : input S -> state S -> Prop;
  output : local_relation
}.

Definition key_of (a : arrival S) :=
  Key (site a)
    (fun x s => exists b, arrives M a b /\ original b = x /\ boundary b = s)
    (fun p d s => exists b, arrives M a b /\ current (before b) = p /\
                           emitted b = d /\ boundary b = s).

Definition same_key k h :=
  node k = node h /\
  (forall x s, global k x s <-> global h x s) /\
  (forall p d s, output k p d s <-> output h p d s).

(* Rows remember the original pair at the cut, even several edges later.
   The local output is a second view, never an independent source of rows. *)
Record layer := Layer {
  rows : input S -> state S -> trace S -> point S -> Prop;
  last_output : local_relation
}.

Definition root k :=
  Layer (fun x s t q => global k x s /\ t = [] /\ q = Point (node k) s)
        (output k).

Definition grow l e :=
  Layer
    (fun x s t q => exists p u v, rows l x s u p /\ step M x p e v q /\ t = u ++ v)
    (fun i d o => exists x s u p, rows l x s u p /\ current p = i /\
                                  step M x p e d (Point (target e) o)).

Fixpoint descend (l : layer) (w : word S) : layer :=
  match w with
  | [] => l
  | e :: rest => descend (grow l e) rest
  end.

Definition expand k := descend (root k).

Definition same_layer l r :=
  (forall x s t q, rows l x s t q <-> rows r x s t q) /\
  (forall i d o, last_output l i d o <-> last_output r i d o).

Lemma grow_congruent l r e :
  same_layer l r -> same_layer (grow l e) (grow r e).
Proof.
  intros [H _]. split; simpl.
  - intros x s t q. split; intros (p & u & v & A & B & C);
      exists p, u, v; rewrite H in *; auto.
  - intros i d o. split; intros (x & s & u & p & A & B & C);
      exists x, s, u, p; rewrite H in *; auto.
Qed.

(* One shared subtree, compared at every finite descendant, including
   the empty word where the predecessor output is still visible. *)
Theorem subtree_equal k h :
  same_key k h -> forall w, same_layer (expand k w) (expand h w).
Proof.
  intros [N [G O]] w.
  assert (R : same_layer (root k) (root h)).
  { split; simpl; [intros; now rewrite G, N|exact O]. }
  unfold expand. generalize (root k) (root h) R.
  induction w; simpl; auto using grow_congruent.
Qed.

Lemma descend_spec l w x s t q :
  rows (descend l w) x s t q <->
  exists p u v, rows l x s u p /\ run M x p w v q /\ t = u ++ v.
Proof.
  revert l. induction w as [|e w IH]; intros l; simpl.
  - split.
    + intros H. exists q, t, []. rewrite app_nil_r. auto using stop.
    + intros (p & u & v & H & R & ->). inversion R; subst. now rewrite app_nil_r.
  - rewrite IH. simpl. split.
    + intros (p & u & v & (m & i & j & A & B & ->) & R & ->).
      exists m, i, (j ++ v). rewrite app_assoc. eauto using move.
    + intros (m & i & j & A & R & ->).
      apply run_cons in R as (p & u & v & B & R & ->).
      exists p, (i ++ u), v. rewrite app_assoc. eauto 8.
Qed.

Theorem expand_spec k w x s t q :
  rows (expand k w) x s t q <->
  global k x s /\ run M x (Point (node k) s) w t q.
Proof.
  unfold expand. rewrite descend_spec. simpl. split.
  - intros (p & u & v & [G [-> ->]] & R & ->). auto.
  - intros [G R]. exists (Point (node k) s), [], t. auto.
Qed.

Lemma descend_snoc l w e :
  descend l (w ++ [e]) = grow (descend l w) e.
Proof. revert l. induction w; simpl; auto. Qed.

Theorem child_output_spec a w e i d o :
  last_output (expand (key_of a) (w ++ [e])) i d o <->
  exists b u p, direct M a b w u p /\ current p = i /\
                step M (original b) p e d (Point (target e) o).
Proof.
  unfold expand. rewrite descend_snoc. simpl.
  split.
  - intros (x & s & u & p & H & C & D).
    apply expand_spec in H as [(b & A & <- & <-) R]. exists b, u, p. split; [split; assumption|auto].
  - intros (b & u & p & [A R] & C & D).
    exists (original b), (boundary b), u, p.
    split; [apply expand_spec; split; [exists b; auto|exact R]|auto].
Qed.

(* A lookup uses the exact reference and its joint boundary tuple. *)
Definition recover (l : layer) a b t q :=
  arrives M a b /\ rows l (original b) (boundary b) t q.

Theorem recover_exact a w b t q :
  recover (expand (key_of a) w) a b t q <-> direct M a b w t q.
Proof.
  unfold recover, direct. rewrite expand_spec. split.
  - intros [A [_ R]]. auto.
  - intros [A R]. split; [assumption|]. split; [exists b; auto|exact R].
Qed.

Definition separate a c h b w t q :=
  (h = a \/ h = c) /\ recover (expand (key_of h) w) h b t q.

Definition shared a c h b w t q :=
  (h = a \/ h = c) /\ recover (expand (key_of a) w) h b t q.

Theorem shared_iff_separate a c :
  same_key (key_of a) (key_of c) ->
  forall h b w t q, shared a c h b w t q <-> separate a c h b w t q.
Proof.
  intros K h b w t q.
  destruct (subtree_equal _ _ K w) as [H _].
  unfold shared, separate, recover.
  split; intros [F R]; split; [exact F| |exact F|];
    destruct F as [->| ->]; try exact R; now rewrite H in *.
Qed.

Theorem shared_iff_direct a c :
  same_key (key_of a) (key_of c) ->
  forall h b w t q, shared a c h b w t q <->
                    (h = a \/ h = c) /\ direct M h b w t q.
Proof.
  intros K h b w t q. rewrite shared_iff_separate by exact K.
  unfold separate. now rewrite recover_exact.
Qed.

Theorem recover_execution a c h w x t q :
  same_key (key_of a) (key_of c) -> (h = a \/ h = c) ->
  (reaches M x (stem h ++ incoming h :: w) t q <->
   exists b u, shared a c h b w u q /\ original b = x /\
               t = earlier b ++ (emitted b ++ u)).
Proof.
  intros K F. rewrite split_execution. split;
    intros (b & u & A & X & T); exists b, u.
  - rewrite shared_iff_direct by exact K. auto.
  - rewrite shared_iff_direct in A by exact K. tauto.
Qed.

Definition completed a c h b w t q :=
  shared a c h b w t q /\ terminal M (original b) q.

Corollary completed_exact a c h b w t q :
  same_key (key_of a) (key_of c) ->
  (completed a c h b w t q <->
   (h = a \/ h = c) /\ direct M h b w t q /\ terminal M (original b) q).
Proof. intros K. unfold completed. rewrite shared_iff_direct by exact K. tauto. Qed.
End Sharing.
