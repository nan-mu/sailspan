From Stdlib Require Import List.
From Continuation Require Import Semantics Sharing Finite.
Import ListNotations.

Section Subtree.
Context {S : signature} (g : @generator S).
Variable pair_eq : equality (input S * state S).

(* Each request describes a finite part of the direction tree. Read can
   also occur at an internal node, alongside requests for its children. *)
Inductive request :=
| Read
| Follow (e : edge S) (rest : request)
| Both (l r : request).

Fixpoint requested (r : request) (w v : word S) : Prop :=
  match r with
  | Read => w = v
  | Follow e rest => requested rest (w ++ [e]) v
  | Both a b => requested a w v \/ requested b w v
  end.

Definition advance (tab : @table S) e : @table S :=
  map (fun '(k, ys) =>
    (k, flat_map (fun '(u, p) =>
          map (fun '(d, q) => (u ++ d, q)) (branches g (fst k) p e)) ys)) tab.

Definition represents (tab : @table S) (l : @layer S) :=
  forall x s t q, (exists ys, In ((x, s), ys) tab /\ In (t, q) ys) <->
                   rows l x s t q.

Lemma advance_spec tab l e :
  represents tab l -> represents (advance tab e) (grow (model g) l e).
Proof.
  intros H x s t q. unfold advance. simpl. split.
  - intros (ys & I & J). apply in_map_iff in I as ([[z r] us] & E & K).
    inversion E; subst. apply in_flat_map in J as ([u p] & U & V).
    apply in_map_iff in V as ([d m] & D & B). inversion D; subst.
    exists p, u, d. split; [apply H; eauto|].
    split; [now apply branches_spec|reflexivity].
  - intros (p & u & d & A & B & ->).
    apply H in A as (ys & I & J). apply branches_spec in B.
    eexists. split.
    + apply in_map_iff. exists ((x, s), ys). split; [reflexivity|assumption].
    + apply in_flat_map. exists (u, p). split; [assumption|].
      apply in_map_iff. exists (d, q). auto.
Qed.

Fixpoint collect (r : request) (w : word S) (tab : @table S) :=
  match r with
  | Read => [(w, tab)]
  | Follow e rest => collect rest (w ++ [e]) (advance tab e)
  | Both a b => collect a w tab ++ collect b w tab
  end.

Lemma collect_indices r w tab v result :
  In (v, result) (collect r w tab) -> map fst result = map fst tab.
Proof.
  revert w tab. induction r as [|e r IH|l L r R]; intros w tab I; simpl in I.
  - destruct I as [H|[]]. now inversion H.
  - rewrite (IH _ _ I). unfold advance. rewrite map_map.
    apply map_ext. intros [k ys]. reflexivity.
  - apply in_app_iff in I as [I|I]; eauto.
Qed.

Definition render h (tree : list (word S * @table S)) :=
  flat_map (fun '(w, tab) => map (fun y => (w, y)) (attach g pair_eq h tab)) tree.

Lemma collect_spec a h r w tab :
  represents tab (expand (model g) (key_of (model g) a) w) ->
  forall v b t q,
  In (v, (b, (t, q))) (render h (collect r w tab)) <->
  requested r w v /\ recover (model g) (expand (model g) (key_of (model g) a) v) h b t q.
Proof.
  revert w tab. induction r as [|e r IH|l L r R]; intros w tab H v b t q.
  - unfold render. simpl. rewrite app_nil_r, in_map_iff.
    split.
    + intros (y & E & I). inversion E; subst.
      rewrite attach_spec in I. unfold index in I. rewrite (H (original b) (boundary b) t q) in I. auto.
    + intros [<- A]. exists (b, (t, q)). split; [reflexivity|].
      rewrite attach_spec. unfold index. now rewrite (H (original b) (boundary b) t q).
  - apply IH. unfold expand. rewrite descend_snoc. now apply advance_spec.
  - simpl. unfold render. rewrite flat_map_app, in_app_iff. fold (render h).
    rewrite (L w tab H), (R w tab H). tauto.
Qed.

Definition make_tree a r := collect r [] (build g pair_eq a []).

Theorem unique_subtree_entries a r v tab :
  In (v, tab) (make_tree a r) -> NoDup (map fst tab).
Proof.
  intros I. rewrite (collect_indices r [] _ _ _ I). apply unique_entries.
Qed.

Theorem render_spec a h r v b t q :
  In (v, (b, (t, q))) (render h (make_tree a r)) <->
  requested r [] v /\ recover (model g) (expand (model g) (key_of (model g) a) v) h b t q.
Proof. apply collect_spec. intros x s u p. apply build_spec. Qed.

Definition independent a c r :=
  (render a (make_tree a r), render c (make_tree c r)).

Definition reuse a c r :=
  let tree := make_tree a r in (render a tree, render c tree).

Definition select {A : Type} (right : bool) (both : A * A) :=
  if right then snd both else fst both.

Theorem independent_spec a c r right v b t q :
  In (v, (b, (t, q))) (select right (independent a c r)) <->
  requested r [] v /\ direct (model g) (select right (a, c)) b v t q.
Proof. destruct right; simpl; now rewrite render_spec, recover_exact. Qed.

Theorem reuse_spec a c r right v b t q :
  same_key (key_of (model g) a) (key_of (model g) c) ->
  (In (v, (b, (t, q))) (select right (reuse a c r)) <->
   requested r [] v /\ direct (model g) (select right (a, c)) b v t q).
Proof.
  intros K. destruct right; simpl; rewrite render_spec.
  - rewrite <- recover_exact. unfold recover.
    destruct (subtree_equal (model g) _ _ K v) as [H _]. now rewrite H.
  - now rewrite recover_exact.
Qed.

Variable site_eq : equality (source S).
Variable local_eq : equality (state S * trace S * state S).

Definition evaluate a c r :=
  if compatible g pair_eq site_eq local_eq a c
  then reuse a c r else independent a c r.

Theorem evaluate_spec a c r right v b t q :
  In (v, (b, (t, q))) (select right (evaluate a c r)) <->
  requested r [] v /\ direct (model g) (select right (a, c)) b v t q.
Proof.
  unfold evaluate. destruct (compatible g pair_eq site_eq local_eq a c) eqn:C.
  - apply reuse_spec. now apply compatible_spec in C.
  - apply independent_spec.
Qed.

Corollary evaluate_iff_independent a c r right answer :
  In answer (select right (evaluate a c r)) <->
  In answer (select right (independent a c r)).
Proof.
  destruct answer as [v [b [t q]]]. now rewrite evaluate_spec, independent_spec.
Qed.
End Subtree.
