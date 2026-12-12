From Stdlib Require Import List.
From Sailspan.abstraction Require Import Execution Locals.
Import ListNotations.

(* A graph edge records the target as well as the choice. An incoming
   jump chain is meaningful even before visiting any ordinary segment. *)
Record edge (K : signature) := Edge {
  src : site K;
  via : option (direction K);
  dst : site K
}.
Arguments Edge {K}.
Arguments src {K}.
Arguments via {K}.
Arguments dst {K}.

Definition projects {K} (f : frame K) (e : edge K) :=
  origin f = src e /\ chosen f = via e /\ position (after f) = At (dst e).

Section FirstArrival.
Context {K : signature} (jump : site K -> Prop) (graph : edge K -> Prop)
  (R : relation K) (x : input K).

(* Structural reachability stops at the first non-jump. The graph may
   overapproximate possible directions. It need not be acyclic. *)
Inductive walk : site K -> list (edge K) -> site K -> Prop :=
| arrive p : ~ jump p -> walk p [] p
| cross e es q : jump (src e) -> graph e -> walk (dst e) es q ->
    walk (src e) (e :: es) q.

(* Each guard and update sees the preceding poststate, starting with
   the actual entry store. Internal effects remain in the witness h. *)
Fixpoint thread (d : store K) (es : list (edge K)) (h : list (frame K)) (u : store K) :=
  match es, h with
  | [], [] => d = u
  | e :: rest, f :: tail =>
      before f = d /\ projects f e /\ R x f /\ thread (data (after f)) rest tail u
  | _, _ => False
  end.

Definition first (p : site K) d es h (q : site K) u :=
  run R x (State (@At K p) d) h (State (@At K q) u) /\
  Forall (fun f => jump (origin f)) h /\ ~ jump q /\ Forall2 projects h es.

Lemma at_next (f : frame K) e (He : projects f e) :
  after f = State (At (dst e)) (data (after f)).
Proof. destruct He as [_ [_ <-]]. now destruct (after f). Qed.

Hypothesis graph_covers : forall f e, R x f -> projects f e -> graph e.

Theorem first_exact p d es h q u :
  first p d es h q u <-> walk p es q /\ thread d es h u.
Proof.
  split.
  - revert p d h. induction es as [|e es IH]; intros p d h (Hr & Hj & Hq & Hp).
    + inversion Hp; subst. inversion Hr; subst. split; [now constructor|reflexivity].
    + inversion Hp as [|f ? tail ? He Htail]; subst.
      inversion Hj; subst. inversion Hr as [|? ? ? Hf Hrun]; subst.
      rewrite (at_next _ _ He) in Hrun.
      assert (Hrest : first (dst e) (data (after f)) es tail q u).
      { repeat split; assumption. }
      apply IH in Hrest as [Hw Ht].
      destruct He as [Hsrc [Hvia Hdst]]. split.
      * rewrite Hsrc. apply cross; auto.
        -- now rewrite <- Hsrc.
        -- eapply graph_covers; [exact Hf|]. repeat split; assumption.
      * simpl. repeat split; auto.
  - intros [Hw Ht]. revert d h Ht.
    induction Hw as [p Hnot | e es q Hj He Hw IH]; intros d h Ht;
      destruct h as [|f tail]; simpl in Ht; try contradiction.
    + subst u. unfold first. repeat split; auto; constructor.
    + destruct Ht as [<- [Hp [Hf Hrest]]].
      destruct (IH _ _ Hrest) as (Hr & Hall & Hq & Hproj).
      unfold first. split.
      * rewrite <- (at_next _ _ Hp) in Hr.
        destruct Hp as [Hsrc _]. rewrite <- Hsrc.
        change (run R x (source f) (f :: tail) (State (@At K q) u)). now constructor.
      * split; [constructor|]; auto using Forall2_cons. now rewrite (proj1 Hp).
Qed.
End FirstArrival.

Section Graph.
Context {K : signature} {L V W D : Type}
  (fetch : store K -> L -> V) (commit : store K -> D -> store K)
  (P : @program K L V W D).

(* An abstract structural graph forgets operand binding and feasibility.
   Retaining both direction and destination still preserves self-loops
   and collisions between distinct directions to the same target. *)
Definition graph (e : edge K) :=
  exists es op x args w,
    In (es,op) (P (src e)) /\
    branch op x args w = via e /\ destination op x args w = At (dst e).

Lemma native_in_graph x f e :
  native fetch commit P x f -> projects f e -> graph e.
Proof.
  intros (es & op & w & Hin & Hg & Hdir & Hop & Hafter) [Hsrc [Hvia Hdst]].
  exists es, op, x, (map (evaluate (fetch (before f))) es), w.
  rewrite Hafter in Hdst. simpl in Hdst. rewrite <- Hsrc. repeat split; congruence.
Qed.

Theorem first_in_graph jump x p d es h q u :
  first jump (native fetch commit P) x p d es h q u <->
  walk jump graph p es q /\ thread (native fetch commit P) x d es h u.
Proof. apply first_exact. apply native_in_graph. Qed.
End Graph.

Print Assumptions first_exact.
Print Assumptions native_in_graph.
Print Assumptions first_in_graph.
