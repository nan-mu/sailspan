From Stdlib Require Import List Arith Lia.
From Sailspan.abstraction Require Import Execution Forest Locals Explore.
From Sailspan.input Require Import Build Finite Query.
Import ListNotations.

(* Connect one observation to its own prestate and operand tuple. The
   input tree is computed from the compiled clauses and finite choices.
   The specification mentions only physical reads and native steps. *)
Section Compiled.
Context {K : signature} {L V W U : Type}
  (D : decisions K) (C : contract K)
  (fetch : store K -> L -> V) (commit : store K -> U -> store K)
  (default : V) (P : @program K L V W U) (x : input K)
  (roots : list (state K)) (choices : list W)
  (test : site K -> @clause K L V W U -> list V -> W -> bool) (fuel : nat)
  (entries : forall s, In s roots <-> root C x s)
  (finite : forall w, In w choices)
  (reflects : forall pc c, In c (compile P pc) ->
    forall args w, test pc c args w = true <-> guard (body c) x args w).

Let N := native fetch commit P.
Let edges := expand fetch commit default P x choices test.
Let T := compute D x roots edges fuel.
Let steps := expand_exact fetch commit default P x choices test finite reflects.

Definition read_args (r : @rule K L V W U) (_ : input K) (s : state K) :=
  arguments fetch default (compile_rule r) (data s).

Theorem operand_input s k p h d es op args :
  In (h,d,args) (inputs D (read_args (es,op)) T s k p) <->
  root C x s /\ run N x s h (State (At p) d) /\ route h = k /\
  length h <= fuel /\ map (evaluate (fetch d)) es = args.
Proof.
  unfold T. rewrite (inputs_exact D C N x roots edges fuel entries steps).
  unfold read_args. rewrite operand_values. reflexivity.
Qed.

Variable select : site K -> observation K -> bool.

Theorem compiled_step s k h f t o :
  In (h ++ [f],t,o) (hits D C select T s (Leaf k (mark f))) <->
  root C x s /\ run N x s h (source f) /\ route h = k /\ length h < fuel /\
  N x f /\ t = after f /\ observe C x f = Some o /\ select (origin f) o = true.
Proof.
  unfold T. rewrite (hits_exact D C N x roots edges fuel entries steps),
    run_append, route_snoc, length_app. unfold address. simpl.
  split.
  - intros (Hs & (m & Hp & Hf) & Hk & Hl & p & g & He & Ho & Hsel).
    apply one_step in Hf as (-> & Hf & ->).
    apply app_inj_tail in Hk as [-> _]. apply app_inj_tail in He as [_ ->].
    split; [assumption|]. split; [assumption|]. split; [reflexivity|].
    split; [lia|auto].
  - intros (Hs & Hp & -> & Hl & Hf & -> & Ho & Hsel).
    split; [assumption|]. split.
    + exists (source f). rewrite one_step. auto.
    + split; [reflexivity|]. split; [lia|now exists h,f].
Qed.

(* Each hit identifies its guarded rule and a single witness that
   determines the direction, operation and poststate simultaneously. *)
Theorem hit_binding s k h f t o :
  In (h ++ [f],t,o) (hits D C select T s (Leaf k (mark f))) <->
  length h < fuel /\ t = after f /\ observe C x f = Some o /\ select (origin f) o = true /\
  exists es op args w, In (es,op) (P (origin f)) /\
    In (h,before f,args) (inputs D (read_args (es,op)) T s k (origin f)) /\
    guard op x args w /\ chosen f = branch op x args w /\
    operation f = emit op x args w /\
    after f = State (destination op x args w) (commit (before f) (update op x args w)).
Proof.
  rewrite compiled_step. split.
  - intros (Hs & Hp & Hk & Hl & (es & op & w & Hin & Hg & Hb & He & Ha) & Ht & Ho & Hsel).
    split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [assumption|].
    exists es,op,(map (evaluate (fetch (before f))) es),w.
    split; [assumption|]. split; [|auto]. apply operand_input.
    split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [lia|reflexivity].
  - intros (Hl & Ht & Ho & Hsel & es & op & args & w & Hin & Hinput & Hg & Hb & He & Ha).
    apply operand_input in Hinput as (Hs & Hp & Hk & _ & <-).
    split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [assumption|].
    split; [now exists es,op,w|auto].
Qed.
End Compiled.
