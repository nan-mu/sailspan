From Stdlib Require Import NArith List Lia PeanoNat.
From Sailspan Require Import BlockSummary.
Import ListNotations.

(* Rewrite just the consumer of an earlier add. Other live users of the
   producer keep the same temp. A stale or forward index gets no rewrite. *)
Section Chain.
Context {Slot : Type}.
Definition fold_add (nodes : list (@expression Slot)) (consumer : @expression Slot) :=
  match consumer with
  | expr add w (temp id) (literal b) =>
      match nth_error nodes id with
      | Some (expr add v base (literal a)) =>
          if N.eqb w v then expr add w base (literal (calc add w a b)) else consumer
      | _ => consumer end
  | _ => consumer end.

Definition history (s : @state Slot) (es : list (@expression Slot)) (vs : list N) :=
  forall n e, nth_error es n = Some e ->
     exists v, nth_error vs n = Some v /\ eval_expr s vs e = Some v.

Lemma value_history s es : forall vs,
  eval_nodes s [] es = Some vs -> history s es vs.
Proof.
  assert (H : forall todo prefix values vs,
    history s prefix values -> length prefix = length values ->
    eval_nodes s values todo = Some vs -> history s (prefix ++ todo) vs).
  { induction todo as [|e todo IH]; intros prefix values vs Hvalid Hlen He.
    - simpl in He; inversion He; subst. now rewrite app_nil_r.
    - simpl in He. destruct (eval_expr s values e) as [v|] eqn:Hv; try discriminate.
      replace (prefix ++ e :: todo) with ((prefix ++ [e]) ++ todo)
        by now rewrite <- app_assoc.
      eapply IH with (values := values ++ [v]); [|now rewrite !length_app, Hlen|exact He].
      + intros n node Hn. destruct (Nat.lt_ge_cases n (length prefix)) as [Hold|Hnew].
        * rewrite nth_error_app1 in Hn by exact Hold.
          destruct (Hvalid n node Hn) as (x & Hx & Hnode).
          exists x. split; [rewrite nth_error_app1 by lia; exact Hx|].
          destruct node as [op w a b]. unfold eval_expr in *; cbn [arg1 arg2 operation BlockSummary.width] in *.
          destruct (lookup s values a) eqn:Ha, (lookup s values b) eqn:Hb; try discriminate.
          now rewrite (lookup_snoc _ _ _ _ v Ha), (lookup_snoc _ _ _ _ v Hb).
        * rewrite nth_error_app2 in Hn by lia.
          specialize (nth_error_app2 values [v] (n:=n) ltac:(lia)) as Hnth. rewrite <- Hlen in Hnth.
          destruct (n - length prefix)%nat as [|[|n']] eqn:Hidx; try discriminate.
          simpl in Hn. inversion Hn; subst node. exists v. split; [exact Hnth|].
          destruct e as [op w a b]. unfold eval_expr in *; cbn [arg1 arg2 operation BlockSummary.width] in *.
          destruct (lookup s values a) eqn:Ha, (lookup s values b) eqn:Hb; try discriminate.
          now rewrite (lookup_snoc _ _ _ _ v Ha), (lookup_snoc _ _ _ _ v Hb).
      }
  intros vs He. apply (H es [] [] vs); auto. intros n e Hn. destruct n; discriminate.
Qed.

Theorem fold_add_correct s nodes vs e :
  eval_nodes s [] nodes = Some vs ->
  eval_expr s vs (fold_add nodes e) = eval_expr s vs e.
Proof.
  intro H. pose proof (value_history s nodes vs H) as Hv.
  destruct e as [op w a b]; destruct op, a, b; try reflexivity.
  cbn [fold_add]. destruct (nth_error nodes _) as [[op width a b]|] eqn:He; try reflexivity.
  destruct op, b; try reflexivity. destruct (N.eqb_spec w width); subst; try reflexivity.
  destruct (Hv _ _ He) as (previous & Hindex & Hval).
  unfold eval_expr in *; cbn [arg1 arg2 operation BlockSummary.width] in *. simpl in *. rewrite Hindex.
  destruct (lookup s vs a); try discriminate. inversion Hval; subst previous.
  unfold calc, narrow. now rewrite N.Div0.add_mod_idemp_l, N.Div0.add_mod_idemp_r, N.add_assoc.
Qed.
End Chain.
Print Assumptions fold_add_correct.
