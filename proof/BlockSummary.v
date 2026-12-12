From Stdlib Require Import List NArith Bool Arith Lia.
Import ListNotations.

(* Each operand selects an input slot or one earlier result. An ordered
   list of operations shares previous results by index, even when several
   outputs use them. Slot identity and the source of the bit widths are
   supplied by the lowering pass; the theorem checks the algebra below. *)
Section Blocks.
Context {slot : Type} (same_slot : forall a b : slot, {a=b}+{a<>b}).
Variable bits : slot -> N.
Definition state := slot -> N.
Definition narrow w v := N.modulo v (2 ^ w).
Definition put {X} (s : slot -> X) (l : slot) (v : X) :=
  fun q => if same_slot q l then v else s q.

Inductive operator := move | add | sub | bit_and | bit_or | bit_xor.
Definition calc op w a b :=
  let m := (2^w)%N in
  narrow w (match op with
    | move => a | add => (a+b)%N | sub => (a + m - narrow w b)%N
    | bit_and => N.land a b | bit_or => N.lor a b | bit_xor => N.lxor a b end).
Inductive operand := read (l : slot) | imm (v : N).
Record assignment := assign { dst : slot; op : operator; lhs : operand; rhs : operand }.
Definition source_value (s : state) a :=
  match a with read l => s l | imm v => v end.
Definition source_step i s :=
  put s (dst i) (calc (op i) (bits (dst i)) (source_value s (lhs i)) (source_value s (rhs i))).
Definition source_block code s := fold_left (fun s i => source_step i s) code s.

Inductive ref := entry (l : slot) | literal (v : N) | temp (id : nat).
Record expression := expr { operation : operator; width : N; arg1 : ref; arg2 : ref }.
Definition regmap := slot -> ref.
Definition bind (m : regmap) a :=
  match a with read l => m l | imm v => literal v end.
Definition lookup (s : state) (values : list N) r :=
  match r with entry l => Some (s l) | literal v => Some v | temp i => nth_error values i end.

(* Constant operations are evaluated at their destination width. Other
   assignments append a DAG node and publish only its ID in the exit map. *)
Definition emit (m : regmap) (nodes : list expression) i :=
  let a := bind m (lhs i) in let b := bind m (rhs i) in
  let w := bits (dst i) in
  match a,b with
  | literal x,literal y => (put m (dst i) (literal (calc (op i) w x y)), nodes)
  | _,_ => (put m (dst i) (temp (length nodes)), nodes ++ [expr (op i) w a b])
  end.
Definition compile_block code :=
  fold_left (fun '(m,nodes) i => emit m nodes i) code (entry,[]).

Definition eval_expr s vs e :=
  match lookup s vs (arg1 e), lookup s vs (arg2 e) with
  | Some a, Some b => Some (calc (operation e) (width e) a b)
  | _,_ => None end.
Fixpoint eval_nodes s vs es :=
  match es with
  | [] => Some vs
  | e::tail => match eval_expr s vs e with
               | Some v => eval_nodes s (vs++[v]) tail | None => None end
  end.

Lemma eval_append s es : forall vs a v,
  eval_nodes s vs es = Some a -> eval_nodes s vs (es ++ [v]) = eval_nodes s a [v].
Proof.
  induction es as [|e es IH]; intros vs a v H; simpl in *.
  - now inversion H.
  - destruct (eval_expr s vs e); [eauto|discriminate].
Qed.

Lemma lookup_snoc s vs r x v :
  lookup s vs r = Some x -> lookup s (vs++[v]) r = Some x.
Proof.
  destruct r; simpl; auto. intros H.
  rewrite nth_error_app1; auto. apply nth_error_Some. congruence.
Qed.

Lemma lookup_bind s vs m current a :
  (forall l, lookup s vs (m l) = Some (current l)) ->
  lookup s vs (bind m a) = Some (source_value current a).
Proof. destruct a; simpl; auto. Qed.

Lemma eval_size s nodes : forall vs ws, eval_nodes s vs nodes = Some ws ->
  length ws = length vs + length nodes.
Proof.
  induction nodes; simpl; intros vs ws He; [inversion He; lia|].
  destruct (eval_expr s vs a); try discriminate.
  apply IHnodes in He. rewrite length_app in He. simpl in He. lia.
Qed.

Definition represents s (m : regmap) nodes (current : state) :=
  exists vs, eval_nodes s [] nodes = Some vs /\
             forall l, lookup s vs (m l) = Some (current l).

Lemma emit_correct s m nodes current i :
  represents s m nodes current ->
  let '(m',ns) := emit m nodes i in represents s m' ns (source_step i current).
Proof.
  intros (vs & He & Hmap).
  pose proof (lookup_bind s vs m current (lhs i) Hmap) as Ha.
  pose proof (lookup_bind s vs m current (rhs i) Hmap) as Hb.
  pose proof (eval_size s nodes [] vs He) as Hlen. simpl in Hlen.
  set (value := calc (op i) (bits (dst i))
                      (source_value current (lhs i)) (source_value current (rhs i))).
  set (node := expr (op i) (bits (dst i)) (bind m (lhs i)) (bind m (rhs i))).
  assert (Hnode : eval_expr s vs node = Some value).
  { unfold node, eval_expr. cbn [arg1 arg2 operation width]. now rewrite Ha,Hb. }
  assert (Happend : represents s (put m (dst i) (temp (length nodes)))
                               (nodes ++ [node]) (source_step i current)).
  { exists (vs ++ [value]); split.
    - rewrite (eval_append s nodes [] vs node He). simpl. now rewrite Hnode.
    - intro l. unfold source_step, put. destruct (same_slot l (dst i)).
      + simpl. rewrite <- Hlen, nth_error_app2 by lia. now rewrite Nat.sub_diag.
      + now apply lookup_snoc. }
  unfold node in Happend. unfold emit.
  destruct (bind m (lhs i)), (bind m (rhs i)); try exact Happend.
  exists vs. split; [exact He|]. intro l. unfold put, source_step, put.
  destruct (same_slot l (dst i)); simpl in *; congruence.
Qed.

Theorem block_correct code s :
  let '(m,nodes) := compile_block code in represents s m nodes (source_block code s).
Proof.
  assert (H : forall is m ns current, represents s m ns current ->
    let '(out,dag) := fold_left (fun '(m,ns) i => emit m ns i) is (m,ns) in
    represents s out dag (source_block is current)).
  { induction is as [|i is IH]; intros m ns current Hr; simpl; auto.
    pose proof (emit_correct s m ns current i Hr) as Hnext.
    destruct (emit m ns i) as [out dag]. apply IH. exact Hnext. }
  apply H. exists []; split; reflexivity.
Qed.

Lemma source_frame code s l :
  ~ In l (map dst code) -> source_block code s l = s l.
Proof.
  revert s. induction code as [|i is IH]; intros s H; simpl; auto.
  change (source_block is (source_step i s) l = s l).
  rewrite IH by (intro Hin; apply H; now right).
  unfold source_step, put; destruct (same_slot l (dst i)); auto.
  exfalso; apply H; left; congruence.
Qed.

(* Preimage and boundary parameters use the very same reconstructed state.
   Completion of a summary alone cannot establish a block's validity. *)

(* Predicates and parameters are extensional in the slots they inspect.
   Coordinate equality avoids assuming function extensionality. *)
Theorem boundary_preimage (valid : state -> Prop) (guard : state -> Prop)
    {Args : Type} (args : state -> Args)
    (guard_ext : forall x y, (forall l, x l = y l) -> (guard x <-> guard y))
    (args_ext : forall x y, (forall l, x l = y l) -> args x = args y)
    code s m ns vs out :
  compile_block code = (m,ns) -> eval_nodes s [] ns = Some vs ->
  (forall l, lookup s vs (m l) = Some (out l)) ->
  ((valid s /\ guard (source_block code s)) <-> (valid s /\ guard out)) /\
  args (source_block code s) = args out.
Proof.
  intros Hc He Ho. pose proof (block_correct code s) as Hblock.
  rewrite Hc in Hblock. destruct Hblock as (vals & Hv & Hslots).
  rewrite He in Hv. inversion Hv; subst vals.
  assert (Hpoint : forall l, source_block code s l = out l).
  { intro l. specialize (Hslots l). specialize (Ho l). congruence. }
  rewrite (guard_ext _ _ Hpoint). split; [tauto|now apply args_ext].
Qed.
End Blocks.

Print Assumptions block_correct.
Print Assumptions source_frame.
Print Assumptions boundary_preimage.
