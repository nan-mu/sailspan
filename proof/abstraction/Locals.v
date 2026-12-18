From Stdlib Require Import List Arith.
From Sailspan.abstraction Require Import Execution.
Import ListNotations.

(* An abstract operand language. Operations can encapsulate arbitrary
   fixed-width functions. A location identifies a physical source, with
   its relevant access metadata. Each use gets a fresh local slot. *)
Inductive expr (A V : Type) :=
| constant (v : V)
| read (a : A)
| combine (op : V -> V -> V) (l r : expr A V).
Arguments constant {A V}.
Arguments read {A V}.
Arguments combine {A V}.

Fixpoint evaluate {A V} (rho : A -> V) (e : expr A V) : V :=
  match e with
  | constant v => v
  | read a => rho a
  | combine op l r => op (evaluate rho l) (evaluate rho r)
  end.

Fixpoint uses {A V} (e : expr A V) : list A :=
  match e with
  | constant _ => []
  | read a => [a]
  | combine _ l r => uses l ++ uses r
  end.

Definition sources {A V} (es : list (expr A V)) := flat_map uses es.

Lemma depends_only_on_reads {A V} (rho rho' : A -> V) (e : expr A V) :
  (forall a, In a (uses e) -> rho a = rho' a) ->
  evaluate rho e = evaluate rho' e.
Proof.
  induction e; simpl; intros H; [reflexivity|apply H; auto|].
  f_equal.
  - apply IHe1. intros a Ha. apply H. apply in_or_app. auto.
  - apply IHe2. intros a Ha. apply H. apply in_or_app. auto.
Qed.

Section Numbering.
Context {L V : Type}.

Fixpoint number (offset : nat) (e : expr L V) : expr nat V :=
  match e with
  | constant v => constant v
  | read _ => read offset
  | combine op l r =>
      combine op (number offset l) (number (offset + length (uses l)) r)
  end.

Fixpoint number_all (offset : nat) (es : list (expr L V)) :=
  match es with
  | [] => []
  | e :: rest => number offset e :: number_all (offset + length (uses e)) rest
  end.

(* This relation compares source identities even when their values agree. *)
Inductive aligned (slots : list L) : expr L V -> expr nat V -> Prop :=
| keep v : aligned slots (constant v) (constant v)
| bind a n : nth_error slots n = Some a -> aligned slots (read a) (read n)
| lift op a b l r : aligned slots a l -> aligned slots b r ->
    aligned slots (combine op a b) (combine op l r).

Lemma number_aligned e left right :
  aligned (left ++ uses e ++ right) e (number (length left) e).
Proof.
  revert left right. induction e; intros left right; simpl.
  - constructor.
  - constructor. rewrite nth_error_app2 by auto. now rewrite Nat.sub_diag.
  - constructor.
    + rewrite <- app_assoc. apply IHe1.
    + rewrite <- length_app, <- app_assoc, app_assoc. apply IHe2.
Qed.

Lemma all_aligned es left :
  Forall2 (aligned (left ++ sources es)) es (number_all (length left) es).
Proof.
  revert left. induction es as [|e es IH]; intros left; simpl.
  - constructor.
  - change (sources (e :: es)) with (uses e ++ sources es).
    constructor.
    + apply number_aligned.
    + rewrite <- length_app, app_assoc. apply IH.
Qed.

Lemma aligned_sources slots e b :
  aligned slots e b ->
  map (nth_error slots) (uses b) = map (@Some L) (uses e).
Proof.
  intros H. induction H; simpl.
  - reflexivity.
  - now rewrite H.
  - now rewrite !map_app, IHaligned1, IHaligned2.
Qed.

Theorem mapping_exact es :
  map (nth_error (sources es)) (sources (number_all 0 es)) =
  map (@Some L) (sources es).
Proof.
  pose proof (all_aligned es []) as H. simpl in H.
  remember (sources es) as slots in H |- *.
  rewrite Heqslots at 2. clear Heqslots.
  induction H; simpl; [reflexivity|].
  unfold sources in *. simpl. now rewrite !map_app, (aligned_sources _ _ _ H), IHForall2.
Qed.

(* A default makes valuation total. Every actual read is proved in bounds
   by [aligned], for every choice of the default. *)
Definition valuation (rho : L -> V) (default : V) (slots : list L) n :=
  match nth_error slots n with Some a => rho a | None => default end.

Lemma aligned_value rho default slots e b :
  aligned slots e b ->
  evaluate (valuation rho default slots) b = evaluate rho e.
Proof.
  intros H. induction H; simpl.
  - reflexivity.
  - unfold valuation. now rewrite H.
  - now rewrite IHaligned1, IHaligned2.
Qed.

Theorem binding_exact (rho : L -> V) default es :
  map (evaluate (valuation rho default (sources es))) (number_all 0 es) =
  map (evaluate rho) es.
Proof.
  pose proof (all_aligned es []) as H. simpl in H.
  remember (sources es) as slots. clear Heqslots.
  induction H; simpl; [reflexivity|].
  now rewrite (aligned_value _ _ _ _ _ H), IHForall2.
Qed.
End Numbering.

(* A primitive consumes one tuple of operands and one choice. The latter
   may encode an external reply. All outputs, including the environment
   update and the direction, use that same witness. A jump has its own
   operands and can read locations absent from its predecessor's outputs. *)
Record primitive (K : signature) (V W D : Type) := Primitive {
  guard : input K -> list V -> W -> Prop;
  branch : input K -> list V -> W -> option (direction K);
  emit : input K -> list V -> W -> action K;
  destination : input K -> list V -> W -> control K;
  update : input K -> list V -> W -> D
}.
Arguments Primitive {K V W D}.
Arguments guard {K V W D}.
Arguments branch {K V W D}.
Arguments emit {K V W D}.
Arguments destination {K V W D}.
Arguments update {K V W D}.

Section Compilation.
Context {K : signature} {L V W D : Type}.
Variable fetch : store K -> L -> V.
Variable commit : store K -> D -> store K.

Definition rule := (list (expr L V) * primitive K V W D)%type.
Definition program := site K -> list rule.

(* The ground semantics consumes expressions over physical locations. *)
Definition native (P : program) : relation K := fun x f =>
  exists es op w,
    In (es,op) (P (origin f)) /\
    let a := map (evaluate (fetch (before f))) es in
    guard op x a w /\
    chosen f = branch op x a w /\
    operation f = emit op x a w /\
    after f = State (destination op x a w) (commit (before f) (update op x a w)).

(* A compiled clause has a private slot environment. There is one
   simultaneous binding for the guard and all uses of the result. *)
Record clause := Clause {
  locations : list L;
  operands : list (expr nat V);
  body : primitive K V W D
}.

Definition compile_rule (r : rule) :=
  Clause (sources (fst r)) (number_all 0 (fst r)) (snd r).

Definition compile (P : program) pc := map compile_rule (P pc).

Variable default : V.
Definition arguments (c : clause) (d : store K) :=
  map (evaluate (valuation (fetch d) default (locations c))) (operands c).

Definition realizes (c : clause) x (p : site K) d w :=
  let a := arguments c d in
  let op := body c in
  Frame p d (branch op x a w) (emit op x a w)
    (State (destination op x a w) (commit d (update op x a w))).

Definition interpret (bank : site K -> list clause) : relation K := fun x f =>
  exists c w,
    In c (bank (origin f)) /\
    guard (body c) x (arguments c (before f)) w /\
    f = realizes c x (origin f) (before f) w.

Lemma operand_values es op d :
  arguments (compile_rule (es,op)) d = map (evaluate (fetch d)) es.
Proof. apply binding_exact. Qed.

Theorem local_exact P x f :
  interpret (compile P) x f <-> native P x f.
Proof.
  destruct f as [p d b a t]. unfold interpret, compile, native. simpl.
  split.
  - intros (c & w & Hc & Hg & Hf).
    apply in_map_iff in Hc as ([es op] & <- & Hin).
    unfold realizes in Hf. rewrite operand_values in Hg, Hf.
    exists es, op, w. inversion Hf; subst. auto.
  - intros (es & op & w & Hin & Hg & -> & -> & ->).
    exists (compile_rule (es,op)), w. split; [now apply in_map|].
    unfold realizes. rewrite operand_values. auto.
Qed.

Theorem paths_exact C P x h t :
  row C (interpret (compile P)) x h t <-> exec C (native P) x h t.
Proof.
  split.
  - apply row_inclusion. intros f. apply local_exact.
  - intros H. apply forward_exact. apply forward_exact in H.
    eapply row_inclusion; [|exact H]. intros f. apply local_exact.
Qed.

(* No semantic preservation premise. This is for the operand language
   above, with the given primitive semantics, read and commit operations. *)
Theorem finite_exact C P x os answer d :
  denotes C (interpret (compile P)) x os answer d <->
  behavior C (native P) x os answer d.
Proof.
  split.
  - apply soundness. intros f. apply local_exact.
  - apply completeness. intros f. apply local_exact.
Qed.
End Compilation.

Print Assumptions depends_only_on_reads.
Print Assumptions mapping_exact.
Print Assumptions binding_exact.
Print Assumptions local_exact.
Print Assumptions paths_exact.
Print Assumptions finite_exact.
