(** One program, two evaluations of a guarded instruction. The only
    names shared on entry are its consecutive input slots. The order in
    which branches are offered for lookup has no semantic significance. *)
From Stdlib Require Export List Arith Bool Permutation.
From Sailspan.reuse Require Export Alignment.
Import ListNotations.
Set Implicit Arguments.

Inductive terminal := Returned | Fault (cause : nat) | Undefined (kind : nat).
Inductive route := Resume (site : nat) | Finish (exit : terminal).
Definition route_eq (a b : route) : {a = b} + {a <> b}.
Proof. decide equality; try apply Nat.eq_dec. decide equality; apply Nat.eq_dec. Defined.

(** A direction is local to the program. Two directions can reach the
    same destination. The outputs include all live values of the next
    instruction or the entire terminal payload in interface order. *)
Record arm := Arm { direction : nat; target : route; body : code; outputs : list name }.
Record outcome (V E : Type) := Step {
    branch : nat; destination : route; word : list E; values : list V
}.
Arguments Step {V E}.

Definition support (n : nat) := diagonal (seq 0 n).

Definition accepts (n : nat) (a b : arm) : bool :=
  Nat.eqb (direction a) (direction b) &&
  (if route_eq (target a) (target b) then true else false) &&
  match check (support n) (body a) (body b) with
  | None => false
  | Some final => compatible final (outputs a) (outputs b)
  end.

Section Instruction.
Context {V E : Type} (M : semantics V E) (default : V).

(** A guard tests feasibility of the entire alternative. It does not
    signal a machine fault. A real fault must have an enabled arm whose
    destination explicitly records the fault and its preceding effects. *)
Definition operand (args : list V) : @env V := fun x => nth x args default.
Definition execute (args : list V) (a : arm) : option (outcome V E) :=
  let '(log,final) := run M (body a) (operand args) in
  match final with
  | None => None
  | Some v => Some (Step (direction a) (target a) log (map v (outputs a)))
  end.

Lemma entry_link args : paired (support (length args)) (operand args) (operand args).
Proof. apply paired_diag. now intros i _. Qed.

Lemma checked_arm args a b :
  accepts (length args) a b = true ->
  execute args a = execute args b /\
  forall k,
    fst (run M (firstn k (body a)) (operand args)) =
    fst (run M (firstn k (body b)) (operand args)).
Proof.
  unfold accepts. rewrite !andb_true_iff, Nat.eqb_eq.
  destruct (route_eq (target a) (target b)) as [T|]; [|intuition discriminate].
  destruct (check (support (length args)) (body a) (body b)) as [D|] eqn:C;
    [|intuition discriminate].
  intros [[L _] O]. apply check_sound in C. apply compatible_iff in O.
  split.
  - pose proof (run_exact M C (entry_link args)) as [W F].
    unfold execute. destruct (run M (body a) (operand args)) as [w [v|]],
                             (run M (body b) (operand args)) as [z [u|]];
      simpl in W,F; try contradiction; auto.
    now rewrite L, T, W, (paired_args O F).
  - apply observed_prefix with (D:=D) (G:=support (length args)); auto using entry_link.
Qed.
End Instruction.

(** Each successful match consumes one candidate. This also preserves
    multiplicity when identical alternatives count against a path limit.
    Failure of this sufficient check only calls for ordinary evaluation. *)
Fixpoint remove_one (p : arm -> bool) (ys : list arm) : option (list arm) :=
  match ys with
  | [] => None
  | y::tl => if p y then Some tl else option_map (cons y) (remove_one p tl)
  end.

Fixpoint complete (n : nat) (left right : list arm) : bool :=
  match left with
  | [] => match right with [] => true | _ => false end
  | a::more =>
    match remove_one (accepts n a) right with
    | None => false
    | Some rest => complete n more rest
    end
  end.

Lemma consumed p ys rest : remove_one p ys = Some rest ->
  exists y, p y = true /\ Permutation (y::rest) ys.
Proof.
  induction ys as [|y ys IH] in rest |- *; simpl; [discriminate|].
  destruct (p y) eqn:P.
  - intro H. inversion H; subst. exists y. auto.
  - destruct (remove_one p ys) as [zs|] eqn:C; [|discriminate].
    intro H. inversion H; subst. destruct (IH zs eq_refl) as [a [A B]].
    exists a. split; auto. eapply Permutation_trans; [apply perm_swap|now apply perm_skip].
Qed.

Section Family.
Context {V E : Type} (M : semantics V E) (default : V).
Definition enabled (args : list V) (edges : list arm) :=
  flat_map (fun a => match execute M default args a with Some r => [r] | None => [] end) edges.

Lemma complete_family args left right :
  complete (length args) left right = true ->
  Permutation (enabled args left) (enabled args right).
Proof.
  induction left as [|a more IH] in right |- *; simpl.
  - destruct right; [auto|discriminate].
  - destruct (remove_one (accepts (length args) a) right) as [rest|] eqn:R;
      [|discriminate].
    intros C. destruct (consumed _ _ R) as [b [B P]].
    eapply Permutation_trans with (l':=enabled args (b::rest)).
    + unfold enabled. simpl. rewrite (proj1 (checked_arm M default args a b B)).
      now apply Permutation_app_head, IH.
    + now apply Permutation_flat_map.
Qed.
End Family.
