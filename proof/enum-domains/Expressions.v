From Stdlib Require Import Arith List.
From Sailspan.Enums Require Import Registry Prefix Types Tuples.

(* Trees with explicit type and literal positions. Other leaves are
   opaque: their interpretation (operators, variables, bit patterns)
   does not depend on the numeric spelling of an enum. Joining nodes
   models arbitrary nesting, including conditional and array terms. *)
Inductive tree (T M A : Type) :=
| SortAt (s : T)
| MemberAt (m : M)
| Atom (v : A)
| Join (p q : tree T M A).
Arguments SortAt {T M A}.
Arguments MemberAt {T M A}.
Arguments Atom {T M A}.
Arguments Join {T M A}.

Fixpoint visit {T M U N A}
    (sort_at : T -> option U) (member_at : M -> option N)
    (p : tree T M A) : option (tree U N A) :=
  match p with
  | SortAt s => option_map SortAt (sort_at s)
  | MemberAt m => option_map MemberAt (member_at m)
  | Atom v => Some (Atom v)
  | Join x y => both Join (visit sort_at member_at x) (visit sort_at member_at y)
  end.

Lemma consecutive {T M U N V O A}
    (s : T -> option U) (m : M -> option N)
    (f : U -> option V) (g : N -> option O) (p : tree T M A) :
  decoded (visit f g) (visit s m p) =
    visit (fun t => decoded f (s t)) (fun k => decoded g (m k)) p.
Proof.
  induction p as [t|k|v|x IH y JK]; simpl.
  - now destruct (s t).
  - now destruct (m k).
  - reflexivity.
  - rewrite <- IH, <- JK. destruct (visit s m x) as [r|], (visit s m y);
      simpl; try reflexivity.
    now destruct (visit f g r).
Qed.

Definition raw A := tree sort (nat * nat) A.
Definition resolved A := tree shape (key * nat * nat) A.
Definition normalize {A} (env : signature) : raw A -> option (resolved A) :=
  visit (read_sort env) (fun p => literal env (fst p) (snd p)).

Definition transfer {A} a d t : raw A -> option (raw A) :=
  visit (change a d t) (fun p => change_literal a d t (fst p) (snd p)).

Theorem expression_exact {A} a d t (x : raw A) :
  recorded a d t ->
  decoded (normalize (entry t)) (transfer a d t x) = normalize (local a d) x.
Proof.
  intro R. unfold normalize, transfer. etransitivity; [apply consecutive|].
  induction x as [s|k|v|l IH r JK]; simpl.
  - now rewrite (sort_exact _ _ _ _ R).
  - now rewrite (literal_exact _ _ _ _ _ R).
  - reflexivity.
  - now rewrite IH, JK.
Qed.

(* A single sequence can contain the definitions, the guard and every
   event field. The result is equality of the resolved syntax, before
   running an evaluator or discarding an inactive branch. *)
Theorem sequence_exact {A} a d t (xs : list (raw A)) :
  recorded a d t ->
  decoded (collect (normalize (entry t))) (collect (transfer a d t) xs) =
    collect (normalize (local a d)) xs.
Proof.
  intro R. rewrite collect_compose. induction xs as [|x xs IH]; [reflexivity|].
  simpl. now rewrite (expression_exact _ _ _ _ R), IH.
Qed.

Theorem typed_transfer {A} a d t u (xs : list (raw A)) ys :
  load a d t = Some u -> collect (normalize (local a d)) xs = Some ys ->
  exists zs, collect (transfer a d u) xs = Some zs /\
             collect (normalize (entry u)) zs = Some ys.
Proof.
  intros L H. destruct (loaded _ _ _ _ L) as [_ R].
  rewrite <- (sequence_exact _ _ _ _ R) in H.
  destruct (collect (transfer a d u) xs) as [zs|]; [now exists zs|discriminate].
Qed.

Theorem rejected_operand {A} a d t (xs : list (raw A)) :
  recorded a d t -> collect (transfer a d t) xs = None ->
  collect (normalize (local a d)) xs = None.
Proof.
  intros R H. now rewrite <- (sequence_exact _ _ _ _ R), H.
Qed.

Definition succeeds {A} (x : option A) := exists v, x = Some v.

Lemma present_map {A B} (f : A -> B) x :
  succeeds (option_map f x) <-> succeeds x.
Proof. unfold succeeds. destruct x; simpl; split; intros [v E]; try discriminate; eauto. Qed.

Lemma present_pair {A B C} (f : A -> B -> C) x y :
  succeeds (both f x y) <-> succeeds x /\ succeeds y.
Proof.
  unfold succeeds. destruct x,y; simpl; split.
  all: try (intros [v E]; discriminate).
  all: try (intros [[v E] [u F]]; congruence).
  all: eauto.
Qed.

Lemma present_sort a d t s :
  recorded a d t -> (succeeds (change a d t s) <-> succeeds (read_sort (local a d) s)).
Proof.
  intro R. induction s as [w|k|i IH e JK]; simpl; [unfold succeeds; split; eauto| |].
  - rewrite !present_map. unfold local. rewrite present_map.
    pose proof (slot_spec _ _ _ k R) as S.
    destruct (size d k) as [n|]; [|now rewrite S].
    destruct S as [j [H _]]. rewrite H. unfold succeeds. split; eauto.
  - now rewrite !present_pair, IH, JK.
Qed.

Lemma present_literal a d t k n :
  recorded a d t ->
  (succeeds (change_literal a d t k n) <-> succeeds (literal (local a d) k n)).
Proof.
  intro R. pose proof (slot_spec _ _ _ k R) as S.
  unfold change_literal, literal, local. destruct (size d k) as [m|].
  - destruct S as [j [L [H _]]]. rewrite L,H. simpl. destruct (n <? m);
      unfold succeeds; split; try solve [eauto|intros [i E]; discriminate].
  - rewrite S. unfold succeeds; split; intros [i E]; discriminate.
Qed.

Theorem expression_accepted {A} a d t (x : raw A) :
  recorded a d t ->
  (succeeds (transfer a d t x) <-> succeeds (normalize (local a d) x)).
Proof.
  intro R. unfold transfer, normalize.
  induction x as [s|[k n]|v|p IH q JK]; simpl.
  - rewrite !present_map. now apply present_sort.
  - rewrite !present_map. now apply present_literal.
  - unfold succeeds. split; eauto.
  - now rewrite !present_pair, IH, JK.
Qed.

Theorem sequence_accepted {A} a d t (xs : list (raw A)) :
  recorded a d t ->
  (succeeds (collect (transfer a d t) xs) <-> succeeds (collect (normalize (local a d)) xs)).
Proof.
  intro R. induction xs as [|x xs IH].
  - split; intros; exists nil; reflexivity.
  - cbn [collect]. now rewrite !present_pair, (expression_accepted _ _ _ _ R), IH.
Qed.
