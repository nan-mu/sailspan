From Stdlib Require Import Arith List.
From Sailspan.Enums Require Import Registry Prefix Types.
Import ListNotations.

(* Arrays are total functions. A positive size is required even when
   a declaration does not appear in the guard or the output. *)
Definition ordinal (n : nat) := {m : nat | m < n}.

Fixpoint values (g : shape) : Type :=
  match g with
  | Vector w => ordinal (2 ^ w)
  | Finite _ n => ordinal n
  | Mapping i e => values i -> values e
  end.

Fixpoint tuple (gs : list shape) : Type :=
  match gs with
  | [] => unit
  | s :: more => (values s * tuple more)%type
  end.

Fixpoint collect {A B} (f : A -> option B) (xs : list A) : option (list B) :=
  match xs with
  | [] => Some []
  | x::r => both cons (f x) (collect f r)
  end.

Lemma collect_compose {A B C} (f : A -> option B) (g : B -> option C) xs :
  decoded (collect g) (collect f xs) =
    collect (fun x => decoded g (f x)) xs.
Proof.
  induction xs as [|x xs IH]; [reflexivity|]. simpl.
  rewrite <- IH. destruct (f x) as [v|], (collect f xs); simpl; try reflexivity.
  now destruct (g v).
Qed.

Definition source a d := collect (read_sort (local a d)).
Definition image a d t block :=
  decoded (collect (read_sort (entry t))) (collect (change a d t) block).

Theorem tuple_exact a d t block :
  recorded a d t -> image a d t block = source a d block.
Proof.
  intro R. unfold image, source. rewrite collect_compose.
  induction block as [|s ss IH]; [reflexivity|].
  simpl. now rewrite (sort_exact _ _ _ s R), IH.
Qed.

Theorem order_exact a d t u t' u' block :
  load a d t = Some u -> load a d t' = Some u' ->
  image a d u block = image a d u' block.
Proof.
  intros H H'. destruct (loaded _ _ _ _ H), (loaded _ _ _ _ H').
  now rewrite !tuple_exact by assumption.
Qed.

Theorem earlier_prefix a d t u block :
  recorded a d t -> extends t u -> image a d u block = image a d t block.
Proof.
  intros R E. rewrite (tuple_exact _ _ _ _ (later_recorded _ _ _ _ R E)).
  symmetry; now apply tuple_exact.
Qed.

Lemma fin_nonzero n : 0 < n -> inhabited (ordinal n).
Proof. intro P. constructor. exact (exist _ 0 P). Qed.

Lemma values_inhabited a d s g :
  consistent d -> read_sort (local a d) s = Some g -> inhabited (values g).
Proof.
  intros C. revert g. induction s as [w|k|i IH e JK]; intros g H; simpl in H.
  - inversion H; subst. apply fin_nonzero.
    apply Nat.neq_0_lt_0, Nat.pow_nonzero. discriminate.
  - unfold local in H. destruct (size d k) as [n|] eqn:L; [|discriminate].
    inversion H; subst. apply fin_nonzero.
    apply (proj1 C k n). now apply size_present.
  - destruct (read_sort (local a d) i) as [A|]; [|discriminate].
    destruct (read_sort (local a d) e) as [B|]; [|discriminate].
    inversion H; subst. destruct (JK B eq_refl) as [v].
    constructor. exact (fun _ : values A => v).
Qed.

Theorem nonempty a d block gs :
  consistent d -> source a d block = Some gs -> inhabited (tuple gs).
Proof.
  intro C. unfold source. revert gs.
  induction block as [|s ss IH]; intros gs H; simpl in H.
  - inversion H; subst. constructor. exact tt.
  - destruct (read_sort (local a d) s) as [g|] eqn:S; [|discriminate].
    destruct (collect (read_sort (local a d)) ss) as [r|] eqn:L; [|discriminate].
    inversion H; subst. destruct (values_inhabited _ _ _ _ C S) as [u].
    destruct (IH r eq_refl) as [v]. constructor. exact (u,v).
Qed.

Theorem successful a d t u block gs :
  load a d t = Some u -> source a d block = Some gs ->
  image a d u block = Some gs /\ inhabited (tuple gs).
Proof.
  intros L S. destruct (loaded _ _ _ _ L) as [_ R].
  split; [now rewrite (tuple_exact _ _ _ _ R)|].
  apply (nonempty a d block gs); [eapply recorded_consistent; exact R|exact S].
Qed.
