(** Indices are zero-based in the CURRENT word. Each points at the left
    member of a pair. Invalid indices and dependent pairs fail closed. *)
From Stdlib Require Import List Arith.
From Sailspan.commutation Require Import Traces.
Import ListNotations.

Section Certificates.
Context {A : Type} (dec : forall x y : A, {x = y} + {x <> y}).
Variable apart : A -> A -> bool.

Fixpoint swap_at (i : nat) (w : list A) : option (list A) :=
  match i, w with
  | 0, x :: y :: t => if apart x y then Some (y :: x :: t) else None
  | S j, x :: t => option_map (cons x) (swap_at j t)
  | _, _ => None
  end.

Fixpoint execute (moves : list nat) (w : list A) : option (list A) :=
  match moves with
  | [] => Some w
  | i :: rest =>
      match swap_at i w with
      | None => None
      | Some v => execute rest v
      end
  end.

Definition verify moves u v :=
  match execute moves u with
  | Some result => if list_eq_dec dec result v then true else false
  | None => false
  end.

Lemma swap_at_sound i u v : swap_at i u = Some v -> swaps apart u v.
Proof.
  revert u v. induction i as [|i IH]; intros [|x u] v H; try discriminate.
  - destruct u as [|y u]; [discriminate|]. simpl in H.
    destruct (apart x y) eqn:D; inversion H. now apply cross.
  - simpl in H. destruct (swap_at i u) eqn:E; inversion H; subst.
    apply under. now apply IH.
Qed.

Lemma execute_sound moves u v : execute moves u = Some v -> swaps apart u v.
Proof.
  revert u. induction moves as [|i moves IH]; simpl; intros u H.
  - inversion H. apply unchanged.
  - destruct (swap_at i u) as [r|] eqn:R; [|discriminate].
    eapply chain; [apply (swap_at_sound i), R|now apply IH].
Qed.

Lemma verify_spec moves u v : verify moves u v = true <-> execute moves u = Some v.
Proof.
  unfold verify. destruct (execute moves u) as [r|]; [|intuition congruence].
  destruct (list_eq_dec dec r v); intuition congruence.
Qed.

Lemma execute_app is js u v : execute is u = Some v ->
  execute (is ++ js) u = execute js v.
Proof.
  revert u. induction is as [|i is IH]; simpl; intros u H; [congruence|].
  destruct (swap_at i u); [now apply IH|discriminate].
Qed.

Lemma execute_under is u v x : execute is u = Some v ->
  execute (map S is) (x :: u) = Some (x :: v).
Proof.
  revert u. induction is as [|i is IH]; simpl; intros u H; [congruence|].
  destruct (swap_at i u); [now apply IH|discriminate].
Qed.

(** Move the first x to the front, then recurse under the fixed head.
    The producer uses [take] to validate each selected prefix. *)
Fixpoint bubble (x : A) (w : list A) : list nat :=
  match w with
  | [] => []
  | y :: tail => if dec x y then [] else map S (bubble x tail) ++ [0]
  end.

Fixpoint synthesize (source target : list A) : option (list nat) :=
  match target with
  | [] => match source with [] => Some [] | _ => None end
  | x :: xs =>
      match take dec apart x source with
      | None => None
      | Some r =>
          option_map (fun is => bubble x source ++ map S is) (synthesize r xs)
      end
  end.

Hypothesis symmetric : forall x y, apart x y = apart y x.

Lemma execute_bubble x u r : take dec apart x u = Some r ->
  execute (bubble x u) u = Some (x :: r).
Proof.
  revert r. induction u as [|y u IH]; simpl; intros r T; [discriminate|].
  destruct (dec x y) as [->|N]; [inversion T; reflexivity|].
  destruct (apart x y) eqn:D; [|discriminate].
  destruct (take dec apart x u) as [v|]; inversion T; subst.
  rewrite (execute_app _ _ _ _ (execute_under _ _ _ y (IH v eq_refl))).
  simpl. now rewrite symmetric, D.
Qed.

Theorem synthesize_sound u v moves :
  synthesize u v = Some moves -> verify moves u v = true.
Proof.
  rewrite verify_spec. revert u moves.
  induction v as [|x v IH]; intros u moves H; simpl in H.
  - destruct u; inversion H. reflexivity.
  - destruct (take dec apart x u) as [r|] eqn:T; [|discriminate].
    destruct (synthesize r v) as [is|] eqn:I; inversion H; subst.
    rewrite (execute_app _ _ _ _ (execute_bubble _ _ _ T)).
    apply execute_under. now apply IH.
Qed.

Lemma synthesize_exists u v :
  accepts dec apart v u = true -> exists moves, synthesize u v = Some moves.
Proof.
  revert u. induction v as [|x v IH]; intros u H; simpl in *.
  - destruct u; [eauto|discriminate].
  - destruct (take dec apart x u) as [r|]; [|discriminate].
    destruct (IH r H) as [is I]. rewrite I. eexists. reflexivity.
Qed.

Hypothesis self : forall x, apart x x = false.

Theorem certificates_exact u v : accepts dec apart u v = true <->
  exists moves, verify moves u v = true.
Proof.
  rewrite accepts_iff_swaps by assumption. split.
  - intros H. apply swaps_sym in H; [|assumption].
    apply (proj2 (accepts_iff_swaps dec apart symmetric self v u)) in H.
    destruct (synthesize_exists _ _ H) as [moves M].
    exists moves. now apply synthesize_sound.
  - intros [moves M]. apply verify_spec in M. now apply (execute_sound moves).
Qed.
End Certificates.
