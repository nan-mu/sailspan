From Stdlib Require Import List Bool Arith.PeanoNat Strings.Byte.
From Families Require Import Families Segments Bytes.
Import ListNotations.
Set Implicit Arguments.

(* The two implementations encode a private bit in opposite ways.
   The split version moves the second key's write to the front and its
   snapshot ahead of the first key's snapshot. *)
Definition bit (b : bool) := if b then x01 else x00.
Definition strategy (wide : bool) := if wide then Whole else Backward.

Definition layout (wide : bool) k j p bs label (b : bool) :=
  let a := At j (Store 0 [bit b]) in
  let x := At k (Mark label) in
  let y := At j (Mark label) in
  if wide then region Whole k p bs ++ [x; a; y]
  else a :: region Backward k p bs ++ [y; x].

Definition example_program wide k j p bs label : program access bool op nat bank observation :=
  {| allowed := fun _ _ => True;
     code := fun _ b => layout wide k j p bs label (Bool.eqb wide b);
     action := fun e _ => transfer e |}.

Lemma scatter_simple k p bs : Forall simple (scatter k p bs).
Proof. revert p. induction bs; intros; cbn; constructor; auto. exact I. Qed.

Lemma layout_simple w k j p bs l b : Forall simple (layout w k j p bs l b).
Proof.
  destruct w; cbn [layout region]; repeat constructor.
  apply Forall_app. split; [apply Forall_rev, scatter_simple|repeat constructor].
Qed.

Lemma select_scatter k p bs i :
  select key i (scatter k p bs) =
    if Nat.eqb k i then scatter k p bs else [].
Proof.
  unfold select. revert p. induction bs; intros p; cbn [scatter filter key].
  - now destruct (Nat.eqb k i).
  - rewrite IHbs. now destruct (Nat.eqb k i).
Qed.

Lemma select_layout w k j p bs l b i :
  k <> j ->
  select key i (layout w k j p bs l b) =
    if Nat.eqb k i then region (strategy w) k p bs ++ [At k (Mark l)]
    else if Nat.eqb j i then [At j (Store 0 [bit b]); At j (Mark l)] else [].
Proof.
  intros N. destruct w; unfold layout, strategy, region, select; cbn [filter app key];
    rewrite ?filter_app; cbn [filter key].
  - destruct (Nat.eqb k i) eqn:K, (Nat.eqb j i) eqn:J; auto.
    apply Nat.eqb_eq in K, J. congruence.
  - pose proof (select_scatter k p bs i) as H.
    unfold select in H. rewrite filter_rev, H.
    destruct (Nat.eqb k i) eqn:K, (Nat.eqb j i) eqn:J; auto.
    apply Nat.eqb_eq in K, J. congruence.
Qed.

Theorem layout_refines w w' k j p bs l e s logs last :
  k <> j -> valid e k p bs s ->
  outcome (example_program w k j p bs l) key e s logs last ->
  outcome (example_program w' k j p bs l) key e s logs last.
Proof.
  intros N V. apply family_refinement with (owner:=fun k => k).
  intros b _. exists (Bool.eqb w' (Bool.eqb w b)).
  cbn [example_program code action allowed].
  split; [exact I|]. split; [apply by_key, layout_simple|].
  split; [apply by_key, layout_simple|]. intros i.
  rewrite !select_layout by exact N.
  replace (Bool.eqb w' (Bool.eqb w' (Bool.eqb w b))) with (Bool.eqb w b)
    by (destruct w', w, b; reflexivity).
  intros x y [-> ->] tr t Run. destruct (Nat.eqb k i) eqn:K.
  - apply Nat.eqb_eq in K. subst i.
    destruct (@width_at_cut e k p bs l (strategy w) (strategy w') s s (conj (fun _ => eq_refl) V) tr t Run)
      as (tr' & u & R & E & T).
    exists tr', u. repeat split; auto. intros c _. apply T.
  - exists tr, t. repeat split; auto.
Qed.

Theorem layout_equivalent k j p bs l e s logs last :
  k <> j -> valid e k p bs s ->
  (outcome (example_program true k j p bs l) key e s logs last <->
   outcome (example_program false k j p bs l) key e s logs last).
Proof. intros. split; now apply layout_refines. Qed.
