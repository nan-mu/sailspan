From Stdlib Require Import List Bool Arith Lia Strings.Byte.
Import ListNotations.

(** A finite sequence of adjacent exchanges at arbitrary positions. *)
Inductive swaps {A : Type} (apart : A -> A -> Prop) : list A -> list A -> Prop :=
| stay u : swaps apart u u
| exchange pre a b post v :
    apart a b ->
    swaps apart (pre ++ b :: a :: post) v ->
    swaps apart (pre ++ a :: b :: post) v.

Section Projections.
Context {A Q : Type} (apart : A -> A -> Prop) (hit : Q -> A -> bool).
Hypothesis visible : forall a, exists q, hit q a = true.
Hypothesis exact_apart : forall a b, apart a b <->
  forall q, hit q a = true -> hit q b = false.

Lemma prefix x u v : swaps apart u v -> swaps apart (x :: u) (x :: v).
Proof.
  induction 1 as [|pre a b post v D _ IH]; [apply stay|].
  exact (exchange apart (x :: pre) a b post _ D IH).
Qed.

Lemma compose u v w : swaps apart u v -> swaps apart v w -> swaps apart u w.
Proof. induction 1; eauto using exchange. Qed.

Lemma invariant u v : swaps apart u v ->
  forall q, filter (hit q) u = filter (hit q) v.
Proof.
  induction 1 as [|pre a b post v D _ IH]; [reflexivity|].
  intro q. rewrite <- IH, !filter_app. simpl.
  destruct (hit q a) eqn:E; [rewrite (proj1 (exact_apart _ _) D q E)|]; reflexivity.
Qed.

(** The first event on every byte of x must be x. Stop at its first
    occurrence. No earlier event can intersect x, even on a single byte. *)
Lemma expose x v :
  (forall q, hit q x = true -> exists t, filter (hit q) v = x :: t) ->
  exists r, swaps apart (x :: r) v.
Proof.
  destruct (visible x) as [p P].
  induction v as [|y v IH]; intro H.
  - destruct (H p P) as [t E]. discriminate.
  - destruct (hit p y) eqn:Y.
    + destruct (H p P) as [t E]. simpl in E. rewrite Y in E.
      injection E as -> _. exists v. apply stay.
    + assert (D : forall q, hit q x = true -> hit q y = false).
      { intros q X. destruct (hit q y) eqn:B; auto.
        destruct (H q X) as [t E]. simpl in E. rewrite B in E. congruence. }
      destruct IH as [r S].
      { intros q X. specialize (H q X). simpl in H. now rewrite D in H. }
      exists (y :: r). apply (exchange apart [] x y r).
      * now apply exact_apart.
      * now apply prefix.
Qed.

Theorem projection_theorem u v :
  (forall q, filter (hit q) u = filter (hit q) v) <-> swaps apart u v.
Proof.
  split; [|apply invariant]. revert v. induction u as [|x u IH]; intros v H.
  - destruct v as [|y v]; [apply stay|].
    destruct (visible y) as [q Y]. specialize (H q). simpl in H.
    rewrite Y in H. discriminate.
  - destruct (expose x v) as [r S].
    { intros q X. rewrite <- H. simpl. rewrite X. eauto. }
    eapply compose; [apply prefix|exact S].
    apply IH. intro q. specialize (H q). rewrite <- (invariant _ _ S q) in H.
    simpl in H. destruct (hit q x); congruence.
Qed.
End Projections.

Record instance := Packet { identity : nat; generation : nat }.
Definition cell := (instance * nat)%type.
Inductive direction := Read | Write.
Record access := Access {
  label : nat;
  owner : instance;
  offset : nat;
  mode : direction;
  first : byte;
  rest : list byte
}.

Definition payload a := first a :: rest a.
Definition width a := length (payload a).
Definition limit a := offset a + width a.

Definition instance_dec (a b : instance) : {a = b} + {a <> b}.
Proof. decide equality; apply Nat.eq_dec. Defined.

Definition inside a i := (offset a <=? i) && (i <? limit a).
Definition covers (q : cell) a :=
  if instance_dec (fst q) (owner a) then inside a (snd q) else false.

Definition separated a b := limit a <= offset b \/ limit b <= offset a.
Definition disjoint a b := owner a <> owner b \/ separated a b.

Lemma inside_spec a i : inside a i = true <-> offset a <= i < limit a.
Proof. unfold inside. now rewrite andb_true_iff, Nat.leb_le, Nat.ltb_lt. Qed.

Lemma covers_spec q a : covers q a = true <->
  fst q = owner a /\ offset a <= snd q < limit a.
Proof.
  unfold covers. destruct (instance_dec _ _); [rewrite inside_spec|];
    intuition congruence.
Qed.

Lemma nonempty a : offset a < limit a.
Proof. unfold limit, width, payload. simpl. lia. Qed.

Lemma access_visible a : exists q, covers q a = true.
Proof. exists (owner a, offset a). apply covers_spec. simpl. auto using nonempty. Qed.

Lemma disjoint_spec a b : disjoint a b <->
  forall q, covers q a = true -> covers q b = false.
Proof.
  unfold disjoint, separated. split.
  - intros D q X. destruct (covers q b) eqn:Y; auto.
    apply covers_spec in X, Y. destruct D as [N|D]; [destruct X, Y; congruence|lia].
  - intro H. destruct (instance_dec (owner a) (owner b)) as [E|N]; auto.
    right. destruct (Nat.le_gt_cases (limit a) (offset b)); auto.
    destruct (Nat.le_gt_cases (limit b) (offset a)); auto.
    set (q := (owner a, Nat.max (offset a) (offset b))).
    pose proof (nonempty a). pose proof (nonempty b).
    assert (X : covers q a = true) by (apply covers_spec; unfold q; simpl; split; [reflexivity|lia]).
    assert (Y : covers q b = true) by (apply covers_spec; unfold q; simpl; split; auto; lia).
    specialize (H q X). congruence.
Qed.

Definition project q := filter (covers q).

Theorem packet_iff u v : (forall q, project q u = project q v) <-> swaps disjoint u v.
Proof. apply projection_theorem; auto using access_visible, disjoint_spec. Qed.
