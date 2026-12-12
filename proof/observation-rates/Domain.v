From Stdlib Require Import List PeanoNat.
Import ListNotations.

(* A setting identifies one complete assignment to the remaining parameters. *)
Definition input := (list nat * nat)%type.
Record scope := {
  width : nat;
  settings : list nat;
  legal : input -> bool
}.

Fixpoint objects (len : nat) : list (list nat) :=
  match len with
  | 0 => [[]]
  | S n => flat_map (fun b => map (cons b) (objects n)) (seq 0 256)
  end.

Definition inputs (s : scope) :=
  filter (legal s) (list_prod (objects (width s)) (nodup Nat.eq_dec (settings s))).

Lemma objects_exact n bs :
  In bs (objects n) <-> length bs = n /\ Forall (fun b => b < 256) bs.
Proof.
  revert bs. induction n as [|n IH]; intros bs.
  - destruct bs; cbn; intuition congruence || constructor.
  - cbn [objects].
    rewrite in_flat_map. split.
    + intros (b & Hb & H). apply in_seq in Hb.
      apply in_map_iff in H as (tail & <- & H).
      apply IH in H as [Hlen Hall]. split; [now cbn; rewrite Hlen | now constructor].
    + destruct bs as [|b tail]; [intros [H _]; discriminate|].
      intros [Hlen Hall]. apply Forall_cons_iff in Hall as [Hb Htail].
      exists b. split; [apply in_seq; split; [apply Nat.le_0_l | exact Hb]|].
      apply in_map, IH. split; [now injection Hlen | exact Htail].
Qed.

Theorem inputs_exact s bs p :
  In (bs,p) (inputs s) <->
    length bs = width s /\ Forall (fun b => b < 256) bs /\
    In p (settings s) /\ legal s (bs,p) = true.
Proof.
  unfold inputs. rewrite filter_In, in_prod_iff, objects_exact, nodup_In. tauto.
Qed.

Lemma unique_map {A B} (f : A -> B) xs :
  (forall x y, f x = f y -> x = y) -> NoDup xs -> NoDup (map f xs).
Proof.
  intros Hinj H. induction H; cbn; constructor; auto.
  rewrite in_map_iff. intros (y & E & Hy). now apply Hinj in E; subst.
Qed.

Lemma objects_unique n : NoDup (objects n).
Proof.
  induction n as [|n IH].
  - repeat constructor. inversion 1.
  - change (NoDup (flat_map (fun b => map (cons b) (objects n)) (seq 0 256))).
    induction (seq_NoDup 256 0) as [|b rest Hfresh _ Hrest].
    + constructor.
    + cbn [flat_map]. apply NoDup_app; auto.
      * apply unique_map; [intros; congruence | assumption].
      * intros bs H1 H2. apply in_map_iff in H1 as (t & <- & _).
        apply in_flat_map in H2 as (c & Hc & H2).
        apply in_map_iff in H2 as (u & E & _). injection E. intros; subst. contradiction.
Qed.

Theorem inputs_unique s : NoDup (inputs s).
Proof.
  apply NoDup_filter. induction (objects_unique (width s)) as [|bs rest Hfresh _ IH].
  - constructor.
  - cbn [list_prod]. apply NoDup_app; auto.
    + apply unique_map; [intros; congruence | apply NoDup_nodup].
    + intros [xs p] H1 H2. apply in_map_iff in H1 as (q & E & _).
      apply in_prod_iff in H2 as [H _]. injection E. intros; subst. contradiction.
Qed.
