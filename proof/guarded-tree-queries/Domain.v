(** A query's points can be tuples of all logical inputs and local
    assignments. Their legality only depends on the input table. *)
From Stdlib Require Import List Bool.
From Sailspan.membership Require Import Table Owner.
Set Implicit Arguments.

Inductive answer (A : Type) :=
| Witness (a : A)
| Excluded
| Inconclusive.
Arguments Witness {A} _.
Arguments Excluded {A}.
Arguments Inconclusive {A}.

Definition valid_answer {A} (p : A -> Prop) (r : answer A) :=
  match r with
  | Witness a => p a
  | Excluded => forall a, ~ p a
  | Inconclusive => True
  end.

(** The procedure asks a finite set of formula kinds. It does not require
    a decision procedure for arbitrary propositions. *)
Inductive request :=
| Entry
| Wide (visit : nat)
| Full (visit : nat)
| Missing (visit : nat).

Definition reliable {A} (meaning : request -> A -> Prop)
    (ask : request -> answer A) :=
  forall q, valid_answer (meaning q) (ask q).

Definition narrow {A} (enabled : bool) (ask : request -> answer A) k :=
  if enabled then
    match ask (Wide k) with
    | Excluded => Excluded
    | Inconclusive => Inconclusive
    | Witness _ => ask (Full k)
    end
  else ask (Full k).

Lemma narrow_sound {A} enabled (ask : request -> answer A) k
    (wide precise : A -> Prop) :
  valid_answer wide (ask (Wide k)) ->
  valid_answer precise (ask (Full k)) ->
  (forall a, precise a -> wide a) ->
  valid_answer precise (narrow enabled ask k).
Proof.
  intros W P I. unfold narrow. destruct enabled; [|assumption].
  destruct (ask (Wide k)); simpl in *; [assumption| |trivial].
  intros a H. exact (W a (I a H)).
Qed.

Lemma precise_witness {A} enabled (ask : request -> answer A) k a :
  narrow enabled ask k = Witness a -> ask (Full k) = Witness a.
Proof.
  unfold narrow. destruct enabled; [destruct (ask (Wide k))|]; congruence.
Qed.

Lemma narrow_total {A} enabled (ask : request -> answer A) k :
  (enabled = true -> ask (Wide k) <> Inconclusive) ->
  ask (Full k) <> Inconclusive ->
  narrow enabled ask k <> Inconclusive.
Proof.
  intros W F. unfold narrow. destruct enabled; [|exact F].
  specialize (W eq_refl). destruct (ask (Wide k)); congruence.
Qed.

Definition domain {A} (image : A -> table) (base : A -> Prop) a :=
  base a /\ layout (image a) /\ legal (image a).

Definition unrestricted {A} (image : A -> table) (base residual : A -> Prop) a :=
  base a /\ layout (image a) /\ residual a.

(** The array witness is local to the positive domain formula. The
    residual cannot inspect it. Its free arguments already include
    any local guards, payloads and definition witnesses. *)
Definition owned {A} (image : A -> table) (base residual : A -> Prop) a :=
  unrestricted image base residual a /\
  exists f, finite_owner f /\ owns (image a) f.

Lemma ownership_exact {A} (image : A -> table) base residual a :
  owned image base residual a <-> domain image base a /\ residual a.
Proof.
  unfold owned, unrestricted, domain. split.
  - intros [[B [L P]] W]. rewrite <- owner_exact in W by exact L. tauto.
  - intros [[B [L K]] P]. split; [tauto|now apply owner_exact].
Qed.

Theorem strict_sound {A} (image : A -> table) base residual result :
  valid_answer (owned image base residual) result ->
  valid_answer (fun a => domain image base a /\ residual a) result.
Proof.
  destruct result; simpl; intro H.
  - now apply ownership_exact.
  - intros a P. now apply (H a), ownership_exact.
  - trivial.
Qed.

Theorem probe_sound {A} enabled (image : A -> table) base
    (ask : request -> answer A) k residual :
  valid_answer (unrestricted image base residual) (ask (Wide k)) ->
  valid_answer (owned image base residual) (ask (Full k)) ->
  valid_answer (fun a => domain image base a /\ residual a) (narrow enabled ask k).
Proof.
  intros W F. apply strict_sound.
  exact (@narrow_sound A enabled ask k _ _ W F (fun _ p => proj1 p)).
Qed.

(** Replay adds an assignment pin to the strict check. A different
    legal assignment cannot justify this witness. *)
Theorem pinned_replay {A X} (image : A -> table) base residual
    (input : A -> X) x a :
  valid_answer (owned image (fun b => base b /\ input b = x) residual)
               (Witness a) ->
  domain image base a /\ input a = x /\ residual a.
Proof.
  intro P. apply strict_sound in P. simpl in P. unfold domain in *. tauto.
Qed.
