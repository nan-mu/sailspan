(** A conjunction of finite disjunctions of equations. Each accepted
    group constrains one new selector. Duplicated labels are allowed. *)
From Stdlib Require Import List Arith Bool.
From Sailspan.extensions Require Import Extension Check.
Import ListNotations.
Set Implicit Arguments.

Section Domains.
Context {V : Type}.
Definition atom := (name * V)%type.
Definition group := list atom.
Definition accepts (a : atom) (v : @env V) := v (fst a) = snd a.
Definition satisfies (g : group) (v : @env V) := Exists (fun a => accepts a v) g.
Definition choose_group (g : group) :=
  match g with
  | [] => None
  | (i,h)::tl =>
      if forallb (fun a => Nat.eqb i (fst a)) tl
      then Some (Bind i (Choice h (fun x => In x (map snd tl))))
      else None
  end.

Lemma choose_iff g b : choose_group g = Some b ->
  forall v, holds b v <-> satisfies g v.
Proof.
  destruct g as [|[j a] tl]; [discriminate|]. simpl.
  destruct (forallb (fun p => Nat.eqb j (fst p)) tl) eqn:U; [|discriminate].
  intros E v. inversion E; subst. rewrite forallb_forall in U.
  unfold satisfies. rewrite Exists_cons. unfold holds, accepts. simpl. split.
  - intros [A|A]; [left;exact A|right]. apply in_map_iff in A as [[k z] [E' I]].
    apply Exists_exists. exists (k,z). split; [exact I|].
    specialize (U _ I). apply Nat.eqb_eq in U. simpl in *. congruence.
  - intros [A|A]; [left;exact A|right]. apply Exists_exists in A as [[k z] [I E']].
    apply in_map_iff. exists (k,z). split; [|exact I].
    specialize (U _ I). apply Nat.eqb_eq in U. simpl in *. congruence.
Qed.

Fixpoint combine_domains (groups : list group) :=
  match groups with
  | [] => Some []
  | g::tl =>
      match choose_group g, combine_domains tl with
      | Some b, Some bs => Some (b::bs)
      | _, _ => None
      end
  end.

Theorem combined_iff groups bs : combine_domains groups = Some bs ->
  forall v, realizes bs v <-> Forall (fun g => satisfies g v) groups.
Proof.
  induction groups as [|g tl IH] in bs |- *; simpl.
  - intros E v. inversion E; subst. split; constructor.
  - destruct (choose_group g) as [b|] eqn:G; [|discriminate].
    destruct (combine_domains tl) as [ys|] eqn:H; [|discriminate].
    intros E v. inversion E; subst.
    unfold realizes. rewrite !Forall_cons_iff.
    rewrite (choose_iff g G v).
    specialize (IH ys eq_refl v). unfold realizes in IH. tauto.
Qed.

(** The kernel proof concerns membership only. A real application must
    check sorts and that each name really is fresh in the preceding trace. *)
Theorem independent_groups X groups bs P :
  combine_domains groups = Some bs ->
  check X bs = true ->
  sees X P ->
  ((exists v, P v /\ Forall (fun g => satisfies g v) groups) <-> exists v, P v).
Proof.
  intros A B H. apply check_spec in B.
  rewrite <- (extension_iff B H).
  split; intros [v [T K]]; exists v; split; try assumption;
    now apply (combined_iff groups A).
Qed.
End Domains.
