From Stdlib Require Import Bool List.
From Sailspan Require Import BehaviorComparison.
Import ListNotations.

(* A small source of certified summaries. Forks can overlap. A cut carries
   an arbitrary remaining semantics, so reaching one cannot certify absence
   of a behavior. No assumption on the code beyond a cut is needed. *)
Inductive tree (X O : Type) :=
| Leaf (result : X -> O)
| Fork (g : X -> bool) (a : tree X O) (h : X -> bool) (b : tree X O)
| Cut (why : obligation) (rest : program X O).
Arguments Leaf {X O}.
Arguments Fork {X O}.
Arguments Cut {X O}.

Section Trees.
Context {X O : Type}.

Fixpoint runs (t : tree X O) (x : X) (z : option O) : Prop :=
  match t with
  | Leaf f => z = Some (f x)
  | Fork g a h b => (g x = true /\ runs a x z) \/ (h x = true /\ runs b x z)
  | Cut _ rest => rest x z
  end.

Definition together (s t : summary X O) :=
  summarize (paths s ++ paths t)
    (fun x => match pending s x with Some r => Some r | None => pending t x end).

Fixpoint collect (t : tree X O) (enabled : X -> bool) : summary X O :=
  match t with
  | Leaf f => summarize [guarded enabled f] (fun _ => None)
  | Fork g a h b =>
      together (collect a (fun x => enabled x && g x))
               (collect b (fun x => enabled x && h x))
  | Cut why _ => summarize [] (fun x => if enabled x then Some why else None)
  end.

Definition extract (t : tree X O) := collect t (fun _ => true).

Lemma collect_supported t x p : forall enabled,
  In p (paths (collect t enabled)) -> guard p x = true ->
  enabled x = true /\ runs t x (Some (output p x)).
Proof.
  induction t as [f|g a IHa h b IHb|why rest]; intros enabled Hin Hg; simpl in *.
  - destruct Hin as [<-|[]]. split; [exact Hg|reflexivity].
  - apply in_app_iff in Hin. destruct Hin as [Ha|Hb].
    + destruct (IHa _ Ha Hg) as [H Hrun]. apply andb_true_iff in H. tauto.
    + destruct (IHb _ Hb Hg) as [H Hrun]. apply andb_true_iff in H. tauto.
  - contradiction.
Qed.

Lemma collect_complete t x z : forall enabled,
  enabled x = true -> pending (collect t enabled) x = None -> runs t x z ->
  exists p, In p (paths (collect t enabled)) /\ guard p x = true /\ z = Some (output p x).
Proof.
  induction t as [f|g a IHa h b IHb|why rest]; intros enabled Hen Hclear Hrun; simpl in *.
  - exists (guarded enabled f). simpl. auto.
  - destruct (pending (collect a (fun y => enabled y && g y)) x) eqn:Ha;
      [discriminate|].
    destruct Hrun as [[Hg Hrun]|[Hh Hrun]].
    + destruct (IHa _ (andb_true_intro (conj Hen Hg)) Ha Hrun) as (p & Hin & Hp).
      exists p. rewrite in_app_iff. auto.
    + destruct (IHb _ (andb_true_intro (conj Hen Hh)) Hclear Hrun) as (p & Hin & Hp).
      exists p. rewrite in_app_iff. auto.
  - rewrite Hen in Hclear. discriminate.
Qed.

Theorem tree_certificate C t : certificate C (runs t) (extract t).
Proof.
  constructor.
  - intros x p _ Hin Hg. exact (proj2 (collect_supported t x p _ Hin Hg)).
  - intros x z _ Hrun. destruct (pending (extract t) x) as [r|] eqn:Hp.
    + left. now exists r.
    + right. exact (collect_complete t x z (fun _ => true) eq_refl Hp Hrun).
Qed.
End Trees.

Print Assumptions tree_certificate.
