From Stdlib Require Import List PeanoNat.
From Sailspan.Quantifiers Require Import Paths Residual.
Import ListNotations.

(* One finite piece of syntax, with arbitrarily many results at an input.
   There is no finite uniform expansion to deterministic guarded paths. *)
Definition upto_path : path nat unit nat :=
  Path nat unit Empty (App (App (Const Nat.leb) Private) Input) [] Private.

Definition upto := Family unit (fun _ => upto_path).

Theorem upto_exact x w :
  behaves upto x w <-> exists n, n <= x /\ w = ([], n).
Proof.
  split.
  - intros ([] & n & H). change nat in n.
    change ((if n <=? x then Some ([], n) else None) = Some w) in H.
    destruct (n <=? x) eqn:Hn; [|discriminate].
    exists n. split; [now apply Nat.leb_le|now injection H as <-].
  - intros (n & Hn & ->). exists tt, n.
    apply Nat.leb_le in Hn.
    change ((if n <=? x then Some (@nil unit, n) else None) = Some ([], n)).
    now rewrite Hn.
Qed.

Theorem finite_at_each x w :
  behaves upto x w <-> In w (map (fun n => ([], n)) (seq 0 (S x))).
Proof.
  rewrite upto_exact, in_map_iff. split.
  - intros (n & Hn & ->). exists n. split; [reflexivity|].
    apply in_seq. split; [apply Nat.le_0_l|now apply Nat.lt_succ_r].
  - intros (n & <- & Hn). apply in_seq in Hn. exists n. split; [|reflexivity].
    apply Nat.lt_succ_r. exact (proj2 Hn).
Qed.

(* Even allowing each deterministic path to return an arbitrary optional
   word cannot cover all these choices with a fixed finite list. *)
Theorem no_uniform_expansion (paths : list (nat -> option (word unit nat))) :
  ~ (forall x w, behaves upto x w ->
       exists p, In p paths /\ p x = Some w).
Proof.
  intro H. set (x := length paths).
  assert (Hsub : incl (seq 0 (S x))
    (map (fun p => match p x with Some w => snd w | None => 0 end) paths)).
  { intros n Hn. destruct (H x ([], n)) as (p & Hin & Hp).
    - apply finite_at_each. now apply in_map.
    - apply in_map_iff. exists p. rewrite Hp. auto. }
  pose proof (NoDup_incl_length (seq_NoDup (S x) 0) Hsub) as Hlen.
  rewrite length_seq, length_map in Hlen. exact (Nat.nle_succ_diag_l x Hlen).
Qed.
