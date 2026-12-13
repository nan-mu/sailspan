(** Fixed-width arithmetic used by the branch-free membership test. *)
From Stdlib Require Import ZArith Bool Lia.
Open Scope Z_scope.

Definition word (z : Z) := 0 <= z < 2^32.
Definition slot (z : Z) := 0 <= z < 2^8.

Lemma small_log z : word z -> Z.log2 z < 32.
Proof.
  unfold word. intros [Hn Hu]. destruct (Z.eq_dec z 0) as [-> | H].
  - now compute.
  - apply (Z.log2_lt_pow2 z 32 ltac:(lia)). now exact Hu.
Qed.

Lemma xor_word x y : word x -> word y -> word (Z.lxor x y).
Proof.
  intros X Y. pose proof (small_log _ X). pose proof (small_log _ Y).
  unfold word in *. assert (N : 0 <= Z.lxor x y) by (apply Z.lxor_nonneg; lia).
  split; [exact N|]. destruct (Z.eq_dec (Z.lxor x y) 0) as [-> | Hne].
  - now compute.
  - apply (Z.log2_lt_pow2 (Z.lxor x y) 32 ltac:(lia)).
    pose proof (Z.log2_lxor x y ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma high_bit z : 2^31 <= z < 2^32 -> Z.testbit z 31 = true.
Proof.
  intros H. apply Z.testbit_true; [lia|].
  assert (z / 2^31 = 1) as ->.
  { symmetry. apply Z.div_unique with (r:=z-2^31); lia. }
  reflexivity.
Qed.

Definition high_or_neg d :=
  Z.testbit (Z.lor d ((-d) mod 2^32)) 31.

Lemma high_or_neg_correct d : word d -> high_or_neg d = negb (d =? 0).
Proof.
  intros [N U]. destruct (Z.eq_dec d 0) as [->|H]; [reflexivity|].
  unfold high_or_neg. rewrite Z.lor_spec, (proj2 (Z.eqb_neq _ _) H).
  destruct (Z_le_gt_dec (2^31) d).
  - rewrite high_bit by lia. reflexivity.
  - assert ((-d) mod 2^32 = 2^32 - d) as ->.
    { symmetry. apply Z.mod_unique with (q:= -1); lia. }
    rewrite (high_bit (2^32 - d)) by lia. now destruct (Z.testbit d 31).
Qed.

Definition select_bit (present : bool) (key query : Z) :=
  present && negb (high_or_neg (Z.lxor key query)).

Theorem select_bit_correct p k q :
  word k -> word q -> select_bit p k q = (p && (k =? q)).
Proof.
  intros K Q. unfold select_bit.
  rewrite high_or_neg_correct by (now apply xor_word).
  rewrite Bool.negb_involutive.
  destruct (Z.eq_dec k q) as [->|H].
  - now rewrite Z.lxor_nilpotent, !Z.eqb_refl.
  - rewrite (proj2 (Z.eqb_neq _ _) H).
    rewrite (proj2 (Z.eqb_neq (Z.lxor k q) 0)); [reflexivity|].
    now rewrite Z.lxor_eq_0_iff.
Qed.

Definition masked (i : Z) (b : bool) :=
  Z.land (i mod 2^8) ((0 - (if b then 1 else 0)) mod 2^8).

Theorem masked_correct i b : slot i -> masked i b = if b then i else 0.
Proof.
  intros H. unfold masked. rewrite Z.mod_small by exact H.
  destruct b.
  - change (Z.land i (Z.ones 8) = i).
    rewrite Z.land_ones by lia. now apply Z.mod_small.
  - change (Z.land i 0 = 0). apply Z.land_0_r.
Qed.
