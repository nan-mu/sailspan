From Stdlib Require Import List Bool Arith.PeanoNat Strings.Byte.
From Families Require Import Families Segments Bytes Partition Programs.
Import ListNotations.
Set Implicit Arguments.

Definition permit : access := fun _ => true.
Definition blank (xs : list byte) : memory := fun _ => Bank xs false.
Definition zeros := blank [x00; x00].

(* Inspect a family of the actual unfiltered execution. *)
Definition view e xs s i :=
  let '(tr,t) := execute e xs s in (events key i tr, t i).

Theorem joint_view e xs s logs last :
  joint (transfer e) key xs s logs last <->
  forall i, view e xs s i = (logs i, last i).
Proof.
  unfold view. destruct (execute e xs s) as [tr t] eqn:E. split.
  - intros (p & u & R & V & T) i. apply run_execute in R.
    rewrite E in R. inversion R; subst. now rewrite V, T.
  - intros H. exists tr, t. split; [now apply run_execute|].
    split; intros i; specialize (H i); now inversion H.
Qed.

Lemma attained e xs s :
  joint (transfer e) key xs s (fun i => fst (view e xs s i)) (fun i => snd (view e xs s i)).
Proof. apply joint_view. intros i. now destruct (view e xs s i). Qed.

Definition separates e xs ys s :=
  exists logs last, joint (transfer e) key xs s logs last /\
                  ~ joint (transfer e) key ys s logs last.

Lemma distinguish i e xs ys s :
  view e xs s i <> view e ys s i -> separates e xs ys s.
Proof.
  intros N. eexists _, _. split; [apply attained|].
  intros Bad. apply joint_view with (i:=i) in Bad.
  apply N. rewrite Bad. now destruct (view e xs s i).
Qed.

Example nonzero_offset :
  view permit (scatter 3 1 [x12; x34; x56] ++ [At 3 (Mark 9)])
    (blank [xaa; x00; x00; x00; xff]) 3 =
  ([Snapshot 3 9 [xaa; x12; x34; x56; xff]], Bank [xaa; x12; x34; x56; xff] false).
Proof. reflexivity. Qed.

Example same_read :
  view permit (around_read true 0 0 x01 [x02]) zeros 0 =
  view permit (around_read false 0 0 x01 [x02]) zeros 0.
Proof. reflexivity. Qed.

Definition wide := At 0 (Store 0 [x01; x02]).
Definition low := At 0 (Store 0 [x01]).
Definition high := At 0 (Store 1 [x02]).
Definition read_high := At 0 (Load 1).

Example intermediate_read :
  view permit [wide; read_high] zeros 0 =
    ([Sample 0 1 x02], Bank [x01; x02] false) /\
  view permit [low; read_high; high] zeros 0 =
    ([Sample 0 1 x00], Bank [x01; x02] false) /\
  separates permit [wide; read_high] [low; read_high; high] zeros.
Proof. repeat split. apply distinguish with 0. discriminate. Qed.

Example torn_snapshot :
  let cut := At 0 (Mark 8) in
  separates permit [low; cut; high] [wide; cut] zeros /\
  separates permit [low; cut; high] [cut; wide] zeros.
Proof. cbn zeta. split; apply distinguish with 0; discriminate. Qed.

Example partial_failure :
  let s := blank [x00] in
  view permit [wide] s 0 = ([Fault 0 0 [x00]], Bank [x00] true) /\
  view permit [low; high] s 0 = ([Fault 0 1 [x01]], Bank [x01] true) /\
  separates permit [wide] [low; high] s.
Proof. cbn zeta. repeat split. apply distinguish with 0. discriminate. Qed.

Definition gated := At 1 (Conditional 0 0 [xff]).

Example control_dependency :
  ~ (exists owner, grouped (fun a c => reads a c || writes a c) key owner [low; gated]).
Proof.
  rewrite grouping_iff. intros H.
  assert (K : key low = key gated).
  { apply H. apply shared with 0; cbn; auto. }
  discriminate.
Qed.

Example control_reorder :
  separates permit [low; gated] [gated; low] zeros.
Proof. apply distinguish with 1. discriminate. Qed.

(* The same bit determines two outputs. Across the two programs the
   individual sets agree, but the sets of pairs are disjoint. *)
Definition pair_code (equal_bits b : bool) :=
  [At 0 (Store 0 [bit b]); At 1 (Store 0 [bit (Bool.eqb equal_bits b)]);
   At 0 (Mark 0); At 1 (Mark 0)].

Definition pair_program flag : program access bool op nat bank observation :=
  {| allowed := fun _ _ => True;
     code := fun _ => pair_code flag;
     action := fun e _ => transfer e |}.

Theorem equal_marginals flag i b :
  exists b', view permit (pair_code flag b) zeros i =
             view permit (pair_code (negb flag) b') zeros i.
Proof.
  destruct i as [|[|i]].
  - exists b. destruct flag, b; reflexivity.
  - exists (negb b). destruct flag, b; reflexivity.
  - exists b. destruct flag, b; reflexivity.
Qed.

Theorem joint_choices_differ flag :
  exists logs last, outcome (pair_program flag) key permit zeros logs last /\
                  ~ outcome (pair_program (negb flag)) key permit zeros logs last.
Proof.
  exists (fun i => fst (view permit (pair_code flag true) zeros i)),
         (fun i => snd (view permit (pair_code flag true) zeros i)).
  split.
  - exists true. split; [exact I|apply attained].
  - intros (b & _ & R). cbn [action code pair_program] in R.
    pose proof (proj1 (joint_view _ _ _ _ _) R 0) as X.
    pose proof (proj1 (joint_view _ _ _ _ _) R 1) as Y.
    destruct flag, b; discriminate.
Qed.

Example transitive_grouping :
  let f := partition [low; gated; At 2 (Conditional 1 0 [x00]); At 3 (Load 0)] in
  f 0 = f 2 /\ f 0 <> f 3.
Proof. split; [reflexivity|discriminate]. Qed.

(* Even a guard on an alternative path affects the partition used
   for this ordinary write path. *)
Example common_universe e s logs last :
  let f := partition [low; high; gated] in
  joint (transfer e) (family f) [low;high] s logs last <->
  forall i, realizes (transfer e) (family f) f i (select (family f) i [low;high])
    s (logs i) last.
Proof.
  cbn zeta. apply factor, classified. unfold incl. cbn. intuition.
Qed.

(* Re-selecting the witness at successive cuts is unsound even for
   one key. A final reset makes the terminal memories identical. *)
Definition two_cuts (equal_bits b : bool) :=
  [At 0 (Store 0 [bit b]); At 0 (Mark 1);
   At 0 (Store 0 [bit (Bool.eqb equal_bits b)]); At 0 (Mark 2);
   At 0 (Store 0 [x00])].

Theorem equal_cut_marginals flag n b :
  exists b',
    nth_error (fst (view permit (two_cuts flag b) zeros 0)) n =
    nth_error (fst (view permit (two_cuts (negb flag) b') zeros 0)) n /\
    same (snd (execute permit (two_cuts flag b) zeros))
         (snd (execute permit (two_cuts (negb flag) b') zeros)).
Proof.
  exists (if Nat.eqb n 1 then negb b else b). split.
  - destruct n as [|[|n]], flag, b; reflexivity.
  - intros [|j]; destruct (Nat.eqb n 1), flag, b; reflexivity.
Qed.

Example incompatible_cuts flag b b' :
  separates permit (two_cuts flag b) (two_cuts (negb flag) b') zeros.
Proof. apply distinguish with 0. destruct flag, b, b'; discriminate. Qed.

Example layout_witness :
  let logs := fun i => if Nat.eqb i 0 then [Snapshot 0 7 [x12; x34]]
                       else if Nat.eqb i 1 then [Snapshot 1 7 [x01; x00]] else [] in
  let last := fun i => if Nat.eqb i 0 then Bank [x12; x34] false
                       else if Nat.eqb i 1 then Bank [x01; x00] false else zeros i in
  forall w, outcome (example_program w 0 1 0 [x12; x34] 7) key permit zeros logs last.
Proof.
  intros logs last w. exists w. split; [exact I|].
  cbn [action code example_program]. apply joint_view.
  intros [|[|i]]; destruct w; reflexivity.
Qed.
