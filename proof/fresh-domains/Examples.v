From Stdlib Require Import List Arith Bool.
From Sailspan.extensions Require Import Extension Slice Check Domains.
Import ListNotations.

Definition labels : list (@group nat) := [[(1,2);(1,3)];[(2,6);(2,6)]].

Example independent_two_selectors :
  match combine_domains labels with
  | Some bs => check [0] bs && Nat.eqb (build bs (fun _ => 0) 2) 6
  | None => false
  end = true.
Proof. reflexivity. Qed.

Example empty_selector : @choose_group nat [] = None.
Proof. reflexivity. Qed.
Example mixed_disjunction : choose_group [(2,5);(3,6)] = None.
Proof. reflexivity. Qed.
Example old_selector : option_map (check [1]) (combine_domains labels) = Some false.
Proof. reflexivity. Qed.
Example repeated_selector :
  option_map (check [0]) (combine_domains [[(1,2)];[(1,3)]]) = Some false.
Proof. reflexivity. Qed.

Example conflicting_guards (v : @env nat) :
  ~ (satisfies [(1,2)] v /\ satisfies [(1,3)] v).
Proof.
  unfold satisfies,accepts. rewrite !Exists_cons. simpl.
  intros [[A|N] [B|M]]; try congruence; inversion N || inversion M.
Qed.

Example constraint_on_an_old_name :
  (exists v : @env nat, v 1 = 2) /\
  ~ (exists v : @env nat, v 1 = 2 /\ satisfies [(1,3)] v).
Proof.
  split; [now exists (fun _ => 2)|].
  intros [v [E C]]. apply (conflicting_guards v). split; [now left|exact C].
Qed.

Definition src := Bind 1 (Choice 7 (fun x => x=8)).
Definition dead := Bind 2 (Choice 44 (fun _ => False)).
Definition dep := Bind 3 (Total [1;0] (fun xs => fold_right Nat.add 0 xs)).
Definition copied := Bind 4 (Total [3] (hd 0)).
Definition seq := [src;dead;dep;copied].
Example ordered_seq : check [0] seq = true.
Proof. reflexivity. Qed.
Example keep_transitive_sources :
  snd (slice [4] seq) = [src;dep;copied].
Proof. reflexivity. Qed.
Example keep_all_guard_dependencies :
  snd (slice [2;4] seq) = seq.
Proof. reflexivity. Qed.
Example forward_reference : check [0] [dep;src] = false.
Proof. reflexivity. Qed.

Definition unobserved (v : @env nat) := v 2 = 0.
Example lost_guard :
  (~exists v, unobserved v /\ realizes seq v) /\
  (exists v, unobserved v /\ realizes (snd (slice [4] seq)) v).
Proof.
  split.
  - intros [v [H T]]. inversion T; subst. inversion H3; subst.
    unfold unobserved in H. cbn [holds rhs lhs dead] in *. intuition congruence.
  - exists (build [src;dep;copied] (fun _ => 0)). split; [reflexivity|].
    exact (proj2 (build_correct (proj1 (check_spec [0] [src;dep;copied]) eq_refl)
      (fun _ => 0))).
Qed.

Definition constant_row : list nat -> Prop := fun _ => True.
Example no_split :
  ~ output [] [src] constant_row [1;1] (fun x => x) [7;8].
Proof. intros [v [[_ H] _]]. simpl in H. congruence. Qed.

Example both_projections :
  output [] [src] constant_row [1] (fun x => x) [7] /\
  output [] [src] constant_row [1] (fun x => x) [8].
Proof.
  split; [exists (fun _ => 7)|exists (fun _ => 8)];
    split; [easy|constructor; [now left|constructor]|easy|constructor; [now right|constructor]].
Qed.
