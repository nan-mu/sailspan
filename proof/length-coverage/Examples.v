From Stdlib Require Import Arith List Bool Lia.
From Sailspan.Lengths Require Import Coverage Packets Search Finite Extrema Packing.
Import ListNotations.

Definition bit_packet := packet unit bool.
Definition sample n b : bit_packet := Packet tt n (fun _ => b).

Example common_prefix_not_transitive :
  compatible (sample 1 false) (sample 0 false) /\
  compatible (sample 0 false) (sample 1 true) /\
  ~ compatible (sample 1 false) (sample 1 true).
Proof.
  unfold compatible, sample. simpl. repeat split; try lia.
  intros [_ H]. discriminate (H 0 ltac:(lia)).
Qed.

Section Byte.
(* First component indicates a one-byte packet. The other component
   represents the padded buffer. Only a long packet observes it. *)
Definition byte := (bool * bool)%type.
Definition len (x : byte) := if fst x then 1 else 0.
Definition retain (x y : byte) :=
  if fst x && fst y then Bool.eqb (snd x) (snd y) else true.
Definition read (x : byte) k := Bool.eqb (fst x && snd x) k.
Definition inputs : list byte := [(false,true); (false,false); (true,true); (true,false)].
Definition points := list_prod inputs [false;true].
Definition stretch (x : byte) := (true,snd x).
Definition fill (_ : byte) := (true,false).
Definition learn (_ _ : byte) := fill.
Definition run ls n := search len retain ls read read
    (scan points) (scan inputs) learn n [stretch].
Definition check ls := replay len retain ls read read (scan points) (scan inputs).

Example budget_no_gap : run [1] 0 = Unknown.
Proof. reflexivity. Qed.

Example learns_extension : run [1] 1 = Covered [fill;stretch].
Proof. reflexivity. Qed.

Example incomplete_certificate :
  check [1] (Covered [stretch]) = false /\
  check [1] (Gap (false,true) false) = false /\
  check [1] (Covered [fill;stretch]) = true.
Proof. repeat split; reflexivity. Qed.

Example real_gap :
  check [0] (Gap (true,true) true) = true /\
  check [0] (Gap (true,false) true) = false /\
  check [1] (Gap (true,true) true) = false.
Proof. repeat split; reflexivity. Qed.

Example false_solver_witness :
  search len retain [1] read read (fun _ => Found ((true,false),true))
    (scan inputs) learn 2 [] = Unknown.
Proof. reflexivity. Qed.

Example solver_timeout :
  search len retain [1] read read (scan points)
    (fun _ => Unresolved) learn 2 [] = Unknown.
Proof. reflexivity. Qed.

Example exhaustive_checker :
  decide len retain [1] read read points inputs =
    Covered [fun _ => (true,true); fun _ => (true,false)].
Proof. reflexivity. Qed.

End Byte.

Definition two_lengths (x : nat) (_ : unit) := x=1 \/ x=2.
Definition exact_length (x : nat) (k : nat) := two_lengths x tt /\ k=x.
Definition any_input (_ _ : nat) := True.
Definition changes (x : nat) := two_lengths x tt /\ Nat.odd x = true.

Lemma both_paths_covered : covers id any_input [2] two_lengths two_lengths.
Proof. intros x k H. exists 2. unfold two_lengths, any_input; simpl; auto. Qed.

Example coarsening_loses_classes :
  covers id any_input [2] two_lengths two_lengths /\
  ~ covers id any_input [2] exact_length exact_length.
Proof.
  split; [exact both_paths_covered|]. intro C.
  destruct (C 1 1 (conj (or_introl eq_refl) eq_refl))
    as (y & [I|[]] & _ & _ & E). unfold id in I. lia.
Qed.

Example separate_control_coverage_does_not_transfer :
  covers id any_input [2] two_lengths two_lengths /\
  (forall x, In x [2] -> ~ changes x) /\ changes 1 /\
  ~ transfers id any_input [2] changes.
Proof.
  assert (H : forall x, In x [2] -> ~ changes x).
  { intros x [<-|[]] [_ D]. discriminate. }
  assert (D : changes 1) by (unfold changes, two_lengths; auto).
  split; [exact both_paths_covered|]. split; [assumption|].
  split; [exact D|]. intro T. exact (extend_agreement T H 1 D).
Qed.

Definition marker (n : nat) (x : nat) (k : bool) :=
  6 <= x <= 8 /\ k = (x =? n).
Definition joint (x : nat) (k : bool*bool) :=
  6 <= x <= 8 /\ k = (x =? 7,x =? 8).

Example separate_markers :
  covers id any_input [7;8] (marker 7) (marker 7) /\
  covers id any_input [7;8] (marker 8) (marker 8) /\
  ~ covers id any_input [7;8] joint joint.
Proof.
  split.
  - intros x k [B ->]. destruct (Nat.eqb_spec x 7).
    + exists 7. unfold marker, any_input, id; cbn; intuition lia.
    + exists 8. unfold marker, any_input, id; cbn; intuition lia.
  - split.
    + intros x k [B ->]. destruct (Nat.eqb_spec x 8).
      * exists 8. unfold marker, any_input, id; cbn; intuition lia.
      * exists 7. unfold marker, any_input, id; cbn; intuition lia.
    + intro C. assert (F : joint 6 (false,false)) by (split; [lia|reflexivity]).
      destruct (C 6 (false,false) F)
        as (y & I & _ & _ & J).
      unfold id in I. destruct I as [<-|[<-|[]]]; discriminate.
Qed.

Example hull_has_holes :
  exact_hull (fun i => i=0 \/ i=2) (Range 0 2) /\
  inside 1 (Range 0 2) /\ ~ (1=0 \/ 1=2).
Proof. unfold exact_hull, inside. cbn [first last]; intuition lia. Qed.
