From Stdlib Require Import List.
From FiniteReads Require Import Reconstruction ReadOverWrite Observations.
Import ListNotations.
Set Universe Polymorphism.

(* Two independently proposed Boolean results. The second address is
   symbolic and aliases the first exactly when the first result is false. *)
Local Abbreviation Choices := (bool * bool)%type.
Local Abbreviation Query := (Probe Choices bool bool bool).
Local Abbreviation Base := (bool * bool -> bool)%type.

Definition first : Query :=
  {| writes := [];
     request := {| owner := false; index := fun _ => false; result := fst |} |}.

Definition second (id : bool) : Query :=
  {| writes := [];
     request := {| owner := id; index := fst; result := snd |} |}.

Definition clash := [request first; request (second false)].
Definition different := [request first; request (second true)].
Definition choice := (false, true).

Example missing_consistency :
  ~ exists m, realizes clash choice m.
Proof.
  intros [m H].
  pose proof (H (request first) (or_introl eq_refl)) as H1.
  pose proof (H (request (second false)) (or_intror (or_introl eq_refl))) as H2.
  change (m (false, false) = false) in H1.
  change (m (false, false) = true) in H2. congruence.
Qed.

(* A satisfiable free formula can be infeasible with a total array. *)
Example free_unsat_converse_fails :
  ~ (exists rho m, realizes clash rho m /\ rho = choice) /\
    (exists rho, rho = choice).
Proof.
  split; [|now exists choice].
  intros [rho [m [Hm ->]]]. apply missing_consistency. now exists m.
Qed.

Example symbolic_nonalias :
  exists m, realizes clash (true, false) m.
Proof.
  exists (fun k => negb (snd k)).
  intros r [<- | [<- | []]]; reflexivity.
Qed.

(* Omitting the array identity from a key rejects this valid assignment. *)
Example merging_arrays_is_wrong :
  (exists m, realizes different choice m) /\
  ~ (forall r s, In r different -> In s different ->
       index r choice = index s choice -> result r choice = result s choice).
Proof.
  split.
  - exists fst. intros r [<- | [<- | []]]; reflexivity.
  - intro H. specialize (H (request first) (request (second true))
      (or_introl eq_refl) (or_intror (or_introl eq_refl)) eq_refl).
    discriminate.
Qed.

(* A store hit and a base read at the same key may disagree. The later
   write to another array does not shadow the latest same-array write. *)
Definition overwritten : Query :=
  {| writes := [fun _ => ((false, false), false);
                fun _ => ((false, false), true);
                fun _ => ((true, false), false)];
     request := request (second false) |}.

Example hit_is_not_a_base_read :
  reduced Bool.bool_dec Bool.bool_dec [first; overwritten] choice /\
  ~ consistent [request first; request overwritten] choice.
Proof.
  split.
  - apply (reduced_iff Bool.bool_dec Bool.bool_dec false).
    exists (fun _ => false). reflexivity.
  - intro H. apply missing_consistency.
    apply (finite_reads_iff Bool.bool_dec Bool.bool_dec false). exact H.
Qed.

(* If a whole array escapes, two realizations of the same finite graph
   can be distinguished at an unlisted address. *)
Definition observed := [request first].
Definition original : Base := fun k => snd k.
Definition rebuilt : Base :=
  rebuild Bool.bool_dec Bool.bool_dec false observed choice.

Example whole_array_escape :
  realizes observed choice original /\ realizes observed choice rebuilt /\
  original <> rebuilt.
Proof.
  split; [intros r [<- | []]; reflexivity |].
  split; [intros r [<- | []]; reflexivity |].
  intro H. pose proof (f_equal (fun f : Base => f (false, true)) H).
  discriminate.
Qed.

(* No observation of this assignment alone can even decide equality
   of the private array with a fixed reference array. *)
Example whole_array_equality_not_scalar :
  ~ exists P : Choices -> Prop, forall rho m,
      realizes observed rho m -> (P rho <-> m = original).
Proof.
  intros [P H]. destruct whole_array_escape as [Ho [Hr Hne]].
  apply Hne. symmetry. apply (H choice rebuilt Hr).
  apply (H choice original Ho). reflexivity.
Qed.

(* A branch asking for [false; true] on the two aliased reads. *)
Definition sample (ps : list Query) (wanted : list bool) : Branch unit bool bool :=
  {| Env := Choices; Array := bool; Addr := bool; Value := bool;
     array_dec := Bool.bool_dec; addr_dec := Bool.bool_dec; default := false;
     probes := fun _ => ps;
     observe := fun _ _ vs =>
       {| guard := vs = wanted; events := [true; false; true]; termination := true |} |}.

Definition impossible := sample [first; second false] [false; true].
Definition always := sample [] [].
Definition output := ([true; false; true], true).

Lemma spurious_match : free impossible tt output.
Proof.
  exists choice. split.
  - intros p v [<- | [<- | []]]; discriminate.
  - split; reflexivity.
Qed.

Lemma no_match t : ~ concrete impossible tt t.
Proof.
  rewrite branch_exact. intros [[x y] [[_ Hbase] [Hguard _]]].
  change ([x; y] = [false; true]) in Hguard. inversion Hguard. subst.
  apply missing_consistency.
  apply (finite_reads_iff Bool.bool_dec Bool.bool_dec false). exact Hbase.
Qed.

(* Relaxing the negated side makes a genuine residual disappear. *)
Example free_under_negation_is_unsound :
  residual (concrete always) (concrete impossible) /\
  ~ residual (concrete always) (free impossible).
Proof.
  split.
  - exists tt, output. split; [|apply no_match].
    exists choice, (fun _ => false). repeat split.
  - intros [[] [t [[rho [m [_ [_ <-]]]] Hnot]]]. exact (Hnot spurious_match).
Qed.
