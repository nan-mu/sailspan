From Stdlib Require Import List Bool.
From Sailspan.Quantifiers Require Import Paths Renaming Residual Boundary Search.
Import ListNotations.

Definition diagonal : path bool bool bool :=
  Path bool unit Empty (Const true) [Private; Private] Private.

Definition copy : path bool bool bool :=
  Path unit unit Empty (Const true) [Input; Input] Input.

Definition literal (b : bool) : path bool bool bool :=
  Path unit unit Empty (Const true) [Const b; Const b] (Const b).

Definition triple (b : bool) : word bool bool := ([b; b], b).

(* a := not u, b := not a. The guard reads b, and the word reads both
   the private choice and b. The input, private and local bits may differ. *)
Definition first : defs bool bool (unit * bool) :=
  Bind Empty (App (Const negb) Private).
Definition chain : defs bool bool (unit * bool * bool) :=
  Bind first (App (Const negb) (App (Const (@snd unit bool)) Locals)).
Definition last_bit : term bool bool (unit * bool * bool) bool :=
  App (Const (@snd (unit * bool) bool)) Locals.
Definition pinned : path bool bool bool :=
  Path bool _ chain (App (App (Const Bool.eqb) Input) last_bit)
    [Private; last_bit] last_bit.

Lemma pinned_exact x w : joint pinned x w <-> w = triple x.
Proof.
  rewrite joint_exact. split.
  - intros (u & H). unfold triple. destruct x, u; cbv in H; congruence.
  - intros ->. exists x. now destruct x.
Qed.

Example separate_guard_is_unsound :
  enabled pinned false /\
  (exists u, emit pinned false u (execute false u (bindings pinned)) = triple true) /\
  ~ joint pinned false (triple true).
Proof.
  split; [now exists false|]. split; [now exists true|].
  rewrite pinned_exact. discriminate.
Qed.

Example unconstrained_locals_are_unsound :
  (exists u l, eval false u l (guard pinned) = true /\
    emit pinned false u l = ([true; false], false) /\
    ~ equations false u (bindings pinned) l) /\
  ~ joint pinned false ([true; false], false).
Proof.
  split.
  - exists true, (tt, false, false). split; [reflexivity|]. split; [reflexivity|].
    rewrite equations_exact. discriminate.
  - rewrite pinned_exact. discriminate.
Qed.

(* Giving each event its own assignment admits an impossible mixed word,
   even if all assignments pass the guard and the terminal is checked. *)
Example separate_events_are_unsound :
  Forall2 (fun t e => exists u, eval false u tt (guard diagonal) = true /\
                        eval false u tt t = e) (events diagonal) [false; true] /\
  (exists u, eval false u tt (terminal diagonal) = true) /\
  ~ joint diagonal false ([false; true], true).
Proof.
  split.
  - constructor; [now exists false|]. constructor; [now exists true|constructor].
  - split; [now exists true|]. rewrite joint_exact.
    intros ([] & H); discriminate.
Qed.

Example terminal_cannot_be_rechosen :
  ~ joint diagonal true ([false; false], true).
Proof. rewrite joint_exact. intros ([] & H); discriminate. Qed.

Example alpha_preserves_chain x w :
  joint (rename pinned negb) x w <-> w = triple x.
Proof.
  rewrite (alpha_rename pinned negb negb negb_involutive). apply pinned_exact.
Qed.

(* Sharing the source tuple with the target or choosing a fixed target
   tuple before the source both reject a valid inclusion. *)
Example target_must_depend_on_source :
  (forall u, exists v, run diagonal false u = run (rename diagonal negb) false v) /\
  (forall u, run diagonal false u <> run (rename diagonal negb) false u) /\
  ~ (exists v, forall u, run diagonal false u = run (rename diagonal negb) false v).
Proof.
  split; [intros []; [now exists false|now exists true]|].
  split; [intros []; discriminate|]. intros (v & H). specialize (H v).
  destruct v; discriminate.
Qed.

Definition only {X E R} (p : path X E R) := Family unit (fun _ => p).

Example dropping_input_is_unsound :
  (forall w, (exists x, joint copy x w) <-> (exists y, joint copy (negb y) w)) /\
  ~ (forall x w, joint copy x w <-> joint copy (negb x) w).
Proof.
  split.
  - intro w. split.
    + intros (x & H). exists (negb x). now rewrite negb_involutive.
    + intros (y & H). now exists (negb y).
  - intro H. specialize (H false (triple false)). rewrite !joint_exact in H.
    destruct (proj1 H (ex_intro _ tt eq_refl)) as ([] & He). discriminate.
Qed.

Definition frontier (b : bool) : family bool unit unit :=
  only (Path unit unit Empty (Const b) [] (Const tt)).
Definition model (p : path bool bool bool) (b : bool) :=
  Explore (only p) (frontier b).

Example pending_can_hide_divergence :
  covers (only copy) false /\
  meaning (model copy true) (fun _ _ => True) false None /\
  ~ meaning (model copy true) (fun _ _ => False) false None.
Proof.
  split; [now exists tt, tt|]. split.
  - right. split; [now exists tt, tt|trivial].
  - intros [(w & H & _)|[_ H]]; [discriminate|contradiction].
Qed.

Definition bits : enumeration bool.
Proof. refine (Enumerate [false; true] _). intros []; simpl; auto. Defined.
Definition singleton : enumeration unit.
Proof. refine (Enumerate [tt] _). intros []; now left. Defined.
Definition no_choices : enumeration Empty_set.
Proof. refine (Enumerate [] _). intros []. Defined.

Definition one_plan {X E R} (p : path X E R) (us : enumeration (choices p)) :=
  Plan (only p) singleton (fun _ => us).

Definition frontier_plan (b : bool) : plan (frontier b) :=
  one_plan (Path unit unit Empty (Const b) [] (Const tt)) singleton.

Definition simple (p : path bool bool bool) (us : enumeration (choices p)) b :=
  SearchPlan (model p b) (one_plan p us) (frontier_plan b).

(* Two target paths with different private types and overlapping guards.
   The first produces only zero, the second only one. *)
Definition partition : family bool bool bool :=
  Family bool (fun b => if b then literal true
    else Path bool unit Empty (App (Const negb) Private) [Private; Private] Private).

Definition partition_plan : plan partition.
Proof.
  refine (Plan partition bits _). intros []; [exact singleton|exact bits].
Defined.

Definition full := simple diagonal bits false.
Definition zero := simple (literal false) singleton false.
Definition split_paths := SearchPlan (Explore partition (frontier false))
  partition_plan (frontier_plan false).

Definition word_eq : eq_dec (word bool bool).
Proof. unfold eq_dec, word. repeat decide equality. Defined.

Definition compare {s t : exploration bool bool bool} (p : search_plan s)
    (q : search_plan t) :=
  proj1_sig (checked word_eq (fun _ => true) (elements bits)
    (fun x _ => complete bits x) p q).

Example different_domains_and_partition :
  compare (simple pinned bits false) (simple copy singleton false) = Equivalent /\
  compare full split_paths = Equivalent.
Proof. split; reflexivity. Qed.

Example one_direction_is_insufficient :
  search word_eq (fun _ => true) (elements bits)
    (resolved_paths zero) (resolved_paths full) = None /\
  compare zero full = Different Right false (triple true).
Proof. split; reflexivity. Qed.

Definition gap : path bool bool bool := Path unit unit Empty Input [Input; Input] Input.
Definition impossible : path bool bool bool :=
  Path Empty_set unit Empty (Const true) [] (Const false).

Example boundaries :
  decide word_eq (fun _ => false) (elements bits) full full = Unknown /\
  compare (simple diagonal bits true) full = Unknown /\
  compare (simple gap singleton false) full = Unknown /\
  compare (simple impossible no_choices false) (simple impossible no_choices false) = Unknown /\
  decide word_eq (fun x => x) [false; true; true]
    (simple gap singleton false) (simple copy singleton false) = Equivalent.
Proof. repeat split; reflexivity. Qed.

Definition short_word : path bool bool bool :=
  Path unit unit Empty (Const true) [Input] Input.

Example length_matters :
  compare (simple short_word singleton false) (simple copy singleton false) =
    Different Left false ([false], false).
Proof. reflexivity. Qed.

(* A product of two private coordinates exercises an actual swap. Reusing
   the first coordinate for both names loses the off-diagonal behaviors. *)
Definition pair_path : path bool bool bool :=
  Path (bool * bool) unit Empty (Const true)
    [App (Const (@fst bool bool)) Private] (App (Const (@snd bool bool)) Private).

Definition swap (p : bool * bool) := (snd p, fst p).
Definition alias (p : bool * bool) := (fst p, fst p).

Example swap_is_hygienic x w :
  joint (rename pair_path swap) x w <-> joint pair_path x w.
Proof. apply (alpha_rename pair_path swap swap). now intros [a b]. Qed.

Example alias_is_not_hygienic :
  joint pair_path false ([false], true) /\
  ~ joint (rename pair_path alias) false ([false], true).
Proof.
  rewrite !joint_exact. split; [now exists (false, true)|].
  intros ([[] b] & H); discriminate.
Qed.

(* The only untested input in this broken enumeration distinguishes them. *)
Example sampling_can_hide_a_difference :
  decide word_eq (fun _ => true) [false] (simple copy singleton false) zero = Equivalent /\
  compare (simple copy singleton false) zero = Different Left true (triple true).
Proof. split; reflexivity. Qed.

(* For unrestricted private types, removing the membership condition from
   both_residuals would eliminate double negation for arbitrary propositions. *)
Definition token (U : Type) : family unit unit unit :=
  only (Path U unit Empty (Const true) [] (Const tt)).

Definition any (_ : unit) := True.

Theorem negation_boundary (P : Prop) :
  (clear any (token unit) (token P) /\ clear any (token P) (token unit) <-> ~ ~ P) /\
  (same any (token unit) (token P) <-> P).
Proof.
  rewrite !clear_exact. split.
  - split.
    + intros [H _] Hn. apply (H tt I ([], tt)).
      * now exists tt, tt.
      * intros (i & p & _). exact (Hn p).
    + intro Hnn. split.
      * intros x _ w (i & u & He) Hn. apply Hnn. intro p. apply Hn.
        now exists i, p.
      * intros x _ w (i & u & He) Hn. apply Hn. now exists i, tt.
  - split.
    + intro H. destruct (proj1 (H tt I ([], tt)) (ex_intro _ tt (ex_intro _ tt eq_refl)))
        as (i & p & _). exact p.
    + intros p x _ w. split; intros (i & u & He); [now exists i, p|now exists i, tt].
Qed.
