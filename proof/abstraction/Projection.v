From Stdlib Require Import List Arith Lia.
From Sailspan.abstraction Require Import Execution Forest.
Import ListNotations.

Section Projection.
Context {S A B : Type} (domain : S -> Prop) (keep : S -> A) (result : S -> B -> Prop).

(* B can itself be a tuple of outputs, effects, witnesses and observations.
   The existential scopes over the whole tuple. *)
Definition projected a b := exists s, domain s /\ keep s = a /\ result s b.
Definition sufficient :=
  forall s t, domain s -> domain t -> keep s = keep t ->
  forall b, result s b <-> result t b.

(* A relational factorization is constructive, including on empty fibers
   and for nondeterministic results. *)
Theorem projection_criterion :
  sufficient <->
  exists F : A -> B -> Prop, forall s, domain s -> forall b,
    F (keep s) b <-> result s b.
Proof.
  split.
  - intros H. exists projected. intros s Hs b. split.
    + intros (t & Ht & He & Hb). now apply (H t s Ht Hs He).
    + intros Hb. now exists s.
  - intros (F & HF) s t Hs Ht He b.
    now rewrite <- (HF s Hs b), <- (HF t Ht b), He.
Qed.

Theorem projection_safe_iff :
  (forall s, domain s -> forall b, projected (keep s) b -> result s b) <->
  sufficient.
Proof.
  split.
  - intros H s t Hs Ht He b. split; intros Hb.
    + apply H; [assumption|]. now exists s.
    + apply H; [assumption|]. exists t. auto.
  - intros H s Hs b (t & Ht & He & Hb). now apply (H t s Ht Hs He).
Qed.
End Projection.

Section Input.
Context {K : signature} {I O : Type} (C : contract K) (R : relation K)
  (k : list (key K)) (read : state K -> I) (write : frame K -> O).

Definition local_input i :=
  exists x s, cell C R x k s /\ read s = i.

Definition local_io i o :=
  exists x f, arc C R x k f /\ read (source f) = i /\ write f = o.

(* The global relation retains the original assignment, the transition
   guard and the whole poststate. Reattaching a local projection is safe
   here because that assignment witnesses membership in the projection. *)
Theorem global_input x h s :
  replay C R x k h s <->
  replay C R x k h s /\ local_input (read s).
Proof.
  split; [|tauto]. intros Hr. split; [assumption|].
  exists x, s. split; [now apply replay_cell with h|reflexivity].
Qed.

Theorem joint_io i o :
  local_io i o <->
  exists x h f, exec C R x (h ++ [f]) (after f) /\ route h = k /\
                read (source f) = i /\ write f = o.
Proof.
  split.
  - intros (x & f & [Hs Hf] & <- & <-).
    apply cell_realized in Hs as (h & Hr).
    apply replay_exact in Hr as [Hr He]. apply forward_exact in Hr.
    exists x, h, f. rewrite exec_snoc. auto.
  - intros (x & h & f & Hr & He & <- & <-).
    apply exec_snoc in Hr as (Hr & Hf & _). exists x, f.
    split; [|auto]. split; [|assumption].
    apply cell_realized. exists h. rewrite replay_exact, forward_exact. auto.
Qed.

Theorem successor_input x h f :
  replay C R x k h (source f) -> R x f ->
  replay C R x (k ++ [mark f]) (h ++ [f]) (after f) /\
  local_io (read (source f)) (write f).
Proof.
  intros Hr Hf. assert (Ha : arc C R x k f).
  { split; [eapply replay_cell; eassumption|assumption]. }
  split; [now apply follow|]. now exists x, f.
Qed.
End Input.

Section Sources.
Context {K : signature} {Location Byte : Type} (R : relation K) (x : input K).
Variable peek : store K -> Location -> Byte.
Variable committed : frame K -> Location -> option Byte.

(* This is a frame law of the native transition system. No second memory
   is maintained. Locations include object identity. Byte may itself be
   an option to represent invalidation or a missing value. *)
Hypothesis frame_law : forall f, R x f -> forall l,
  peek (data (after f)) l =
    match committed f l with
    | Some b => b
    | None => peek (before f) l
    end.

Definition unchanged l h := Forall (fun f => committed f l = None) h.

Lemma frame_across l s h t :
  run R x s h t -> unchanged l h -> peek (data t) l = peek (data s) l.
Proof.
  intros Hr. induction Hr; [reflexivity|].
  intros Hu. inversion Hu; subst. rewrite IHHr by assumption.
  rewrite frame_law by assumption. simpl. now rewrite H2.
Qed.

Definition latest l initial h b :=
  (unchanged l h /\ initial = b) \/
  exists p f suffix, h = p ++ f :: suffix /\ committed f l = Some b /\
                     unchanged l suffix.

Lemma latest_exists l s h t :
  run R x s h t -> latest l (peek (data s) l) h (peek (data t) l).
Proof.
  revert t. induction h using rev_ind; intros t Hr.
  - inversion Hr; subst. left. split; [constructor|reflexivity].
  - apply run_append in Hr as (m & Hh & Hf).
    apply one_step in Hf as (-> & Hf & ->). rewrite frame_law by assumption.
    destruct (committed x0 l) eqn:Hc.
    + right. exists h, x0, []. split; [reflexivity|]. split; [assumption|constructor].
    + specialize (IHh _ Hh). simpl in IHh.
      unfold unchanged in *. destruct IHh as [[Hu He]|(p & f & suffix & -> & Hw & Hu)].
      * left. split; [|assumption]. apply Forall_app. split; [assumption|].
        now repeat constructor.
      * right. exists p, f, (suffix ++ [x0]). rewrite <- app_assoc.
        split; [reflexivity|]. split; [assumption|].
        apply Forall_app. split; [assumption|]. now repeat constructor.
Qed.

Theorem last_writer l s h t b (Hr : run R x s h t) :
  latest l (peek (data s) l) h b <-> peek (data t) l = b.
Proof.
  split.
  - intros [[Hu <-]|(p & f & suffix & -> & Hw & Hu)].
    + exact (frame_across _ _ _ _ Hr Hu).
    + apply run_append in Hr as (m & Hp & Htail).
      inversion Htail as [|? ? ? Hf Hrest]; subst.
      rewrite (frame_across _ _ _ _ Hrest Hu), (frame_law f Hf), Hw. reflexivity.
  - intros <-. now apply latest_exists.
Qed.

(* For overlapping reads each byte may have a different last writer.
   The same history still witnesses the entire interval. *)
Theorem interval_sources (addresses : list Location) s h t :
  run R x s h t ->
  Forall2 (fun l b => latest l (peek (data s) l) h b)
          addresses (map (peek (data t)) addresses).
Proof.
  intros Hr. induction addresses; simpl; [constructor|].
  constructor; [now apply latest_exists|assumption].
Qed.
End Sources.

Print Assumptions projection_criterion.
Print Assumptions projection_safe_iff.
Print Assumptions global_input.
Print Assumptions joint_io.
Print Assumptions successor_input.
Print Assumptions last_writer.
Print Assumptions interval_sources.
