(* Whole words are reordered before consumption by a common plan.
   No byte expansion participates in the independence test. The certificate
   concerns decoded words at one input. Other carries a lossless tag for
   any barrier or terminal action. Packet is a read, Store a packet write. *)
From Stdlib Require Import List Arith NArith Bool Lia.
From Sailspan.commutation Require Import Traces Certificates.
Import ListNotations.
Local Open Scope N_scope.

(* Little-endian digits, with fixed width including high zeroes. *)
Fixpoint digits (n : nat) v :=
  match n with
  | O => []
  | S k => (v mod 256) :: digits k (v / 256)
  end.
Fixpoint pack xs :=
  match xs with [] => 0 | b::bs => b + 256 * pack bs end.
Fixpoint radix n :=
  match n with O => 1 | S k => 256 * radix k end.
Lemma byte_range n v : Forall (fun b => b < 256) (digits n v).
Proof.
  revert v. induction n; intro v; simpl; constructor; auto.
  apply N.mod_lt. discriminate.
Qed.
Lemma assemble n v : v < radix n -> pack (digits n v) = v.
Proof.
  revert v. induction n; intro v; cbn [radix digits pack]; intro B.
  - lia.
  - rewrite IHn by (apply N.Div0.div_lt_upper_bound; lia).
    pose proof (N.div_mod v 256 ltac:(discriminate)). lia.
Qed.
Lemma decompose xs : Forall (fun b => b < 256) xs ->
  digits (List.length xs) (pack xs) = xs.
Proof.
  induction 1 as [|b bs B F IH]; cbn [List.length digits pack]; auto.
  rewrite (N.mul_comm 256), N.Div0.mod_add.
  rewrite N.mod_small by assumption.
  rewrite N.div_add by discriminate.
  rewrite N.div_small by assumption. rewrite N.add_0_l, IH. reflexivity.
Qed.

(* Concrete decoded alphabet. Opaque data are lossless identifiers. *)
Inductive event :=
| Packet (off : N) (width : nat) (value : N)
| Store (off : N) (width : nat) (value : N)
| MapOp (obj key : N) (write : bool) (off : N) (width : nat) (value : N)
| Hit (obj key size : N)
| Other (payload : N).
Inductive block :=
| Keep (x : event)
| Packet16 (wideLeft : bool) (off v : N)
| Counter32 (wideLeft : bool) (obj key off old : N).
Definition inc v := (v + 1) mod 4294967296.
Fixpoint singles (mk : N -> nat -> N -> event) off bs :=
  match bs with
  | [] => []
  | b::rest => mk off 1%nat b :: singles mk (off + 1) rest
  end.
Definition emit wide mk off n v :=
  if wide : bool then [mk off n v] else singles mk off (digits n v).
Definition expand left b :=
  match b with
  | Keep x => [x]
  | Packet16 w off v => emit (Bool.eqb left w) Packet off 2%nat v
  | Counter32 w obj key off v =>
      emit (Bool.eqb left w) (MapOp obj key false) off 4%nat v ++
      emit (Bool.eqb left w) (MapOp obj key true) off 4%nat (inc v)
  end.
Definition bytes x :=
  match x with
  | Packet off n v => singles Packet off (digits n v)
  | MapOp m k w off n v => singles (MapOp m k w) off (digits n v)
  | _ => [x] end.
Definition effects := flat_map bytes.
Lemma singles_effect mk :
  (forall off n v, bytes (mk off n v) = singles mk off (digits n v)) ->
  forall bs off, Forall (fun b => b < 256) bs -> effects (singles mk off bs) = singles mk off bs.
Proof.
  intros M bs off F. revert off. induction F; intro off; [reflexivity|].
  cbn [singles effects flat_map]. rewrite M. cbn [digits singles].
  rewrite N.mod_small by assumption. simpl. f_equal. apply IHF.
Qed.
Lemma emit_effect wide mk off n v :
  (forall i k x, bytes (mk i k x) = singles mk i (digits k x)) ->
  effects (emit wide mk off n v) = singles mk off (digits n v).
Proof.
  intro M. destruct wide.
  - unfold emit, effects. simpl. rewrite app_nil_r. apply M.
  - apply singles_effect; auto using byte_range.
Qed.
Lemma block_effect b : effects (expand true b) = effects (expand false b).
Proof.
  destruct b; [reflexivity| |]; cbn [expand].
  - rewrite !emit_effect by reflexivity. reflexivity.
  - unfold effects. rewrite !flat_map_app. fold effects.
    rewrite !emit_effect by reflexivity. reflexivity.
Qed.

Record assumptions := Env { packetLen : N; packetPrivate : bool; mapPrivate : bool }.
Definition valid env (binding : option (N*N*N)) b :=
  match b with
  | Keep _ => true
  | Packet16 _ off v => packetPrivate env && (off + 2 <=? packetLen env) && (v <? 65536)
  | Counter32 _ m k off v =>
    match binding with
    | None => false
    | Some (obj,key,size) => mapPrivate env && (m =? obj) && (k =? key) &&
       (off + 4 <=? size) && (v <? 4294967296)
    end
  end.
Definition event_dec (x y : event) : {x=y}+{x<>y}.
Proof. decide equality; auto using N.eq_dec, Nat.eq_dec, Bool.bool_dec. Defined.
Theorem counter_values v : v < 4294967296 ->
  pack (digits 4 v) = v /\ pack (digits 4 (inc v)) = (v+1) mod 4294967296.
Proof.
  intro B. split; apply assemble; [exact B|].
  unfold inc. apply N.mod_lt. discriminate.
Qed.
Theorem packet_value v : v < 65536 -> pack (digits 2 v) = v.
Proof. exact (assemble 2 v). Qed.

(* Only the immediately preceding successful lookup can bind Counter32.
   Native import additionally checks the actual helper, the initial slot,
   the map size and the absence of earlier writes. *)
Definition advance (b : block) : option (N*N*N) :=
  match b with Keep (Hit m k size) => Some (m,k,size) | _ => None end.
Fixpoint validate env binding plan :=
  match plan with
  | [] => true
  | b::rest => valid env binding b && validate env (advance b) rest
  end.

Definition word side := flat_map (expand side).

Fixpoint previous binding (plan:list block) :=
  match plan with
  | [] => binding
  | b::bs => previous (advance b) bs
  end.

Definition licensed env plan :=
  forall prefix b suffix, plan = prefix ++ b::suffix ->
  valid env (previous None prefix) b = true.

Lemma licenses env plan : validate env None plan = true -> licensed env plan.
Proof.
  intros V pre b post ->. generalize dependent (@None (N*N*N)).
  induction pre as [|a pre IH]; intros binding V; simpl in *.
  - apply andb_true_iff in V. tauto.
  - apply andb_true_iff in V as [_ T]. now apply IH.
Qed.

Theorem licensed_counter env plan pre w obj key off old post :
  licensed env plan -> plan = pre ++ Counter32 w obj key off old :: post ->
  exists size, previous None pre = Some (obj,key,size) /\
    mapPrivate env = true /\ off + 4 <= size /\ old < 4294967296 /\
    pack (digits 4 old) = old /\ pack (digits 4 (inc old)) = (old+1) mod 4294967296.
Proof.
  intros L H. specialize (L _ _ _ H). cbn [valid] in L.
  destruct (previous None pre) as [[[m k] size]|]; [|discriminate].
  rewrite !andb_true_iff, !N.eqb_eq, N.leb_le, N.ltb_lt in L.
  destruct L as [[[[P ->] ->] B] V]. exists size.
  pose proof (counter_values old V). intuition.
Qed.
Lemma word_effects plan : effects (word true plan) = effects (word false plan).
Proof.
  induction plan as [|b bs IH]; [reflexivity|].
  unfold word in *. cbn [flat_map]. unfold effects in *.
  rewrite !flat_map_app, IH. fold (effects (expand true b)).
  now rewrite block_effect.
Qed.

Section Ideals.
Variable independent : event -> event -> bool.
Hypothesis sym : forall x y, independent x y = independent y x.
Hypothesis irr : forall x, independent x x = false.

(* Selecting an event from the residual word takes it across exactly the
   unconsumed predecessors. Equal decoded events keep their ranks. *)
Definition ready x xs ys :=
  exists pre post, xs = pre ++ x::post /\ ys = pre ++ post /\
                   Forall (fun e => independent x e = true) pre.
Lemma ready_iff x xs ys :
  ready x xs ys <-> take event_dec independent x xs = Some ys.
Proof.
  split.
  - intros (pre & post & -> & -> & F).
    induction F as [|e rest I F IH]; simpl.
    + destruct (event_dec x x); congruence.
    + destruct (event_dec x e) as [->|_]; [rewrite irr in I; discriminate|].
      now rewrite I, IH.
  - revert ys. induction xs as [|e rest IH]; intros ys T; simpl in T; [discriminate|].
    destruct (event_dec x e) as [->|N].
    + injection T as T. subst ys. exists [],rest. simpl. repeat split. constructor.
    + destruct (independent x e) eqn:I; [|discriminate].
      destruct (take event_dec independent x rest) as [other|] eqn:H; [|discriminate].
      injection T as T. subst ys. destruct (IH other eq_refl) as (pre & post & -> & -> & F).
      exists (e::pre),post. simpl. repeat split. now constructor.
Qed.

Inductive consume : list event -> list event -> list event -> Prop :=
| nil_step xs : consume [] xs xs
| one_step e rest xs ys zs :
    ready e xs ys -> consume rest ys zs -> consume (e::rest) xs zs.

Lemma append_steps a b x z :
  consume (a++b) x z <-> exists y, consume a x y /\ consume b y z.
Proof.
  revert x. induction a as [|e rest IH]; intro x; simpl.
  - split; [intro C; exists x; split; [constructor|assumption]|].
    intros (y & C & D). inversion C; subst. assumption.
  - split.
    + intro C. inversion C; subst.
      match goal with H : consume (rest++b) _ _ |- _ =>
        apply IH in H as (k & R & B); exists k; split; [econstructor; eauto|exact B] end.
    + intros (y & C & D). inversion C; subst.
      econstructor; [eassumption|]. apply IH. eauto.
Qed.

Lemma consume_full goal xs :
  consume goal xs [] <-> swaps independent goal xs.
Proof.
  rewrite <- (accepts_iff_swaps event_dec independent sym irr).
  revert xs. induction goal as [|e goal IH]; intro xs; simpl.
  - split; [intro H; inversion H; reflexivity|].
    destruct xs; [constructor|discriminate].
  - split.
    + intro H. inversion H; subst.
      match goal with H1: ready e xs ?y |- _ =>
        rewrite (proj1 (ready_iff e xs y) H1); now apply IH end.
    + destruct (take event_dec independent e xs) as [y|] eqn:T; [|discriminate].
      intro A. econstructor; [apply ready_iff; exact T|now apply IH].
Qed.

(* A block boundary is the only point where a pair of residual ideals may
   be shared. All members of the chosen block must be consumed. *)
Inductive paired : list block -> list event -> list event -> Prop :=
| done : paired [] [] []
| step b plan l r ll rr :
    consume (expand true b) l ll -> consume (expand false b) r rr ->
    paired plan ll rr -> paired (b::plan) l r.

Lemma paired_words plan l r : paired plan l r <->
  consume (word true plan) l [] /\ consume (word false plan) r [].
Proof.
  revert l r. induction plan as [|b plan IH]; intros l r; unfold word in *; simpl.
  - split; [intro P; inversion P; split; constructor|].
    intros [A B]. inversion A. inversion B. subst. constructor.
  - rewrite !append_steps. split.
    + intro P. inversion P; subst.
      match goal with H : paired plan _ _ |- _ => apply IH in H as [L R] end.
      split; eauto.
    + intros [(ll & X & A) (rr & Y & B)]. econstructor; [exact X|exact Y|now apply IH].
Qed.

Theorem checked_plan env plan l r :
  validate env None plan = true -> paired plan l r ->
  exists ml mr,
    verify event_dec independent ml l (word true plan) = true /\
    verify event_dec independent mr r (word false plan) = true /\
    effects (word true plan) = effects (word false plan) /\ licensed env plan.
Proof.
  intros V P. rewrite paired_words, !consume_full in P.
  destruct P as [A B].
  apply (swaps_sym independent sym) in A. apply (swaps_sym independent sym) in B.
  apply (proj2 (accepts_iff_swaps event_dec independent sym irr _ _)) in A.
  apply (proj2 (accepts_iff_swaps event_dec independent sym irr _ _)) in B.
  apply (proj1 (certificates_exact event_dec independent sym irr _ _)) in A as [ml L].
  apply (proj1 (certificates_exact event_dec independent sym irr _ _)) in B as [mr R].
  exists ml,mr. repeat split; auto using word_effects, licenses.
Qed.
End Ideals.
Print Assumptions ready_iff.
Print Assumptions consume_full.
Print Assumptions paired_words.
Print Assumptions checked_plan.
Print Assumptions packet_value.
Print Assumptions counter_values.
Print Assumptions licensed_counter.
