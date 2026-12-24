(* Each row is a complete source history tagged with its direction.
   Keep the peer inside the conjunction of the tree and plan obligations.
   A byte-count difference excludes a peer. Equal counts prove no plan. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From Sailspan.commutation Require Import Traces Certificates Joint Refinement ReadSupply ReadOrder Segments.
Import ListNotations.

Section Footprint.
Variable write : bool.
Variable address byte : N.
(* Logical address, direction and little-endian byte value are the key.
   Coordinates here are unbounded; the implementation declines overflow. *)
Fixpoint occurrences (off v : N) (n : nat) :=
  match n with
  | O => 0
  | S rest =>
      (if N.eqb off address && N.eqb (v mod 256) byte then 1 else 0) +
      occurrences (off+1) (v / 256) rest
  end.
Definition hits e :=
  match e with
  | Packet o n v => if write then 0 else occurrences o v n
  | Store o n v => if write then occurrences o v n else 0
  | _ => 0 end.
Fixpoint count_bytes xs :=
  match xs with
  | [] => 0
  | e :: es => hits e + count_bytes es
  end.

Lemma split_read off v :
  occurrences off v 2 =
  occurrences off (v mod 256) 1 + occurrences (off+1) ((v / 256) mod 256) 1.
Proof.
  cbn [occurrences]. rewrite !N.Div0.mod_mod.
  now rewrite !Nat.add_0_r.
Qed.

Lemma block_count b :
  count_bytes (expand true b) = count_bytes (expand false b).
Proof.
  destruct b as [e|w off v|w m k off v]; try reflexivity;
    destruct w; try reflexivity;
    cbn [expand Bool.eqb emit singles digits count_bytes hits];
    destruct write; try reflexivity;
    rewrite !Nat.add_0_r; apply split_read || (symmetry; apply split_read).
Qed.

Lemma count_append xs ys :
  count_bytes (xs ++ ys) = count_bytes xs + count_bytes ys.
Proof. induction xs; simpl; lia. Qed.

Lemma plan_count plan :
  count_bytes (word true plan) = count_bytes (word false plan).
Proof.
  induction plan as [|b bs IH]; [reflexivity|].
  unfold word in *. cbn [flat_map]. rewrite !count_append, block_count, IH.
  reflexivity.
Qed.

Lemma exchange_count apart xs ys :
  swaps apart xs ys -> count_bytes xs = count_bytes ys.
Proof. induction 1; simpl; lia. Qed.

Theorem packet_count_necessary apart ml mr xs ys plan :
  verify event_dec apart ml xs (word true plan) = true ->
  verify event_dec apart mr ys (word false plan) = true ->
  count_bytes xs = count_bytes ys.
Proof.
  rewrite !verify_spec. intros L R.
  rewrite (exchange_count _ _ _ (execute_sound apart ml _ _ L)),
          (exchange_count _ _ _ (execute_sound apart mr _ _ R)).
  apply plan_count.
Qed.
End Footprint.

(* A read must stay on the same side of every write covering its byte.
   Two reads can reverse even if their intervals overlap. *)
Section WriterRank.
Variable address : N.

Variable write : bool.
Variable byte : N.
Variable index : nat.
Definition next e (r : nat) := if writes_here address e then S r else r.
Fixpoint ranked xs r :=
  match xs with
  | [] => 0
  | e :: es =>
      (if Nat.eqb index r then hits write address byte e else 0) +
      ranked es (next e r)
  end.

Lemma outside off n v :
  ((off <=? address) && (address <? off + N.of_nat n))%N = false ->
  occurrences address byte off v n = 0.
Proof.
  revert off v. induction n as [|n IH]; intros off v A; [reflexivity|].
  rewrite andb_false_iff, N.leb_gt, N.ltb_ge in A.
  cbn [occurrences].
  assert (off <> address) by lia.
  rewrite (proj2 (N.eqb_neq _ _) H). simpl. apply IH.
  rewrite andb_false_iff, N.leb_gt, N.ltb_ge. lia.
Qed.
Lemma silent e : touches address e = false ->
  writes_here address e = false /\ hits write address byte e = 0.
Proof.
  destruct e; cbn [touches writes_here hits]; intros H; try tauto;
    split; auto; destruct write; auto using outside.
Qed.
Lemma ranked_swap apart xs ys : local_swaps address apart ->
  swaps apart xs ys -> forall r, ranked xs r = ranked ys r.
Proof.
  intros safe exchanges.
  induction exchanges as [xs|x u v _ IH|x y xs H|u v z _ A _ B]; intro r; cbn [ranked].
  - reflexivity.
  - now rewrite IH.
  - destruct (safe x y H) as [[X Y]|[X|Y]]; unfold next.
    + rewrite X,Y. lia.
    + destruct (silent x X) as [W Z]. rewrite W,Z.
      destruct (Nat.eqb index r), (Nat.eqb index (if writes_here address y then S r else r)); lia.
    + destruct (silent y Y) as [W Z]. rewrite W,Z.
      destruct (Nat.eqb index r), (Nat.eqb index (if writes_here address x then S r else r)); lia.
  - now rewrite A, B.
Qed.
Lemma unchanged_rank xs ys r : Forall (fun e => writes_here address e = false) xs ->
  ranked (xs++ys) r =
  (if Nat.eqb index r then count_bytes write address byte xs else 0) + ranked ys r.
Proof.
  induction 1; cbn [app ranked count_bytes]; [destruct (Nat.eqb index r); reflexivity|].
  unfold next at 1. rewrite H, IHForall. destruct (Nat.eqb index r); lia.
Qed.
Lemma ranked_words plan : forall r, ranked (word true plan) r = ranked (word false plan) r.
Proof.
  induction plan as [|b bs IH]; intro r; [reflexivity|].
  change (ranked (expand true b ++ word true bs) r = ranked (expand false b ++ word false bs) r).
  destruct b as [e|w o v|w m k o v].
  - cbn [expand app ranked]. now rewrite IH.
  - rewrite !unchanged_rank, block_count, IH; try reflexivity;
      destruct w; repeat constructor.
  - rewrite !unchanged_rank, block_count, IH; try reflexivity;
      destruct w; repeat constructor.
Qed.
Theorem ranked_byte_necessary apart ml mr xs ys plan :
  local_swaps address apart ->
  verify event_dec apart ml xs (word true plan) = true ->
  verify event_dec apart mr ys (word false plan) = true ->
  ranked xs 0 = ranked ys 0.
Proof.
  rewrite !verify_spec. intros S0 L R.
  rewrite (ranked_swap _ _ _ S0 (execute_sound apart ml _ _ L)),
          (ranked_swap _ _ _ S0 (execute_sound apart mr _ _ R)).
  apply ranked_words.
Qed.
End WriterRank.

Section Shared.
Context {E U S P : Type}.
Variable base : (E -> bool) -> bool.
Variable sources : list S.
Variable peers : S -> list P.
Variable active : U -> S -> bool.
Variable enabled : U -> S -> P -> bool.
Variable edges : list E.
Variable crossings : list (E * E).
Variable valid : U -> S -> P -> E -> bool.
Variable safe : U -> S -> P -> E -> E -> bool.
Variable left right : U -> S -> P -> list event.
Variable apart : U -> event -> event -> bool.
Hypothesis disjoint : forall u a, local_swaps a (apart u).
Hypothesis barriers : forall u, packet_moves (apart u).
Variable env : U -> assumptions.
Inductive test_kind :=
| Count (write : bool) (address byte : N) (index : nat)
| Supply (side : bool) (address byte : N) (index : nat) (labels : ReadSupply.selection)
| Crossing (address : N) (i j k l : nat).
(* None as the first component selects the complete packet history. *)
Variable test : U -> S -> P -> option (option nat * test_kind).

Definition feasible u s p :=
  exists plan ml mr, licensed (env u) plan /\
    verify event_dec (apart u) ml (left u s p) (word true plan) = true /\
    verify event_dec (apart u) mr (right u s p) (word false plan) = true.
Definition check_pair kind xs ys :=
  match kind with
  | Count w a b k => Nat.eqb (ranked a w b k xs 0) (ranked a w b k ys 0)
  | Supply side a b k labels =>
      Nat.leb (total (wants a b k labels) (fun _=>0) (if side then xs else ys))
              (total (offers a b k labels) (fun _=>0) (if side then ys else xs))
  | Crossing a i j k l => consistent a i j k l xs ys
  end.
Definition possible u s p :=
  match test u s p with
  | None => true
  | Some (segment, kind) =>
      check_pair kind (focus segment (left u s p)) (focus segment (right u s p))
  end.
Lemma necessary u s p : feasible u s p -> possible u s p = true.
Proof.
  intros (plan & ml & mr & _ & L & R). unfold possible.
  destruct (test u s p) as [[segment kind]|]; [|reflexivity].
  apply (interval_necessary segment _ _ _ _ _ (barriers u)) in L as [il L].
  apply (interval_necessary segment _ _ _ _ _ (barriers u)) in R as [ir R].
  destruct kind; cbn [check_pair].
  - apply Nat.eqb_eq. eapply ranked_byte_necessary; eauto.
  - apply Nat.leb_le. eapply supply_necessary; eauto.
  - eapply read_order_necessary; eauto.
Qed.

Theorem all_peers_excluded u s :
  (forall p, In p (peers s) -> enabled u s p = true -> possible u s p = false) ->
  ~ exists p, In p (peers s) /\ enabled u s p = true /\ feasible u s p.
Proof.
  intros excluded (p & I & A & F). apply necessary in F.
  now rewrite (excluded p I A) in F.
Qed.

Definition eligible u s p := enabled u s p && possible u s p.
Definition joint := compatible enabled edges crossings valid safe.
Definition witness (plans : U -> S -> P -> Prop) m u s :=
  exists p, In p (peers s) /\ joint m u s p /\ plans u s p.
Definition solution m :=
  base m = true /\ forall u s, In s sources -> active u s = true ->
    witness feasible m u s.
Definition row m u s := learned [s] peers active eligible edges crossings valid safe m u.
Definition family samples m :=
  base m = true /\ forall u s, In (u,s) samples -> row m u s = true.

Lemma row_exact m u s : active u s = true ->
  (row m u s = true <-> witness (fun x y z => possible x y z = true) m u s).
Proof.
  intro A. unfold row. rewrite exact_round. unfold good, witness, joint.
  split.
  - intro H. destruct (H s (or_introl eq_refl) A) as (p & I & B & T).
    unfold eligible in B. apply andb_true_iff in B.
    exists p. unfold compatible. tauto.
  - intros (p & I & [B T] & W) t H _. destruct H as [<- | []].
    exists p. unfold compatible, eligible. rewrite B, W. auto.
Qed.

Definition sampled samples :=
  forall u s, In (u,s) samples -> In s sources /\ active u s = true.
Theorem no_lost_solutions samples m :
  sampled samples -> solution m -> family samples m.
Proof.
  intros H [B W]. split; auto. intros u s I. destruct (H u s I) as [S0 A].
  apply row_exact; auto. destruct (W u s S0 A) as (p & P0 & J & F).
  exists p. auto using necessary.
Qed.

Theorem no_shared_relation samples :
  sampled samples -> (~ exists m, family samples m) -> ~ exists m, solution m.
Proof.
  intros legal none (m & solved). apply none. exists m.
  now apply no_lost_solutions.
Qed.

(* A remaining unknown peer can prevent an exact answer. Restricting
   enabled to the already proved plans yields a lower bound. We only
   transfer membership from this family, never nonmembership. *)
Section Lower.
Variable known : U -> S -> P -> bool.
Hypothesis plan_sound : forall u s p, known u s p = true -> feasible u s p.
Definition checked_peer u s p := enabled u s p && known u s p.
Variable upper : (E -> bool) -> bool.
Hypothesis original : forall m, upper m = true -> base m = true.
Definition certified :=
  Joint.family upper sources peers active checked_peer edges crossings valid safe.

Theorem certified_subset checks :
  (forall m, certified checks m = true ->
   ~ Joint.failed sources peers active checked_peer edges crossings valid safe m) ->
  forall m, certified checks m = true -> solution m.
Proof.
  intros done m C.
  apply (projection_exhausted upper sources peers active checked_peer
    edges crossings valid safe checks done m) in C as [B G].
  split; [auto|]. intros u s I A.
  destruct (G u s I A) as (p & P0 & K & J).
  unfold checked_peer in K. apply andb_true_iff in K as [En Ok].
  exists p. unfold joint, compatible. auto.
Qed.
End Lower.

Definition closed (plans : U -> S -> P -> Prop) samples u s :=
  forall m, family samples m -> witness plans m u s.

(* Later steps add verified plans and conjoin necessary selector clauses.
   They cannot reopen a discharged direction, input or source terminal. *)
Lemma stays_closed (plans more : U -> S -> P -> Prop) samples a u s :
  (forall x y z, plans x y z -> more x y z) ->
  closed plans samples u s -> closed more (a :: samples) u s.
Proof.
  intros grow H m [B R].
  assert (F : family samples m).
  { split; auto. intros x y I. apply R. now right. }
  destruct (H m F) as (p & I & J & G). exists p. auto.
Qed.

(* A successful round discharges the entire sampled row, even if it only
   added a plan and did not remove any selection. *)
Inductive progress : list (U*S) -> (U -> S -> P -> Prop) -> Prop :=
| initial plans : progress [] plans
| advance samples (old more : U -> S -> P -> Prop) u s :
    progress samples old ->
    (forall x y z, old x y z -> more x y z) ->
    ~closed old samples u s ->
    closed more ((u,s)::samples) u s ->
    progress ((u,s)::samples) more.

Theorem fresh_rows samples plans : progress samples plans ->
  NoDup samples /\ forall u s, In (u,s) samples -> closed plans samples u s.
Proof.
  induction 1 as [plans|samples old more u s _ [D H] grow gap done].
  - split; [constructor|]. intros x y [].
  - split.
    + constructor; [|exact D]. intro I. now apply gap, H.
    + intros x y [K|I].
      * inversion K; subst; assumption.
      * eapply stays_closed; eauto.
Qed.

Theorem shared_family_exact (plans : U -> S -> P -> Prop) samples :
  sampled samples ->
  (forall u s p, plans u s p -> feasible u s p) ->
  (forall u s, In s sources -> active u s = true -> closed plans samples u s) ->
  forall m, family samples m <-> solution m.
Proof.
  intros H sound done m. split; [|now apply no_lost_solutions].
  intro F. split; [exact (proj1 F)|]. intros u s I A.
  destruct (done u s I A m F) as (p & P0 & J & G).
  exists p. auto.
Qed.
End Shared.

Print Assumptions packet_count_necessary.
Print Assumptions ranked_byte_necessary.
Print Assumptions all_peers_excluded.
Print Assumptions row_exact.
Print Assumptions no_lost_solutions.
Print Assumptions no_shared_relation.
Print Assumptions certified_subset.
Print Assumptions stays_closed.
Print Assumptions fresh_rows.
Print Assumptions shared_family_exact.
