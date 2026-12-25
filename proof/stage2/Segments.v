(* A nonempty run of non-packet events separates two packet intervals.
   Count runs, not individual events: a counter expands to two events on
   one side and eight on the other. The projection keeps earlier stores
   so that writer ranks are those of the original word. *)
From Stdlib Require Import List Bool Arith.
From Sailspan.commutation Require Import Traces Certificates Refinement.
Import ListNotations.

Definition is_packet e :=
  match e with Packet _ _ _ | Store _ _ _ => true | _ => false end.
Definition packet_moves (apart : event -> event -> bool) :=
  forall x y, apart x y = true -> is_packet x = true /\ is_packet y = true.
Definition retained (target index : nat) e :=
  match e with
  | Packet _ _ _ => Nat.eqb index target
  | Store _ _ _ => Nat.leb index target
  | _ => false
  end.
Definition enter (n : nat) (inside : bool) := if inside then n else S n.

Fixpoint interval target index inside (xs : list event) : list event :=
  match xs with
  | [] => []
  | x::tail =>
      if is_packet x then
        let rest := interval target index false tail in
        if retained target index x then x::rest else rest
      else interval target (enter index inside) true tail
  end.

Fixpoint interval_plan target index inside (bs : list block) : list block :=
  match bs with
  | [] => []
  | b::tail =>
      let keep := interval_plan target index false tail in
      let skip := interval_plan target (enter index inside) true tail in
      match b with
      | Keep x =>
          if is_packet x then
            if retained target index x then b::keep else keep
          else skip
      | Packet16 _ _ _ => if Nat.eqb index target then b::keep else keep
      | Counter32 _ _ _ _ _ => skip
      end
  end.

Lemma interval_word target side bs : forall i inside,
  interval target i inside (word side bs) =
  word side (interval_plan target i inside bs).
Proof.
  induction bs as [|b bs IH]; intros i inside; [reflexivity|].
  change (interval target i inside (expand side b ++ word side bs) =
          word side (interval_plan target i inside (b::bs))).
  destruct b as [x|w o v|w m k o v].
  - cbn [interval_plan expand app interval].
    destruct (is_packet x), (retained target i x); rewrite IH; reflexivity.
  - destruct side,w; cbn [interval_plan expand emit Bool.eqb digits singles
      app interval is_packet retained]; destruct (Nat.eqb i target); rewrite IH; reflexivity.
  - destruct side,w; cbn [interval_plan expand emit Bool.eqb digits singles
      app interval is_packet]; apply IH.
Qed.

Lemma interval_swaps target apart xs ys :
  packet_moves apart -> swaps apart xs ys ->
  forall i inside, swaps apart (interval target i inside xs) (interval target i inside ys).
Proof.
  intros A M. induction M as [xs|x u v _ IH|x y w E|u v w _ L _ R];
    intros i inside; cbn [interval].
  - apply unchanged.
  - destruct (is_packet x), (retained target i x); auto using under.
  - destruct (A _ _ E) as [X Y]. rewrite X,Y.
    destruct (retained target i x), (retained target i y); auto using unchanged, cross.
  - eapply chain; eauto.
Qed.

(* Rebuild the list of adjacent transpositions on a shorter word. *)
Lemma swaps_verify (apart : event -> event -> bool) xs ys :
  swaps apart xs ys -> exists moves, verify event_dec apart moves xs ys = true.
Proof.
  intros M. setoid_rewrite verify_spec.
  induction M as [xs|x u v _ [is IH]|x y w E|u v w _ [is L] _ [js R]].
  - exists []. reflexivity.
  - exists (map S is). now apply execute_under.
  - exists [0]. simpl. now rewrite E.
  - exists (is++js). now rewrite (execute_app apart is js u v L).
Qed.

Definition focus segment xs :=
  match segment with None => xs | Some t => interval t 0 false xs end.
Definition focus_plan segment plan :=
  match segment with None => plan | Some t => interval_plan t 0 false plan end.

Theorem interval_necessary segment apart moves xs plan side :
  packet_moves apart -> verify event_dec apart moves xs (word side plan) = true ->
  exists local, verify event_dec apart local (focus segment xs)
    (word side (focus_plan segment plan)) = true.
Proof.
  intros A H. destruct segment as [target|]; [|now exists moves].
  cbn [focus focus_plan]. rewrite <- interval_word.
  apply swaps_verify, interval_swaps; auto.
  apply verify_spec in H. now apply (execute_sound apart moves).
Qed.

Lemma swaps_append (apart : event -> event -> bool) u v x y :
  swaps apart u v -> swaps apart x y -> swaps apart (u++x) (v++y).
Proof.
  intros L R. eapply chain with (v := v++x).
  - induction L; simpl; eauto using unchanged, under, cross, chain.
  - clear L. induction v; simpl; auto using under.
Qed.

(* Segment plans compose as words. Lookup binding and licensing must
   still be checked on the concatenated plan and the original input. *)
Theorem join_intervals apart side a b xs ys ml mr :
  verify event_dec apart ml xs (word side a) = true ->
  verify event_dec apart mr ys (word side b) = true ->
  exists moves, verify event_dec apart moves (xs++ys) (word side (a++b)) = true.
Proof.
  rewrite !verify_spec. intros L R. apply swaps_verify.
  unfold word. rewrite flat_map_app. apply swaps_append.
  - now apply (execute_sound apart ml).
  - now apply (execute_sound apart mr).
Qed.

Print Assumptions interval_necessary.
Print Assumptions join_intervals.
