(* Necessary constraints for joint v6. Labels are attached to original
   whole transfers. Only the supply proof looks inside a split block. *)
From Stdlib Require Import List Permutation Arith Bool NArith Lia.
From Sailspan.commutation Require Import Traces Refinement JointV6.
From Sailspan.commutation Require PacketTransfers Joint.
Import ListNotations.

Section Labels.
(* Select the packet or all map slots for a run check. Global tests
   ignore the interval component. A barrier run advances it once. *)
Variable select : region -> bool.
Definition focus e :=
  match location e with Some (r,_) => select r | None => false end.
Fixpoint cuts (outside : bool) (flags : list bool) : nat :=
  match flags with
  | [] => 0
  | true :: rest => cuts false rest
  | false :: rest => (if outside then 0 else 1) + cuts true rest
  end.

Definition stores c e := writes e && at_cell c e.
Definition rank c past := length (filter (stores c) past).
Definition key := (event * nat * nat)%type.
Definition mark past e : key :=
  (e, match location e with Some c => rank c past | None => 0 end,
   if focus e then cuts false (map focus past) else 0).
Definition label_at past e := map (mark past) (PacketTransfers.expand e).
Fixpoint labels past es :=
  match es with
  | [] => []
  | e :: t => label_at past e :: labels (past ++ PacketTransfers.expand e) t
  end.

Lemma rank_app c a b : rank c (a ++ b) = rank c a + rank c b.
Proof. unfold rank. now rewrite filter_app, length_app. Qed.

Lemma cuts_inside a b flag : Forall (fun x => x = true) b ->
  cuts flag (a ++ b) = cuts flag a.
Proof.
  intro H. revert flag. induction a as [|x a IH]; intro flag.
  - simpl. revert flag. induction H; intro flag; [reflexivity|].
    subst. simpl. apply IHForall.
  - destruct x; simpl; now rewrite IH.
Qed.

Definition uniform flag es := Forall (fun e => focus e = flag) es.
Lemma same_mark h more e :
  uniform (focus e) more ->
  (forall c, location e = Some c -> rank c more = 0) ->
  mark (h ++ more) e = mark h e.
Proof.
  intros U Z. unfold mark. destruct (location e) as [c|] eqn:L;
    [rewrite rank_app, (Z c eq_refl), Nat.add_0_r|];
    destruct (focus e); try reflexivity;
    rewrite map_app, cuts_inside; try reflexivity; now apply Forall_map.
Qed.

Lemma uniform_singles flag mk a bs :
  (forall i b, focus (mk i 1 b) = flag) -> uniform flag (singles mk a bs).
Proof.
  intros M. unfold uniform. revert a. induction bs; intro; simpl; constructor; auto.
Qed.

Lemma uniform_region p x r : movable p x = Some r ->
  uniform (select r) (PacketTransfers.expand (snd x)).
Proof.
  unfold movable. destruct (ordinary p (fst x)); [|discriminate].
  destruct (snd x) as [a n v|a n v|m k w a n v| |]; try discriminate;
    cbn [location]; try (destruct (packetPrivate (env p)); [|discriminate]).
  - intros [= <-]. cbn [PacketTransfers.expand Refinement.bytes].
    apply uniform_singles. reflexivity.
  - intros [= <-]. cbn [PacketTransfers.expand].
    apply uniform_singles. reflexivity.
  - destruct (isolation p) as [g|]; [|discriminate].
    destruct (MapEffects.permitted g); [|discriminate].
    intros [= <-]. cbn [PacketTransfers.expand Refinement.bytes].
    apply uniform_singles. reflexivity.
Qed.

Lemma untag_atoms x : map snd (atoms x) = PacketTransfers.expand (snd x).
Proof.
  unfold atoms. generalize (PacketTransfers.expand (snd x)), 0.
  induction l; intro k; simpl; [reflexivity|]. now rewrite IHl.
Qed.

Lemma clear_rank x y e c :
  clear y x = true -> In e (PacketTransfers.expand (snd x)) ->
  location e = Some c -> rank c (PacketTransfers.expand (snd y)) = 0.
Proof.
  intros C E L. rewrite <- untag_atoms in E. apply in_map_iff in E as (a & <- & A).
  assert (Y : lane c x <> []).
  { assert (B : In a (lane c x)).
    { apply filter_In. split; [assumption|]. unfold at_cell. rewrite L.
      now destruct (cell_dec c c). }
    intro N. rewrite N in B. contradiction. }
  pose proof (read_if_shared c y x C Y) as R. unfold read_only in R.
  rewrite Forall_forall in R. unfold rank. rewrite <- untag_atoms.
  assert (Z : forall b, In b (atoms y) -> stores c (snd b) = false).
  { intros b I. unfold stores. destruct (at_cell c (snd b)) eqn:B; [|apply andb_false_r].
    rewrite (R b); [reflexivity|]. now apply filter_In. }
  generalize dependent (atoms y). intros bs H. induction bs as [|b bs IH]; simpl; auto.
  rewrite H by now left. apply IH. intros t T. apply H. now right.
Qed.

Lemma label_swap p x y h : apart p x y = true ->
  label_at (h ++ PacketTransfers.expand (snd x)) (snd y) = label_at h (snd y).
Proof.
  intro A. destruct (one_region _ _ _ A) as (r & L & R).
  apply uniform_region in L, R. unfold apart in A. rewrite !andb_true_iff in A.
  apply map_ext_in. intros e I. apply same_mark.
  - rewrite (proj1 (Forall_forall _ _) R e I). exact L.
  - intros c C. exact (clear_rank y x e c (proj1 (proj2 A)) I C).
Qed.

Lemma flat_flags flag es : uniform flag es -> map focus es = repeat flag (length es).
Proof. induction 1; simpl; auto. now rewrite H, IHForall. Qed.

Lemma past_equiv h k es :
  (forall c, rank c h = rank c k) -> map focus h = map focus k ->
  labels h es = labels k es.
Proof.
  revert h k. induction es as [|e es IH]; intros h k R F; [reflexivity|].
  cbn [labels]. f_equal.
  - apply map_ext. intro x. unfold mark. rewrite F.
    destruct (location x); [now rewrite R|reflexivity].
  - apply IH; [intro c; now rewrite !rank_app, R|now rewrite !map_app, F].
Qed.

Theorem stamped_swaps p xs ys : swaps (apart p) xs ys ->
  forall h, Permutation (labels h (map snd xs)) (labels h (map snd ys)).
Proof.
  induction 1 as [w|x u v _ IH|x y w A|u v w _ IH _ JH]; intro h.
  - reflexivity.
  - cbn [labels map]. now apply perm_skip.
  - cbn [labels map]. rewrite (label_swap _ _ _ _ A), (label_swap p y x h)
      by (rewrite symmetric; exact A).
    eapply Permutation_trans; [apply perm_swap|]. apply perm_skip, perm_skip.
    apply Permutation_refl'. apply past_equiv.
    + intro c. rewrite !rank_app. lia.
    + destruct (one_region _ _ _ A) as [r [X Y]].
      rewrite !map_app, (flat_flags _ _ (uniform_region _ _ _ X)),
        (flat_flags _ _ (uniform_region _ _ _ Y)), <- !app_assoc, <- !repeat_app.
      now rewrite Nat.add_comm.
  - eapply Permutation_trans; eauto.
Qed.

Lemma labels_app h a b :
  labels h (a ++ b) = labels h a ++ labels (h ++ PacketTransfers.word a) b.
Proof.
  revert h. induction a as [|e a IH]; intro h; unfold PacketTransfers.word in *;
    cbn [app flat_map labels].
  - now rewrite app_nil_r.
  - now rewrite IH, app_assoc.
Qed.

(* A list of ascending singles never changes the rank of a later byte
   of that same transfer. The slot key and direction stay in every key. *)
Lemma later r w a bs c : In c (singles (transfer r w) a bs) ->
  exists i, (a <= i)%N /\ location c = Some (r,i).
Proof.
  revert a. induction bs as [|b bs IH]; intros a H; [contradiction|].
  destruct H as [<-|H].
  - exists a. split; [lia|now destruct r,w].
  - destruct (IH _ H) as (i & B & L). exists i. split; [lia|assumption].
Qed.

Lemma single_byte r w a b : (b < 256)%N ->
  PacketTransfers.expand (transfer r w a 1 b) = [transfer r w a 1 b].
Proof.
  intro H. destruct r,w; cbn [transfer PacketTransfers.packet PacketTransfers.expand
    Refinement.bytes digits singles]; now rewrite N.mod_small.
Qed.

Lemma single_labels r w bs a h :
  Forall (fun b => (b < 256)%N) bs ->
  labels h (singles (transfer r w) a bs) =
  map (fun b => [mark h b]) (singles (transfer r w) a bs).
Proof.
  intros F. revert h a. induction F as [|b bs B F IH]; intros h a; [reflexivity|].
  cbn [singles labels label_at map]. unfold label_at at 1.
  rewrite single_byte by assumption. rewrite IH. f_equal.
  apply map_ext_in. intros e I.
  destruct (later _ _ _ _ _ I) as (i & D & L).
  f_equal. apply same_mark.
  - constructor; [unfold focus; rewrite L; now destruct r,w|constructor].
  - intros c C. rewrite L in C. injection C as <-.
    assert (X : at_cell (r,i) (transfer r w a 1 b) = false).
    { unfold at_cell. replace (location (transfer r w a 1 b)) with (Some (r,a))
        by (now destruct r,w). destruct (cell_dec (r,i) (r,a)) as [T|];
        [injection T as T; lia|reflexivity]. }
    unfold rank. cbn [filter]. unfold stores. now rewrite X, andb_false_r.
Qed.


Definition singles_of (l : list key) := map (fun k => [k]) l.
Inductive grouped : list (list key) -> list (list key) -> Prop :=
| direct ls : grouped ls ls
| split_left l : grouped [l] (singles_of l)
| split_right l : grouped (singles_of l) [l]
| join_groups l r x y : grouped l r -> grouped x y -> grouped (l ++ x) (r ++ y).

Lemma split_shape h r w a n v wide :
  grouped (labels h (emit wide (transfer r w) a n v))
          (labels h (emit (negb wide) (transfer r w) a n v)).
Proof.
  assert (B : PacketTransfers.expand (transfer r w a n v) =
       singles (transfer r w) a (digits n v)) by (now destruct r,w).
  destruct wide; cbn [negb emit]; rewrite single_labels by apply byte_range;
    cbn [labels]; unfold label_at; rewrite B;
    rewrite <- (map_map (mark h) (fun k => [k])); constructor.
Qed.

Lemma group_shape p binding g h : permit p binding g ->
  grouped (labels h (emit_group true g)) (labels h (emit_group false g)).
Proof.
  destruct g as [b|wide r w a n v]; intro H.
  - destruct b as [e|wide a v|wide m k a v]; [constructor| |].
    + destruct wide; apply (split_shape h Pkt false).
    + destruct H as [H _]. cbn [valid] in H.
      destruct binding as [[[obj key] sz]|]; try discriminate.
      rewrite !andb_true_iff, N.ltb_lt in H. destruct H as [_ B].
      cbn [emit_group expand]. rewrite !labels_app.
      change (v < radix 4)%N in B.
      replace (PacketTransfers.word (emit (Bool.eqb true wide) (MapOp m k false) a 4 v))
        with (PacketTransfers.word [MapOp m k false a 4 v]) by
        (symmetry; exact (emit_transfer (Slot m k) false a 4 v _ B)).
      replace (PacketTransfers.word (emit (Bool.eqb false wide) (MapOp m k false) a 4 v))
        with (PacketTransfers.word [MapOp m k false a 4 v]) by
        (symmetry; exact (emit_transfer (Slot m k) false a 4 v _ B)).
      destruct wide; apply join_groups;
        [apply (split_shape _ (Slot m k) false)|apply (split_shape _ (Slot m k) true)|
         apply (split_shape _ (Slot m k) false)|apply (split_shape _ (Slot m k) true)].
  - destruct wide; apply split_shape.
Qed.

Lemma plan_shape p binding plan : licensed p binding plan ->
  forall h, grouped (labels h (map snd (scheduled true plan)))
                    (labels h (map snd (scheduled false plan))).
Proof.
  revert binding. induction plan as [|s t IH]; intros b H h; [constructor|].
  destruct H as [P [G [_ L]]]. unfold scheduled in *. cbn [flat_map].
  rewrite !map_app, !G, !labels_app, (group_bytes _ _ _ P).
  apply join_groups; [exact (group_shape _ _ _ h P)|exact (IH _ L _)].
Qed.

Lemma same_keys xs ys : grouped xs ys -> concat xs = concat ys.
Proof.
  induction 1; [reflexivity| | |now rewrite !concat_app, IHgrouped1, IHgrouped2];
    cbn [concat]; rewrite app_nil_r; unfold singles_of;
    induction l; simpl; congruence.
Qed.

Definition stamped (raw : list occurrence) := labels [] (map snd raw).
Theorem common_blocks p plan ml mr left right :
  checked p plan ml mr left right ->
  exists l r, Permutation (stamped left) l /\ Permutation (stamped right) r /\ grouped l r.
Proof.
  intros [H [[_ L] [_ R]]]. apply actual_swaps in L, R.
  exists (stamped (scheduled true plan)), (stamped (scheduled false plan)).
  split; [now apply stamped_swaps with p|].
  split; [now apply stamped_swaps with p|]. exact (plan_shape _ _ _ H []).
Qed.


Lemma concat_permutation (l r : list (list key)) :
  Permutation l r -> Permutation (concat l) (concat r).
Proof.
  induction 1; cbn [concat]; try reflexivity.
  - now apply Permutation_app_head.
  - rewrite !app_assoc. apply Permutation_app_tail, Permutation_app_comm.
  - eapply Permutation_trans; eauto.
Qed.

Theorem interval_counts p plan ml mr left right :
  checked p plan ml mr left right ->
  Permutation (concat (stamped left)) (concat (stamped right)).
Proof.
  intro C. destruct (common_blocks _ _ _ _ _ _ C) as (l & r & L & R & G).
  eapply Permutation_trans; [apply concat_permutation, L|].
  rewrite (same_keys _ _ G). symmetry. now apply concat_permutation.
Qed.

(* Choose any subset of complete labels. A target fixes one direction,
   logical byte, value, preceding write count and optionally its interval.
   The same physical single cannot count once per chosen label. *)
Variable target : key -> bool.
Variable choose : list key -> bool.
Definition demand l :=
  match l with _ :: _ :: _ => choose l && existsb target l | _ => false end.
Definition offer l := match l with [b] => target b | _ => demand l end.
Definition count (f : list key -> bool) xs := length (filter f xs).

Lemma count_app f x y : count f (x ++ y) = count f x + count f y.
Proof. unfold count. now rewrite filter_app, length_app. Qed.
Lemma count_perm f x y : Permutation x y -> count f x = count f y.
Proof.
  unfold count. induction 1; simpl; try congruence.
  - destruct (f x); simpl; congruence.
  - destruct (f x), (f y); reflexivity.
Qed.

Lemma whole_bound xs : count demand xs <= count offer xs.
Proof.
  unfold count. induction xs as [|l xs IH]; [reflexivity|].
  simpl. destruct l as [|b [|c l]]; simpl; auto.
  - destruct (target b); simpl; lia.
  - destruct (choose _ && _); simpl; lia.
Qed.
Lemma single_bound l : count demand [l] <= count offer (singles_of l).
Proof.
  unfold count. cbn [filter]. destruct (demand l) eqn:D; [|apply Nat.le_0_l].
  destruct l as [|a [|b l]]; try discriminate.
  unfold demand in D. apply andb_true_iff in D as [_ T].
  apply existsb_exists in T as (x & I & X).
  assert (H : In [x] (filter offer (singles_of (a::b::l)))).
  { apply filter_In. split; [apply in_map_iff; now exists x|assumption]. }
  destruct (filter offer (singles_of (a::b::l))); [contradiction|simpl; lia].
Qed.
Lemma no_wide_demand l : count demand (singles_of l) = 0.
Proof. induction l; auto. Qed.
Lemma capacity l r : grouped l r -> count demand l <= count offer r.
Proof.
  induction 1; auto using whole_bound, single_bound.
  - rewrite no_wide_demand. lia.
  - rewrite !count_app. lia.
Qed.
Lemma reverse_groups l r : grouped l r -> grouped r l.
Proof. induction 1; constructor; assumption. Qed.

Theorem physical_supply p plan ml mr left right : checked p plan ml mr left right ->
  count demand (stamped left) <= count offer (stamped right) /\
  count demand (stamped right) <= count offer (stamped left).
Proof.
  intro C. destruct (common_blocks _ _ _ _ _ _ C) as (l & r & L & R & G).
  rewrite !(count_perm _ _ _ L), !(count_perm _ _ _ R).
  split; apply capacity; auto using reverse_groups.
Qed.


(* Two addresses can be anywhere inside the respective transfers. Both
   stamps of a wide occurrence come from one cut of the same byte word. *)
Definition observes d a b i j (ls : list (list key)) :=
  exists l e f s t, In l ls /\ location e = Some a /\ location f = Some b /\
    In (e,i,s) l /\ In (f,j,t) l /\ Forall (fun k => writes (fst (fst k)) = d) l.
Definition touches c es := exists e, In e es /\ location e = Some c.
Definition at_cut d a b i j (xs : list event) :=
  exists pre body post, xs = pre ++ body ++ post /\ rank a pre = i /\ rank b pre = j /\
    Forall (fun e => writes e = d) body /\ touches a body /\ touches b body.

Lemma label_cut h es d a b i j :
  observes d a b i j (labels h es) -> at_cut d a b i j (h ++ PacketTransfers.word es).
Proof.
  revert h. induction es as [|e es IH]; intros h (l & x & y & s & t & I & X & Y & A & B & D);
    [contradiction|].
  unfold PacketTransfers.word. cbn [flat_map]. destruct I as [<-|I].
  - exists h, (PacketTransfers.expand e), (PacketTransfers.word es). split; [reflexivity|].
    apply in_map_iff in A as (u & E & U), B as (v & F & V).
    unfold mark in E,F. injection E as <- E _. injection F as <- F _.
    rewrite X in E. rewrite Y in F. unfold label_at in D. rewrite Forall_map in D.
    repeat split; auto; unfold touches; eauto.
  - rewrite app_assoc. apply IH. exists l,x,y,s,t. auto 8.
Qed.

Lemma original_cut p plan side m raw d a b i j :
  replay_side p plan side m raw -> observes d a b i j (stamped raw) ->
  at_cut d a b i j (PacketTransfers.word (map snd (scheduled side plan))).
Proof.
  intros [_ M] (l & x & y & s & t & I & H).
  apply actual_swaps in M. pose proof (stamped_swaps _ _ _ M []) as P.
  apply (label_cut [] _). exists l,x,y,s,t. split; [eapply Permutation_in; eauto|assumption].
Qed.

Theorem no_crossing p plan ml mr left right d a b i j k l :
  checked p plan ml mr left right ->
  observes d a b i j (stamped left) -> observes d a b k l (stamped right) ->
  (i <= k /\ j <= l) \/ (k <= i /\ l <= j).
Proof.
  intros [H [L R]] X Y.
  apply (original_cut _ _ _ _ _ _ _ _ _ _ L) in X.
  apply (original_cut _ _ _ _ _ _ _ _ _ _ R) in Y.
  rewrite (scheduled_bytes _ _ _ H) in X.
  destruct X as (u & x & v & E & <- & <- & _), Y as (w & y & z & F & <- & <- & _).
  rewrite E in F. apply app_eq_app in F as [q [[-> _]|[-> _]]]; rewrite !rank_app; lia.
Qed.

Lemma advances c body :
  Forall (fun e => writes e = true) body -> touches c body -> 0 < rank c body.
Proof.
  intros D (x & I & X). rewrite Forall_forall in D.
  assert (In x (filter (stores c) body)).
  { apply filter_In. split; [assumption|]. unfold stores, at_cell.
    rewrite (D x I), X. now destruct (cell_dec c c). }
  unfold rank. destruct (filter (stores c) body); [contradiction|simpl; lia].
Qed.

(* A read block cannot start inside a store block of the common word. *)
Lemma separate x u t y v s :
  Forall (fun e => writes e = true) u -> Forall (fun e => writes e = false) v ->
  v <> [] -> x ++ u ++ t = y ++ v ++ s ->
  exists z, x = y ++ z \/ y = x ++ u ++ z.
Proof.
  intros U V N E. apply app_eq_app in E as [q [[E _]|[-> F]]]; [exists q; auto|].
  apply app_eq_app in F as [r [[A B]|[A B]]].
  - destruct r as [|a r].
    + exists []. right. now rewrite A, !app_nil_r.
    + rewrite A, Forall_app in U. destruct U as [_ U]. inversion U; subst.
      destruct v; [contradiction|]. inversion V; subst. injection B as -> _. congruence.
  - exists r. right. now rewrite A.
Qed.

Theorem mixed_order p plan ml mr left right (store_left : bool) a b i j k l :
  checked p plan ml mr left right ->
  observes true a b i j (stamped (if store_left then left else right)) ->
  observes false a b k l (stamped (if store_left then right else left)) ->
  (i < k /\ j < l) \/ (k <= i /\ l <= j).
Proof.
  intros [H [L R]] X Y.
  assert (cuts : forall side d c f m n,
    observes d c f m n (stamped (if side : bool then left else right)) ->
    at_cut d c f m n (PacketTransfers.word (map snd (scheduled true plan)))).
  { intros [] d c f m n; [eapply original_cut; exact L|].
    rewrite (scheduled_bytes _ _ _ H). eapply original_cut; exact R. }
  apply (cuts store_left) in X.
  assert (Z : at_cut false a b k l (PacketTransfers.word (map snd (scheduled true plan)))).
  { apply (cuts (negb store_left)). now destruct store_left. }
  destruct X as (x & u & t & E & <- & <- & U & A & B),
           Z as (y & v & s & F & <- & <- & V & [r [I _]] & _).
  rewrite E in F. assert (N : v <> []) by (intro D; subst; contradiction).
  pose proof (advances _ _ U A). pose proof (advances _ _ U B).
  destruct (separate _ _ _ _ _ _ U V N F) as [q [-> | ->]]; rewrite !rank_app; lia.
Qed.
End Labels.

Definition necessary left right :=
  forall sel, let l := stamped sel left in let r := stamped sel right in
  Permutation (concat l) (concat r) /\
  (forall t f,
    count (demand t f) l <= count (offer t f) r /\
    count (demand t f) r <= count (offer t f) l) /\
  (forall d a b i j k n,
    observes d a b i j l -> observes d a b k n r ->
    (i <= k /\ j <= n) \/ (k <= i /\ n <= j)) /\
  (forall (side : bool) a b i j k n,
    observes true a b i j (if side then l else r) ->
    observes false a b k n (if side then r else l) ->
    (i < k /\ j < n) \/ (k <= i /\ n <= j)).

Theorem every_plan p x y z : proves p x y z -> necessary x y.
Proof.
  intros C sel. split; [exact (interval_counts sel _ _ _ _ _ _ C)|].
  split; [intros t f; exact (physical_supply sel t f _ _ _ _ _ _ C)|].
  split.
  - intros d a b i j k n. exact (no_crossing sel _ _ _ _ _ _ d a b i j k n C).
  - intros [] a b i j k n;
      [exact (mixed_order sel _ _ _ _ _ _ true a b i j k n C)|
       exact (mixed_order sel _ _ _ _ _ _ false a b i j k n C)].
Qed.

(* A peer can remain untested. Removing it requires an actual failure
   of a necessary condition. A failed proposal supplies no such proof. *)
Section Exclusions.
Context {E U S P : Type}.
Variable peers : S -> list P.
Variable active : U -> S -> bool.
Variable enabled keep : U -> S -> P -> bool.
Variable edges : list E.
Variable crossings : list (E * E).
Variable valid_edge : U -> S -> P -> E -> bool.
Variable safe : U -> S -> P -> E -> E -> bool.
Variable left right : U -> S -> P -> list occurrence.
Variable grant : U -> policy.
Hypothesis excluded : forall u s t, keep u s t = false ->
  ~ necessary (left u s t) (right u s t).

Theorem no_peer_lost m u s t z : In t (peers s) ->
  Joint.compatible enabled edges crossings valid_edge safe m u s t ->
  proves (grant u) (left u s t) (right u s t) z ->
  Joint.learned [s] peers active (fun x y p => enabled x y p && keep x y p)
    edges crossings valid_edge safe m u = true.
Proof.
  intros I [Y C] Z. apply Joint.exact_round. intros s' [<-|[]] _.
  exists t. split; [assumption|]. split; [|assumption].
  rewrite Y. destruct (keep u s t) eqn:K; [reflexivity|].
  exfalso. apply (excluded _ _ _ K). exact (every_plan _ _ _ _ Z).
Qed.

Theorem refuted_row u s :
  (forall t, In t (peers s) -> enabled u s t = true -> keep u s t = false) ->
  ~ exists t z, In t (peers s) /\ enabled u s t = true /\
     proves (grant u) (left u s t) (right u s t) z.
Proof.
  intros all (t & z & I & Y & Z).
  apply (excluded _ _ _ (all t I Y)). exact (every_plan _ _ _ _ Z).
Qed.
End Exclusions.

Print Assumptions stamped_swaps.
Print Assumptions common_blocks.
Print Assumptions interval_counts.
Print Assumptions physical_supply.
Print Assumptions no_crossing.
Print Assumptions mixed_order.
Print Assumptions every_plan.
Print Assumptions no_peer_lost.
Print Assumptions refuted_row.
