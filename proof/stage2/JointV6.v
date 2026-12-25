(* The certificate is for one input and one pair of complete terminal
   histories. Occurrences carry their native case IDs. The initial context
   has already been checked. Case IDs include the side. Public lookup-key
   reads retain their packet bytes but their IDs are not ordinary. *)
From Stdlib Require Import List Permutation Bool Arith NArith Lia.
From Sailspan.commutation Require Import Traces Certificates Refinement Joint.
From Sailspan.commutation Require Effects MapEffects PacketTransfers.
Import ListNotations.

Inductive region := Pkt | Slot (id key : N).
Definition transfer r w :=
  match r with
  | Pkt => PacketTransfers.packet w
  | Slot id k => MapOp id k w
  end.

Inductive group :=
| Original (b : block)
| Split (wide_left : bool) (r : region) (write : bool) (off : N) (n : nat) (v : N).

Definition emit_group side g :=
  match g with
  | Original b => expand side b
  | Split wide r w a n v => emit (Bool.eqb side wide) (transfer r w) a n v
  end.

Record policy := Policy {
  env : assumptions;
  isolation : option MapEffects.grant;
  slot_bytes : N;
  slots : nat;
  resolve : nat -> nat -> option nat;
  entry : Effects.memory;
  ordinary : nat -> bool
}.

(* The live pointer, key binding, membership and read values are checked
   on the original histories by MapEffects before granting map exchanges. *)
Definition isolated p :=
  exists g, isolation p = Some g /\ MapEffects.permitted g = true.
Definition permit p binding g :=
  match g with
  | Original b =>
      valid (env p) binding b = true /\
      match b with Counter32 _ _ _ _ _ => isolation p = None | _ => True end
  | Split _ r _ a n v =>
      In n [2;4;8] /\ (v < radix n)%N /\
      match r with
      | Pkt => packetPrivate (env p) = true /\ (a + N.of_nat n <= packetLen (env p))%N
      | Slot _ _ => isolated p /\ (a + N.of_nat n <= slot_bytes p)%N
      end
  end.
Definition after g :=
  match g with Original b => advance b | _ => None end.

Lemma emit_transfer r w a n v wide :
  (v < radix n)%N ->
  PacketTransfers.word (emit wide (transfer r w) a n v) =
  PacketTransfers.word [transfer r w a n v].
Proof.
  intro B. destruct wide; [reflexivity|]. symmetry. destruct r.
  - exact (proj2 (PacketTransfers.little_endian w a n v B)).
  - apply PacketTransfers.map_transfer.
Qed.

Theorem group_bytes p binding g : permit p binding g ->
  PacketTransfers.word (emit_group true g) = PacketTransfers.word (emit_group false g).
Proof.
  destruct g as [b|wide r w a n v]; intro H.
  - destruct b as [e|wide a v|wide m k a v]; [reflexivity| |].
    + destruct H as [H _]. cbn [valid] in H.
      rewrite !andb_true_iff, N.ltb_lt in H. destruct H as [_ B].
      destruct wide; cbn [emit_group expand Bool.eqb emit];
        [|symmetry]; exact (proj2 (PacketTransfers.little_endian false a 2 v B)).
    + destruct wide; cbn [emit_group expand Bool.eqb emit]; [|symmetry];
        unfold PacketTransfers.word; rewrite !flat_map_app;
        fold PacketTransfers.word; now rewrite !PacketTransfers.map_transfer.
  - destruct H as [_ [B _]]. cbn [emit_group]. now rewrite !emit_transfer.
Qed.

Definition occurrence := (nat * event)%type.
Definition occurrence_dec (x y : occurrence) : {x=y}+{x<>y}.
Proof. decide equality; auto using event_dec, Nat.eq_dec. Defined.
Record step := Step {
  label : group;
  cases : bool -> list occurrence
}.
Definition scheduled side := flat_map (fun s => cases s side).
Fixpoint licensed p binding plan :=
  match plan with
  | [] => True
  | s :: rest =>
      permit p binding (label s) /\
      (forall side, map snd (cases s side) = emit_group side (label s)) /\
      (match label s with
       | Original (Keep _) => True
       | _ => forall side, Forall (fun x => ordinary p (fst x) = true) (cases s side)
       end) /\
      licensed p (after (label s)) rest
  end.

Theorem scheduled_bytes p binding plan : licensed p binding plan ->
  PacketTransfers.word (map snd (scheduled true plan)) =
  PacketTransfers.word (map snd (scheduled false plan)).
Proof.
  revert binding. induction plan as [|s plan IH]; intros b H; [reflexivity|].
  destruct H as [P [G [_ T]]]. unfold scheduled in *. cbn [flat_map].
  rewrite !map_app, !G. unfold PacketTransfers.word in *.
  rewrite !flat_map_app. f_equal; [exact (group_bytes p b _ P)|exact (IH _ T)].
Qed.

(* Expanding a transfer tags each byte with its original case and its
   offset in that case. Slot identity is part of every map coordinate. *)
Definition cell := (region * N)%type.
Definition cell_dec (x y : cell) : {x=y}+{x<>y}.
Proof. decide equality; [apply N.eq_dec|decide equality; apply N.eq_dec]. Defined.
Definition location e : option cell :=
  match e with
  | Packet a _ _ | Store a _ _ => Some (Pkt,a)
  | MapOp m k _ a _ _ => Some (Slot m k,a)
  | _ => None
  end.
Definition writes e :=
  match e with Store _ _ _ | MapOp _ _ true _ _ _ => true | _ => false end.
Definition at_cell a e :=
  match location e with
  | Some b => if cell_dec a b then true else false
  | None => false
  end.

Definition atom := ((nat * nat) * event)%type.
Fixpoint number (id k : nat) (xs : list event) : list atom :=
  match xs with
  | [] => []
  | e :: t => ((id,k),e) :: number id (S k) t
  end.
Definition atoms (x : occurrence) := number (fst x) 0 (PacketTransfers.expand (snd x)).
Definition lane c x := filter (fun b => at_cell c (snd b)) (atoms x).
Definition visits c := flat_map (lane c).
Definition read_only (bs : list atom) := Forall (fun b => writes (snd b) = false) bs.

Lemma untag c id k es :
  map snd (filter (fun b => at_cell c (snd b)) (number id k es)) =
  filter (at_cell c) es.
Proof.
  revert k. induction es as [|e es IH]; intro k; simpl; auto.
  destruct (at_cell c e); simpl; now rewrite IH.
Qed.

Lemma untag_word c xs :
  map snd (visits c xs) = filter (at_cell c) (PacketTransfers.word (map snd xs)).
Proof.
  induction xs as [|x xs IH]; [reflexivity|].
  unfold visits, PacketTransfers.word in *. cbn [flat_map map].
  rewrite map_app, filter_app, IH. unfold lane, atoms. now rewrite untag.
Qed.

(* A barrier has no movable region. Every adjacent exchange requires
   equal regions, permission, distinct occurrences and no covering store. *)
Definition movable p (x : occurrence) :=
  if ordinary p (fst x) then
  match location (snd x) with
  | Some (Pkt,_) => if packetPrivate (env p) then Some Pkt else None
  | Some (Slot m k,_) =>
      match isolation p with
      | Some g => if MapEffects.permitted g then Some (Slot m k) else None
      | None => None
      end
  | None => None
  end else None.
Definition region_dec (x y : region) : {x=y}+{x<>y}.
Proof. decide equality; apply N.eq_dec. Defined.
Definition same_region p x y :=
  match movable p x, movable p y with
  | Some a, Some b => if region_dec a b then true else false
  | _, _ => false
  end.
Definition clear x y :=
  forallb (fun b =>
    if writes (snd b) then
      match location (snd b) with
      | Some a => match lane a y with [] => true | _ => false end
      | None => false
      end
    else true) (atoms x).
Definition apart p x y :=
  negb (Nat.eqb (fst x) (fst y)) && same_region p x y && (clear x y && clear y x).

Lemma symmetric p x y : apart p x y = apart p y x.
Proof.
  unfold apart, same_region. rewrite Nat.eqb_sym, (andb_comm (clear x y)).
  destruct (movable p x), (movable p y); try reflexivity.
  destruct (region_dec r r0), (region_dec r0 r); congruence.
Qed.
Lemma irreflexive p x : apart p x x = false.
Proof. unfold apart. now rewrite Nat.eqb_refl. Qed.

Theorem one_region p x y : apart p x y = true ->
  exists r, movable p x = Some r /\ movable p y = Some r.
Proof.
  unfold apart, same_region. rewrite !andb_true_iff. intros [[_ H] _].
  destruct (movable p x), (movable p y); try discriminate.
  destruct (region_dec r r0); [subst; eauto|discriminate].
Qed.

Lemma read_if_shared c x y : clear x y = true -> lane c y <> [] -> read_only (lane c x).
Proof.
  unfold clear, read_only. rewrite forallb_forall, Forall_forall.
  intros H Y b I. apply filter_In in I as [I L].
  specialize (H b I). destruct (writes (snd b)); [|reflexivity].
  unfold at_cell in L. destruct (location (snd b)) as [d|]; [|discriminate].
  destruct (cell_dec c d); [subst|discriminate].
  destruct (lane d y); [contradiction|discriminate].
Qed.

Theorem independent_bytes p c x y : apart p x y = true ->
  lane c x = [] \/ lane c y = [] \/ (read_only (lane c x) /\ read_only (lane c y)).
Proof.
  unfold apart. rewrite !andb_true_iff. intros [_ [A B]].
  destruct (lane c x) eqn:X; [now left|].
  destruct (lane c y) eqn:Y; [now right; left|].
  right. right. rewrite <- X, <- Y. split; eapply read_if_shared; eauto; congruence.
Qed.


(* Store the complete, most-recent-first writer prefix for each visit.
   Its head is the original byte source, its length the write rank. *)
Definition visit := (atom * list atom)%type.
Definition save (b : atom) (past : list atom) :=
  if writes (snd b) then b :: past else past.
Fixpoint annotate (bs : list atom) past : list visit :=
  match bs with
  | [] => []
  | b :: t => (b,past) :: annotate t (save b past)
  end.
Lemma annotate_app a b past :
  annotate (a ++ b) past = annotate a past ++ annotate b (fold_left (fun h x => save x h) a past).
Proof. revert past. induction a; intro past; simpl; auto. now rewrite IHa. Qed.

Lemma read_prefix a b past : read_only a ->
  annotate (a ++ b) past = annotate a past ++ annotate b past.
Proof.
  induction 1 as [|x a X _ IH]; [reflexivity|].
  cbn [app annotate]. unfold save at 1 2. now rewrite X, IH.
Qed.

Theorem sources_preserved p c xs ys : swaps (apart p) xs ys ->
  forall past, Permutation (annotate (visits c xs) past) (annotate (visits c ys) past).
Proof.
  induction 1 as [w|x u v _ IH|x y w S|u v w _ IH _ JH]; intro past.
  - reflexivity.
  - unfold visits in *. cbn [flat_map]. rewrite !annotate_app.
    apply Permutation_app_head, IH.
  - unfold visits. cbn [flat_map].
    destruct (independent_bytes p c x y S) as [-> | [-> | [X Y]]]; try reflexivity.
    rewrite !read_prefix by assumption. rewrite !app_assoc.
    apply Permutation_app_tail, Permutation_app_comm.
  - eapply Permutation_trans; eauto.
Qed.

Definition paired_byte (pairs : list (atom * atom)) (x y : atom) :=
  In (x,y) pairs /\ snd x = snd y.
Definition paired_visit pairs (x y : visit) :=
  paired_byte pairs (fst x) (fst y) /\
  Forall2 (paired_byte pairs) (snd x) (snd y).

Lemma align c d pairs l r :
  map snd c = map snd d ->
  incl (combine c d) pairs ->
  Forall2 (paired_byte pairs) l r ->
  Forall2 (paired_visit pairs) (annotate c l) (annotate d r).
Proof.
  revert d l r. induction c as [|x xs IH]; intros [|y ys] l r E I P;
    try discriminate; [constructor|].
  cbn [map] in E. injection E as H T.
  assert (A : paired_byte pairs x y) by (split; [apply I; now left|assumption]).
  constructor; [now split|]. apply IH; [assumption| |].
  - intros z Z. apply I. now right.
  - unfold save. rewrite H. destruct (writes (snd y)); auto using Forall2_cons.
Qed.

(* This is the witness used by the source check, including Entry vs an
   equal-valued Write and distinct byte indices of a single wide store. *)
Definition source (v : visit) := option_map (@fst (nat * nat) event) (hd_error (snd v)).
Theorem mapped_writer pairs x y : paired_visit pairs x y ->
  length (snd x) = length (snd y) /\
  ((source x = None /\ source y = None) \/
   exists a b, paired_byte pairs a b /\ source x = Some (fst a) /\ source y = Some (fst b)).
Proof.
  intros [_ F]. split; [now apply Forall2_length in F|].
  unfold source. inversion F; subst; simpl; eauto 8.
Qed.

Definition moves p m xs ys :=
  verify occurrence_dec (apart p) m xs ys = true.
Lemma actual_swaps p m xs ys : moves p m xs ys -> swaps (apart p) xs ys.
Proof. unfold moves. rewrite verify_spec. apply execute_sound. Qed.

Lemma all_cases p xs ys :
  swaps (apart p) xs ys -> Permutation xs ys.
Proof.
  induction 1; auto using Permutation_refl, perm_skip, perm_swap.
  eapply Permutation_trans; eauto.
Qed.

(* Import the same complete, unswapped slot history as the ordered
   checker. Calls, misses and terminal payloads have opaque labels. *)
Definition width p := N.to_nat (slot_bytes p).
Definition decoded p (x : occurrence) op :=
  match snd x with
  | MapOp id k w off n v =>
      let m := N.to_nat id in let key := N.to_nat k in
      exists s, resolve p m key = Some s /\
        op = (if w then MapEffects.Save else MapEffects.Load)
          m key s (N.to_nat off) (PacketTransfers.octets n v)
  | Hit id k size => size = slot_bytes p /\
      exists l s, op = MapEffects.Lookup l (N.to_nat id) (N.to_nat k) (Some s)
  | Packet _ _ _ | Store _ _ _ => exists l, op = MapEffects.Cut l
  | Other _ =>
      match op with
      | MapEffects.Call _ _ _ | MapEffects.Lookup _ _ _ None
      | MapEffects.Finish _ | MapEffects.Cut _ => True
      | _ => False
      end
  end.
Definition validated p raw :=
  match isolation p with
  | None => True
  | Some g => MapEffects.unique_owner (resolve p) /\
      exists ops, Forall2 (decoded p) raw ops /\
        MapEffects.licensed (width p) (slots p) (resolve p) (entry p) g ops = true
  end.

Definition replay_side p plan side m raw :=
  (NoDup (map fst raw) /\ validated p raw) /\ moves p m raw (scheduled side plan).

Fixpoint authority_after ops a :=
  match ops with
  | [] => a
  | op :: t => authority_after t
      (match op with
       | MapEffects.Call _ id k => MapEffects.Requested id k
       | MapEffects.Lookup _ id k (Some s) => MapEffects.Live id k s
       | MapEffects.Lookup _ _ _ None => MapEffects.Revoked
       | _ => a
       end)
  end.
Fixpoint memory_after p ops mem :=
  match ops with
  | [] => mem
  | op :: t => memory_after p t
      (match op with
       | MapEffects.Save _ _ s off bs =>
           Effects.write mem (MapEffects.address (width p) s off) bs
       | _ => mem
       end)
  end.

Lemma valid_suffix p pre a mem x post :
  MapEffects.valid (width p) (slots p) (resolve p) a mem (pre ++ x :: post) = true ->
  MapEffects.valid (width p) (slots p) (resolve p)
    (authority_after pre a) (memory_after p pre mem) (x :: post) = true.
Proof.
  revert a mem. induction pre as [|op pre IH]; intros a mem H; [exact H|].
  cbn [app MapEffects.valid] in H. cbn [authority_after memory_after]. apply IH.
  destruct op; try (apply andb_true_iff in H; exact (proj2 H)).
  - destruct a; try discriminate. apply andb_true_iff in H. now destruct result.
  - exact H.
  - destruct pre; discriminate.
Qed.

Theorem live_map_source p plan side m pre id obj k off n v post g :
  isolation p = Some g ->
  replay_side p plan side m (pre ++ (id, MapOp obj k false off n v) :: post) ->
  exists ops s,
    Forall2 (decoded p) pre ops /\ resolve p (N.to_nat obj) (N.to_nat k) = Some s /\
    authority_after ops MapEffects.Revoked = MapEffects.Live (N.to_nat obj) (N.to_nat k) s /\
    N.to_nat off + n <= width p /\
    PacketTransfers.octets n v =
      MapEffects.source (width p) (memory_after p ops (entry p)) s (N.to_nat off) n.
Proof.
  intros G [[_ V] _]. unfold validated in V. rewrite G in V.
  destruct V as [_ [history [F H]]]. unfold MapEffects.licensed in H.
  apply andb_true_iff in H as [_ H].
  apply Forall2_app_inv_l in F as (ops & tail & A & T & ->).
  destruct tail as [|op t]; [inversion T|].
  apply Forall2_cons_iff in T as [[s [S ->]] _].
  apply valid_suffix, MapEffects.read_source in H.
  rewrite PacketTransfers.octets_size in H. exists ops,s. tauto.
Qed.

Theorem original_once p plan side m raw : replay_side p plan side m raw ->
  Permutation raw (scheduled side plan) /\ NoDup (map fst (scheduled side plan)).
Proof.
  intros [[N _] M]. apply actual_swaps, all_cases in M.
  split; [assumption|]. eapply Permutation_NoDup; [apply Permutation_map, M|assumption].
Qed.

(* In particular two dependent occurrences in distinct groups cannot
   be inverted, even when the groups use different numbers of cases. *)
Theorem cross_group_order p plan side m raw : replay_side p plan side m raw ->
  ordered occurrence_dec (apart p) raw (scheduled side plan).
Proof.
  intros [_ M]. apply actual_swaps in M.
  now apply swaps_ordered; [apply symmetric|apply irreflexive|].
Qed.

Definition checked p plan ml mr left right :=
  licensed p None plan /\ replay_side p plan true ml left /\ replay_side p plan false mr right.
Definition alignment c plan :=
  combine (visits c (scheduled true plan)) (visits c (scheduled false plan)).
Definition log c raw := annotate (visits c raw) [].

Theorem byte_sources p plan ml mr left right :
  checked p plan ml mr left right ->
  forall c, exists l r,
    Permutation (log c left) l /\ Permutation (log c right) r /\
    Forall2 (paired_visit (alignment c plan)) l r.
Proof.
  intros [L [[_ A] [_ B]]] c.
  exists (log c (scheduled true plan)), (log c (scheduled false plan)).
  unfold log. split; [apply sources_preserved with p, actual_swaps with ml, A|].
  split; [apply sources_preserved with p, actual_swaps with mr, B|].
  apply align; [|apply incl_refl|constructor].
  rewrite !untag_word. now rewrite (scheduled_bytes p None _ L).
Qed.


Definition ranked (v : visit) := (snd (fst v), length (snd v)).
Definition footprint c xs := map ranked (log c xs).

Lemma paired_ranks pairs l r : Forall2 (paired_visit pairs) l r ->
  map ranked l = map ranked r.
Proof.
  induction 1 as [|x y l r [[_ E] F] _ IH]; [reflexivity|].
  apply Forall2_length in F. cbn [map]. rewrite IH. unfold ranked. now rewrite E, F.
Qed.

(* A necessary exclusion, even when two writes store the same value. *)
Theorem ranked_bytes p plan ml mr left right c :
  checked p plan ml mr left right ->
  Permutation (footprint c left) (footprint c right).
Proof.
  intro H. destruct (byte_sources _ _ _ _ _ _ H c) as (l & r & L & R & F).
  unfold footprint. eapply Permutation_trans; [apply Permutation_map, L|].
  rewrite (paired_ranks _ _ _ F). symmetry. now apply Permutation_map.
Qed.

Record certificate := Certificate {
  groups : list step;
  moves_left : list nat;
  moves_right : list nat
}.
Definition proves p left right z :=
  checked p (groups z) (moves_left z) (moves_right z) left right.

(* Both directions occur as distinct rows of sources. Additional
   certificates extend the known plans for a particular pair only. *)
Section CommonTerminal.
Context {E U S P : Type}.
Variable base : (E -> bool) -> bool.
Variable sources : list S.
Variable peers : S -> list P.
Variable active : U -> S -> bool.
Variable enabled : U -> S -> P -> bool.
Variable edges : list E.
Variable crossings : list (E * E).
Variable valid_edge : U -> S -> P -> E -> bool.
Variable safe : U -> S -> P -> E -> E -> bool.
Variable grant : U -> policy.
Variable left right : U -> S -> P -> list occurrence.

Definition plan_for u s t z := proves (grant u) (left u s t) (right u s t) z.
Variable known : forall u s t, option {z | plan_for u s t z}.
Definition certified u s t :=
  enabled u s t && match known u s t with Some _ => true | None => false end.
Definition selections :=
  Joint.family base sources peers active certified edges crossings valid_edge safe.

(* The residual solver obligation is for the conjunction on the same
   peer, at all inputs, with one static selection across all rows. *)
Theorem shared_terminal checks :
  (forall m, selections checks m = true ->
     ~ Joint.failed sources peers active certified edges crossings valid_edge safe m) ->
  forall m, selections checks m = true ->
    base m = true /\ forall u s, In s sources -> active u s = true ->
      exists t z, In t (peers s) /\
        Joint.compatible enabled edges crossings valid_edge safe m u s t /\
        plan_for u s t z /\
        forall c, exists l r,
          Permutation (log c (left u s t)) l /\ Permutation (log c (right u s t)) r /\
          Forall2 (paired_visit (alignment c (groups z))) l r.
Proof.
  intros done m M. apply (Joint.projection_exhausted base sources peers active
    certified edges crossings valid_edge safe checks done m) in M as [B F].
  split; [assumption|]. intros u s I A.
  destruct (F u s I A) as (t & T & C & V & W).
  unfold certified in C. apply andb_true_iff in C as [Y C].
  destruct (known u s t) as [[z Z]|]; [|discriminate].
  exists t,z. split; [assumption|]. split; [now unfold Joint.compatible|].
  split; [assumption|]. exact (byte_sources _ _ _ _ _ _ Z).
Qed.

Theorem excluded_terminals u s :
  (forall t, In t (peers s) -> enabled u s t = true ->
     exists c, ~ Permutation (footprint c (left u s t)) (footprint c (right u s t))) ->
  ~ exists t z, In t (peers s) /\ enabled u s t = true /\ plan_for u s t z.
Proof.
  intros bad (t & z & I & Y & Z). destruct (bad t I Y) as [c N].
  apply N. exact (ranked_bytes _ _ _ _ _ _ c Z).
Qed.
End CommonTerminal.

Print Assumptions group_bytes.
Print Assumptions scheduled_bytes.
Print Assumptions one_region.
Print Assumptions independent_bytes.
Print Assumptions sources_preserved.
Print Assumptions mapped_writer.
Print Assumptions original_once.
Print Assumptions live_map_source.
Print Assumptions cross_group_order.
Print Assumptions byte_sources.
Print Assumptions ranked_bytes.
Print Assumptions shared_terminal.
Print Assumptions excluded_terminals.
