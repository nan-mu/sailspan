(* A finite certificate at one common input. Histories and host authority
   are parameters of the claim, never inferred from successful comparison. *)
From Stdlib Require Import List Bool Arith NArith Lia Permutation.
Import ListNotations.
Set Implicit Arguments.

Definition eqb {A : Type} (dec : forall x y : A, {x = y} + {x <> y}) (x y : A) :=
  if dec x y then true else false.
Lemma eqb_spec {A : Type} dec (x y : A) : eqb dec x y = true <-> x = y.
Proof. unfold eqb. destruct (dec x y); intuition congruence. Qed.
Definition member {A : Type} dec (x : A) xs :=
  if in_dec dec x xs then true else false.
Lemma member_spec {A : Type} dec (x : A) xs : member dec x xs = true <-> In x xs.
Proof. unfold member. destruct (in_dec dec x xs); intuition congruence. Qed.
Fixpoint unique {A : Type} dec (xs : list A) :=
  match xs with
  | [] => true
  | x :: rest => negb (member dec x rest) && unique dec rest
  end.
Lemma unique_spec {A : Type} dec (xs : list A) :
  unique dec xs = true <-> NoDup xs.
Proof.
  induction xs; simpl.
  - split; constructor.
  - rewrite andb_true_iff, Bool.negb_true_iff, <- not_true_iff_false,
      member_spec, IHxs. split; [intros [? ?]; constructor | inversion 1]; auto.
Qed.
Fixpoint all2 {A B : Type} (f : A -> B -> bool) xs ys :=
  match xs, ys with
  | [], [] => true
  | x :: l, y :: r => f x y && all2 f l r
  | _, _ => false
  end.
Lemma all2_spec {A B : Type} (f : A -> B -> bool) (P : A -> B -> Prop)
  (F : forall x y, f x y = true <-> P x y) xs ys :
  all2 f xs ys = true <-> Forall2 P xs ys.
Proof.
  revert ys. induction xs; intros [|y ys]; simpl;
    try (split; [discriminate | inversion 1]).
  - split; constructor.
  - rewrite andb_true_iff, F, IHxs. split; [intros [? ?]; constructor | inversion 1]; auto.
Qed.

(* All byte lists are little-endian, in increasing address order, including
   high zeroes. The directory lists exactly the present (map,key) pairs. *)
Definition bytes := list nat.
Definition key := (N * N)%type.
Definition slots := list (key * bytes).
Definition key_dec (a b : key) : {a = b} + {a <> b}.
Proof. decide equality; apply N.eq_dec. Defined.
Definition bytes_dec := list_eq_dec Nat.eq_dec.
Definition byte_list bs := forallb (fun b => b <? 256) bs.
Definition key_ok (k : key) := (snd k <? 2^32)%N.
Definition slot_ok (s : key * bytes) :=
  key_ok (fst s) && member Nat.eq_dec (length (snd s)) [4;8] && byte_list (snd s).

Record memory := Mem { packet : bytes; table : slots }.
Record input := Input {
  packet_len : N;
  entry : memory;
  left_base : N;
  right_base : N;
  ctx_extra : bytes
}.
Definition layout n base := ((0 <? base) && (base + n <? 2^32))%N.
Definition input_ok i :=
  N.eqb (packet_len i) (N.of_nat (length (packet (entry i)))) && byte_list (packet (entry i)) &&
  unique key_dec (map fst (table (entry i))) && forallb slot_ok (table (entry i)) &&
  (length (ctx_extra i) =? 8) && byte_list (ctx_extra i) &&
  layout (packet_len i) (left_base i) && layout (packet_len i) (right_base i).
Definition legal_input i :=
  packet_len i = N.of_nat (length (packet (entry i))) /\
  Forall (fun b => b < 256) (packet (entry i)) /\
  NoDup (map fst (table (entry i))) /\
  Forall (fun s => (snd (fst s) < 2^32)%N /\ In (length (snd s)) [4;8] /\
                   Forall (fun b => b < 256) (snd s)) (table (entry i)) /\
  length (ctx_extra i) = 8 /\ Forall (fun b => b < 256) (ctx_extra i) /\
  (0 < left_base i /\ left_base i + packet_len i < 2^32 /\
   0 < right_base i /\ right_base i + packet_len i < 2^32)%N.
Lemma bytes_spec bs : byte_list bs = true <-> Forall (fun b => b < 256) bs.
Proof.
  unfold byte_list. rewrite forallb_forall, Forall_forall.
  split; intros H b B; specialize (H b B); now apply Nat.ltb_lt.
Qed.
Lemma input_spec i : input_ok i = true <-> legal_input i.
Proof.
  assert (S : forall t, forallb slot_ok t = true <->
    Forall (fun s => (snd (fst s) < 2^32)%N /\ In (length (snd s)) [4;8] /\
                     Forall (fun b => b < 256) (snd s)) t).
  { intro t. rewrite forallb_forall, Forall_forall. unfold slot_ok, key_ok.
    split; intros H s I; specialize (H s I);
    rewrite !andb_true_iff, N.ltb_lt, member_spec, bytes_spec in *; tauto. }
  unfold input_ok, legal_input, layout.
  rewrite !andb_true_iff, !N.ltb_lt, S, unique_spec, !bytes_spec, Nat.eqb_eq, N.eqb_eq. tauto.
Qed.

(* The isolation choice is supplied by the host. An access also names
   the occurrence of the lookup that granted its pointer, even for a
   repeated lookup of the same key. Only logical payloads cross sides. *)
Inductive mode := Strict | Isolated.
Inductive event :=
| ContextRead (off : N) (data : bytes)
| ContextWrite (off : N) (data : bytes)
| PacketRead (off : N) (data : bytes)
| PacketWrite (off : N) (data : bytes)
| MapLookup (k : key) (hit : bool)
| MapRead (k : key) (off : N) (data : bytes)
| MapWrite (k : key) (off : N) (data : bytes)
| HelperCall (helper : N) (k : key)
| Finish (action : N)
| OutFault (code offset width : N).
Record occurrence := Occ {
  ident : N; pc : N; ordinal : N; via : option N; op : event
}.
Definition word := list occurrence.
Definition label := (N * event)%type.
Definition role x : label := (ordinal x, op x).
Definition event_dec (a b : event) : {a = b} + {a <> b}.
Proof. decide equality; auto using key_dec, bytes_dec, N.eq_dec, Bool.bool_dec. Defined.
Definition label_dec (a b : label) : {a = b} + {a <> b}.
Proof. decide equality; auto using N.eq_dec, event_dec. Defined.
Inductive region := Pkt | Slot (k : key).
Definition region_dec (a b : region) : {a = b} + {a <> b}.
Proof. decide equality; apply key_dec. Defined.
Record transfer := Transfer { area : region; store : bool; off : N; data : bytes }.
Definition access e :=
  match e with
  | PacketRead a bs => Some (Transfer Pkt false a bs)
  | PacketWrite a bs => Some (Transfer Pkt true a bs)
  | MapRead k a bs => Some (Transfer (Slot k) false a bs)
  | MapWrite k a bs => Some (Transfer (Slot k) true a bs)
  | _ => None
  end.
Definition contents m r :=
  match r with
  | Pkt => Some (packet m)
  | Slot k => option_map snd (find (fun s => eqb key_dec (fst s) k) (table m))
  end.
Definition slice a n (bs : bytes) := firstn n (skipn a bs).
Definition replace a (bs old : bytes) := firstn a old ++ bs ++ skipn (a + length bs) old.
Definition put m r a bs :=
  match r with
  | Pkt => Mem (replace a bs (packet m)) (table m)
  | Slot k =>
      Mem (packet m) (map (fun s => if key_dec (fst s) k
        then (k, replace a bs (snd s)) else s) (table m))
  end.

(* A later store changes precisely its interval, including on overlap. *)
Lemma replace_byte a bs old j : a + length bs <= length old ->
  nth_error (replace a bs old) j =
    if (a <=? j) && (j <? a + length bs) then nth_error bs (j - a)
    else nth_error old j.
Proof.
  intro B. unfold replace.
  assert (L : length (firstn a old) = a) by (rewrite length_firstn; lia).
  destruct (a <=? j) eqn:E; simpl.
  - apply Nat.leb_le in E. rewrite nth_error_app2 by lia. rewrite L.
    destruct (j <? a + length bs) eqn:F.
    + apply Nat.ltb_lt in F. now rewrite nth_error_app1 by lia.
    + apply Nat.ltb_ge in F. rewrite nth_error_app2 by lia.
      rewrite nth_error_skipn. f_equal. lia.
  - apply Nat.leb_gt in E. rewrite nth_error_app1 by lia.
    rewrite <- (firstn_skipn a old) at 2. now rewrite nth_error_app1 by lia.
Qed.

Lemma put_contents m target a bs r :
  contents (put m target a bs) r =
  option_map (fun old => if region_dec r target then replace a bs old else old)
    (contents m r).
Proof.
  destruct m as [pkt slots], target as [|k], r as [|q];
    cbn [contents put table packet option_map]; try reflexivity.
  - destruct (find _ slots); reflexivity.
  - unfold eqb. induction slots as [|[p v] slots IH]; [reflexivity|].
    cbn [map find fst]. destruct (key_dec p k) as [E|E]; cbn [fst].
    + subst p. destruct (key_dec k q) as [A|A]; [subst q|exact IH].
      destruct (region_dec (Slot k) (Slot k)); [reflexivity|congruence].
    + destruct (key_dec p q) as [A|A]; [subst p|exact IH].
      destruct (region_dec (Slot q) (Slot k)); [congruence|reflexivity].
Qed.

Fixpoint le (n : nat) (v : N) : bytes :=
  match n with 0 => [] | S k => N.to_nat (v mod 256) :: le k (v / 256) end.
Definition context i base := le 4 base ++ le 4 (base + packet_len i) ++ ctx_extra i.
(* Check every external offset in binary before indexing a finite list.
   In particular extraction must never expand a rejected address to nat. *)
Definition bounded a bs (old : bytes) :=
  member Nat.eq_dec (length bs) [1;2;4;8] && byte_list bs &&
  (a + N.of_nat (length bs) <=? N.of_nat (length old))%N.
Definition matches a bs old :=
  if bounded a bs old then eqb bytes_dec bs (slice (N.to_nat a) (length bs) old) else false.
Definition apply_access m t :=
  match contents m (area t) with
  | None => None
  | Some old =>
      if store t then
        if bounded (off t) (data t) old
        then Some (put m (area t) (N.to_nat (off t)) (data t)) else None
      else if matches (off t) (data t) old then Some m else None
  end.

Inductive authority :=
| Revoked
| Pending (site : N) (requested : key) (read_key : bool)
| Live (owner : key) (lookup : N).
Record state := State { mem : memory; auth : authority; ctx : bytes }.
Definition initial_state i base := State (entry i) Revoked (context i base).
Definition set_auth s p := State (mem s) p (ctx s).
Definition set_mem s m := State m (auth s) (ctx s).
Definition write_ctx s a bs :=
  State (mem s) (auth s) (replace (N.to_nat a) bs (ctx s)).

Definition grant_ok p k token :=
  match p, token with
  | Live owner id, Some n => eqb key_dec owner k && N.eqb id n
  | _, _ => false
  end.
Definition isolated m := match m with Strict => false | Isolated => true end.
Definition ordinary x := N.eqb (ordinal x) 0.
Definition no_token x := match via x with None => true | Some _ => false end.
Definition transfer_ok m p x t :=
  match area t with
  | Pkt => no_token x
  | Slot k => grant_ok p k (via x) && (negb (isolated m) || ordinary x)
  end.
Definition present s k := match contents (mem s) (Slot k) with Some _ => true | _ => false end.

(* Status 4 crosses the packet boundary. Status 10 reports an
   uninitialized stack read. Stack initialization is a producer premise. *)
Definition fault_ok s code a n :=
  member N.eq_dec n [1%N;2%N;4%N;8%N] &&
  ((code =? 10) || ((code =? 4) && (N.of_nat (length (packet (mem s))) <? a + n)))%N.

(* Call 1, an optional ordered packet-key read, and the lookup are one
   protocol. A new call revokes the old pointer before reading the key. *)
Definition transition m s x :=
  match auth s with
  | Pending site k seen =>
      if N.eqb (pc x) site && no_token x then
        match op x with
        | PacketRead a bs =>
            if negb seen && N.eqb (ordinal x) 1 && eqb bytes_dec bs (le 4 (snd k)) &&
               matches a bs (packet (mem s))
            then Some (set_auth s (Pending site k true)) else None
        | MapLookup q hit =>
            if N.eqb (ordinal x) 2 && eqb key_dec k q && Bool.eqb hit (present s k)
            then Some (set_auth s (if hit then Live k (ident x) else Revoked)) else None
        | _ => None
        end
      else None
  | _ =>
      match op x with
      | HelperCall h k =>
          if ordinary x && no_token x && N.eqb h 1 && key_ok k
          then Some (set_auth s (Pending (pc x) k false)) else None
      | ContextRead a bs =>
          if ordinary x && no_token x && matches a bs (ctx s) then Some s else None
      | ContextWrite a bs =>
          if ordinary x && no_token x && N.leb 8 a && bounded a bs (ctx s)
          then Some (write_ctx s a bs) else None
      | Finish _ => if ordinary x && no_token x then Some s else None
      | OutFault code a n =>
          if ordinary x && no_token x && fault_ok s code a n then Some s else None
      | _ =>
          match access (op x) with
          | Some t =>
              if transfer_ok m (auth s) x t then
                option_map (set_mem s) (apply_access (mem s) t)
              else None
          | None => None
          end
      end
  end.

(* Declarative semantics for one event, including read values, bounds,
   authority and the resulting memory. *)
Definition within a bs old :=
  In (length bs) [1;2;4;8] /\ Forall (fun b => b < 256) bs /\
  (a + N.of_nat (length bs) <= N.of_nat (length (old : bytes)))%N.
Definition reads a bs old := within a bs old /\ bs = slice (N.to_nat a) (length bs) old.
Definition effect before t after :=
  exists old, contents before (area t) = Some old /\ within (off t) (data t) old /\
    if store t then after = put before (area t) (N.to_nat (off t)) (data t)
    else data t = slice (N.to_nat (off t)) (length (data t)) old /\ after = before.
Definition licensed m p x t :=
  match area t with
  | Pkt => via x = None
  | Slot k => (exists id, p = Live k id /\ via x = Some id) /\
              (m = Strict \/ ordinal x = 0%N)
  end.
Definition step m s x v :=
  match auth s with
  | Pending site k seen =>
      pc x = site /\ via x = None /\
      match op x with
      | PacketRead a bs =>
          seen = false /\ ordinal x = 1%N /\ bs = le 4 (snd k) /\
          reads a bs (packet (mem s)) /\ v = set_auth s (Pending site k true)
      | MapLookup q hit =>
          ordinal x = 2%N /\ k = q /\
          (if hit then contents (mem s) (Slot k) <> None else contents (mem s) (Slot k) = None) /\
          v = set_auth s (if hit then Live k (ident x) else Revoked)
      | _ => False
      end
  | _ =>
      match op x with
      | HelperCall h k =>
          ordinal x = 0%N /\ via x = None /\ h = 1%N /\ (snd k < 2^32)%N /\
          v = set_auth s (Pending (pc x) k false)
      | ContextRead a bs => ordinal x = 0%N /\ via x = None /\ reads a bs (ctx s) /\ v = s
      | ContextWrite a bs =>
          ordinal x = 0%N /\ via x = None /\ (8 <= a)%N /\
          within a bs (ctx s) /\ v = write_ctx s a bs
      | Finish _ => ordinal x = 0%N /\ via x = None /\ v = s
      | OutFault code a n =>
          ordinal x = 0%N /\ via x = None /\ In n [1%N;2%N;4%N;8%N] /\
          (code = 10 \/ (code = 4 /\ N.of_nat (length (packet (mem s))) < a + n))%N /\ v = s
      | _ =>
          match access (op x) with
          | Some t => licensed m (auth s) x t /\
                      exists after, effect (mem s) t after /\ v = set_mem s after
          | None => False
          end
      end
  end.

Lemma gate {A : Type} (b : bool) (x : option A) y :
  (if b then x else None) = Some y <-> b = true /\ x = Some y.
Proof. destruct b; intuition congruence. Qed.
Lemma some_eq {A : Type} (x y : A) : Some x = Some y <-> y = x.
Proof. intuition congruence. Qed.
Lemma bounded_spec a bs old : bounded a bs old = true <-> within a bs old.
Proof.
  unfold bounded, within. rewrite !andb_true_iff, member_spec, bytes_spec, N.leb_le. tauto.
Qed.
Lemma matches_spec a bs old : matches a bs old = true <-> reads a bs old.
Proof.
  unfold matches, reads. rewrite <- bounded_spec. destruct (bounded a bs old).
  - rewrite eqb_spec. tauto.
  - intuition discriminate.
Qed.
Lemma effect_spec before t after : apply_access before t = Some after <-> effect before t after.
Proof.
  unfold apply_access, effect. destruct (contents before (area t)) as [old|].
  - destruct (store t); rewrite gate, some_eq.
    + rewrite bounded_spec. split; [intros; exists old; intuition|].
      intros [x [E H]]. now inversion E.
    + rewrite matches_spec. unfold reads. split; [intros; exists old; intuition|].
      intros [x [E H]]. inversion E; subst. tauto.
  - split; [discriminate|]. intros [? [E _]]. discriminate.
Qed.
Theorem last_write m t after old j : effect m t after -> store t = true ->
  contents m (area t) = Some old ->
  exists next, contents after (area t) = Some next /\
    nth_error next j =
      if (N.to_nat (off t) <=? j) && (j <? N.to_nat (off t) + length (data t))
      then nth_error (data t) (j - N.to_nat (off t)) else nth_error old j.
Proof.
  intros [v [V [[_ [_ B]] W]]] S E. rewrite S in W. rewrite V in E.
  inversion E; subst. rewrite put_contents, V.
  destruct (region_dec (area t) (area t)); [|congruence].
  eexists. split; [reflexivity | apply replace_byte; lia].
Qed.

Lemma no_token_spec x : no_token x = true <-> via x = None.
Proof. unfold no_token. destruct (via x); intuition congruence. Qed.
Lemma grant_spec p k token :
  grant_ok p k token = true <-> exists i, p = Live k i /\ token = Some i.
Proof.
  destruct p, token; simpl;
    try (split; [discriminate | intros [? [? ?]]; discriminate]).
  rewrite andb_true_iff, eqb_spec, N.eqb_eq. split.
  - intros [-> ->]. eauto.
  - intros [i [H E]]. now inversion H; inversion E.
Qed.
Lemma license_spec m p x t : transfer_ok m p x t = true <-> licensed m p x t.
Proof.
  unfold transfer_ok, licensed, ordinary. destruct (area t); [apply no_token_spec|].
  rewrite andb_true_iff, grant_spec, orb_true_iff, N.eqb_eq. destruct m; simpl; intuition congruence.
Qed.
Lemma lookup_spec s k hit : Bool.eqb hit (present s k) = true <->
  if hit then contents (mem s) (Slot k) <> None else contents (mem s) (Slot k) = None.
Proof.
  unfold present. destruct hit, (contents (mem s) (Slot k)); simpl; intuition congruence.
Qed.
Lemma access_step_spec m s p x t v :
  (if transfer_ok m p x t then
     option_map (set_mem s) (apply_access (mem s) t) else None) = Some v <->
  licensed m p x t /\ exists after, effect (mem s) t after /\ v = set_mem s after.
Proof.
  rewrite gate, license_spec. apply and_iff_compat_l.
  split.
  - destruct (apply_access (mem s) t) eqn:E; inversion 1; subst.
    apply effect_spec in E. eauto.
  - intros [after [H ->]]. apply effect_spec in H. now rewrite H.
Qed.
Lemma transition_spec m s x v : transition m s x = Some v <-> step m s x v.
Proof.
  unfold transition, step. destruct (auth s) eqn:P, (op x);
    cbn [access]; try apply access_step_spec; unfold ordinary, key_ok, fault_ok;
    rewrite ?gate, ?gate, ?some_eq, ?andb_true_iff, ?orb_true_iff, ?andb_true_iff,
      ?N.eqb_eq, ?N.ltb_lt, ?N.leb_le, ?negb_true_iff, ?member_spec,
      ?eqb_spec, ?no_token_spec, ?matches_spec, ?bounded_spec, ?lookup_spec; intuition congruence.
Qed.

Theorem context_last_write m s x v a bs j :
  op x = ContextWrite a bs -> transition m s x = Some v ->
  nth_error (ctx v) j =
    if (N.to_nat a <=? j) && (j <? N.to_nat a + length bs)
    then nth_error bs (j - N.to_nat a) else nth_error (ctx s) j.
Proof.
  rewrite transition_spec. intro E. unfold step. rewrite E.
  destruct (auth s); [|tauto|];
    intros [_ [_ [_ [[_ [_ B]] ->]]]]; apply replace_byte; lia.
Qed.

Lemma access_authorized m s x v k a bs :
  (op x = MapRead k a bs \/ op x = MapWrite k a bs) ->
  transition m s x = Some v ->
  exists id, auth s = Live k id /\ via x = Some id.
Proof.
  rewrite transition_spec. unfold step.
  intros [E|E]; rewrite E; destruct (auth s); cbn [access licensed area]; tauto.
Qed.

Definition final x := match op x with Finish _ | OutFault _ _ _ => true | _ => false end.
Definition barrier m x :=
  match op x with
  | ContextRead _ _ => false
  | PacketRead _ _ | PacketWrite _ _ => negb (ordinary x)
  | MapRead _ _ _ | MapWrite _ _ _ => negb (isolated m)
  | _ => true
  end.
Definition snapshot := (label * memory)%type.
Definition trace := list snapshot.
Definition observe m s x rest : trace :=
  if barrier m x then
    (role x, if isolated m then mem s else Mem (packet (mem s)) []) :: rest
  else rest.

Definition visible m x :=
  match op x with
  | ContextRead _ _ => False
  | PacketRead _ _ | PacketWrite _ _ => ordinal x <> 0%N
  | MapRead _ _ _ | MapWrite _ _ _ => m = Strict
  | _ => True
  end.
Definition emits m s x (suffix result : trace) :=
  let view := match m with Strict => Mem (packet (mem s)) [] | Isolated => mem s end in
  (visible m x /\ result = (role x, view) :: suffix) \/
  (~ visible m x /\ result = suffix).
Lemma barrier_spec m x : barrier m x = true <-> visible m x.
Proof.
  unfold barrier, visible, ordinary. destruct (op x), m; simpl;
    rewrite ?negb_true_iff, ?N.eqb_neq; intuition congruence.
Qed.
Lemma observe_spec m s x suffix result :
  result = observe m s x suffix <-> emits m s x suffix result.
Proof.
  unfold observe, emits. rewrite <- barrier_spec.
  destruct (barrier m x), m; simpl; intuition congruence.
Qed.
Definition ends x := (exists a, op x = Finish a) \/ (exists c a n, op x = OutFault c a n).
Lemma final_spec x : final x = true <-> ends x.
Proof.
  unfold final, ends. destruct (op x); split; try discriminate; eauto;
    intros [[? E]|[? [? [? E]]]]; discriminate.
Qed.

(* Context stores are visible barriers. Only a checked store can update
   bytes 8..15 for a later read. *)
(* Exactly one finish or fault, at the end. Observe before the transition. *)
Inductive runs m : state -> word -> trace -> Prop :=
| Done s x v t : step m s x v -> ends x -> emits m s x [] t -> runs m s [x] t
| More s x v w t r : step m s x v -> ~ends x ->
    runs m v w t -> emits m s x t r -> runs m s (x::w) r.

Fixpoint replay m s w : option trace :=
  match w with
  | [] => None
  | x::rest =>
      match transition m s x with
      | None => None
      | Some v =>
          if final x then
            match rest with [] => Some (observe m s x []) | _ => None end
          else option_map (observe m s x) (replay m v rest)
      end
  end.
Lemma replay_spec m s w t : replay m s w = Some t <-> runs m s w t.
Proof.
  split.
  - revert s t. induction w as [|x w IH]; intros s t H; simpl in H; try discriminate.
    destruct (transition m s x) as [v|] eqn:E; try discriminate.
    apply transition_spec in E. destruct (final x) eqn:F.
    + destruct w; inversion H; subst. apply Done with v; auto.
      * now apply final_spec.
      * now apply observe_spec.
    + destruct (replay m v w) eqn:R; inversion H; subst.
      eapply More; [exact E| |eauto|now apply observe_spec].
      now rewrite <- final_spec, not_true_iff_false.
  - induction 1; simpl; apply transition_spec in H; rewrite H.
    + apply final_spec in H0. apply observe_spec in H1. now rewrite H0,H1.
    + rewrite <- final_spec, not_true_iff_false in H0. apply observe_spec in H2.
      now rewrite H0, IHruns, H2.
Qed.

Definition terminal m i base w t :=
  NoDup (map ident w) /\ runs m (initial_state i base) w t.
Fixpoint project m i base ws : option (list trace) :=
  match ws with
  | [] => Some []
  | w :: rest =>
      if unique N.eq_dec (map ident w) then
        match replay m (initial_state i base) w with
        | Some t => option_map (cons t) (project m i base rest)
        | None => None
        end
      else None
  end.
Lemma project_spec m i base ws ts :
  project m i base ws = Some ts <-> Forall2 (terminal m i base) ws ts.
Proof.
  split.
  - revert ts. induction ws as [|w ws IH]; intros ts E; simpl in E.
    + inversion E. constructor.
    + destruct (unique _ _) eqn:U; try discriminate.
      destruct (replay _ _ _) eqn:R; try discriminate.
      destruct (project m i base ws) eqn:P; inversion E; subst.
      apply unique_spec in U. apply replay_spec in R. constructor; [now split | auto].
  - induction 1 as [|w t ws ts [U R] P IH]; simpl; auto.
    apply unique_spec with (dec := N.eq_dec) in U. apply replay_spec in R.
    now rewrite U, R, IH.
Qed.

(* JointV6. Only a validated initial context prefix is outside the plan. *)
Fixpoint body (w : word) :=
  match w with
  | [] => []
  | x :: xs => match op x with ContextRead _ _ => body xs | _ => w end
  end.
Definition movable m x :=
  if ordinary x then
    match access (op x) with
    | Some t => match area t with
                | Pkt => Some t
                | Slot _ => if isolated m then Some t else None
                end
    | None => None
    end
  else None.
Definition limit t := (off t + N.of_nat (length (data t)))%N.
Definition apart m x y :=
  match movable m x, movable m y with
  | Some a, Some b =>
      negb (N.eqb (ident x) (ident y)) && eqb region_dec (area a) (area b) &&
      (negb (store a || store b) || N.leb (limit a) (off b) || N.leb (limit b) (off a))
  | _, _ => false
  end.
Definition independent m x y :=
  exists a b, movable m x = Some a /\ movable m y = Some b /\
    ident x <> ident y /\ area a = area b /\
    ((store a = false /\ store b = false) \/ (limit a <= off b)%N \/ (limit b <= off a)%N).
Lemma apart_spec m x y : apart m x y = true <-> independent m x y.
Proof.
  unfold apart, independent.
  destruct (movable m x) as [a|], (movable m y) as [b|];
    try (split; [discriminate | intros [? [? [? [? _]]]]; discriminate]).
  rewrite !andb_true_iff, !orb_true_iff, !negb_true_iff, orb_false_iff,
    !N.leb_le, N.eqb_neq, eqb_spec.
  split; [intros; exists a,b; tauto|].
  intros [u [v [A [B H]]]]. inversion A; inversion B; subst; tauto.
Qed.

Inductive exchange m : nat -> word -> word -> Prop :=
| Here x y w : independent m x y -> exchange m 0 (x::y::w) (y::x::w)
| Later i x u v : exchange m i u v -> exchange m (S i) (x::u) (x::v).
Inductive moves m : list N -> word -> word -> Prop :=
| Stop w : moves m [] w w
| Move i is u v w : exchange m (N.to_nat i) u v -> moves m is v w -> moves m (i::is) u w.
Fixpoint swap m i w : option word :=
  match i,w with
  | 0, x::y::rest => if apart m x y then Some (y::x::rest) else None
  | S j, x::rest => option_map (cons x) (swap m j rest)
  | _,_ => None
  end.
Definition swap_at m i w :=
  if (i <? N.of_nat (length w))%N then swap m (N.to_nat i) w else None.
Fixpoint execute m is w : option word :=
  match is with
  | [] => Some w
  | i::rest =>
      match swap_at m i w with None => None | Some v => execute m rest v end
  end.
Lemma swap_spec m i u v : swap m i u = Some v <-> exchange m i u v.
Proof.
  split.
  - revert u v. induction i; intros [|x w] v E; try discriminate.
    + destruct w as [|y w]; simpl in E; try discriminate.
      destruct (apart m x y) eqn:A; inversion E; subst. constructor. now apply apart_spec.
    + simpl in E. destruct (swap m i w) eqn:S; inversion E; subst. constructor. now apply IHi.
  - induction 1; simpl; [apply apart_spec in H; now rewrite H | now rewrite IHexchange].
Qed.
Lemma swap_at_spec m i u v : swap_at m i u = Some v <-> exchange m (N.to_nat i) u v.
Proof.
  unfold swap_at. rewrite gate, N.ltb_lt, swap_spec. split; [tauto|].
  assert (B : forall j x y, exchange m j x y -> j < length x).
  { intros j x y E. induction E; simpl; lia. }
  intro E. split; [pose proof (B _ _ _ E); lia | exact E].
Qed.
Lemma execute_spec m is u v : execute m is u = Some v <-> moves m is u v.
Proof.
  split.
  - revert u. induction is; intros u H; simpl in H.
    + inversion H. constructor.
    + destruct (swap_at m a u) eqn:S; try discriminate. apply swap_at_spec in S.
      econstructor; eauto.
  - induction 1; simpl; auto. apply swap_at_spec in H. now rewrite H.
Qed.
Lemma moves_permutation m is u v : moves m is u v -> Permutation u v.
Proof.
  induction 1; auto. apply Permutation_trans with v; auto.
  clear IHmoves H0. induction H; auto using perm_swap, perm_skip.
Qed.
Theorem occurrence_once m is u v :
  NoDup (map ident u) -> moves m is u v ->
  Permutation u v /\ NoDup (map ident v).
Proof.
  intros U M. apply moves_permutation in M. split; auto.
  now apply (Permutation_NoDup (Permutation_map ident M)).
Qed.

Definition single t a b :=
  match area t, store t with
  | Pkt, false => PacketRead a [b]
  | Pkt, true => PacketWrite a [b]
  | Slot k, false => MapRead k a [b]
  | Slot k, true => MapWrite k a [b]
  end.
Fixpoint singles ord t a (bs : bytes) : list label :=
  match bs with
  | [] => []
  | b::rest => (ord, single t a b) :: singles ord t (N.succ a) rest
  end.
Definition split_ok m wide narrow :=
  match wide with
  | [x] =>
      match movable m x with
      | None => false
      | Some t => member Nat.eq_dec (length (data t)) [2;4;8] &&
                  eqb (list_eq_dec label_dec) (map role narrow) (singles 0 t (off t) (data t))
      end
  | _ => false
  end.
Definition split_group m wide narrow :=
  exists x t, wide = [x] /\ movable m x = Some t /\ In (length (data t)) [2;4;8] /\
              map role narrow = singles 0 t (off t) (data t).
Lemma split_spec m wide narrow : split_ok m wide narrow = true <-> split_group m wide narrow.
Proof.
  unfold split_ok, split_group. destruct wide as [|x [|y rest]];
    try (split; [discriminate | intros [? [? [E _]]]; discriminate]).
  destruct (movable m x) as [t|] eqn:T.
  - rewrite andb_true_iff, member_spec, eqb_spec.
    split; [intros; exists x,t; tauto|].
    intros [u [v [E [F H]]]]. inversion E; subst. rewrite T in F. now inversion F.
  - split; [discriminate|]. intros [u [v [E [F _]]]]. inversion E; subst. congruence.
Qed.
Definition keep l r :=
  match l,r with [x],[y] => eqb label_dec (role x) (role y) | _,_ => false end.
Definition block_ok m l r := keep l r || split_ok m l r || split_ok m r l.
Definition block m l r :=
  (exists x y, l = [x] /\ r = [y] /\ role x = role y) \/
  split_group m l r \/ split_group m r l.
Lemma block_spec m l r : block_ok m l r = true <-> block m l r.
Proof.
  assert (K : keep l r = true <-> exists x y, l = [x] /\ r = [y] /\ role x = role y).
  { destruct l as [|x [|x' xs]], r as [|y [|y' ys]]; simpl;
      try (split; [discriminate | intros [? [? [? [? _]]]]; discriminate]).
    rewrite eqb_spec. split; [eauto|]. intros [a [b [A [B E]]]]. congruence. }
  unfold block_ok, block. rewrite !orb_true_iff, K, !split_spec. tauto.
Qed.

(* Blocks consume whole occurrences, in order, to exhaustion. In particular
   the two halves of a wide action cannot fund different blocks. *)
Definition group := (list N * list N)%type.
Definition ids_dec := list_eq_dec N.eq_dec.
Inductive grouped m : list group -> word -> word -> Prop :=
| EndGroups : grouped m [] [] []
| Group l r gs u v : block m l r -> grouped m gs u v ->
    grouped m ((map ident l, map ident r)::gs) (l++u) (r++v).
Fixpoint group_check m gs (l r : word) :=
  match gs with
  | [] => match l,r with [],[] => true | _,_ => false end
  | (a,b)::rest =>
      let x := firstn (length a) l in
      let y := firstn (length b) r in
      eqb ids_dec a (map ident x) && eqb ids_dec b (map ident y) &&
      block_ok m x y && group_check m rest (skipn (length a) l) (skipn (length b) r)
  end.
Lemma group_spec m gs l r : group_check m gs l r = true <-> grouped m gs l r.
Proof.
  split.
  - revert l r. induction gs as [|[a b] gs IH]; intros l r E; simpl in E.
    + destruct l,r; try discriminate. constructor.
    + rewrite !andb_true_iff, !eqb_spec, block_spec in E.
      destruct E as [[[A B] G] R]. apply IH in R. pose proof (Group G R) as H.
      now rewrite <- A, <- B, !firstn_skipn in H.
  - induction 1; simpl; auto. rewrite !length_map, !firstn_app, !skipn_app,
      !Nat.sub_diag, !firstn_all, !skipn_all, !app_nil_r. simpl.
    rewrite !andb_true_iff, !eqb_spec, block_spec. tauto.
Qed.

(* Replay sources on the two original words and again on both schedules.
   Entry carries no writer. A writer carries BOTH its occurrence and byte
   number, so even equal-valued overwrites cannot be substituted. *)
Definition tag := (N * nat)%type.
Definition tag_dec (a b : tag) : {a = b} + {a <> b}.
Proof. decide equality; [apply Nat.eq_dec | apply N.eq_dec]. Defined.
Definition atom := (tag * label)%type.
Fixpoint number id n (xs : list label) : list atom :=
  match xs with [] => [] | x::rest => ((id,n),x) :: number id (S n) rest end.
Definition atoms := flat_map (fun x =>
  number (ident x) 0 (match access (op x) with
    | Some t => singles (ordinal x) t (off t) (data t)
    | None => [role x]
    end)).
Definition writes_to t (y : atom) :=
  match access (snd (snd y)) with
  | Some u => store u && eqb region_dec (area t) (area u) && N.eqb (off t) (off u)
  | None => false
  end.
Fixpoint preceding (id : tag) t past (xs : list atom) : option tag :=
  match xs with
  | [] => past
  | y::ys => if tag_dec (fst y) id then past
             else preceding id t (if writes_to t y then Some (fst y) else past) ys
  end.
Definition source xs (x : atom) :=
  match access (snd (snd x)) with
  | Some t => preceding (fst x) t None xs
  | None => None
  end.
Definition pair_dec (x y : tag * tag) : {x = y} + {x <> y}.
Proof. decide equality; apply tag_dec. Defined.
Definition source_dec (x y : option tag) : {x = y} + {x <> y}.
Proof. decide equality; apply tag_dec. Defined.
Definition paired pairs l r :=
  match l,r with
  | None,None => true
  | Some x,Some y => member pair_dec (x,y) pairs
  | _,_ => false
  end.
Definition aligned_byte a b l r pairs x y :=
  eqb label_dec (snd x) (snd y) &&
  eqb source_dec (source a x) (source l x) &&
  eqb source_dec (source b y) (source r y) &&
  paired pairs (source a x) (source b y).
Definition preserves a b l r pairs x y :=
  snd x = snd y /\ source a x = source l x /\ source b y = source r y /\
  match source a x,source b y with
  | None,None => True
  | Some u,Some v => In (u,v) pairs
  | _,_ => False
  end.
Definition alignment (l r : list atom) := combine (map fst l) (map fst r).
Definition sources_ok a b l r :=
  all2 (aligned_byte (atoms a) (atoms b) (atoms l) (atoms r)
    (alignment (atoms l) (atoms r))) (atoms l) (atoms r).
Definition sources a b l r :=
  Forall2 (preserves (atoms a) (atoms b) (atoms l) (atoms r)
    (alignment (atoms l) (atoms r))) (atoms l) (atoms r).
Lemma sources_spec a b l r : sources_ok a b l r = true <-> sources a b l r.
Proof.
  unfold sources_ok, sources. apply all2_spec. intros x y.
  unfold aligned_byte, preserves, paired. rewrite !andb_true_iff, !eqb_spec.
  destruct (source (atoms a) x), (source (atoms b) y);
    try rewrite member_spec; intuition congruence.
Qed.

Record plan := Plan {
  left_moves : list N; right_moves : list N; groups : list group
}.
Definition joint m p a b :=
  match execute m (left_moves p) (body a), execute m (right_moves p) (body b) with
  | Some l,Some r => group_check m (groups p) l r && sources_ok (body a) (body b) l r
  | _,_ => false
  end.
Definition joint_spec m p a b :=
  exists l r, moves m (left_moves p) (body a) l /\ moves m (right_moves p) (body b) r /\
    grouped m (groups p) l r /\ sources (body a) (body b) l r.
Lemma joint_iff m p a b : joint m p a b = true <-> joint_spec m p a b.
Proof.
  unfold joint, joint_spec. split.
  - destruct (execute m (left_moves p) (body a)) as [l|] eqn:L,
      (execute m (right_moves p) (body b)) as [r|] eqn:R; try discriminate.
    rewrite andb_true_iff, group_spec, sources_spec. intro H. exists l,r.
    now rewrite <- !execute_spec.
  - intros [l [r [L [R [G S]]]]]. apply execute_spec in L,R.
    now rewrite L, R, andb_true_iff, group_spec, sources_spec.
Qed.

Lemma grouped_ids m gs l r : grouped m gs l r ->
  flat_map fst gs = map ident l /\ flat_map snd gs = map ident r.
Proof.
  induction 1; simpl; [auto|]. rewrite !map_app. destruct IHgrouped as [-> ->]. auto.
Qed.
Lemma body_unique w : NoDup (map ident w) -> NoDup (map ident (body w)).
Proof.
  induction w; simpl; auto. intro U. destruct (op a); auto.
  apply IHw. now inversion U.
Qed.
Definition consumes w ids := Permutation (map ident (body w)) ids /\ NoDup ids.
Lemma moves_ids m w is l : NoDup (map ident w) -> moves m is (body w) l ->
  consumes w (map ident l).
Proof.
  intros U M. destruct (occurrence_once (body_unique w U) M) as [P N].
  split; [now apply Permutation_map|exact N].
Qed.
Theorem joint_consumes_once m p a b : NoDup (map ident a) -> NoDup (map ident b) ->
  joint m p a b = true ->
  consumes a (flat_map fst (groups p)) /\ consumes b (flat_map snd (groups p)).
Proof.
  rewrite joint_iff. intros U V [l [r [L [R [G _]]]]].
  destruct (grouped_ids G) as [-> ->]. split; eauto using moves_ids.
Qed.

(* A finite dossier contains every supplied terminal on each side, not
   just pairs selected by search. Equality is mutual set inclusion. *)
Definition slot_dec (a b : key * bytes) : {a = b} + {a <> b}.
Proof. decide equality; auto using key_dec, bytes_dec. Defined.
Definition memory_dec (a b : memory) : {a = b} + {a <> b}.
Proof. decide equality; [apply list_eq_dec; apply slot_dec | apply bytes_dec]. Defined.
Definition snapshot_dec (a b : snapshot) : {a = b} + {a <> b}.
Proof. decide equality; auto using memory_dec, label_dec. Defined.
Definition trace_dec := list_eq_dec snapshot_dec.
Definition inclusion (xs ys : list trace) := forallb (fun x => member trace_dec x ys) xs.
Lemma inclusion_spec xs ys : inclusion xs ys = true <-> incl xs ys.
Proof.
  unfold inclusion, incl. rewrite forallb_forall. split; intros H x I;
    specialize (H x I); now rewrite member_spec in *.
Qed.

Definition nthN {A : Type} (xs : list A) i :=
  if (i <? N.of_nat (length xs))%N then nth_error xs (N.to_nat i) else None.
Lemma nthN_spec {A : Type} (xs : list A) i : nthN xs i = nth_error xs (N.to_nat i).
Proof.
  unfold nthN. destruct (i <? N.of_nat (length xs))%N eqn:B; auto.
  apply N.ltb_ge in B. symmetry. apply nth_error_None. lia.
Qed.
Lemma nthN_nat {A : Type} (xs : list A) i : nthN xs (N.of_nat i) = nth_error xs i.
Proof. now rewrite nthN_spec, Nat2N.id. Qed.
Definition label_at (xs : trace) i := option_map fst (nthN xs i).
Definition byte_at (xs : trace) i r a :=
  match nthN xs i with
  | None => None
  | Some (_,v) =>
      match contents v r with None => None | Some bs => nthN bs a end
  end.
Inductive witness :=
| Count (left right : N)
| Barrier (at_index : N) (left right : label)
| Byte (at_index : N) (r : region) (offset : N) (left right : nat).
Definition some_dec {A : Type} (dec : forall x y : A, {x=y}+{x<>y})
    (x y : option A) : {x=y}+{x<>y}.
Proof. decide equality. Defined.
Definition unequal {A : Type} dec (x y : A) := negb (eqb dec x y).
Lemma unequal_spec {A : Type} dec (x y : A) : unequal dec x y = true <-> x <> y.
Proof. unfold unequal. now rewrite negb_true_iff, <- not_true_iff_false, eqb_spec. Qed.
Definition witness_ok w (l r : trace) :=
  match w with
  | Count x y => eqb N.eq_dec (N.of_nat (length l)) x &&
                 eqb N.eq_dec (N.of_nat (length r)) y && unequal N.eq_dec x y
  | Barrier i x y =>
      eqb (some_dec label_dec) (label_at l i) (Some x) &&
      eqb (some_dec label_dec) (label_at r i) (Some y) && unequal label_dec x y
  | Byte i reg a x y =>
      eqb (some_dec Nat.eq_dec) (byte_at l i reg a) (Some x) &&
      eqb (some_dec Nat.eq_dec) (byte_at r i reg a) (Some y) && unequal Nat.eq_dec x y
  end.
Definition difference w (l r : trace) :=
  match w with
  | Count x y => N.of_nat (length l) = x /\ N.of_nat (length r) = y /\ x <> y
  | Barrier i x y => label_at l i = Some x /\ label_at r i = Some y /\ x <> y
  | Byte i reg a x y =>
      byte_at l i reg a = Some x /\ byte_at r i reg a = Some y /\ x <> y
  end.
Lemma witness_spec w l r : witness_ok w l r = true <-> difference w l r.
Proof. destruct w; simpl; rewrite !andb_true_iff, !eqb_spec, unequal_spec; tauto. Qed.
Lemma difference_neq w l r : difference w l r -> l <> r.
Proof. destruct w; simpl; intros [? [? ?]]; congruence. Qed.

(* The source may be on either side. Witness payloads always retain the
   original left/right orientation. Exactly one witness per opposite row. *)
Definition oriented {A : Type} (rev : bool) (f : witness -> trace -> trace -> A)
    x w y := if rev then f w y x else f w x y.
Definition refute (rev : bool) i ws (l r : list trace) :=
  match nthN (if rev then r else l) i with
  | None => false
  | Some x => all2 (oriented rev witness_ok x) ws (if rev then l else r)
  end.
Definition refutation (rev : bool) i ws (l r : list trace) :=
  exists x, nthN (if rev then r else l) i = Some x /\
    Forall2 (oriented rev difference x) ws (if rev then l else r).
Lemma refute_spec d i ws l r : refute d i ws l r = true <-> refutation d i ws l r.
Proof.
  unfold refute, refutation. destruct (nthN _ i) as [x|].
  - rewrite (all2_spec _ (oriented d difference x)).
    + split; [eauto|]. intros [a [E H]]. now inversion E.
    + intros w y. unfold oriented. destruct d; apply witness_spec.
  - split; [discriminate|]. intros [? [E _]]. discriminate.
Qed.
Theorem no_peer d i ws l r : refutation d i ws l r ->
  exists x, In x (if d then r else l) /\ ~In x (if d then l else r).
Proof.
  intros [x [E D]]. rewrite nthN_spec in E. exists x. split; [now apply nth_error_In in E |].
  clear E. induction D; simpl; [tauto|].
  unfold oriented in H. destruct d; apply difference_neq in H; intuition congruence.
Qed.

Record edge := Edge { li : N; ri : N; proof : plan }.
Definition edge_ok m l r (lt rt : list trace) e :=
  match nthN l (li e), nthN r (ri e), nthN lt (li e), nthN rt (ri e) with
  | Some a,Some b,Some x,Some y => eqb trace_dec x y && joint m (proof e) a b
  | _,_,_,_ => false
  end.
Definition valid_edge m l r (lt rt : list trace) e :=
  exists a b t, nthN l (li e) = Some a /\ nthN r (ri e) = Some b /\
    nthN lt (li e) = Some t /\ nthN rt (ri e) = Some t /\ joint_spec m (proof e) a b.
Lemma edge_spec m l r lt rt e :
  edge_ok m l r lt rt e = true <-> valid_edge m l r lt rt e.
Proof.
  unfold edge_ok, valid_edge. split.
  - destruct (nthN l (li e)) as [a|], (nthN r (ri e)) as [b|],
      (nthN lt (li e)) as [x|], (nthN rt (ri e)) as [y|]; try discriminate.
    rewrite andb_true_iff, eqb_spec, joint_iff. intros [-> J]. exists a,b,y. auto 6.
  - intros [a [b [t [A [B [L [R J]]]]]]].
    now rewrite A, B, L, R, andb_true_iff, eqb_spec, joint_iff.
Qed.
Definition covers (idx : edge -> N) es (ts : list trace) :=
  forallb (fun i => member N.eq_dec (N.of_nat i) (map idx es)) (seq 0 (length ts)).
Definition covered (idx : edge -> N) es (ts : list trace) :=
  forall i, i < length ts -> exists e, In e es /\ idx e = N.of_nat i.
Lemma covers_spec idx es ts : covers idx es ts = true <-> covered idx es ts.
Proof.
  unfold covers, covered. rewrite forallb_forall.
  split; intros H i I.
  - specialize (H i ltac:(apply in_seq; lia)). apply member_spec, in_map_iff in H.
    firstorder.
  - apply in_seq in I. apply member_spec, in_map_iff. specialize (H i ltac:(lia)). firstorder.
Qed.
Definition checked_edges m l r lt rt es :=
  Forall (valid_edge m l r lt rt) es /\ covered li es lt /\ covered ri es rt.
Lemma joint_coverage m l r lt rt es :
  checked_edges m l r lt rt es -> incl lt rt /\ incl rt lt.
Proof.
  intros [E [L R]]. rewrite Forall_forall in E.
  split; intros t I; apply In_nth_error in I; destruct I as [i I].
  - destruct (L i ltac:(apply nth_error_Some; congruence)) as [e [H J]].
    destruct (E e H) as [? [? [u [_ [_ [A [B _]]]]]]].
    rewrite J, nthN_nat, I in A. rewrite nthN_spec in B. inversion A; subst.
    now apply nth_error_In in B.
  - destruct (R i ltac:(apply nth_error_Some; congruence)) as [e [H J]].
    destruct (E e H) as [? [? [u [_ [_ [A [B _]]]]]]].
    rewrite J, nthN_nat, I in B. rewrite nthN_spec in A. inversion B; subst.
    now apply nth_error_In in A.
Qed.

Inductive claim :=
| Equivalent
| Different (from_right : bool) (row : N) (evidence : list witness)
| JointV6 (edges : list edge).
Record certificate := Cert {
  assignment : input; lhs : list word; rhs : list word; verdict : claim
}.
Definition compare m c lt rt :=
  match verdict c with
  | Equivalent => inclusion lt rt && inclusion rt lt
  | Different d i ws => refute d i ws lt rt
  | JointV6 es =>
      forallb (edge_ok m (lhs c) (rhs c) lt rt) es && covers li es lt && covers ri es rt
  end.
Definition conclusion m c lt rt :=
  match verdict c with
  | Equivalent => incl lt rt /\ incl rt lt
  | Different d i ws => refutation d i ws lt rt
  | JointV6 es => checked_edges m (lhs c) (rhs c) lt rt es
  end.
Lemma compare_spec m c lt rt : compare m c lt rt = true <-> conclusion m c lt rt.
Proof.
  unfold compare, conclusion, checked_edges. destruct (verdict c).
  - now rewrite andb_true_iff, !inclusion_spec.
  - apply refute_spec.
  - rewrite !andb_true_iff, !covers_spec, forallb_forall, Forall_forall.
    split.
    + intros [[H A] B]. repeat split; auto. intros e I. now apply edge_spec, H.
    + intros [H [A B]]. repeat split; auto. intros e I. now apply edge_spec, H.
Qed.

Definition nonempty {A : Type} (xs : list A) := match xs with [] => false | _ => true end.
Lemma nonempty_spec {A : Type} (xs : list A) : nonempty xs = true <-> xs <> [].
Proof. destruct xs; simpl; intuition congruence. Qed.
Definition cert_check m c :=
  let i := assignment c in
  input_ok i && nonempty (lhs c) && nonempty (rhs c) &&
  match project m i (left_base i) (lhs c), project m i (right_base i) (rhs c) with
  | Some lt,Some rt => compare m c lt rt
  | _,_ => false
  end.

(* This specification has no test for cert_check, replay, execute or
   group_check. Both universal directions range over the supplied rows. *)
Definition cert_spec m c :=
  let i := assignment c in
  legal_input i /\ lhs c <> [] /\ rhs c <> [] /\
  exists lt rt,
    Forall2 (terminal m i (left_base i)) (lhs c) lt /\
    Forall2 (terminal m i (right_base i)) (rhs c) rt /\ conclusion m c lt rt.

Theorem cert_check_sound m c : cert_check m c = true -> cert_spec m c.
Proof.
  unfold cert_check, cert_spec. cbn zeta. rewrite !andb_true_iff, input_spec, !nonempty_spec.
  intros [[[I L] R] C]. split; [exact I|]. split; [exact L|]. split; [exact R|].
  destruct (project m (assignment c) (left_base (assignment c)) (lhs c)) as [lt|] eqn:A,
           (project m (assignment c) (right_base (assignment c)) (rhs c)) as [rt|] eqn:B;
    try discriminate.
  exists lt,rt. now rewrite <- !project_spec, <- compare_spec.
Qed.
Theorem cert_check_complete m c : cert_spec m c -> cert_check m c = true.
Proof.
  unfold cert_check, cert_spec. cbn zeta. rewrite !andb_true_iff, input_spec, !nonempty_spec.
  intros [I [L [R [lt [rt [A [B C]]]]]]]. apply project_spec in A,B.
  rewrite A,B, compare_spec. tauto.
Qed.

(* Expressiveness of the witness format. Any two unequal projections
   from this input differ in count, label or a concrete visible byte.
   In particular a changed directory or extent cannot masquerade as a
   difference for which there is no byte witness. *)
Definition keys m := map fst (table m).
Definition shape x y :=
  keys x = keys y /\
  forall r, option_map (@length nat) (contents x r) = option_map (@length nat) (contents y r).
Lemma shape_refl x : shape x x.
Proof. now split. Qed.
Lemma shape_trans x y z : shape x y -> shape y z -> shape x z.
Proof.
  intros [A B] [C D]. split; [congruence|]. intro r. now rewrite B, D.
Qed.
Lemma put_keys m r a bs : keys (put m r a bs) = keys m.
Proof.
  destruct r; [reflexivity|]. unfold keys. cbn [put table]. rewrite map_map.
  apply map_ext. intros [q v]. cbn [fst]. destruct (key_dec q k); simpl; congruence.
Qed.
Lemma effect_shape m t v : effect m t v -> shape v m.
Proof.
  intros [old [C [[_ [_ B]] E]]]. destruct (store t).
  - subst v. split; [apply put_keys|]. intro r. rewrite put_contents.
    destruct (region_dec r (area t)) as [->|D].
    + rewrite C. simpl. f_equal. unfold replace.
      rewrite !length_app, length_firstn, length_skipn. lia.
    + destruct (contents m r); reflexivity.
  - destruct E as [_ ->]. apply shape_refl.
Qed.
Lemma step_shape m s x v : step m s x v -> shape (mem v) (mem s).
Proof.
  unfold step. destruct (auth s), (op x); cbn [access]; intros H;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    try contradiction; try (subst v; apply shape_refl);
    match goal with H : exists _, _ |- _ => destruct H as [after [E ->]] end;
    exact (effect_shape E).
Qed.
Definition observed m s :=
  match m with Strict => Mem (packet s) [] | Isolated => s end.
Lemma observed_shape m x y : shape x y -> shape (observed m x) (observed m y).
Proof.
  destruct m; [|auto]. intros [_ H]. split; [reflexivity|].
  intros [|k]; [apply (H Pkt) | reflexivity].
Qed.
Definition shaped base (t : trace) := Forall (fun s => shape (snd s) base) t.
Lemma emitted_shape m s x suffix result base :
  emits m s x suffix result -> shape (mem s) base ->
  shaped (observed m base) suffix -> shaped (observed m base) result.
Proof.
  intros [[_ ->]|[_ ->]] H T; auto. constructor; [now apply observed_shape|assumption].
Qed.
Lemma run_shape m s w t : runs m s w t ->
  forall base, shape (mem s) base -> shaped (observed m base) t.
Proof.
  induction 1; intros base B.
  - eapply emitted_shape; [eassumption|assumption|constructor].
  - eapply emitted_shape; [eassumption|assumption|].
    apply IHruns. apply step_shape in H. now apply shape_trans with (mem s).
Qed.
Lemma directory_shape m i base ws ts :
  Forall2 (terminal m i base) ws ts -> Forall (shaped (observed m (entry i))) ts.
Proof.
  induction 1; constructor; auto. destruct H as [_ R]. eapply run_shape; [exact R|apply shape_refl].
Qed.

Lemma list_difference {A : Type} (dec : forall a b : A, {a=b}+{a<>b}) (l r : list A) :
  length l = length r -> l <> r ->
  exists i x y, nth_error l i = Some x /\ nth_error r i = Some y /\ x <> y.
Proof.
  revert r. induction l as [|x l IH]; intros [|y r] L D; simpl in L; try congruence.
  destruct (dec x y) as [->|E].
  - destruct (IH r ltac:(lia) ltac:(congruence)) as [i [a [b H]]].
    exists (S i),a,b. exact H.
  - exists 0,x,y. simpl. auto.
Qed.
Lemma table_difference (l r : slots) :
  NoDup (map fst l) -> map fst l = map fst r -> l <> r ->
  exists k x y, In k (map fst l) /\
    contents (Mem [] l) (Slot k) = Some x /\ contents (Mem [] r) (Slot k) = Some y /\ x <> y.
Proof.
  revert r. induction l as [|[k x] l IH]; intros [|[q y] r] U L D;
    simpl in L; try congruence.
  inversion L; subst q. inversion U; subst.
  destruct (bytes_dec x y) as [->|B].
  - destruct (IH r ltac:(assumption) ltac:(congruence) ltac:(congruence))
      as [p [a [b [P H]]]].
    exists p,a,b. split; [now right|].
    cbn [contents table find fst]. unfold eqb. destruct (key_dec k p); [congruence|exact H].
  - exists k,x,y. split; [now left|].
    cbn [contents table find fst]. unfold eqb. destruct (key_dec k k); simpl; auto; congruence.
Qed.
Lemma memory_difference base l r :
  NoDup (keys base) -> shape l base -> shape r base -> l <> r ->
  exists reg a x y,
    (exists bs, contents l reg = Some bs /\ nth_error bs a = Some x) /\
    (exists bs, contents r reg = Some bs /\ nth_error bs a = Some y) /\ x <> y.
Proof.
  intros U [KL L] [KR R] D.
  assert (M : exists reg xs ys, contents l reg = Some xs /\ contents r reg = Some ys /\ xs <> ys).
  { destruct l as [p ls], r as [q rs]. destruct (bytes_dec p q) as [->|N].
    - unfold keys in KL,KR. simpl in KL,KR.
      destruct (@table_difference ls rs ltac:(now rewrite KL) ltac:(congruence) ltac:(congruence))
        as [k [x [y [_ H]]]]. exists (Slot k),x,y. exact H.
    - exists Pkt,p,q. auto. }
  destruct M as [reg [xs [ys [A [B N]]]]]. specialize (L reg). specialize (R reg).
  rewrite A in L. rewrite B in R. simpl in L,R.
  destruct (@list_difference nat Nat.eq_dec xs ys ltac:(congruence) N) as [a [x [y [X [Y E]]]]].
  exists reg,a,x,y. split; [exists xs; auto|]. split; [exists ys; auto|assumption].
Qed.

Theorem witness_complete base l r :
  NoDup (keys base) -> shaped base l -> shaped base r -> l <> r ->
  exists w, difference w l r.
Proof.
  intros U L R D. destruct (Nat.eq_dec (length l) (length r)) as [N|N].
  - destruct (@list_difference snapshot snapshot_dec l r N D)
      as [i [[a x] [[b y] [A [B E]]]]].
    destruct (label_dec a b) as [->|F].
    + unfold shaped in L,R. rewrite Forall_forall in L,R.
      specialize (L _ (nth_error_In _ _ A)). specialize (R _ (nth_error_In _ _ B)).
      destruct (@memory_difference base x y U L R ltac:(congruence))
        as [reg [j [u [v [[xs [P X]] [[ys [Q Y]] H]]]]]].
      exists (Byte (N.of_nat i) reg (N.of_nat j) u v). cbn [difference]. unfold byte_at.
      now rewrite !nthN_nat, A,B,P,Q, !nthN_nat.
    + exists (Barrier (N.of_nat i) a b). cbn [difference]. unfold label_at.
      rewrite !nthN_nat, A,B. simpl. auto.
  - exists (Count (N.of_nat (length l)) (N.of_nat (length r))). simpl. lia.
Qed.
Lemma all_witnesses base d x ys :
  NoDup (keys base) -> shaped base x -> Forall (shaped base) ys -> ~In x ys ->
  exists ws, Forall2 (oriented d difference x) ws ys.
Proof.
  intros U X Y. induction Y as [|y ys H T IH]; intro D.
  - exists []; constructor.
  - destruct (IH ltac:(intro I; apply D; now right)) as [ws W].
    assert (N : y <> x) by (intro E; apply D; now left).
    assert (P : exists w, oriented d difference x w y).
    { unfold oriented. destruct d; apply witness_complete with base; auto. }
    destruct P as [w P]. exists (w::ws). now constructor.
Qed.
Theorem different_complete m i a b l r (d : bool) idx x :
  legal_input i -> a <> [] -> b <> [] ->
  Forall2 (terminal m i (left_base i)) a l -> Forall2 (terminal m i (right_base i)) b r ->
  nth_error (if d then r else l) idx = Some x -> ~In x (if d then l else r) ->
  exists ws, cert_check m (Cert i a b (Different d (N.of_nat idx) ws)) = true.
Proof.
  intros I A B L R E N.
  pose proof (directory_shape L) as SL. pose proof (directory_shape R) as SR.
  set (base := observed m (entry i)).
  assert (U : NoDup (keys base)).
  { unfold base. destruct m; [constructor|]. exact (proj1 (proj2 (proj2 I))). }
  assert (X : shaped base x).
  { apply nth_error_In in E. rewrite Forall_forall in SL, SR. destruct d; auto. }
  destruct (@all_witnesses base d x (if d then l else r) U X ltac:(destruct d; auto) N)
    as [ws W].
  exists ws. apply cert_check_complete. unfold cert_spec; cbn [assignment lhs rhs].
  split; [exact I|]. split; [exact A|]. split; [exact B|].
  exists l,r. split; [exact L|]. split; [exact R|]. exists x. now rewrite nthN_nat.
Qed.

(* Synthetic unit cases for the finite relation, without machine provenance. *)
Definition empty_extra := repeat 0 8.
Definition sample n := Input (N.of_nat n) (Mem (repeat 0 n) []) 16 32 empty_extra.
Definition ev id e := Occ id id 0 None e.
Definition done id := ev id (Finish 3).
Definition row i l r claim := Cert i [l] [r] claim.
Definition stores2 := [ev 0 (PacketWrite 0 [1;2]); done 1].
Definition split2 := [ev 2 (PacketWrite 0 [1]); ev 3 (PacketWrite 1 [2]); done 4].
Definition by_plan ml mr gs := JointV6 [Edge 0 0 (Plan ml mr gs)].
Definition paired2 := [([0],[2;3]); ([1],[4])]%N.

Example split_accepted :
  cert_check Strict (row (sample 2) stores2 split2 (by_plan [] [] paired2)) = true.
Proof. vm_compute. reflexivity. Qed.
Example missing_store_rejected :
  cert_check Strict (row (sample 2) stores2 [ev 2 (PacketWrite 0 [1]);done 4] Equivalent) = false.
Proof. vm_compute. reflexivity. Qed.
Definition mark n := [ev 0 (PacketWrite 77 [n]); done 1].
Definition mark_case n :=
  row (sample 82) (mark 1) (mark n) (Different false 0 [Byte 0 Pkt 77 1 2]).
Example offset_77_accepted : cert_check Strict (mark_case 2) = true.
Proof. vm_compute. reflexivity. Qed.
Example tampered_77_rejected : cert_check Strict (mark_case 3) = false.
Proof. vm_compute. reflexivity. Qed.
Example reuse_rejected :
  cert_check Strict (row (sample 2) stores2 split2
    (by_plan [] [] [([0],[2;2]);([1],[4])]%N)) = false.
Proof. vm_compute. reflexivity. Qed.
Example duplicate_id_rejected :
  cert_check Strict (row (sample 2) stores2 [ev 0 (PacketWrite 0 [1;2]);done 0] Equivalent) = false.
Proof. vm_compute. reflexivity. Qed.
Example barrier_swap_rejected :
  cert_check Strict (row (sample 2) stores2 split2 (by_plan [0;0]%N [] paired2)) = false.
Proof. vm_compute. reflexivity. Qed.
Definition k0 : key := (1,0)%N.
Definition call := ev 0 (HelperCall 1 k0).
Definition lookup hit := Occ 1 0 2 None (MapLookup k0 hit).
Definition invalid_miss := [call; lookup false; Occ 2 2 0 (Some 1%N) (MapRead k0 0 [0]); done 3].
Example miss_read_rejected :
  cert_check Isolated (row (sample 0) invalid_miss invalid_miss Equivalent) = false.
Proof. vm_compute. reflexivity. Qed.
Example missing_peer_rejected :
  cert_check Strict (Cert (sample 82) [mark 1] [mark 2; mark 1]
    (Different false 0 [Byte 0 Pkt 77 1 2])) = false.
Proof. vm_compute. reflexivity. Qed.
Definition tested_slot := Input 0 (Mem [] [(k0,[0;0;0;0])]) 1 2 empty_extra.
Definition updated n :=
  [call; lookup true; Occ 2 2 0 (Some 1%N) (MapWrite k0 0 [4;5]);
   Occ 3 3 0 (Some 1%N) (MapWrite k0 1 [n]);
   Occ 4 4 0 (Some 1%N) (MapRead k0 0 [4;7]); done 5].
Example last_write_accepted :
  cert_check Isolated (row tested_slot (updated 7) (updated 7) Equivalent) = true.
Proof. vm_compute. reflexivity. Qed.
Example stale_map_read_rejected :
  cert_check Isolated (row tested_slot (updated 6) (updated 6) Equivalent) = false.
Proof. vm_compute. reflexivity. Qed.

Definition high_input :=
  Input 8 (Mem (repeat 0 8) []) 0x80000000 0x10000 [1;2;3;4;5;6;7;8].
Definition fault_path b :=
  [Occ 0x10000 0x80000000 0 None (ContextRead 8 [1;2;3;4;5;6;7;8]);
   ev 1 (ContextWrite 15 [9]); ev 2 (ContextRead 15 [b]);
   Occ 3 0xffffffffffffffff 0 None (OutFault 4 8 1)].
Example fault_and_extra_accepted :
  cert_check Strict (row high_input (fault_path 9) (fault_path 9) Equivalent) = true.
Proof. vm_compute. reflexivity. Qed.
Example stale_extra_rejected :
  cert_check Strict (row high_input (fault_path 8) (fault_path 8) Equivalent) = false.
Proof. vm_compute. reflexivity. Qed.
Example after_fault_rejected :
  cert_check Strict (row high_input (fault_path 9 ++ [done 4]) (fault_path 9) Equivalent) = false.
Proof. vm_compute. reflexivity. Qed.
Example fault_vs_finish :
  cert_check Strict (row high_input [ev 0 (OutFault 10 0xfffffffffffffffc 4)] [done 0]
    (Different false 0 [Barrier 0 (0%N, OutFault 10 0xfffffffffffffffc 4) (0%N, Finish 3)])) = true.
Proof. vm_compute. reflexivity. Qed.
Example huge_offset_rejected :
  let bad := [ev 0 (PacketRead 0xffffffffffffffff [0]); done 1] in
  cert_check Strict (row high_input bad bad Equivalent) = false.
Proof. vm_compute. reflexivity. Qed.
