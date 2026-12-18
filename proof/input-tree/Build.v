From Stdlib Require Import List Permutation.
From Sailspan.abstraction Require Import Execution Forest.
From Sailspan.input Require Import Trie.
Import ListNotations.

(* A sample names its own initial state, even for an empty history.
   These uncompressed pairs are transient during construction. *)
Definition sample (K : signature) := (state K * list (frame K))%type.
Record decisions (K : signature) := Decisions {
  key_eq : equality (key K);
  state_eq : equality (state K);
  frame_eq : equality (frame K)
}.
Arguments Decisions {K}.
Arguments key_eq {K}.
Arguments state_eq {K}.
Arguments frame_eq {K}.

Inductive link (K : signature) :=
| Initial (s : state K)
| Via (parent : nat) (last : frame K).
Arguments Initial {K}.
Arguments Via {K}.

Record tree (K : signature) := Tree {
  original : input K;
  nodes : trie (key K) (link K)
}.
Arguments Tree {K}.
Arguments original {K}.
Arguments nodes {K}.

Section Prefixes.
Context {A : Type}.

Fixpoint prefixes (h : list A) : list (list A) :=
  match h with [] => [[]] | f :: p => [] :: map (cons f) (prefixes p) end.

Lemma prefixes_exact p h : In p (prefixes h) <-> exists tail, h = p ++ tail.
Proof.
  revert p. induction h as [|f h IH]; intros [|g p]; simpl.
  - split; [now exists []|auto].
  - split; [intuition discriminate|intros [? H]; discriminate].
  - split; [now exists (f :: h)|auto].
  - rewrite in_map_iff. split.
    + intros [He|(q & He & Hq)]; [discriminate|].
      inversion He; subst. apply IH in Hq as (tail & ->). now exists tail.
    + intros (tail & He). inversion He; subst. right. exists p.
      split; [reflexivity|]. apply IH. now exists tail.
Qed.

Fixpoint slot (eqA : equality A) (a : A) (xs : list A) :=
  match xs with
  | [] => 0
  | b :: rest => if eqA a b then 0 else S (slot eqA a rest)
  end.

Lemma slot_exact eqA a xs : In a xs -> nth_error xs (slot eqA a xs) = Some a.
Proof.
  induction xs as [|b xs IH]; simpl; [tauto|].
  destruct (eqA a b); subst; simpl; intuition congruence.
Qed.
End Prefixes.

Section Construction.
Context {K : signature} (D : decisions K).

Definition sample_eq : equality (sample K).
Proof.
  intros [s h] [t p]. destruct (state_eq D s t), (list_eq_dec (frame_eq D) h p);
    [left|right|right|right]; congruence.
Defined.

Definition closure (xs : list (sample K)) :=
  nodup sample_eq
    (flat_map (fun '(s,h) => map (pair s) (prefixes h)) xs).

(* Construct a temporary directory once so that parent numbering only
   searches the relevant bucket. The output tree retains no samples. *)
Definition directory (rows : list (sample K)) :=
  index (key_eq D) (map (fun e => (route (snd e),e)) rows).

Definition bucket xs k := get (key_eq D) k (directory (closure xs)).

Lemma bucket_filter xs k :
  bucket xs k =
  filter (fun e => if list_eq_dec (key_eq D) (route (snd e)) k then true else false)
         (closure xs).
Proof.
  unfold bucket, directory. rewrite get_index.
  generalize (closure xs). intros l. induction l as [|a l IH]; [reflexivity|].
  simpl. destruct (list_eq_dec _ _ _); simpl; congruence.
Qed.

Lemma bucket_exact xs k s h :
  In (s,h) (bucket xs k) <->
  (exists tail, In (s,h ++ tail) xs) /\ route h = k.
Proof.
  rewrite bucket_filter. unfold closure. rewrite filter_In, nodup_In, in_flat_map. simpl.
  split.
  - intros [([t p] & Hin & Hm) Hk]. apply in_map_iff in Hm as (q & He & Hq).
    inversion He; subst. apply prefixes_exact in Hq as (tail & ->).
    split; [now exists tail|]. destruct (list_eq_dec _ _ _); congruence.
  - intros [(tail & Hin) <-]. split.
    + exists (s,h ++ tail). split; [assumption|]. apply in_map.
      apply prefixes_exact. now exists tail.
    + destruct (list_eq_dec _ _ _); congruence.
Qed.

Definition encode (dir : trie (key K) (sample K)) (e : sample K) :=
  let '(s,h) := e in
  match rev h with
  | [] => Initial s
  | f :: rest =>
      let p := rev rest in
      Via (slot sample_eq (s,p) (get (key_eq D) (route p) dir)) f
  end.

Definition build (x : input K) xs :=
  let rows := closure xs in
  let dir := directory rows in
  Tree x (index (key_eq D)
    (map (fun e => (route (snd e),encode dir e)) rows)).

Theorem shared x xs : unique (key_eq D) (nodes (build x xs)).
Proof. apply index_unique. Qed.

Lemma links_at x xs k :
  get (key_eq D) k (nodes (build x xs)) = map (encode (directory (closure xs))) (bucket xs k).
Proof.
  unfold build. simpl. rewrite get_index, bucket_filter.
  generalize (encode (directory (closure xs))). intros pack.
  generalize (closure xs). intros l. induction l as [|a l IH]; [reflexivity|].
  simpl. destruct (list_eq_dec _ _ _); simpl; congruence.
Qed.

(* Parent slots are local to the immediately preceding bucket. The
   decoder uses only the trie. It has no step relation or sample oracle. *)
Definition unpack (parents : list (sample K)) (l : link K) :=
  match l with
  | Initial s => [(s,[])]
  | Via i f =>
      match nth_error parents i with
      | Some (s,p) => [(s,p ++ [f])]
      | None => []
      end
  end.

Fixpoint climb (T : tree K) (rk : list (key K)) : list (sample K) :=
  let parents := match rk with [] => [] | _ :: rest => climb T rest end in
  flat_map (unpack parents) (get (key_eq D) (rev rk) (nodes T)).

Definition recover T k := climb T (rev k).

Lemma decode_links (parents : list (sample K)) dir es :
  (forall e, In e es -> unpack parents (encode dir e) = [e]) ->
  flat_map (unpack parents) (map (encode dir) es) = es.
Proof.
  induction es as [|e es IH]; simpl; [reflexivity|]. intros H.
  rewrite H by auto. simpl. f_equal. apply IH. auto.
Qed.

Lemma climb_exact x xs rk : climb (build x xs) rk = bucket xs (rev rk).
Proof.
  induction rk as [|b rk IH].
  - cbn [climb]. rewrite links_at. apply decode_links.
    intros [s [|f h]] Hin; [reflexivity|].
    apply bucket_exact in Hin as [_ He]. discriminate.
  - cbn [climb]. rewrite IH, links_at. apply decode_links.
    intros [s h] Hin. apply bucket_exact in Hin as [(tail & Hin) He].
    induction h as [|f h _] using rev_ind; [simpl in He; destruct (rev rk); discriminate|].
    rewrite route_snoc in He. simpl in He. apply app_inj_tail in He as [Hp Hb].
    unfold encode. rewrite rev_app_distr. simpl. rewrite rev_involutive, Hp.
    unfold unpack. rewrite slot_exact; [reflexivity|].
    apply bucket_exact. split; [exists (f :: tail); now rewrite <- app_assoc in Hin|assumption].
Qed.

Theorem recover_exact x xs k s h :
  In (s,h) (recover (build x xs) k) <->
  (exists tail, In (s,h ++ tail) xs) /\ route h = k.
Proof.
  unfold recover. rewrite climb_exact, rev_involutive. apply bucket_exact.
Qed.

Theorem recover_unique x xs k : NoDup (recover (build x xs) k).
Proof.
  unfold recover. rewrite climb_exact, bucket_filter. apply NoDup_filter, NoDup_nodup.
Qed.

(* Check the actual integer stored in the trie in both directions. In
   particular, no dangling parent can disappear silently in [unpack]. *)
Theorem parent_exact x xs k b n f :
  In (Via n f) (get (key_eq D) (k ++ [b]) (nodes (build x xs))) <->
  mark f = b /\ exists s h,
    nth_error (recover (build x xs) k) n = Some (s,h) /\
    In (s,h ++ [f]) (recover (build x xs) (k ++ [b])).
Proof.
  rewrite links_at, in_map_iff. unfold recover. rewrite !climb_exact, !rev_involutive.
  split.
  - intros ([s u] & He & Hin).
    induction u as [|g h _] using rev_ind; [discriminate|].
    unfold encode in He. rewrite rev_app_distr in He. simpl in He.
    rewrite rev_involutive in He. inversion He; subst.
    pose proof Hin as Hp. apply bucket_exact in Hp as [(tail & Ht) Hk].
    rewrite route_snoc in Hk. apply app_inj_tail in Hk as [Hpath Hkey]. subst k b.
    split; [reflexivity|]. exists s,h. split; [apply slot_exact|assumption].
    apply bucket_exact. split; [exists (f :: tail); now rewrite <- app_assoc in Ht|reflexivity].
  - intros [<- (s & h & Hn & Hin)]. exists (s,h ++ [f]). split; [|assumption].
    unfold encode. rewrite rev_app_distr. simpl. rewrite rev_involutive.
    pose proof (nth_error_In _ _ Hn) as Hp.
    pose proof Hp as Hk. apply bucket_exact in Hk as [_ ->].
    f_equal. symmetry. apply (proj1 (NoDup_nth_error (bucket xs k))).
    + rewrite bucket_filter. apply NoDup_filter, NoDup_nodup.
    + apply nth_error_Some. intros Hbad. apply (eq_trans (eq_sym Hn)) in Hbad. discriminate.
    + transitivity (Some (s,h)); [exact Hn|symmetry; now apply slot_exact].
Qed.

Corollary link_count x xs k :
  length (get (key_eq D) k (nodes (build x xs))) = length (recover (build x xs) k).
Proof. unfold recover. now rewrite links_at, length_map, climb_exact, rev_involutive. Qed.

Theorem reorder x xs ys (H : forall e, In e xs <-> In e ys) k :
  Permutation (recover (build x xs) k) (recover (build x ys) k).
Proof.
  apply NoDup_Permutation; try apply recover_unique.
  intros [s h]. rewrite !recover_exact. setoid_rewrite H. reflexivity.
Qed.

Definition routes (T : tree K) :=
  nodup (list_eq_dec (key_eq D)) (addresses (nodes T)).

Theorem routes_exact x xs k :
  In k (routes (build x xs)) <-> exists s h, In (s,h) (recover (build x xs) k).
Proof.
  unfold routes, recover. rewrite nodup_In, addresses_exact by apply shared.
  rewrite links_at, climb_exact, rev_involutive. destruct (bucket xs k) as [|[s h] es].
  - split; [contradiction|intros (? & ? & H); contradiction].
  - split; [intros; exists s,h; now left|discriminate].
Qed.
End Construction.
