From Stdlib Require Import List Bool Arith Lia.
From Sailspan.abstraction Require Import Execution Locals.
Import ListNotations.

(* Static layout uses decoded instruction ordinals, independent of byte
   width. The decoder supplies jump sites, sequential continuations, and
   all possible entries (including explicit targets). *)
Record layout := Layout {
  count : nat;
  jump : nat -> bool;
  falls : nat -> bool;
  target : nat -> bool
}.

Section Partition.
Variable L : layout.
Definition ordinary i := (i <? count L) && negb (jump L i).
Definition link i :=
  ordinary i && falls L i && ordinary (S i) && negb (target L (S i)).
Definition starts i :=
  ordinary i && match i with 0 => true | S p => negb (link p) end.
Definition heads := filter starts (seq 0 (count L)).

Fixpoint owner i :=
  match i with
  | 0 => 0
  | S p => if link p then owner p else S p
  end.

(* Independent specification of membership in a maximal linear chain. *)
Inductive chain (a : nat) : nat -> Prop :=
| first : starts a = true -> chain a a
| next i : chain a i -> link i = true -> chain a (S i).

Lemma link_ends i : link i = true -> ordinary i = true /\ ordinary (S i) = true.
Proof. unfold link. rewrite !andb_true_iff. tauto. Qed.

Lemma starts_ordinary i : starts i = true -> ordinary i = true.
Proof. unfold starts. rewrite andb_true_iff. tauto. Qed.

Lemma starts_listed a : In a heads <-> starts a = true.
Proof.
  unfold heads. rewrite filter_In, in_seq. split; [tauto|].
  intros H. split; [|assumption].
  apply starts_ordinary in H. unfold ordinary in H.
  apply andb_true_iff in H as [H _]. apply Nat.ltb_lt in H. lia.
Qed.

Theorem heads_unique : NoDup heads.
Proof. apply NoDup_filter, seq_NoDup. Qed.

Lemma owner_starts a : starts a = true -> owner a = a.
Proof.
  destruct a; [reflexivity|]. unfold starts. simpl.
  destruct (link a); simpl; [rewrite andb_false_r; discriminate|reflexivity].
Qed.

Lemma owner_chain i : ordinary i = true -> chain (owner i) i.
Proof.
  induction i as [|i IH]; intros Hi.
  - apply first. unfold starts. now rewrite Hi.
  - simpl. destruct (link i) eqn:He.
    + apply next; [apply IH; now apply link_ends|assumption].
    + apply first. unfold starts. now rewrite Hi, He.
Qed.

Theorem chain_spec a i :
  chain a i <-> ordinary i = true /\ owner i = a.
Proof.
  split.
  - intros H. induction H.
    + split; [now apply starts_ordinary|now apply owner_starts].
    + split; [now apply link_ends|]. simpl. rewrite H0. tauto.
  - intros [Hi <-]. now apply owner_chain.
Qed.

Lemma chain_head a i : chain a i -> In a heads.
Proof.
  intros H. apply starts_listed. induction H; assumption.
Qed.

Theorem partition i : ordinary i = true ->
  exists! a, In a heads /\ chain a i.
Proof.
  intros Hi. pose proof (owner_chain _ Hi) as H.
  exists (owner i). split.
  - split; [eapply chain_head; eassumption|assumption].
  - intros a [_ Ha]. now apply chain_spec in Ha as [_ Ha].
Qed.

Lemma chain_order a i : chain a i -> a <= i.
Proof. intros H. induction H; lia. Qed.

Theorem maximal a i (Hi : chain a i) :
  chain a (S i) <-> link i = true.
Proof.
  split; [|now apply next].
  intros H. apply chain_spec in H as [_ H].
  pose proof (chain_order _ _ Hi).
  simpl in H. destruct (link i); [reflexivity|lia].
Qed.

Theorem jump_excluded i : jump L i = true -> forall a, ~ chain a i.
Proof.
  intros Hj a H. apply chain_spec in H as [H _].
  unfold ordinary in H. rewrite Hj, andb_false_r in H. discriminate.
Qed.

Theorem target_starts i :
  target L i = true -> ordinary i = true -> In i heads.
Proof.
  intros Ht Hi. apply starts_listed. unfold starts. rewrite Hi.
  destruct i; [reflexivity|]. unfold link. now rewrite Ht, andb_false_r.
Qed.
End Partition.

(* Chunking is defined for any policy. A positive bit joins this step to
   its successor if one exists. The last chunk can be a proper prefix. *)
Section Chunking.
Context {A : Type}.
Variable keep : A -> bool.

Fixpoint chunks (xs : list A) : list (list A) :=
  match xs with
  | [] => []
  | a :: rest =>
      match chunks rest with
      | [] => [[a]]
      | b :: bs => if keep a then (a :: b) :: bs else [a] :: b :: bs
      end
  end.

Theorem flatten_chunks xs : concat (chunks xs) = xs.
Proof.
  induction xs as [|a xs IH]; [reflexivity|].
  simpl. destruct (chunks xs) as [|b bs]; simpl in *.
  - now rewrite <- IH.
  - destruct (keep a); simpl; now rewrite IH.
Qed.

Inductive block : list A -> bool -> Prop :=
| last a : block [a] (keep a)
| more a b k : keep a = true -> block b k -> block (a :: b) k.

Inductive normalized : list (list A) -> Prop :=
| empty : normalized []
| front b bs k : block b k -> (k = false \/ bs = []) ->
    normalized bs -> normalized (b :: bs).

Lemma normalized_chunks xs : normalized (chunks xs).
Proof.
  induction xs as [|a xs IH]; simpl; [constructor|].
  destruct (chunks xs) as [|b bs].
  - eapply front; [apply last|auto|constructor].
  - destruct (keep a) eqn:Ha.
    + inversion IH; subst. eapply front; [eapply more; eassumption|assumption|assumption].
    + eapply front; [apply last|auto|assumption].
Qed.

Lemma rebuild b k (Hb : block b k) bs :
  (k = false \/ bs = []) -> chunks (concat bs) = bs ->
  chunks (b ++ concat bs) = b :: bs.
Proof.
  intros Hcut Htail. induction Hb.
  - simpl. rewrite Htail. destruct bs; [reflexivity|].
    destruct Hcut as [->|He]; [reflexivity|discriminate].
  - simpl. rewrite IHHb, H; auto.
Qed.

Theorem chunk_unique xs bs :
  normalized bs -> concat bs = xs -> bs = chunks xs.
Proof.
  intros H <-. induction H; [reflexivity|].
  simpl. symmetry. eapply rebuild; [exact H|assumption|now symmetry].
Qed.
End Chunking.

Section Boundaries.
Context {K : signature} (L : layout) (index : site K -> nat)
  (last_phase : frame K -> bool).

(* Within an instruction we stay at the same ordinal. At its final phase
   we may continue only to the actual linear successor. Each jump phase
   remains separate, including a jump at entry or another jump's target. *)
Definition continues (f : frame K) :=
  let i := index (origin f) in
  match position (after f) with
  | Stopped _ => false
  | At p =>
      if last_phase f then link L i && Nat.eqb (index p) (S i)
      else ordinary L i && Nat.eqb (index p) i
  end.

Lemma stays_in_chain a f g :
  chain L a (index (origin f)) -> continues f = true ->
  after f = source g -> chain L a (index (origin g)).
Proof.
  intros H Hkeep He. unfold continues in Hkeep. rewrite He in Hkeep.
  simpl in Hkeep. destruct (last_phase f);
    apply andb_true_iff in Hkeep as [Hlink Hi]; apply Nat.eqb_eq in Hi;
    rewrite Hi; [now apply next|assumption].
Qed.

Theorem jump_alone f rest k :
  jump L (index (origin f)) = true -> block continues (f :: rest) k -> rest = [].
Proof.
  intros Hj Hb. inversion Hb as [|? ? ? Hkeep]; subst; [reflexivity|].
  unfold continues in Hkeep. destruct (position (after f)); [|discriminate].
  destruct (last_phase f); apply andb_true_iff in Hkeep as [Hkeep _].
  - apply link_ends in Hkeep as [Hkeep _].
    unfold ordinary in Hkeep. rewrite Hj, andb_false_r in Hkeep. discriminate.
  - unfold ordinary in Hkeep. rewrite Hj, andb_false_r in Hkeep. discriminate.
Qed.

Theorem block_membership (R : relation K) x a b k s t :
  block continues b k -> run R x s b t ->
  (forall f tail, b = f :: tail -> chain L a (index (origin f))) ->
  forall g, In g b -> chain L a (index (origin g)).
Proof.
  intros Hb. revert s. induction Hb as [f|f b k Hc Hb IH]; intros s Hr Hfirst g Hin.
  - destruct Hin as [<-|[]]. eapply Hfirst. reflexivity.
  - destruct Hin as [<-|Hin]; [eapply Hfirst; reflexivity|].
    inversion Hr as [|? ? ? Hf Htail]; subst.
    eapply IH; [exact Htail| |assumption].
    intros j tail He. subst b.
    inversion Htail; subst. eapply stays_in_chain; [eapply Hfirst; reflexivity| |]; eauto.
Qed.
End Boundaries.

Section Composition.
Context {K : signature} (R : relation K) (x : input K).

(* The ordered join shares the same intermediate state between adjacent
   segments. A cut does not perform an extra transition. *)
Inductive pieces : state K -> list (list (frame K)) -> state K -> Prop :=
| no_pieces s : pieces s [] s
| join_piece s b m rest t :
    run R x s b m -> pieces m rest t -> pieces s (b :: rest) t.

Theorem compose s bs t : pieces s bs t <-> run R x s (concat bs) t.
Proof.
  revert s. induction bs as [|b bs IH]; intros s; simpl.
  - split; intros H; inversion H; subst; constructor.
  - rewrite run_append. split.
    + intros H. inversion H; subst. eexists. split; [eassumption|].
      now apply IH.
    + intros (m & Hr & Hrest). apply join_piece with m; [assumption|now apply IH].
Qed.

Theorem split_run (keep : frame K -> bool) s h t :
  run R x s h t <-> pieces s (chunks keep h) t.
Proof. now rewrite compose, flatten_chunks. Qed.
End Composition.

Section CompiledSegments.
Context {K : signature} {L V W D : Type}
  (fetch : store K -> L -> V) (commit : store K -> D -> store K)
  (default : V) (C : contract K) (P : @program K L V W D) (x : input K).

Theorem segmented_exact keep h t :
  (exists s, root C x s /\
     pieces (interpret fetch commit default (compile P)) x s (chunks keep h) t) <->
  exec C (native fetch commit P) x h t.
Proof.
  rewrite <- (paths_exact fetch commit default C P), forward_exact.
  unfold exec. split; intros (s & Hs & Hr); exists s; split;
    [assumption|now apply split_run in Hr|assumption|now apply split_run].
Qed.
End CompiledSegments.

Print Assumptions heads_unique.
Print Assumptions partition.
Print Assumptions maximal.
Print Assumptions jump_excluded.
Print Assumptions target_starts.
Print Assumptions normalized_chunks.
Print Assumptions chunk_unique.
Print Assumptions jump_alone.
Print Assumptions block_membership.
Print Assumptions segmented_exact.
