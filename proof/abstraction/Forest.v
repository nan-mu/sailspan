From Stdlib Require Import List Arith Lia.
From Sailspan.abstraction Require Import Execution Locals.
Import ListNotations.

(* An index contains the complete sequence of visited sites and selected
   directions. Values and choice witnesses live in the relation at this
   index. Equal targets do not identify different branch directions. *)
Definition key (K : signature) := (site K * option (direction K))%type.
Definition mark {K} (f : frame K) : key K := (origin f, chosen f).
Definition route {K} (h : list (frame K)) := map mark h.

Lemma route_snoc {K} (h : list (frame K)) f :
  route (h ++ [f]) = route h ++ [mark f].
Proof. unfold route. now rewrite map_app. Qed.

Section Sharing.
Context {K : signature} (C : contract K) (R : relation K) (x : input K).

(* A prefix table stores only the current states at each index. Edges
   relate those states to their successors. Neither carries a copy of
   the full sequence of earlier stores. *)
Inductive cell : list (key K) -> state K -> Prop :=
| base s : root C x s -> cell [] s
| push k f : cell k (source f) -> R x f ->
    cell (k ++ [mark f]) (after f).

Definition arc k f := cell k (source f) /\ R x f.

(* Reading the table joins the edge to its exact source. In particular
   the same original input and world must survive the join. *)
Inductive replay : list (key K) -> list (frame K) -> state K -> Prop :=
| begin_path s : root C x s -> replay [] [] s
| follow k h f : replay k h (source f) -> arc k f ->
    replay (k ++ [mark f]) (h ++ [f]) (after f).

Lemma replay_cell k h t : replay k h t -> cell k t.
Proof.
  intros H. induction H.
  - now constructor.
  - apply push; [assumption|]. exact (proj2 H0).
Qed.

Theorem cell_realized k t : cell k t <-> exists h, replay k h t.
Proof.
  split.
  - intros H. induction H.
    + exists []. now constructor.
    + destruct IHcell as (h & Hr). exists (h ++ [f]).
      apply follow; [assumption|]. now split.
  - intros (h & Hr). now apply replay_cell with h.
Qed.

Theorem replay_exact k h t :
  replay k h t <-> row C R x h t /\ route h = k.
Proof.
  split.
  - intros H. induction H.
    + split; [now constructor|reflexivity].
    + destruct IHreplay as [Hr <-]. split.
      * apply extend; [assumption|exact (proj2 H0)].
      * apply route_snoc.
  - intros [Hr <-]. induction Hr.
    + now constructor.
    + rewrite route_snoc. apply follow; [assumption|].
      split; [eapply replay_cell; eassumption|assumption].
Qed.

Theorem prefix_cell k tail t :
  cell (k ++ tail) t -> exists s, cell k s.
Proof.
  intros H. apply cell_realized in H as (h & Hr).
  apply replay_exact in Hr as (Hr & He).
  apply forward_exact in Hr as (s & Hs & Hrun).
  set (n := length k).
  rewrite <- (firstn_skipn n h) in Hrun.
  apply run_append in Hrun as (m & Hp & _). exists m.
  apply cell_realized. exists (firstn n h). apply replay_exact. split.
  - apply forward_exact. now exists s.
  - unfold route in *. rewrite <- firstn_map, He. unfold n.
    now rewrite firstn_app, Nat.sub_diag, firstn_all, app_nil_r.
Qed.

(* The source graph can have arbitrary back edges. No nonempty sequence
   of extensions of a prefix points back to that same prefix. *)
Lemma strict_extension (k tail : list (key K)) :
  tail <> [] -> length k < length (k ++ tail).
Proof. rewrite length_app. destruct tail; simpl; [congruence|lia]. Qed.
End Sharing.

(* An occurrence has a separate final reference, even when other leaves
   continue through the corresponding table entry. *)
Record leaf (K : signature) := Leaf {
  stem : list (key K);
  last_key : key K
}.
Arguments Leaf {K}.
Arguments stem {K}.
Arguments last_key {K}.

Definition address {K} (r : leaf K) := stem r ++ [last_key r].

Lemma address_injective {K} (r r' : leaf K) :
  address r = address r' -> r = r'.
Proof.
  destruct r, r'. unfold address. simpl. intros H.
  apply app_inj_tail in H as [-> ->]. reflexivity.
Qed.

Section Query.
Context {K : signature} (C : contract K) (R : relation K) (x : input K).
Variable target : site K -> observation K -> Prop.

(* A query reads only the existing arcs. The last operation is selected
   at its own prefix, without any hypothesis on a later state. *)
Definition query (r : leaf K) h t o :=
  exists p f,
    replay C R x (stem r) p (source f) /\
    arc C R x (stem r) f /\ last_key r = mark f /\
    h = p ++ [f] /\ t = after f /\
    observe C x f = Some o /\ target (origin f) o.

(* Independent occurrence criterion in the original small-step semantics. *)
Definition occurs h t o :=
  exec C R x h t /\
  exists p f, h = p ++ [f] /\ observe C x f = Some o /\ target (origin f) o.

Theorem query_exact r h t o :
  query r h t o <-> occurs h t o /\ route h = address r.
Proof.
  split.
  - intros (p & f & Hp & [_ Hf] & Hkey & -> & -> & Ho & Htarget).
    apply replay_exact in Hp as [Hr He]. split.
    + split.
      * apply exec_snoc. apply forward_exact in Hr. auto.
      * now exists p, f.
    + unfold address. now rewrite route_snoc, He, Hkey.
  - intros [[Hr (p & f & -> & Ho & Htarget)] He].
    apply exec_snoc in Hr as (Hp & Hf & ->).
    unfold address in He. rewrite route_snoc in He.
    apply app_inj_tail in He as [Hstem Hkey].
    assert (Hreplay : replay C R x (stem r) p (source f)).
    { apply replay_exact. split; [now apply forward_exact|assumption]. }
    exists p, f. split; [assumption|]. split.
    + split; [eapply replay_cell; eassumption|assumption].
    + auto.
Qed.

(* A leaf groups alternatives at the same occurrence, retaining all the
   payloads [h,t,o]. Uniqueness is for its reference, never its value. *)
Theorem leaf_bijection k :
  (exists h t o, occurs h t o /\ route h = k) <->
  exists! r, address r = k /\ exists h t o, query r h t o.
Proof.
  split.
  - intros (h & t & o & Hocc & <-).
    destruct Hocc as [Hrun (p & f & -> & Ho & Htarget)].
    exists (Leaf (route p) (mark f)). split.
    + split; [symmetry; apply route_snoc|]. exists (p ++ [f]), t, o.
      apply query_exact. split; [|apply route_snoc].
      split; [assumption|now exists p, f].
    + intros r [Hr _]. apply address_injective. rewrite Hr. symmetry. apply route_snoc.
  - intros (r & [He (h & t & o & Hq)] & _). exists h, t, o.
    apply query_exact in Hq as [Hocc Hr]. now rewrite <- He.
Qed.

Theorem query_uses_prefix r h t o k suffix :
  query r h t o -> address r = k ++ suffix -> exists s, cell C R x k s.
Proof.
  intros Hq He. apply query_exact in Hq as [[Hr _] Hroute].
  apply (prefix_cell C R x k suffix t). apply cell_realized. exists h.
  apply replay_exact. split; [now apply forward_exact|congruence].
Qed.
End Query.

(* Connecting the compiler to the shared table and to native occurrences. *)
Section Compiled.
Context {K : signature} {L V W D : Type}
  (fetch : store K -> L -> V) (commit : store K -> D -> store K)
  (default : V) (C : contract K) (P : @program K L V W D) (x : input K).
Let E := interpret fetch commit default (compile P).
Let N := native fetch commit P.

Theorem sharing_exact k h t :
  replay C E x k h t <-> exec C N x h t /\ route h = k.
Proof. unfold E, N. now rewrite replay_exact, paths_exact. Qed.

Theorem compiled_query_exact target r h t o :
  query C E x target r h t o <->
  occurs C N x target h t o /\ route h = address r.
Proof.
  rewrite query_exact. unfold occurs, E, N.
  now rewrite <- (forward_exact C (interpret fetch commit default (compile P)) x h t), paths_exact.
Qed.
End Compiled.

Print Assumptions replay_exact.
Print Assumptions leaf_bijection.
Print Assumptions query_uses_prefix.
Print Assumptions sharing_exact.
Print Assumptions compiled_query_exact.
