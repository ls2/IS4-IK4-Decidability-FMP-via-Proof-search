(** * Kruskal's Theorem for proper layers (Lemma 5.4)

  Homomorphisms between proper layers need not be injective, so we do not need
  the full strength of Kruskal's Theorem, and there is a short constructive
  proof.  Instead of "every infinite sequence has i < j with K_i ⊑ K_j" we show
  the (constructively stronger) statement that the process of adding a layer
  that is not above any previous one is well-founded. *)
From Stdlib Require List.
From mathcomp Require Import all_ssreflect.
From IS4 Require Import Syntax Layers.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** ** Well-quasi-orders *)
Section WQ.
Variables (T : Type) (le : T -> T -> Prop).

Inductive wq (X : T -> Prop) : Prop :=
  Wq : (forall x, X x -> wq (fun y => X y /\ ~ le x y)) -> wq X.

(** Recursion into [Type]; this is what makes the main loop of the algorithm
  an executable function. *)
Section Rec.
Variable Q : (T -> Prop) -> Type.
Hypothesis H : forall X, (forall x, X x -> Q (fun y => X y /\ ~ le x y)) -> Q X.
Fixpoint wq_recT X (w : wq X) {struct w} : Q X :=
  H (fun x Xx => wq_recT (match w with Wq h => h x Xx end)).
End Rec.

Lemma wq_sub X : wq X -> forall Y : T -> Prop, (forall y, Y y -> X y) -> wq Y.
Proof.
elim=> {}X _ IH Y YX; constructor=> y Yy; apply: (IH y (YX _ Yy)) => z [/YX]; by split.
Qed.

Lemma wq_union X Y : wq X -> wq Y -> wq (fun x => X x \/ Y x).
Proof.
move=> wX; elim: wX Y => {}X HX IHX Y wY; elim: wY => {}Y HY IHY.
have wY : wq Y by constructor.
have wX : wq X by constructor.
constructor=> x [Xx|Yx].
  apply: (wq_sub (IHX x Xx _ wY)) => y [[?|?] ?]; by [left|right].
by apply: (wq_sub (IHY x Yx)) => y [[?|?] ?]; [left|right].
Qed.

Lemma wq_empty : wq (fun _ => False). Proof. by constructor. Qed.

Lemma wq_fin (I : finType) (X : I -> T -> Prop) :
  (forall i, wq (X i)) -> wq (fun x => exists i, X i x).
Proof.
move=> H; suff G (s : seq I) : wq (fun x => exists2 i, i \in s & X i x).
  by apply: (wq_sub (G (enum I))) => x [i Xi]; exists i; rewrite ?mem_enum.
elim: s => [|i s IH]; first by apply: wq_sub wq_empty _ _ => x [].
apply: (wq_sub (wq_union (H i) IH)) => x [j]; rewrite inE => /orP[/eqP->|js] ?; first by left.
by right; exists j.
Qed.
End WQ.

(** Quasi-embeddings reflect well-quasi-orders. *)
Lemma wq_rel (T U : Type) (le : T -> T -> Prop) (le' : U -> U -> Prop) (f : U -> T -> Prop)
    (X : T -> Prop) : wq le X -> forall Y : U -> Prop,
  (forall y, Y y -> exists2 p, X p & f y p) ->
  (forall y z p q, f y p -> f z q -> le p q -> le' y z) -> wq le' Y.
Proof.
elim=> {}X _ IH Y YX fle; constructor=> y /YX[p Xp fyp].
apply: (IH p Xp) => // z [/YX[q Xq fzq] n]; exists q => //; split=> // /(fle _ _ _ _ fyp fzq); exact: n.
Qed.

Section Trees.
Variable F : form.
Notation lay := (lay F).

(** A label in a layer *)
Record pt := Pt { pl : lay; pv : pl }.
Definition ple (p q : pt) : Prop := subt (pv p) (pv q).
Definition ptree (K : lay) := nice K /\ proper K.

(** The trees where every label has its formulas in [S], except that below
  (i.e. strictly ahead of) the cut everything is in [X]. *)
Inductive Tr (S : {set {set pf F}}) (X : pt -> Prop) : pt -> Prop :=
| TrX p : X p -> Tr S X p
| TrN K v : ptree K -> lb v \in S -> (forall w : K, R v w -> w != v -> Tr S X (Pt w)) ->
    Tr S X (@Pt K v).

Definition isptree (p : pt) := ptree (pl p).

Lemma wq_Tr n (S : {set {set pf F}}) : #|S| < n -> forall X : pt -> Prop,
  (forall p, X p -> isptree p) -> wq ple X -> wq ple (Tr S X).
Proof.
elim: n S => [S|n IHn S]; first by rewrite ltn0.
rewrite ltnS => ltS X XP wX; elim: wX XP => {}X wX IHX XP.
have {}wX : wq ple X by constructor.
have TP p : Tr S X p -> isptree p by case=> [q /XP|].
constructor=> t0 T0; elim: T0 => {t0} [p Xp|K v [nK pK] vS TK IHt].
  apply: (wq_sub (IHX p Xp _)) => [q [/XP]//|t [Tt]].
  elim: Tt => {t} [t Xt nt|K v [nK pK] vS _ IH nt]; first by apply: TrX.
  apply: TrN => // w vw ne; apply: IH => // le; apply: nt; exact: subt_behind nK vw le.
pose Y (i : {w : K | R v w && (w != v)}) t := Tr S X t /\ ~ ple (Pt (val i)) t.
have wY : wq ple (fun t => X t \/ exists i, Y i t).
  have wYi i : wq ple (Y i) by case: i => w h; case/andP: (h) => vw ne; exact: IHt w vw ne.
  exact: wq_union wX (wq_fin wYi).
have lt' : #|S :\ lb v| < n by apply: leq_trans ltS; rewrite (cardsD1 (lb v) S) vS add1n.
apply: (wq_sub (IHn _ lt' _ _ wY)) => [t [/XP//|[i [/TP]]]//|t [Tt]].
elim: Tt => {t} [t Xt nt|K' v' [nK' pK'] vS' TK' IH nt]; first by apply: TrX; left.
have [E|ne] := eqVneq (lb v') (lb v); last first.
  apply: TrN => //; first by rewrite !inE ne.
  by move=> w vw nw; apply: IH => // le; apply: nt; apply: subt_behind nK' vw le.
apply: TrX; right.
have [/forallP H|/forallPn[w]] := boolP [forall w, (R v w && (w != v)) ==> subt w v'].
  case: nt; apply/(subt_unfold _ _ nK pK nK'); exists v'; split; [exact: nR|by rewrite E|].
  by move=> w vw nw; have := H w; rewrite vw nw.
rewrite negb_imply => /andP[h nw]; exists (exist _ w h); split; first exact: TrN.
exact/negP.
Qed.

Lemma kruskal_pt : wq ple isptree.
Proof.
have W : wq ple (Tr setT (fun _ => False)) by apply: (wq_Tr (leqnn _)) => //; apply: wq_empty.
apply: (wq_sub W).
move=> [K v] H; have [nK pK] : ptree K := H; clear H; have [n] := ubnP #|[set u | R v u]|; elim: n v => [v|n IH v]; first by rewrite ltn0.
rewrite ltnS => lt; apply: TrN; [by []|by rewrite inE|move=> w vw ne]; apply: IH; apply: leq_trans lt.
apply: proper_card; apply/properP; split.
  by apply/subsetP=> t; rewrite !inE => /(nT nK vw).
by exists v; rewrite !inE ?(nR nK) //; apply: contra ne => wv; apply/eqP/pK.
Qed.

(** Lemma 5.4 *)
Theorem kruskal : wq (fun K L : lay => hle K L) ptree.
Proof.
apply: (wq_rel (f := fun K p => pl p = K /\ forall x, R (pv p) x) kruskal_pt).
  by move=> K [nK pK]; have [r Hr] := nr nK; exists (Pt r).
move=> K L [K' v] [L' w] /= [<- Hv] [<- _] /subtP[h H]; apply/hleP; exists h; apply/homP.
by split=> [u|u u']; have [? _ ?] := H u (Hv u); auto.
Qed.

(** The classical formulation: no infinite sequence is bad. *)
Corollary kruskal_seq (K : nat -> lay) : (forall i, ptree (K i)) ->
  ~ (forall i j, i < j -> ~~ hle (K i) (K j)).
Proof.
move=> HK H; suff G X : wq (fun K L : lay => hle K L) X -> forall n, (forall m, n <= m -> X (K m)) -> False.
  exact: (G _ kruskal 0).
elim=> {}X _ IH n Xn; apply: (IH (K n) (Xn n (leqnn n)) n.+1) => m lt; split; first exact/Xn/ltnW.
exact/negP/H.
Qed.
End Trees.
