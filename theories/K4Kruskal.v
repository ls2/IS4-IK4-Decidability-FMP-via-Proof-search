(** * Kruskal's Theorem for layers with irreflexive labels (Theorem 9.10)

  As in [Kruskal.v], but now the homomorphisms are strict: if [w] is ahead of
  [v], then the image of [w] is strictly ahead of the image of [v]. *)
From Stdlib Require List.
From mathcomp Require Import all_ssreflect.
From IS4 Require Import Syntax Layers Kruskal K4Layers.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section Trees.
Variable F : form.
Notation lay := (lay F).
Notation pt := (pt F).

Definition ple (p q : pt) : Prop := subt (pv p) (pv q).
Definition ptree (K : lay) := nice K /\ proper K.
Definition isptree (p : pt) := ptree (pl p).

Lemma ple_behind p (K : lay) (v w : K) : nice K -> R v w -> ple p (Pt w) -> ple p (Pt v).
Proof. by move=> nK vw h; apply: subp_subt; apply: subt_subp h. Qed.

(** The trees where everything strictly ahead of the root is in [Y] *)
Definition above (Y : pt -> Prop) (t : pt) :=
  isptree t /\ forall w, R (pv t) w -> Y (Pt w).

Lemma not_sat (K L : lay) (v : K) (y : L) : lb v \subset lb y -> ~ sat v y ->
  exists2 w, R v w & ~ subp w y.
Proof.
move=> l n; have [/forallP H|/forallPn[w]] := boolP [forall w, R v w ==> subp w y].
  by case: n; split=> // w vw; have := H w; rewrite vw.
by rewrite negb_imply => /andP[? /negP ?]; exists w.
Qed.

Lemma wq_above Y : wq ple Y -> wq ple (above Y).
Proof.
move=> wY; suff H (l : {set pf F}) : wq ple (fun t => above Y t /\ lb (pv t) = l).
  by apply: (wq_sub (wq_fin H)) => t At; exists (lb (pv t)).
elim: wY => {}Y _ IH; constructor=> -[K v] [[[nK pK] /= Yv] lv].
pose Z (i : {w : K | R v w}) t := above (fun y => Y y /\ ~ ple (Pt (val i)) y) t /\ lb (pv t) = l.
have wZ i : wq ple (Z i) by case: i => w vw; exact: IH (Yv w vw).
apply: (wq_sub (wq_fin wZ)) => -[K' v'] [[[pt' /= Yv'] /= lv'] n]; have [nK' pK'] := pt'.
have ns : ~ sat v v'.
  by move=> s; apply: n; apply/(subt_unfold nK pK nK'); exists v'; first exact: re_refl.
have [|w vw nw] := not_sat _ ns; first by rewrite lv lv'.
exists (exist _ w vw); split=> //; split=> //= u vu; split; first exact: Yv'.
by move=> h; apply: nw; apply: subt_subp h.
Qed.

Inductive Tr (S : {set {set pf F}}) (X : pt -> Prop) : pt -> Prop :=
| TrX p : X p -> Tr S X p
| TrN K v : ptree K -> lb v \in S -> (forall w : K, R v w -> Tr S X (Pt w)) ->
    Tr S X (@Pt F K v).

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
  apply: TrN => // w vw; apply: IH => // le; apply: nt; exact: ple_behind nK vw le.
pose Y (i : {w : K | R v w}) t := Tr S X t /\ ~ ple (Pt (val i)) t.
have wY : wq ple (fun t => X t \/ exists i, Y i t).
  have wYi i : wq ple (Y i) by case: i => w h; exact: IHt w h.
  exact: wq_union wX (wq_fin wYi).
have lt' : #|S :\ lb v| < n by apply: leq_trans ltS; rewrite (cardsD1 (lb v) S) vS add1n.
apply: (wq_sub (IHn _ lt' _ _ (wq_union wY (wq_above wY)))) => [t [[/XP//|[i [/TP]]]//|[]//]|t [Tt]].
elim: Tt => {t} [t Xt nt|K' v' [nK' pK'] vS' TK' IH nt]; first by apply: TrX; left; left.
have [E|ne] := eqVneq (lb v') (lb v); last first.
  apply: TrN => //; first by rewrite !inE ne.
  by move=> w vw; apply: IH => // le; apply: nt; apply: ple_behind nK' vw le.
have ns : ~ sat v v'.
  by move=> s; apply: nt; apply/(subt_unfold nK pK nK'); exists v'; first exact: re_refl.
have [|w vw nw] := not_sat _ ns; first by rewrite E.
apply: TrX; right; split=> // u vu; right; exists (exist _ w vw); split; first exact: TK'.
by move=> h; apply: nw; apply: subt_subp h.
Qed.

Lemma kruskal_pt : wq ple isptree.
Proof.
have W : wq ple (Tr setT (fun _ => False)) by apply: (wq_Tr (leqnn _)) => //; apply: wq_empty.
apply: (wq_sub W).
move=> [K v] H; have [nK pK] : ptree K := H; clear H; have [n] := ubnP #|[set u | R v u]|; elim: n v => [v|n IH v]; first by rewrite ltn0.
rewrite ltnS => lt; apply: TrN; [by []|by rewrite inE|move=> w vw]; apply: IH; apply: leq_trans lt.
apply: proper_card; apply/properP; split.
  by apply/subsetP=> t; rewrite !inE => /(nT nK vw).
by exists w; rewrite !inE ?(negbTE (pK _)).
Qed.

Theorem kruskal : wq (fun K L : lay => hle K L) ptree.
Proof.
apply: (wq_rel (f := fun K p => pl p = K /\ forall x, re (pv p) x) kruskal_pt).
  by move=> K [nK pK]; have [r Hr] := nr nK; exists (Pt r).
move=> K L [K' v] [L' w] /= [<- Hv] [<- _] /subqP[h H]; apply/hleP; exists h; apply/homP.
by split=> [u|u u']; have [? _ ?] := H u (Hv u); auto.
Qed.
End Trees.
