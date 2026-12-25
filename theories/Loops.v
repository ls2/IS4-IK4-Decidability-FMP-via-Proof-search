(** * Learned layers, the relation ⪯_P, the Copy Lemma, folding
    (Sections 3.3 - 3.6) *)
From Stdlib Require List.
From mathcomp Require Import all_ssreflect.
From IS4 Require Import Syntax Layers.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section Loops.
Variable F : form.
Notation lay := (lay F).

(** The formulas that a label passes on to the labels ahead (Remark 3.6):
  input boxes and output diamonds. *)
Definition passes (A : form) := match A with Box _ | Dia _ => true | _ => false end.
Definition pasb (A : form) := if A is Box _ then inp else out.

Lemma alts_pass (T : Type) (x y : T) b A :
  alts x y b A = if passes A && (b == pasb A) then alts y y b A else alts x x b A.
Proof. by case: b A => -[]. Qed.

Lemma alts_has (T T' : finType) (l : T -> {set pf F}) (l' : T' -> {set pf F}) x y x' y' b A :
  l x = l' x' -> l y = l' y' ->
  has (altin l) (alts x y b A) = has (altin l') (alts x' y' b A).
Proof. by move=> E1 E2; case: b A => -[|a|A B|A B|A B|A|A]; rewrite /altin /= ?E1 ?E2. Qed.

Section P.
Variable P : seq lay.

(** Definition 3.20 *)
Definition blocked (L : lay) : bool := axiomatic L || has (fun K => hle K L) P.

Lemma hasIn (T : Type) (p : pred T) s : has p s <-> exists2 x, List.In x s & p x.
Proof.
elim: s => /= [|a s IH]; first by split=> // -[].
split=> [/orP[?|/IH[x ? ?]]|[x [<-|xs] px]]; [by exists a; [left|]|by exists x; [right|]|by rewrite px|].
by apply/orP; right; apply/IH; exists x.
Qed.

Lemma blocked_hom (K L : lay) (h : K -> L) : hom h -> blocked K -> blocked L.
Proof.
move=> H /orP[/axiomaticP[x Hx]|/hasIn[K' KP HK]]; apply/orP; [left|right].
  have /homP[h1 _] := H; apply/axiomaticP; exists (h x).
  by case: Hx => [|[A [? ?]]]; [left|right; exists A]; try split; apply: hasfS (h1 x) _.
by apply/hasIn; exists K' => //; apply: hle_trans HK _; apply/hleP; exists h.
Qed.

(** X_P, the set of all labels of the learned layers *)
Fixpoint XPl (Q : seq lay) : finType :=
  if Q is K :: Q' then (K + XPl Q')%type else void.
Definition XP := XPl P.

(** T(v) can be found ahead of [x], for a label [v] of a learned layer *)
Fixpoint xsub (L : lay) (x : L) (Q : seq lay) : XPl Q -> bool :=
  match Q with
  | [::] => fun _ => false
  | K :: Q' => fun v => match v with inl v => subt v x | inr v => xsub x v end
  end.

(** Definition 3.21.  [Phi x] collects what is relevant at [x]:
  the formulas that are passed on, and the trees of learned layers that cannot
  be found ahead of [x]. *)
Definition Phi (L : lay) (x : L) : {set sform F + XP} :=
  [set s | match s with
           | inl a => passes (val a) && lab x (pasb (val a)) (val a)
           | inr v => ~~ xsub x v
           end].
Definition leP (L M : lay) (x : L) (y : M) := Phi x \subset Phi y.

Lemma xsubP (L M : lay) (x : L) (y : M) Q :
  (forall v : XPl Q, xsub y v -> xsub x v) <->
  (forall K, List.In K Q -> forall v : K, subt v y -> subt v x).
Proof.
elim: Q => [|K Q IH] /=; first by split=> // _ [].
split=> [H K' [<-|KQ] v|H [v|v]].
- exact: (H (inl v)).
- by apply: (proj1 IH) KQ v => w; apply: (H (inr w)).
- by apply: H; left.
- by apply: (proj2 IH) => K' KQ; apply: H; right.
Qed.

(** (P1) and (P2) *)
Lemma lePP (L M : lay) (x : L) (y : M) : leP x y <->
  (forall A, passes A -> lab x (pasb A) A -> lab y (pasb A) A) /\
  (forall K, List.In K P -> forall v : K, subt v y -> subt v x).
Proof.
split=> [/subsetP H|[H1 H2]]; first split.
- move=> A pA h; have [s E] := sformP (hasf_sub h).
  by have := H (inl s); rewrite !inE E pA h => /(_ isT).
- apply/xsubP=> v; have := H (inr v); rewrite !inE.
  by case: (xsub x v) => // /(_ isT)/negP.
apply/subsetP=> -[s|v]; rewrite !inE; first by case/andP=> pA /(H1 _ pA) ->; rewrite pA.
by apply: contra; move: v; apply/xsubP.
Qed.

Lemma leP_trans (L M N : lay) (x : L) (y : M) (z : N) : leP x y -> leP y z -> leP x z.
Proof. exact: subset_trans. Qed.
Lemma leP_refl (L : lay) (x : L) : leP x x. Proof. exact: subxx. Qed.

(** Lemma 3.22(a) *)
Lemma leP_R (L : lay) (x y : L) : nice L -> ss L -> R x y -> leP x y.
Proof.
move=> nL /ssfP sL xy; apply/lePP; split=> [A pA h|K _ v]; last exact: subt_behind.
have := sL _ _ _ _ h xy; case: A pA {h} => //= A _; rewrite orbF /altin /= => /and3P[]//.
Qed.

Hypothesis Pn : forall K, List.In K P -> nice K /\ proper K.

Lemma subt_hle (K L : lay) (r : K) : (forall x, R r x) ->
  hle K L <-> exists x : L, subt r x.
Proof.
move=> Hr; split=> [/hleP[h /homP[h1 h2]]|[x /subtP[h H]]].
  by exists (h r); apply/subtP; exists h => u _; split=> //; [apply/h2|move=> w /h2].
by apply/hleP; exists h; apply/homP; split=> [u|u v uv]; have [? ? ?] := H u (Hr u); auto.
Qed.

(** Lemma 3.23 *)
Section Copy.
Variables (L M : lay) (m : L -> M).
Hypotheses (nL0 : nice L) (nM : nice M) (sM : ss M).
Hypothesis C1 : forall x, lb x = lb (m x).
Hypothesis C2 : forall x y, R x y -> leP (m x) (m y).

Lemma copy_tree (K : lay) (v : K) (x : L) : List.In K P -> subt v x -> subt v (m x).
Proof.
move=> KP; have [nK pK] := Pn KP.
have [n] := ubnP #|[set u | R v u]|; elim: n v x => // n IH v x; rewrite ltnS => lt.
case/(subt_unfold _ _ nK pK nL0)=> y [xy ly H].
have /lePP[_ /(_ K KP v)] := C2 xy; apply.
apply/(subt_unfold _ _ nK pK nM); exists (m y); split; [exact: nR|by rewrite -C1|].
move=> w vw ne; apply: IH _ _ _ (H w vw ne); apply: leq_trans lt; apply: proper_card; apply/properP; split.
  by apply/subsetP=> t; rewrite !inE => /(nT nK vw).
by exists v; rewrite !inE ?(nR nK) //; apply: contra ne => wv; apply/eqP/pK.
Qed.

Lemma copy_ss : ss L.
Proof.
apply/ssfP=> x y b A h xy; have h' : lab (m x) b A by rewrite /lab -C1.
rewrite alts_pass; case: ifP => [/andP[pA /eqP Eb]|_].
  have [/(_ A pA) H _] := proj1 (lePP _ _) (C2 xy); rewrite Eb in h' *.
  rewrite (alts_has _ _ (C1 y) (C1 y)); exact: (ssfP _ _ sM) (H h') (nR nM _).
rewrite (alts_has _ _ (C1 x) (C1 x)); exact: (ssfP _ _ sM) h' (nR nM _).
Qed.

Lemma copy_open : ~~ blocked M -> ~~ blocked L.
Proof.
apply: contra => /orP[/axiomaticP[x H]|/hasIn[K KP HK]]; apply/orP; [left|right].
  by apply/axiomaticP; exists (m x); rewrite /lab -C1.
apply/hasIn; exists K => //; have [nK _] := Pn KP; have [r Hr] := nr nK.
by have [x /(copy_tree KP) ?] := proj1 (subt_hle _ Hr) HK; apply/(subt_hle _ Hr); exists (m x).
Qed.
End Copy.

(** The layers that the search visits *)
Definition good (L : lay) := [/\ nice L, ss L & ~~ blocked L].

(** ** Folding (Definition 3.24) *)
Definition loopr (L : lay) (x y : L) : rel L := fun u v => R u v || (R u y && R x v).
Definition loop (L : lay) (x y : L) : lay := Lay (loopr x y) (@lb F L).
Definition canloop (L : lay) (x y : L) := [&& R x y, ~~ R y x & Phi x == Phi y].

Definition shrink (L : lay) (h : L -> L) : lay :=
  @Lay F {x : L | h x == x} (fun u v => R (val u) (val v)) (fun u => lb (val u)).
Definition canshrink (L : lay) (h : L -> L) :=
  [&& hom h, [forall x, h (h x) == h x] & [exists x, h x != x]].

Definition folded (L : lay) :=
  ~~ [exists x : L, exists y : L, canloop x y] && ~~ [exists h : {ffun L -> L}, canshrink h].

Lemma good_loop (L : lay) (x y : L) : good L -> canloop x y -> good (loop x y).
Proof.
move=> [nL0 sL oL] /and3P[xy _ /eqP E].
have nl : nice (loop x y).
  have [RR RT RL [r Rr]] := nL0; split.
  - by move=> u; rewrite /= /loopr RR.
  - move=> u v w /orP[uv|/andP[uy xv]] /orP[vw|/andP[vy xw]]; rewrite /= /loopr.
    + by rewrite (RT _ _ _ uv vw).
    + by rewrite (RT _ _ _ uv vy) xw orbT.
    + by rewrite uy (RT _ _ _ xv vw) orbT.
    + by rewrite uy xw orbT.
  - move=> u v w /orP[uw|/andP[uy xw]] /orP[vw|/andP[vy xw']]; rewrite /= /loopr.
    + by case/orP: (RL _ _ _ uw vw) => ->; rewrite ?orbT.
    + case/orP: (RL _ _ _ uw xw') => [ux|xu]; last by rewrite vy xu !orbT.
      by case/orP: (RL _ _ _ (RT _ _ _ ux xy) vy) => ->; rewrite ?orbT.
    + case/orP: (RL _ _ _ vw xw) => [vx|xv]; last by rewrite uy xv orbT.
      by case/orP: (RL _ _ _ uy (RT _ _ _ vx xy)) => ->; rewrite ?orbT.
    + by case/orP: (RL _ _ _ uy vy) => ->; rewrite ?orbT.
  - by exists r => u; rewrite /= /loopr Rr.
have C2 (u v : loop x y) : R u v -> leP (u : L) (v : L).
  case/orP=> [/(leP_R nL0 sL)//|/andP[/(leP_R nL0 sL) uy /(leP_R nL0 sL) xv]].
  by apply: subset_trans uy _; rewrite -E.
split=> //; first exact: (@copy_ss (loop x y) L id).
exact: (@copy_open (loop x y) L id).
Qed.

Lemma hom_loop (L : lay) (x y : L) : hom (id : L -> loop x y).
Proof. by apply/homP; split=> //= u v uv; rewrite /loopr uv. Qed.

Lemma shrink_nice (L : lay) (h : L -> L) : nice L -> hom h -> (forall x, h (h x) = h x) ->
  nice (shrink h).
Proof.
move=> [RR RT RL [r Rr]] /homP[_ h2] hh; split=> [u|u v w|u v w|] /=; [exact: RR|exact: RT|exact: RL|].
have hr : h (h r) == h r by apply/eqP.
by exists (exist _ (h r) hr) => -[u /= /eqP <-]; apply/h2.
Qed.

Lemma hom_val (L : lay) (h : L -> L) : hom (val : shrink h -> L).
Proof. exact/homP. Qed.

Lemma good_shrink (L : lay) (h : {ffun L -> L}) : good L -> canshrink h -> good (shrink h).
Proof.
move=> [nL0 sL oL] /and3P[Hh /forallP hh _]; split.
- by apply: shrink_nice => // x; apply/eqP.
- apply/ssfP=> x y b A /= hx xy; rewrite (alts_has (l' := @lb F L) (x' := val x) (y' := val y)) //.
  exact: (ssfP _ _ sL).
- by apply: contra oL; apply: blocked_hom (hom_val h).
Qed.

Lemma hom_shrink (L : lay) (h : {ffun L -> L}) : canshrink h -> hle L (shrink h).
Proof.
case/and3P=> /homP[h1 h2] /forallP hh _; apply/hleP.
by exists (fun x => exist _ (h x) (hh x)); apply/homP.
Qed.

(** Lemma 3.25 *)
Definition foldspec (L L' : lay) := [/\ good L', folded L' & hle L L'].

Theorem fold_ex (L : lay) : good L -> {L' : lay | foldspec L L'}.
Proof.
have [n] := ubnP #|L|; elim: n L => // n IHn L ltn.
have [m] := ubnP #|[set p : L * L | ~~ R p.1 p.2]|.
elim: m L ltn => // m IHm L ltn; rewrite ltnS => ltm gL.
have [/existsP/sigW[x /existsP/sigW[y Hc]]|nl] := boolP [exists x : L, exists y : L, canloop x y].
  have [|L' [? ? H]] := IHm (loop x y) ltn _ (good_loop gL Hc).
    apply: leq_trans ltm; apply: proper_card; apply/properP; split.
      by apply/subsetP=> p; rewrite !inE /= /loopr negb_or => /andP[].
    have [nL0 _ _] := gL; case/and3P: Hc => xy yx _; exists (y, x); rewrite !inE //= /loopr.
    by rewrite !(nR nL0) orbT.
  by exists L'; split=> //; apply: hle_trans H; apply/hleP; exists id; apply: hom_loop.
have [/existsP/sigW[h Hc]|ns] := boolP [exists h : {ffun L -> L}, canshrink h].
  have [|L' [? ? H]] := IHn (shrink h) _ (good_shrink gL Hc).
    rewrite ltnS in ltn; apply: leq_trans ltn; rewrite card_sig; case/and3P: Hc => _ _ /existsP[x hx].
    by apply: proper_card; apply/properP; split; [apply/subsetP|exists x; rewrite // inE].
  by exists L'; split=> //; apply: hle_trans H; apply: hom_shrink.
by exists L; split; rewrite /folded ?nl ?ns //; apply/hleP; exists id; apply: hom_id.
Qed.

End P.

(** A bigger P means more conditions *)
Lemma folded_cons (P : seq lay) K (L : lay) : folded P L -> folded (K :: P) L.
Proof.
case/andP=> n1 n2; apply/andP; split=> //; apply: contra n1 => /existsP[x /existsP[y]].
case/and3P=> xy yx /eqP E; apply/existsP; exists x; apply/existsP; exists y; rewrite /canloop xy yx /=.
have H (u v : L) : leP (K :: P) u v -> leP P u v.
  by move/lePP=> [h1 h2]; apply/lePP; split=> // K' KP; apply: h2; right.
by rewrite eqEsubset; apply/andP; split; apply: H; rewrite /leP E.
Qed.

End Loops.
