(** * Loops for IK4: the relation ◁_P, the Copy Lemma, folding (Section 9.2) *)
From Stdlib Require List.
From mathcomp Require Import all_ssreflect.
From IS4 Require Import Syntax Layers Loops K4Layers.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section Loops.
Variable F : form.
Notation lay := (lay F).

Lemma alts_pass (T : Type) (x y : T) b A :
  alts x y b A = if passes A && (b == pasb A) then alts y y b A else alts x x b A.
Proof. by case: b A => -[]. Qed.

Section P.
Variable P : seq lay.
Notation XP := (XP P).

(** There is a homomorphism from T(v) to T(x), respectively to T+(x), for a
  label [v] of a learned layer. *)
Fixpoint xsubt (L : lay) (x : L) (Q : seq lay) : XPl Q -> bool :=
  match Q with
  | [::] => fun _ => false
  | K :: Q' => fun v => match v with inl v => subt v x | inr v => xsubt x v end
  end.
Fixpoint xsubp (L : lay) (x : L) (Q : seq lay) : XPl Q -> bool :=
  match Q with
  | [::] => fun _ => false
  | K :: Q' => fun v => match v with inl v => subp v x | inr v => xsubp x v end
  end.

(** [Need x]: what a label must satisfy that is ahead of [x];
    [Have y]: what [y] satisfies. *)
Definition Need (L : lay) (x : L) : {set sform F + XP} :=
  [set s | match s with
           | inl a => passes (val a) && lab x (pasb (val a)) (val a)
           | inr v => ~~ xsubp x v
           end].
Definition body (A : form) := match A with Box B | Dia B => B | _ => A end.
Definition Have (L : lay) (x : L) : {set sform F + XP} :=
  [set s | match s with
           | inl a => [&& passes (val a), lab x (pasb (val a)) (val a) &
                       lab x (pasb (val a)) (body (val a))]
           | inr v => ~~ xsubt x v
           end].

(** Definition 9.3: "[y] can be ahead of [x]" *)
Definition leP (L M : lay) (x : L) (y : M) := Need x \subset Have y.

Lemma xsubP (L M : lay) (x : L) (y : M) Q :
  (forall v : XPl Q, xsubt y v -> xsubp x v) <->
  (forall K, List.In K Q -> forall v : K, subt v y -> subp v x).
Proof.
elim: Q => [|K Q IH] /=; first by split=> // _ [].
split=> [H K' [<-|KQ] v|H [v|v]].
- exact: (H (inl v)).
- by apply: (proj1 IH) KQ v => w; apply: (H (inr w)).
- by apply: H; left.
- by apply: (proj2 IH) => K' KQ; apply: H; right.
Qed.

(** (P1+) and (P2+) *)
Lemma lePP (L M : lay) (x : L) (y : M) : leP x y <->
  (forall A, passes A -> lab x (pasb A) A -> lab y (pasb A) A /\ lab y (pasb A) (body A)) /\
  (forall K, List.In K P -> forall v : K, subt v y -> subp v x).
Proof.
split=> [/subsetP H|[H1 H2]]; first split.
- move=> A pA h; have [s E] := sformP (hasf_sub h).
  by have := H (inl s); rewrite !inE E pA h => /(_ isT)/and3P[_ -> ->].
- apply/xsubP=> v; have := H (inr v); rewrite !inE.
  by case: (xsubp x v) => // /(_ isT)/negP.
apply/subsetP=> -[s|v]; rewrite !inE; first by case/andP=> pA /(H1 _ pA)[-> ->]; rewrite pA.
by apply: contra; move: v; apply/xsubP.
Qed.

Lemma Have_Need (L : lay) (x : L) : Have x \subset Need x.
Proof.
apply/subsetP=> -[s|v]; rewrite !inE; first by case/and3P=> -> ->.
apply: contra; elim: P v => //= K Q IH [v|v]; [exact: subp_subt|exact: IH].
Qed.

(** Lemma 9.5(b) *)
Lemma leP_trans (L M N : lay) (x : L) (y : M) (z : N) : leP x y -> leP y z -> leP x z.
Proof. by move=> xy yz; apply: subset_trans xy (subset_trans (Have_Need y) yz). Qed.

(** Lemma 9.5(a) *)
Lemma leP_R (L : lay) (x y : L) : nice L -> ss L -> R x y -> leP x y.
Proof.
move=> nL /ssfP sL xy; apply/lePP; split=> [A pA h|K _ v]; last exact: subt_subp.
have := sL _ y _ _ h; rewrite /rr pA eqxx => /(_ xy).
by case: A pA {h} => //= A _; rewrite orbF /altin /= => /and3P[].
Qed.

Hypothesis Pn : forall K, List.In K P -> nice K /\ proper K.

Lemma sat_hle (K L : lay) (r : K) : nice K -> proper K -> nice L -> (forall x, re r x) ->
  hle K L <-> exists x : L, sat r x.
Proof.
move=> nK pK nL Hr; split=> [/hleP[h /homP[h1 h2]]|[x /(conj (re_refl x)) [xx sx]]].
  exists (h r); split=> // w rw; apply/subqP; exists h => u wu.
  by split=> // [|t /h2//]; apply: h2; apply: (reT2 nK rw wu).
have /subqP[h H] : subt r x by apply/(subt_unfold nK pK nL); exists x.
by apply/hleP; exists h; apply/homP; split=> [u|u v uv]; have [? ? ?] := H u (Hr u); auto.
Qed.

(** Lemma 9.6 *)
Section Copy.
Variables (L M : lay) (m : L -> M).
Hypotheses (nL0 : nice L) (nM : nice M) (sM : ss M).
Hypothesis C1 : forall x, lb x = lb (m x).
Hypothesis C2 : forall x y, R x y -> leP (m x) (m y).

Lemma copy_tree (K : lay) (v : K) (x : L) : List.In K P -> sat v x -> sat v (m x).
Proof.
move=> KP; have [nK pK] := Pn KP.
have [n] := ubnP #|[set u | R v u]|; elim: n v x => // n IH v x; rewrite ltnS => lt.
case=> ly H; split; first by rewrite -C1.
move=> w vw; have /(subp_unfold nK pK nL0)[y xy sy] := H w vw.
have /lePP[_ /(_ K KP w)] := C2 xy; apply.
apply/(subt_unfold nK pK nM); exists (m y); first exact: re_refl.
apply: IH sy; apply: leq_trans lt; apply: proper_card; apply/properP; split.
  by apply/subsetP=> t; rewrite !inE => /(nT nK vw).
by exists w; rewrite !inE ?(negbTE (pK _)).
Qed.

Lemma copy_ss : ss L.
Proof.
apply/ssfP=> x y b A h; have h' : lab (m x) b A by rewrite /lab -C1.
rewrite /rr; case: ifP => [/andP[pA /eqP Eb] xy|np /eqP <-]; last first.
  rewrite (alts_has _ _ (C1 x) (C1 x)); apply: (ssfP _ _ sM) h' _; by rewrite /rr np.
have [/(_ A pA) H _] := proj1 (lePP _ _) (C2 xy); rewrite Eb in h' *.
have [h1 h2] := H h'; rewrite /lab -!C1 in h1 h2.
by move: h1 h2; case: A pA {h h' Eb H} => //= A _ h1 h2; rewrite /altin /= h1 h2.
Qed.

Lemma copy_open : ~~ blocked P M -> ~~ blocked P L.
Proof.
apply: contra => /orP[/axiomaticP[x H]|/hasIn[K KP HK]]; apply/orP; [left|right].
  by apply/axiomaticP; exists (m x); rewrite /lab -C1.
apply/hasIn; exists K => //; have [nK pK] := Pn KP; have [r Hr] := nr nK.
have [x /(copy_tree KP) ?] := proj1 (sat_hle nK pK nL0 Hr) HK.
by apply/(sat_hle nK pK nM Hr); exists (m x).
Qed.
End Copy.

Definition good (L : lay) := [/\ nice L, ss L & ~~ blocked P L].

(** ** Folding (Definition 9.4) *)
Definition loopr (L : lay) (x y : L) : rel L := fun u v => R u v || (re u y && re x v).
Definition loop (L : lay) (x y : L) : lay := Lay (loopr x y) (@lb F L).
Definition canloop (L : lay) (x y : L) := [&& R x y, ~~ R y x & leP y x].

Definition folded (L : lay) :=
  ~~ [exists x : L, exists y : L, canloop x y] && ~~ [exists h : {ffun L -> L}, canshrink h].

Lemma good_loop (L : lay) (x y : L) : good L -> canloop x y -> good (loop x y).
Proof.
move=> [nL0 sL oL] /and3P[xy _ E].
have RT := nT nL0; have re3 := @reT _ _ _ _ _ nL0.
have nl : nice (loop x y).
  split.
  - move=> u v w /orP[uv|/andP[uy xv]] /orP[vw|/andP[vy xw]]; rewrite /= /loopr.
    + by rewrite (RT _ _ _ uv vw).
    + by rewrite (re3 _ _ _ (reR uv) vy) xw orbT.
    + by rewrite uy (re3 _ _ _ xv (reR vw)) orbT.
    + by rewrite uy xw orbT.
  - have main (u v w : L) : re u w -> re v w -> re (L := loop x y) u v || R (l := loop x y) v u.
      move=> uw vw; case/orP: (nLe nL0 uw vw) => [/orP[/eqP->|uv]|vu]; rewrite /re /= /loopr ?eqxx //.
        by rewrite uv orbT.
      by rewrite vu !orbT.
    have both (u v : L) : re u y -> re v y -> re (L := loop x y) u v || R (l := loop x y) v u.
      exact: main.
    move=> u v w /orP[uw|/andP[uy xw]] /orP[vw|/andP[vy xw']].
    + exact: main (reR uw) (reR vw).
    + case/orP: (nLe nL0 (reR uw) xw') => [ux|xu].
        exact: both (re3 _ _ _ ux (reR xy)) vy.
      by rewrite /re /= /loopr vy (reR xu) !orbT.
    + case/orP: (nLe nL0 (reR vw) xw) => [vx|xv].
        exact: both uy (re3 _ _ _ vx (reR xy)).
      by rewrite /re /= /loopr uy (reR xv) !orbT.
    + exact: both.
  - have [r Hr] := nr nL0; exists r => u; have := Hr u; rewrite /re /= /loopr.
    by case/orP=> ->; rewrite ?orbT.
have C2 (u v : loop x y) : R u v -> leP (u : L) (v : L).
  have pr (a b : L) : re a b -> a = b \/ leP a b.
    by case/orP=> [/eqP|/(leP_R nL0 sL)]; [left|right].
  case/orP=> [/(leP_R nL0 sL)//|/andP[/pr uy /pr xv]].
  have uvx : leP (u : L) x by case: uy => [->//|uy]; apply: leP_trans uy E.
  by case: xv => [<-//|]; apply: leP_trans.
split=> //; first exact: (@copy_ss (loop x y) L id).
exact: (@copy_open (loop x y) L id).
Qed.

Lemma hom_loop (L : lay) (x y : L) : hom (id : L -> loop x y).
Proof. by apply/homP; split=> //= u v uv; rewrite /loopr uv. Qed.

Lemma shrink_nice (L : lay) (h : L -> L) : nice L -> hom h -> (forall x, h (h x) = h x) ->
  nice (shrink h).
Proof.
move=> [RT RL [r Rr]] /homP[_ h2] hh; split=> [u v w|u v w|] /=; [exact: RT|exact: RL|].
have hr : h (h r) == h r by apply/eqP.
exists (exist _ (h r) hr) => -[u hu]; rewrite /re -val_eqE /=.
by rewrite -{1 2}(eqP hu); case/orP: (Rr u) => [/eqP->|/h2->]; rewrite ?eqxx ?orbT.
Qed.

Lemma good_shrink (L : lay) (h : {ffun L -> L}) : good L -> canshrink h -> good (shrink h).
Proof.
move=> [nL0 sL oL] /and3P[Hh /forallP hh _]; split.
- by apply: shrink_nice => // x; apply/eqP.
- apply/ssfP=> x y b A /= hx xy; rewrite (alts_has (l' := @lb F L) (x' := val x) (y' := val y)) //.
  by apply: (ssfP _ _ sL) => //; move: xy; rewrite /rr; case: ifP.
- by apply: contra oL; apply: blocked_hom (hom_val h).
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
    case/and3P: Hc => xy yx _; exists (y, x); rewrite !inE //= /loopr.
    by rewrite !re_refl orbT.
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
case/and3P=> xy yx E; apply/existsP; exists x; apply/existsP; exists y; rewrite /canloop xy yx /=.
move/lePP: E => [h1 h2]; apply/lePP; split=> // K' KP; apply: h2; by right.
Qed.

End Loops.
