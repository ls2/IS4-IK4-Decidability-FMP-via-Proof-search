(** * Happy sequents and countermodels (Section 2.4, Section 6) *)
From Stdlib Require List.
From mathcomp Require Import all_ssreflect.
From IS4 Require Import Syntax Semantics Layers Loops Premises Kruskal.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** ** The truth lemma

  [la w b A] says that the labelled formula [w:A] with polarity [b] occurs. The
  hypotheses are the conditions of Definition 2.19 and (mon). *)
Section Truth.
Variables (M : finmodel) (la : M -> bool -> form -> bool).
Record happy_lab : Prop := HappyLab {
  h_mon : forall w w' A, fle w w' -> la w inp A -> la w' inp A;
  h_atI : forall w a, la w inp (Atom a) -> fV w a;
  h_atO : forall w a, la w out (Atom a) -> ~~ fV w a;
  h_bot : forall w, ~~ la w inp Bot;
  h_andI : forall w A B, la w inp (And A B) -> la w inp A && la w inp B;
  h_andO : forall w A B, la w out (And A B) -> la w out A || la w out B;
  h_orI : forall w A B, la w inp (Or A B) -> la w inp A || la w inp B;
  h_orO : forall w A B, la w out (Or A B) -> la w out A && la w out B;
  h_impI : forall w A B, la w inp (Imp A B) -> la w out A || la w inp B;
  h_impO : forall w A B, la w out (Imp A B) -> exists2 w', fle w w' & la w' inp A && la w' out B;
  h_boxI : forall w u A, la w inp (Box A) -> fR w u -> la u inp A;
  h_boxO : forall w A, la w out (Box A) -> exists w' u, [/\ fle w w', fR w' u & la u out A];
  h_diaI : forall w A, la w inp (Dia A) -> exists2 u, fR w u & la u inp A;
  h_diaO : forall w u A, la w out (Dia A) -> fR w u -> la u out A }.

Lemma truth : happy_lab -> forall A (w : M),
  (la w inp A -> @forces M w A) /\ (la w out A -> ~ @forces M w A).
Proof.
case=> mon atI atO bot aI aO oI oO iI iO bI bO dI dO.
elim=> [|a|A IA B IB|A IA B IB|A IA B IB|A IA|A IA] w; split=> /=.
- by move/negP: (bot w).
- by move=> _ [].
- exact: atI.
- by move/atO/negP.
- by move/aI/andP=> [/(proj1 (IA w)) ? /(proj1 (IB w)) ?].
- by move/aO/orP=> [/(proj2 (IA w)) H|/(proj2 (IB w)) H] [].
- by move/oI/orP=> [/(proj1 (IA w)) ?|/(proj1 (IB w)) ?]; [left|right].
- by move/oO/andP=> [/(proj2 (IA w)) ? /(proj2 (IB w)) ?] [].
- move=> h w' L fA; case/orP: (iI _ _ _ (mon _ _ _ L h)) => [/(proj2 (IA w'))//|]; exact: (proj1 (IB w')).
- case/iO=> w' L /andP[/(proj1 (IA w')) a /(proj2 (IB w')) b] H; exact: b (H _ L a).
- move=> h w' u L Ru; apply: (proj1 (IA u)); exact: bI (mon _ _ _ L h) Ru.
- case/bO=> w' [u [L Ru /(proj2 (IA u)) n]] H; exact: n (H _ _ L Ru).
- by case/dI=> u Ru /(proj1 (IA u)) ?; exists u.
- by move=> h [u [Ru]]; apply: (proj2 (IA u)); exact: dO h Ru.
Qed.
End Truth.

(** ** Happy sequents (Definitions 2.18 - 2.22, Theorem 2.23) *)
Section Sequents.
Variable G : sequent.

Definition happy_formula (x : nat) (b : bool) (A : form) : Prop :=
  match b, A with
  | true, Atom _ => True
  | false, Atom a => Fm x inp (Atom a) \notin G
  | true, Bot => False
  | false, Bot => True
  | true, And A B => Fm x inp A \in G /\ Fm x inp B \in G
  | false, And A B => Fm x out A \in G \/ Fm x out B \in G
  | true, Or A B => Fm x inp A \in G \/ Fm x inp B \in G
  | false, Or A B => Fm x out A \in G /\ Fm x out B \in G
  | true, Imp A B => Fm x out A \in G \/ Fm x inp B \in G
  | false, Imp A B => exists y, [/\ LAt x y \in G, Fm y inp A \in G & Fm y out B \in G]
  | true, Box A => forall z, RAt x z \in G -> Fm z inp A \in G /\ Fm z inp (Box A) \in G
  | false, Box A => exists y z, [/\ LAt x y \in G, RAt y z \in G & Fm z out A \in G]
  | true, Dia A => exists y, RAt x y \in G /\ Fm y inp A \in G
  | false, Dia A => forall y, RAt x y \in G -> Fm y out A \in G /\ Fm y out (Dia A) \in G
  end.

Record struct_happy : Prop := StructHappy {
  sh_mon : forall x y A, LAt x y \in G -> Fm x inp A \in G -> Fm y inp A \in G;
  sh_fc : forall x y z, RAt x y \in G -> LAt x z \in G -> exists u, LAt y u \in G /\ RAt z u \in G;
  sh_bc : forall x y z, RAt x y \in G -> LAt y z \in G -> exists u, LAt x u \in G /\ RAt u z \in G;
  sh_ltr : forall x y z, LAt x y \in G -> LAt y z \in G -> LAt x z \in G;
  sh_lrf : forall x, x \in labels G -> LAt x x \in G;
  sh_Rtr : forall x y z, RAt x y \in G -> RAt y z \in G -> RAt x z \in G;
  sh_Rrf : forall x, x \in labels G -> RAt x x \in G }.

Definition happy : Prop :=
  struct_happy /\ forall x b A, Fm x b A \in G -> happy_formula x b A.

Hypothesis H : happy.
Let SH := proj1 H.
Definition slab : finType := seq_sub (labels G).

Lemma lab_mem i y : i \in G -> y \in item_labels i -> exists z : slab, val z = y.
Proof. by move=> iG yi; have h : y \in labels G by [apply/labelsP; exists i]; exists (SeqSub h). Qed.

(** The model of a happy sequent (Definition 2.18) *)
Definition seq_model : finmodel.
Proof.
refine (@FinModel slab (fun x y => RAt (val x) (val y) \in G) (fun x y => LAt (val x) (val y) \in G)
  (fun x a => Fm (val x) inp (Atom a) \in G) _ _ _ _ _).
- move=> x; apply: (sh_lrf SH); exact: valP.
- by move=> x y z; apply: (sh_ltr SH).
- move=> x y z xz xy; have [u [yu zu]] := sh_fc SH xy xz.
  have [u' E] := lab_mem yu (y := u) ltac:(by rewrite !inE eqxx orbT); by exists u'; rewrite E.
- move=> x y z xy yz; have [u [xu uz]] := sh_bc SH xy yz.
  have [u' E] := lab_mem xu (y := u) ltac:(by rewrite !inE eqxx orbT); by exists u'; rewrite E.
- by move=> x y a L; apply: (sh_mon SH).
Defined.

Theorem seq_model_is4 : is4_model seq_model.
Proof. by split=> [x|x y z]; [apply: (sh_Rrf SH); apply: valP|apply: (sh_Rtr SH)]. Qed.

(** Theorem 2.23 *)
Theorem happy_truth (x : seq_model) A :
  (Fm (val x) inp A \in G -> @forces seq_model x A) /\
  (Fm (val x) out A \in G -> ~ @forces seq_model x A).
Proof.
have HF := proj2 H.
have R2 x0 y : RAt x0 y \in G -> exists z : slab, val z = y.
  by move/lab_mem; apply; rewrite !inE eqxx orbT.
have L2 x0 y : LAt x0 y \in G -> exists z : slab, val z = y.
  by move/lab_mem; apply; rewrite !inE eqxx orbT.
apply: (@truth seq_model (fun x b A => Fm (val x) b A \in G)); split=> /=.
- by move=> w w' B; apply: (sh_mon SH).
- by [].
- by move=> w a /HF.
- by move=> w; apply/negP=> /HF.
- by move=> w B C /HF[-> ->].
- by move=> w B C /HF[]->; rewrite ?orbT.
- by move=> w B C /HF[]->; rewrite ?orbT.
- by move=> w B C /HF[-> ->].
- by move=> w B C /HF[]->; rewrite ?orbT.
- move=> w B C /HF[y [L h1 h2]]; have [z E] := L2 _ _ L; exists z; by rewrite E ?h1.
- by move=> w u B /HF h /h[].
- move=> w B /HF[y [z [L r h]]]; have [y' Ey] := L2 _ _ L; have [z' Ez] := R2 _ _ r.
  by exists y', z'; rewrite Ey Ez.
- move=> w B /HF[y [r h]]; have [y' Ey] := R2 _ _ r; by exists y'; rewrite Ey.
- by move=> w u B /HF h /h[].
Qed.
End Sequents.

(** ** Simulation of layers (Definition 3.29, Proposition 3.30) *)
Section Simulation.
Variable F : form.
Notation lay := (lay F).

Definition simb (L' L : lay) : bool := [exists S : {set L' * L},
  [&& S != set0, [forall p in S, lb p.1 == lb p.2],
     [forall p in S, forall y, R p.2 y ==> [exists y', R p.1 y' && ((y', y) \in S)]] &
     [forall p in S, forall y, R y p.2 ==> [exists y', R y' p.1 && ((y', y) \in S)]]]].

Lemma simbP (L' L : lay) : reflect (exists S : {set L' * L}, [/\ S != set0,
    forall x' x, (x', x) \in S -> lb x' = lb x,
    forall x' x y, (x', x) \in S -> R x y -> exists2 y', R x' y' & (y', y) \in S &
    forall x' x y, (x', x) \in S -> R y x -> exists2 y', R y' x' & (y', y) \in S]) (simb L' L).
Proof.
apply: (iffP existsP) => -[S].
  case/and4P=> S0 /forall_inP S1 /forall_inP S2 /forall_inP S3; exists S; split=> //.
  - by move=> x' x /S1/eqP.
  - move=> x' x y /S2/forallP/(_ y)/implyP h /h/existsP[y' /andP[? ?]]; by exists y'.
  - move=> x' x y /S3/forallP/(_ y)/implyP h /h/existsP[y' /andP[? ?]]; by exists y'.
case=> S0 S1 S2 S3; exists S; rewrite S0 /=; apply/and3P; split; apply/forall_inP=> -[x' x] h /=.
- by apply/eqP/S1.
- apply/forallP=> y; apply/implyP=> /(S2 _ _ _ h)[y' ? ?]; by apply/existsP; exists y'; apply/andP.
- apply/forallP=> y; apply/implyP=> /(S3 _ _ _ h)[y' ? ?]; by apply/existsP; exists y'; apply/andP.
Qed.

(** A simulation can be used as a future relation from [L] back to [L'] *)
Lemma sim_lifting (L' L : lay) : nice L -> simb L' L ->
  exists2 E : L -> L' -> bool, lifting E & forall x, exists2 x', E x x' & lb x = lb x'.
Proof.
move=> nI /simbP[S [/set0Pn[[x0' x0] h0] S1 S2 S3]]; exists (fun x x' => (x', x) \in S).
  split=> [x y A /S1 E|x y z xy h|x y z xy h]; first by rewrite /lab E.
    by have [y' ? ?] := S2 _ _ _ h xy; exists y'.
  by have [y' ? ?] := S3 _ _ _ h xy; exists y'.
have [r Hr] := nr nI; have [r' _ hr] := S3 _ _ _ h0 (Hr x0).
by move=> x; have [x' _ h] := S2 _ _ _ hr (Hr x); exists x'; rewrite ?(S1 _ _ h).
Qed.

(** ** Decidability of "x:C is happy because of L'" *)
Definition liftb (L L' : lay) (E : {set L * L'}) : bool :=
  [&& [forall p in E, inputs (lb p.1) \subset lb p.2],
      [forall p in E, forall y, R p.1 y ==> [exists u, ((y, u) \in E) && R p.2 u]] &
      [forall p in E, forall y, R y p.1 ==> [exists u, ((y, u) \in E) && R u p.2]]].

Lemma liftbP (L L' : lay) (E : {set L * L'}) :
  reflect (lifting (fun x y => (x, y) \in E)) (liftb E).
Proof.
apply: (iffP and3P) => [[/forall_inP H1 /forall_inP H2 /forall_inP H3]|[H1 H2 H3]]; split.
- by move=> x y A /H1 /= S h; apply: hasfS S _; rewrite hasf_inputs.
- move=> x y z xy /H2/forallP/(_ y); rewrite xy => /existsP[u /andP[? ?]]; by exists u.
- move=> x y z xy /H3/forallP/(_ x); rewrite xy => /existsP[u /andP[? ?]]; by exists u.
- apply/forall_inP=> -[x y] h; apply/subfP=> b A; rewrite hasf_inputs => /andP[->]; exact: H1 h.
- apply/forall_inP=> -[x z] h; apply/forallP=> y; apply/implyP=> /= xy.
  by have [u ? ?] := H2 _ _ _ xy h; apply/existsP; exists u; apply/andP.
- apply/forall_inP=> -[y z] h; apply/forallP=> x; apply/implyP=> /= xy.
  by have [u ? ?] := H3 _ _ _ xy h; apply/existsP; exists u; apply/andP.
Qed.

Lemma lifting_set (L L' : lay) (E : L -> L' -> bool) : lifting E ->
  liftb [set p | E p.1 p.2].
Proof.
case=> H1 H2 H3; apply/liftbP; split=> x y.
- by move=> A; rewrite inE; apply: H1.
- by move=> z xy; rewrite inE => /(H2 _ _ _ xy)[u ? ?]; exists u; rewrite ?inE.
- by move=> z xy; rewrite inE => /(H3 _ _ _ xy)[u ? ?]; exists u; rewrite ?inE.
Qed.

Definition servedb (L L' : lay) (E : {set L * L'}) (x : L) (C : form) : bool :=
  match C with
  | Box A => [exists p, exists q, [&& (x, p) \in E, R p q & lab q out A]]
  | Imp A B => [exists p, [&& (x, p) \in E, lab p inp A & lab p out B]]
  | _ => false
  end.
Definition servesb (L : lay) (x : L) (C : form) (L' : lay) : bool :=
  [exists E : {set L * L'}, liftb E && servedb E x C].

Lemma servesP (L : lay) (x : L) C (L' : lay) : reflect (serves x C L') (servesb x C L').
Proof.
apply: (iffP existsP) => [[E /andP[/liftbP l s]]|[E l s]].
  exists (fun x y => (x, y) \in E) => //; case: C s => //= [A B|A].
    by case/existsP=> p /and3P[? ? ?]; exists p.
  by case/existsP=> p /existsP[q /and3P[? ? ?]]; exists p, q.
exists [set p | E p.1 p.2]; rewrite lifting_set //=; case: C s => //= [A B [p [? ? ?]]|A [p [q [? ? ?]]]].
  by apply/existsP; exists p; rewrite inE; apply/and3P.
by apply/existsP; exists p; apply/existsP; exists q; rewrite inE; apply/and3P.
Qed.

(** ** The countermodel (Construction 6.1)

  The worlds are the labels of the layers in a finite list. We take
  [x <= y] iff some lifting relates [x] and [y].  This contains all the
  [<=]-atoms of the sequent G, and all the atoms that come from simulations. *)
Notation pt := (pt F).
Definition lep (p q : pt) : bool :=
  [exists E : {set pl p * pl q}, liftb E && ((pv p, pv q) \in E)].

Lemma lepP (p q : pt) : reflect (exists2 E : pl p -> pl q -> bool, lifting E & E (pv p) (pv q)) (lep p q).
Proof.
apply: (iffP existsP) => [[E /andP[/liftbP l e]]|[E l e]]; first by exists (fun x y => (x, y) \in E).
by exists [set p | E p.1 p.2]; rewrite lifting_set // inE.
Qed.

Lemma lep_refl p : lep p p.
Proof.
apply/lepP; exists (fun x y => y == x) => //; split=> [x y A /eqP->//|x y z xy /eqP->|x y z xy /eqP->].
  by exists y.
by exists x.
Qed.

Lemma lifting_comp (K L M : lay) (E1 : K -> L -> bool) (E2 : L -> M -> bool) :
  lifting E1 -> lifting E2 -> lifting (fun x z => [exists y, E1 x y && E2 y z]).
Proof.
move=> [a1 a2 a3] [b1 b2 b3]; split.
- by move=> x z A /existsP[y /andP[/a1 h /b1 h']] /h/h'.
- move=> x x' z xx /existsP[y /andP[e1 e2]]; have [y' e3 r] := a2 _ _ _ xx e1.
  have [z' e4 r'] := b2 _ _ _ r e2; exists z' => //; apply/existsP; exists y'; exact/andP.
- move=> x x' z xx /existsP[y /andP[e1 e2]]; have [y' e3 r] := a3 _ _ _ xx e1.
  have [z' e4 r'] := b3 _ _ _ r e2; exists z' => //; apply/existsP; exists y'; exact/andP.
Qed.

Lemma lep_trans p q s : lep p q -> lep q s -> lep p s.
Proof.
move=> /lepP[E1 l1 e1] /lepP[E2 l2 e2]; apply/lepP.
exists (fun x z => [exists y, E1 x y && E2 y z]); first exact: lifting_comp.
by apply/existsP; exists (pv q); apply/andP.
Qed.

Fixpoint wpt (Q : seq lay) : XPl Q -> pt :=
  match Q with
  | [::] => fun w => match w with end
  | K :: Q' => fun w => match w with inl v => Pt v | inr v => wpt v end
  end.
Fixpoint wR (Q : seq lay) : XPl Q -> XPl Q -> bool :=
  match Q with
  | [::] => fun _ _ => false
  | K :: Q' => fun w w' => match w, w' with
      | inl v, inl v' => R v v' | inr v, inr v' => wR v v' | _, _ => false end
  end.

Lemma wR_pt Q (w w' : XPl Q) : wR w w' ->
  exists (L : lay) (x y : L), [/\ wpt w = Pt x, wpt w' = Pt y & R x y].
Proof.
elim: Q w w' => //= K Q IH [v|v] [v'|v'] //; last exact: IH.
by exists K, v, v'.
Qed.
Lemma wR_fw Q (w : XPl Q) (L : lay) (x y : L) : wpt w = Pt x -> R x y ->
  exists2 w', wpt w' = Pt y & wR w w'.
Proof.
elim: Q w x y => //= K Q IH [v|v] x y E r; last by have [w' ? ?] := IH v x y E r; exists (inr w').
move: x y E r; suff H (p : pt) : Pt v = p -> forall y : pl p, R (pv p) y ->
    exists2 w' : XPl (K :: Q), wpt w' = Pt y & wR (inl v : XPl (K :: Q)) w'.
  by move=> x y E r; exact: (H (Pt x) E y r).
by move=> <- y /= r; exists (inl y).
Qed.
Lemma wR_bw Q (w : XPl Q) (L : lay) (x y : L) : wpt w = Pt x -> R y x ->
  exists2 w', wpt w' = Pt y & wR w' w.
Proof.
elim: Q w x y => //= K Q IH [v|v] x y E r; last by have [w' ? ?] := IH v x y E r; exists (inr w').
move: x y E r; suff H (p : pt) : Pt v = p -> forall y : pl p, R y (pv p) ->
    exists2 w' : XPl (K :: Q), wpt w' = Pt y & wR w' (inl v : XPl (K :: Q)).
  by move=> x y E r; exact: (H (Pt x) E y r).
by move=> <- y /= r; exists (inl y).
Qed.
Lemma wpt_ex Q (L : lay) (x : L) : List.In L Q -> exists w : XPl Q, wpt w = Pt x.
Proof.
elim: Q => //= K Q IH [E|/IH[w ?]]; last by exists (inr w).
by subst K; exists (inl x).
Qed.
Lemma wpt_in Q (w : XPl Q) : List.In (pl (wpt w)) Q.
Proof. by elim: Q w => //= K Q IH [v|v]; [left|right; apply: IH]. Qed.

Lemma wR_refl Q (w : XPl Q) : (forall L, List.In L Q -> nice L) -> wR w w.
Proof.
elim: Q w => //= K Q IH [v|v] N; first by apply: nR (N K _) _; left.
by apply: IH => K' h; apply: N; right.
Qed.
Lemma wR_trans Q (w v u : XPl Q) : (forall L, List.In L Q -> nice L) -> wR w v -> wR v u -> wR w u.
Proof.
elim: Q w v u => //= K Q IH [w|w] [v|v] [u|u] N //.
  by move=> a b; have nK := N K (or_introl erefl); exact: (nT nK a b).
by apply: IH => K' h; apply: N; right.
Qed.

Section Model.
Variable Ls : seq lay.
Record okLs : Prop := OkLs {
  ok_nice : forall L, List.In L Ls -> nice L;
  ok_ss : forall L, List.In L Ls -> ss L;
  ok_ax : forall L, List.In L Ls -> ~~ axiomatic L;
  ok_dia : forall L, List.In L Ls -> forall (x : L) A, lab x inp (Dia A) ->
    exists2 y, R x y & lab y inp A;
  ok_out : forall L, List.In L Ls -> forall (x : L) C, demand x C -> pol C = out ->
    exists2 L', List.In L' Ls & serves x C L' }.
Hypothesis ok : okLs.

Definition cmodel : finmodel.
Proof.
refine (@FinModel (XPl Ls) (@wR Ls) (fun w w' => lep (wpt w) (wpt w'))
  (fun w a => lab (pv (wpt w)) inp (Atom a)) _ _ _ _ _).
- by move=> w; apply: lep_refl.
- by move=> x y z; apply: lep_trans.
- move=> x y z L /wR_pt[K [a [b [Ea Eb ab]]]]; move: L; rewrite Ea Eb.
  case Ez : (wpt z) => [K' c] /lepP[E l /= e]; have [u bu cu] := li_fc l ab e.
  by have [w Ew zw] := wR_fw Ez cu; exists w; split=> //; rewrite Ew; apply/lepP; exists E.
- move=> x y z /wR_pt[K [a [b [Ea Eb ab]]]] L; move: L; rewrite Ea Eb.
  case Ez : (wpt z) => [K' c] /lepP[E l /= e]; have [u bu cu] := li_bc l ab e.
  by have [w Ew zw] := wR_bw Ez cu; exists w; split=> //; rewrite Ew; apply/lepP; exists E.
- by move=> x y a /lepP[E l e]; apply: (li_mon l e).
Defined.

Theorem cmodel_is4 : is4_model cmodel.
Proof.
split=> [w|w v u] /=; [exact: wR_refl (ok_nice ok)|exact: wR_trans (ok_nice ok)].
Qed.

(** Lemma 6.2 and Theorem 6.3 *)
Lemma cmodel_truth (w : cmodel) A :
  (lab (pv (wpt w)) inp A -> @forces cmodel w A) /\ (lab (pv (wpt w)) out A -> ~ @forces cmodel w A).
Proof.
have S (v : cmodel) (y : pl (wpt v)) b B : lab (pv (wpt v)) b B -> R (pv (wpt v)) y ->
    has (altin (@lb F (pl (wpt v)))) (alts (pv (wpt v)) y b B).
  exact: (ssfP _ _ (ok_ss ok (wpt_in v))).
have rf (v : cmodel) : R (pv (wpt v)) (pv (wpt v)) := nR (ok_nice ok (wpt_in v)) _.
have two b a c : a || c -> a = b \/ c = b -> True by [].
apply: (@truth cmodel (fun w b A => lab (pv (wpt w)) b A)); split=> /=.
- by move=> v v' B /lepP[E l e]; apply: (li_mon l e).
- by [].
- move=> v a h; apply/negP=> h'; case/negP: (ok_ax ok (wpt_in v)); apply/axiomaticP.
  by exists (pv (wpt v)); right; exists (Atom a).
- move=> v; apply/negP=> h; case/negP: (ok_ax ok (wpt_in v)); apply/axiomaticP.
  by exists (pv (wpt v)); left.
- by move=> v B C /S/(_ (rf v)); rewrite /altin /= orbF andbT.
- by move=> v B C /S/(_ (rf v)); rewrite /altin /= orbF !andbT.
- by move=> v B C /S/(_ (rf v)); rewrite /altin /= orbF !andbT.
- by move=> v B C /S/(_ (rf v)); rewrite /altin /= orbF andbT.
- by move=> v B C /S/(_ (rf v)); rewrite /altin /= orbF !andbT.
- move=> v B C h; have [L' L'in [E l [p [e h1 h2]]]] := ok_out ok (wpt_in v) (C := Imp B C) h erefl.
  have [w' Ew] := wpt_ex p L'in; exists w'; rewrite Ew /= ?h1 //; by apply/lepP; exists E.
- move=> v u B h /wR_pt[L [x [y [Ex Ey xy]]]]; rewrite Ex /= in h; rewrite Ey /=.
  have Lin : List.In L Ls by have := wpt_in v; rewrite Ex.
  have := ssfP _ _ (ok_ss ok Lin) _ _ _ _ h xy; by rewrite /altin /= orbF andbT => /andP[].
- move=> v B h; have [L' L'in [E l [p [q [e pq hq]]]]] := ok_out ok (wpt_in v) (C := Box B) h erefl.
  have [w' Ew] := wpt_ex p L'in; have [u Eu wu] := wR_fw Ew pq.
  exists w', u; rewrite Ew Eu; split=> //; by apply/lepP; exists E.
- move=> v B h; have [y xy hy] := ok_dia ok (wpt_in v) h.
  have [u Eu vu] := wR_fw (w := v) (x := pv (wpt v)) ltac:(by case: (wpt v)) xy.
  by exists u; rewrite // Eu.
- move=> v u B h /wR_pt[L [x [y [Ex Ey xy]]]]; rewrite Ex /= in h; rewrite Ey /=.
  have Lin : List.In L Ls by have := wpt_in v; rewrite Ex.
  have := ssfP _ _ (ok_ss ok Lin) _ _ _ _ h xy; by rewrite /altin /= orbF andbT => /andP[].
Qed.

Theorem countermodel (L : lay) (x : L) A : List.In L Ls -> lab x out A ->
  exists w : cmodel, ~ @forces cmodel w A.
Proof.
move=> Lin h; have [w Ew] := wpt_ex x Lin; exists w; apply: (proj2 (cmodel_truth w A)); by rewrite Ew.
Qed.
End Model.
End Simulation.
