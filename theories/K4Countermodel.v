(** * Countermodels for IK4 (Theorem 9.10, completeness part) *)
From Stdlib Require List.
From mathcomp Require Import all_ssreflect.
From IS4 Require Import Syntax Semantics Layers Loops Premises Kruskal Countermodel
  K4Layers K4Loops K4Premises.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section Simulation.
Variable F : form.
Notation lay := (lay F).

(** A simulation can be used as a future relation from [L] back to [L'] *)
Lemma sim_lifting (L' L : lay) : nice L -> simb L' L ->
  exists2 E : L -> L' -> bool, lifting E & forall x, exists2 x', E x x' & lb x = lb x'.
Proof.
move=> nI /simbP[S [/set0Pn[[x0' x0] h0] S1 S2 S3]]; exists (fun x x' => (x', x) \in S).
  split=> [x y A /S1 E|x y z xy h|x y z xy h]; first by rewrite /lab E.
    by have [y' ? ?] := S2 _ _ _ h xy; exists y'.
  by have [y' ? ?] := S3 _ _ _ h xy; exists y'.
have [r Hr] := nr nI; have [r' hr] : exists r', (r', r) \in S.
  by case/orP: (Hr x0) => [/eqP->|/(S3 _ _ _ h0)[r' _ hr]]; [exists x0'|exists r'].
move=> x; have [x' h] : exists x', (x', x) \in S.
  by case/orP: (Hr x) => [/eqP<-|/(S2 _ _ _ hr)[x' _ h]]; [exists r'|exists x'].
by exists x'; rewrite ?(S1 _ _ h).
Qed.

Lemma wR_trans (Q : seq lay) (w v u : XPl Q) : (forall L, List.In L Q -> nice L) -> wR w v -> wR v u -> wR w u.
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

Theorem cmodel_ik4 : ik4_model (cmodel Ls).
Proof. by move=> w v u; apply: wR_trans (ok_nice ok). Qed.

(** Lemma 6.2 and Theorem 6.3 *)
Lemma cmodel_truth (w : cmodel Ls) A :
  (lab (pv (wpt w)) inp A -> @forces (cmodel Ls) w A) /\ (lab (pv (wpt w)) out A -> ~ @forces (cmodel Ls) w A).
Proof.
have S (v : cmodel Ls) (y : pl (wpt v)) b B : lab (pv (wpt v)) b B -> rr (@R F _) b B (pv (wpt v)) y ->
    has (altin (@lb F (pl (wpt v)))) (alts (pv (wpt v)) y b B).
  exact: (ssfP _ _ (ok_ss ok (wpt_in v))).
apply: (@truth (cmodel Ls) (fun w b A => lab (pv (wpt w)) b A)); split=> /=.
- by move=> v v' B /lepP[E l e]; apply: (li_mon l e).
- by [].
- move=> v a h; apply/negP=> h'; case/negP: (ok_ax ok (wpt_in v)); apply/axiomaticP.
  by exists (pv (wpt v)); right; exists (Atom a).
- move=> v; apply/negP=> h; case/negP: (ok_ax ok (wpt_in v)); apply/axiomaticP.
  by exists (pv (wpt v)); left.
- by move=> v B C /S/(_ (eqxx _)); rewrite /altin /= orbF andbT.
- by move=> v B C /S/(_ (eqxx _)); rewrite /altin /= orbF !andbT.
- by move=> v B C /S/(_ (eqxx _)); rewrite /altin /= orbF !andbT.
- by move=> v B C /S/(_ (eqxx _)); rewrite /altin /= orbF andbT.
- by move=> v B C /S/(_ (eqxx _)); rewrite /altin /= orbF !andbT.
- move=> v B C h; have [L' L'in [E l [p [e h1 h2]]]] := ok_out ok (wpt_in v) (C := Imp B C) h erefl.
  have [w' Ew] := wpt_ex p L'in; exists w'; rewrite Ew /= ?h1 //; by apply/lepP; exists E.
- move=> v u B h /wR_pt[L [x [y [Ex Ey xy]]]]; rewrite Ex /= in h; rewrite Ey /=.
  have Lin : List.In L Ls by have := wpt_in v; rewrite Ex.
  have := ssfP _ _ (ok_ss ok Lin) _ y _ _ h xy; by rewrite /altin /= orbF andbT => /andP[].
- move=> v B h; have [L' L'in [E l [p [q [e pq hq]]]]] := ok_out ok (wpt_in v) (C := Box B) h erefl.
  have [w' Ew] := wpt_ex p L'in; have [u Eu wu] := wR_fw Ew pq.
  exists w', u; rewrite Ew Eu; split=> //; by apply/lepP; exists E.
- move=> v B h; have [y xy hy] := ok_dia ok (wpt_in v) h.
  have [u Eu vu] := wR_fw (w := v) (x := pv (wpt v)) ltac:(by case: (wpt v)) xy.
  by exists u; rewrite // Eu.
- move=> v u B h /wR_pt[L [x [y [Ex Ey xy]]]]; rewrite Ex /= in h; rewrite Ey /=.
  have Lin : List.In L Ls by have := wpt_in v; rewrite Ex.
  have := ssfP _ _ (ok_ss ok Lin) _ y _ _ h xy; by rewrite /altin /= orbF andbT => /andP[].
Qed.

Theorem countermodel (L : lay) (x : L) A : List.In L Ls -> lab x out A ->
  exists w : cmodel Ls, ~ @forces (cmodel Ls) w A.
Proof.
move=> Lin h; have [w Ew] := wpt_ex x Lin; exists w; apply: (proj2 (cmodel_truth w A)); by rewrite Ew.
Qed.
End Model.
End Simulation.
