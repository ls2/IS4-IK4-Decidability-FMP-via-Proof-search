(** * Macro-rules and premise layers (Sections 3.2 - 3.4) *)
From Stdlib Require List.
From mathcomp Require Import all_ssreflect.
From IS4 Require Import Syntax Layers Loops.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section Premises.
Variable F : form.
Notation lay := (lay F).
Notation pf := (pf F).

(** The formulas to which a macro-rule applies: input diamonds, output boxes,
  output implications. *)
Definition shape (C : form) := match C with Dia _ | Box _ | Imp _ _ => true | _ => false end.
Definition pol (C : form) := if C is Dia _ then inp else out.
Definition demand (L : lay) (x : L) (C : form) := shape C && lab x (pol C) C.

(** The input formulas of a label *)
Definition inputs (l : {set pf}) : {set pf} := [set p in l | p.1].
Lemma hasf_inputs l b A : hasf (inputs l) b A = b && hasf l b A.
Proof. by rewrite /hasf; case: insubP => [s _ _|_]; rewrite ?inE /= ?andbF // andbC. Qed.
Lemma hasf0 b A : hasf (set0 : {set pf}) b A = false.
Proof. by rewrite /hasf; case: insubP => // s _ _; rewrite inE. Qed.

(** One new label [None] ahead of [x] (rule dia_m, and box-lifting) *)
Definition topR (L : lay) (x : L) : rel (option L) := fun p q =>
  match p, q with
  | Some u, Some v => R u v
  | Some u, None => R u x
  | None, None => true
  | None, Some _ => false
  end.
Definition topD (L : lay) (x : L) (A : form) : lay :=
  Lay (topR x) (fun p => if p is Some u then lb u else addf set0 inp A).
(** Construction 3.9 *)
Definition topB (L : lay) (x : L) (A : form) : lay :=
  Lay (topR x) (fun p => if p is Some u then inputs (lb u) else addf set0 out A).

(** Constructions 3.10 and 3.11.  A label [z] of the cluster of [x] has two
  copies [(z,0)] and [(z,2)] if the cluster is not a singleton, and the suricata
  is [(x,1)].  Every other label [z] has one copy [(z,0)]. *)
Definition sgl (L : lay) (x : L) := [forall u, cl u x ==> (u == x)].
Definition i1 : 'I_3 := Ordinal (isT : 1 < 3).
Definition i2 : 'I_3 := Ordinal (isT : 2 < 3).
Definition validI (L : lay) (x : L) (p : L * 'I_3) :=
  if cl p.1 x then (if p.2 == i1 then p.1 == x else ~~ sgl x) else p.2 == ord0.
Definition topIR (L : lay) (x : L) : rel {p | validI x p} := fun p q =>
  R (val p).1 (val q).1 &&
  ((cl (val p).1 x && cl (val q).1 x) ==> ((val p).2 <= (val q).2)).
Definition topI (L : lay) (x : L) (A B : form) : lay :=
  @Lay F {p | validI x p} (@topIR L x) (fun p =>
    if (val p).2 == i1 then addf (addf (inputs (lb (val p).1)) inp A) out B
    else inputs (lb (val p).1)).

(** Definition 3.17 *)
Definition top (L : lay) (x : L) (C : form) : lay :=
  match C with
  | Dia A => topD x A
  | Box A => topB x A
  | Imp A B => topI x A B
  | _ => L
  end.
Definition prems (L : lay) (x : L) (C : form) : seq lay :=
  [seq Lay (@R F (top x C)) l | l <- semisat (@R F (top x C)) (@lb F (top x C))].

Lemma cl_refl (L : lay) (x : L) : nice L -> cl x x.
Proof. by move=> nL; rewrite /cl nR. Qed.
Lemma cl_sym (L : lay) (x y : L) : cl x y = cl y x.
Proof. by rewrite /cl andbC. Qed.
Lemma cl_trans (L : lay) (x y z : L) : nice L -> cl x y -> cl y z -> cl x z.
Proof. by move=> nL /andP[a b] /andP[c d]; rewrite /cl (nT nL a c) (nT nL d b). Qed.
(* sandwiched labels are in the cluster *)
Lemma cl_mid (L : lay) (x a b c : L) : nice L -> cl a x -> cl c x -> R a b -> R b c -> cl b x.
Proof.
by move=> nL /andP[a1 a2] /andP[c1 c2] ab bc; rewrite /cl (nT nL bc c1) (nT nL a2 ab).
Qed.

Lemma nice_topR (L : lay) (x : L) l : nice L -> nice (@Lay F (option L) (topR x) l).
Proof.
move=> [RR RT RL [r Rr]]; split=> /=.
- by case=> [u|] //=; apply: RR.
- by case=> [u|] [v|] [w|] //=; apply: RT.
- by case=> [u|] [v|] [w|] //=; try (exact: RL); do 2?[move=> ->]; rewrite ?orbT //; move=> _ ->; rewrite ?orbT.
- by exists (Some r); case=> [u|] /=; exact: Rr.
Qed.

Lemma nice_topI (L : lay) (x : L) l : nice L -> nice (@Lay F {p | validI x p} (@topIR L x) l).
Proof.
move=> nL; have [RR RT RL [r Rr]] := nL; split; rewrite /= /topIR.
- by move=> p; rewrite RR leqnn implybT.
- move=> p q s /andP[pq /implyP h1] /andP[qs /implyP h2]; rewrite (RT _ _ _ pq qs) /=.
  apply/implyP=> /andP[cp cs]; have cq := cl_mid nL cp cs pq qs.
  by apply: leq_trans (h1 _) (h2 _); rewrite ?cp ?cq ?cs.
- move=> p q s /andP[ps _] /andP[qs _].
  have [/andP[cp cq]|/negbTE nc] := boolP (cl (val p).1 x && cl (val q).1 x); last first.
    by rewrite (andbC (cl (val q).1 x)) nc !andbT; case/orP: (RL _ _ _ ps qs) => ->; rewrite ?orbT.
  have /andP[-> ->] : cl (val p).1 (val q).1 by apply: cl_trans nL cp _; rewrite cl_sym.
  by rewrite cp cq /= leq_total.
- have mk p : validI x p -> (forall q, validI x q -> R p.1 q.1 && ((cl p.1 x && cl q.1 x) ==> (p.2 <= q.2))) ->
      exists r0 : {p | validI x p}, forall q : {p | validI x p}, R (val r0).1 (val q).1 &&
        ((cl (val r0).1 x && cl (val q).1 x) ==> ((val r0).2 <= (val q).2)).
    by move=> vp H; exists (exist _ p vp) => -[q vq]; apply: H.
  have [cr|ncr] := boolP (cl r x); last first.
    by apply: (mk (r, ord0)) => [|q _]; rewrite /validI /= ?(negbTE ncr) ?Rr.
  have [sx|nsx] := boolP (sgl x).
    apply: (mk (x, i1)) => [|[q i] vq]; first by rewrite /validI /= cl_refl //= eqxx.
    have rx : r = x by apply/eqP; move/forallP/(_ r): sx; rewrite cr.
    rewrite /= -{1}rx Rr /=; apply/implyP=> /andP[_ cq]; move: vq; rewrite /validI /= cq sx.
    by case: eqP => // ->.
  by apply: (mk (r, ord0)) => [|q _]; rewrite /validI /= ?cr ?Rr //= implybT.
Qed.

Lemma nice_top (L : lay) (x : L) C : nice L -> nice (top x C).
Proof. by case: C => //= *; [apply: nice_topI|apply: nice_topR|apply: nice_topR]. Qed.

Lemma nice_relab (L : lay) l : nice L -> nice (@Lay F L (@R F L) l).
Proof. by case. Qed.

Lemma lab_hom (K L : lay) (h : K -> L) u b A : hom h -> lab u b A -> lab (h u) b A.
Proof. by move=> /homP[h1 _]; apply: hasfS (h1 u). Qed.

(** ** Futures

  [lifting E]: the relation [E] between the labels of [L] and the labels of
  [L'] can be used as [<=] between the two layers, i.e. it satisfies the
  conditions (mon), (fc) and (bc) of Definition 2.21. *)
Record lifting (L L' : lay) (E : L -> L' -> bool) : Prop := Lifting {
  li_mon : forall x y A, E x y -> lab x inp A -> lab y inp A;
  li_fc : forall x y z, R x y -> E x z -> exists2 u, E y u & R z u;
  li_bc : forall x y z, R x y -> E y z -> exists2 u, E x u & R u z }.

(** [x:C], an output box or implication, is happy because of the layer [L']. *)
Definition served_by (L L' : lay) (E : L -> L' -> bool) (x : L) (C : form) : Prop :=
  match C with
  | Box A => exists p q, [/\ E x p, R p q & lab q out A]
  | Imp A B => exists p, [/\ E x p, lab p inp A & lab p out B]
  | _ => False
  end.
Definition serves (L : lay) (x : L) (C : form) (L' : lay) : Prop :=
  exists2 E : L -> L' -> bool, lifting E & served_by E x C.

Lemma serves_hle (L L' L2 : lay) (x : L) C : serves x C L' -> hle L' L2 -> serves x C L2.
Proof.
move=> [E [E1 E2 E3] S] /hleP[h Hh]; have /homP[h1 h2] := Hh.
exists (fun u v => [exists p, E u p && (h p == v)]).
  split.
  - move=> u v A /existsP[p /andP[up /eqP <-]] /(E1 _ _ _ up); exact: lab_hom.
  - move=> u v w uv /existsP[p /andP[up /eqP <-]]; have [q vq pq] := E2 _ _ _ uv up.
    by exists (h q); [apply/existsP; exists q; rewrite vq /=|apply: h2].
  - move=> u v w uv /existsP[p /andP[up /eqP <-]]; have [q vq pq] := E3 _ _ _ uv up.
    by exists (h q); [apply/existsP; exists q; rewrite vq /=|apply: h2].
case: C S => //= [A B [p [xp ? ?]]|A [p [q [xp pq ?]]]].
  by exists (h p); split; [by apply/existsP; exists p; rewrite xp eqxx| |]; exact: (lab_hom Hh).
exists (h p), (h q); split; [by apply/existsP; exists p; rewrite xp /=|exact: h2|exact: (lab_hom Hh)].
Qed.

(** Lemma 3.15: the lifted layer makes the principal formula happy, and the
  structural conditions hold. *)
Lemma serves_top (L : lay) (x : L) C : nice L -> demand x C -> pol C = out -> serves x C (top x C).
Proof.
move=> nL; have [RR RT RL _] := nL; case: C => //= [A B|A] /hasf_sub.
  move=> S _; have SA : A \in sub F by apply: sub_trans S; rewrite /= inE mem_cat sub_refl orbT.
  have SB : B \in sub F by apply: sub_trans S; rewrite /= inE mem_cat sub_refl !orbT.
  have vx : validI x (x, i1) by rewrite /validI /= cl_refl //= eqxx.
  pose xh : topI x A B := exist _ (x, i1) vx.
  have v0 u : ~~ cl u x || ~~ sgl x -> validI x (u, ord0).
    by rewrite /validI /=; case: (cl u x).
  have v2 u : cl u x -> ~~ sgl x -> validI x (u, i2) by rewrite /validI /= => ->.
  exists (fun u (p : topI x A B) => (val p).1 == u).
    split=> [u p C /eqP <-|u v p uv /eqP Ep|u v p uv /eqP Ep].
    - by rewrite /lab /=; case: ifP => _ h; rewrite ?hasf_add ?hasf_inputs ?h ?orbT.
    - have [/andP[cu cv]|nc] := boolP (cl u x && cl v x); last first.
        have [cv|ncv] := boolP (cl v x); last first.
          exists (exist _ (v, ord0) (v0 v (introT orP (or_introl ncv)))) => //=.
          by rewrite /topIR /= Ep uv (negbTE ncv) andbF.
        have ncu : cl u x = false by move: nc; rewrite cv andbT => /negbTE.
        have [sx|nsx] := boolP (sgl x).
          have vx' : v = x by apply/eqP; move/forallP/(_ v): sx; rewrite cv.
          have uv' : R u x by rewrite -vx'.
          by exists xh; rewrite /= ?vx' // /topIR /= Ep ncu uv'.
        exists (exist _ (v, ord0) (v0 v (introT orP (or_intror nsx)))) => //=.
        by rewrite /topIR /= Ep uv ncu.
      have [sx|nsx] := boolP (sgl x).
        have Ev : v = x by apply/eqP; move/forallP/(_ v): sx; rewrite cv.
        have Eu : u = x by apply/eqP; move/forallP/(_ u): sx; rewrite cu.
        by exists p; rewrite /= ?Ep ?Eu ?Ev // /topIR RR leqnn implybT.
      exists (exist _ (v, i2) (v2 v cv nsx)) => //=.
      by rewrite /topIR /= Ep uv /=; apply/implyP=> _; case: (val p).2 => i /=; rewrite ltnS.
    - have [/andP[cu cv]|nc] := boolP (cl u x && cl v x); last first.
        have [cu|ncu] := boolP (cl u x); last first.
          exists (exist _ (u, ord0) (v0 u (introT orP (or_introl ncu)))) => //=.
          by rewrite /topIR /= Ep uv (negbTE ncu).
        have ncv : cl v x = false by move: nc; rewrite cu /= => /negbTE.
        have [sx|nsx] := boolP (sgl x).
          have ux' : u = x by apply/eqP; move/forallP/(_ u): sx; rewrite cu.
          have uv' : R x v by rewrite -ux'.
          by exists xh; rewrite /= ?ux' // /topIR /= Ep ncv andbF uv'.
        exists (exist _ (u, ord0) (v0 u (introT orP (or_intror nsx)))) => //=.
        by rewrite /topIR /= Ep uv ncv andbF.
      have [sx|nsx] := boolP (sgl x).
        have Ev : v = x by apply/eqP; move/forallP/(_ v): sx; rewrite cv.
        have Eu : u = x by apply/eqP; move/forallP/(_ u): sx; rewrite cu.
        by exists p; rewrite /= ?Ep ?Eu ?Ev // /topIR RR leqnn implybT.
      exists (exist _ (u, ord0) (v0 u (introT orP (or_intror nsx)))) => //=.
      by rewrite /topIR /= Ep uv /= implybT.
  by exists xh; split; rewrite /= ?eqxx // /lab /= !hasf_add // !xpair_eqE !eqxx ?orbT.
move=> S _; have SA : A \in sub F by apply: sub_trans S; rewrite /= inE sub_refl orbT.
exists (fun u (p : topB x A) => p == Some u).
  split=> [u p C /eqP ->|u v p uv /eqP ->|u v p uv /eqP ->].
  - by rewrite /lab /= hasf_inputs.
  - by exists (Some v).
  - by exists (Some u).
by exists (Some x), None; split; rewrite //= /lab /= hasf_add // eqxx.
Qed.

Lemma in_prems (L : lay) (x : L) C M : List.In M (prems x C) ->
  exists l, [/\ M = Lay (@R F (top x C)) l, List.In l (semisat (@R F (top x C)) (@lb F (top x C))),
    forall z, lb z \subset l z & ss M].
Proof. by move=> /List.in_map_iff[l [<- h]]; have [? ?] := semisatP h; exists l. Qed.

Lemma prem_hle (L : lay) (x : L) C M : List.In M (prems x C) -> hle (top x C) M.
Proof. by case/in_prems=> l [-> _ S _]; apply/hleP; exists id; apply/homP. Qed.

Lemma prem_nice (L : lay) (x : L) C M : nice L -> List.In M (prems x C) -> nice M /\ ss M.
Proof. by move=> nL /in_prems[l [-> _ _ ?]]; split=> //; apply/nice_relab/nice_top. Qed.

Lemma topD_hle (L : lay) (x : L) A : hle L (topD x A).
Proof. by apply/hleP; exists Some; apply/homP. Qed.

(** Definition of a dead end (Section 3.7): all premise layers are blocked. *)
Definition dead (P : seq lay) (L : lay) (x : L) (C : form) :=
  demand x C /\ forall M, List.In M (prems x C) -> blocked P M.

Lemma prem_dec (P : seq lay) (L : lay) (x : L) (C : form) :
  {M | List.In M (prems x C) & ~~ blocked P M} + {forall M, List.In M (prems x C) -> blocked P M}.
Proof.
elim: (prems x C) => [|M s [[N h1 h2]|IH]]; first by right.
  by left; exists N => //; right.
have [bM|oM] := boolP (blocked P M); last by left; exists M => //; left.
by right=> N [<-//|/IH].
Qed.

End Premises.
