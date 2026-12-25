(** * Macro-rules and premise layers for IK4 (Section 9.1) *)
From Stdlib Require List.
From mathcomp Require Import all_ssreflect.
From IS4 Require Import Syntax Layers Loops Premises K4Layers K4Loops.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section Premises.
Variable F : form.
Notation lay := (lay F).
Notation pf := (pf F).

(** One new irreflexive label [None] ahead of [x] *)
Definition topR (L : lay) (x : L) : rel (option L) := fun p q =>
  match p, q with
  | Some u, Some v => R u v
  | Some u, None => re u x
  | None, _ => false
  end.
Definition topD (L : lay) (x : L) (A : form) : lay :=
  Lay (topR x) (fun p => if p is Some u then lb u else addf set0 inp A).
Definition topB (L : lay) (x : L) (A : form) : lay :=
  Lay (topR x) (fun p => if p is Some u then inputs (lb u) else addf set0 out A).

(** The two implication liftings in one definition: if [x] is irreflexive, its
  only copy is the suricata label [(x,1)]. If [x] is reflexive, every label [z]
  in its cluster has two more copies [(z,0)] and [(z,2)]. The suricata label is
  irreflexive. *)
Definition validI (L : lay) (x : L) (p : L * 'I_3) :=
  if cl p.1 x then (if p.2 == i1 then p.1 == x else R x x) else p.2 == ord0.
Definition topIR (L : lay) (x : L) : rel {p | validI x p} := fun p q =>
  if cl (val p).1 x && cl (val q).1 x
  then ((val p).2 < (val q).2) || (((val p).2 == (val q).2) && ((val p).2 != i1))
  else R (val p).1 (val q).1.
Definition topI (L : lay) (x : L) (A B : form) : lay :=
  @Lay F {p | validI x p} (@topIR L x) (fun p =>
    if (val p).2 == i1 then addf (addf (inputs (lb (val p).1)) inp A) out B
    else inputs (lb (val p).1)).

Definition top (L : lay) (x : L) (C : form) : lay :=
  match C with
  | Dia A => topD x A
  | Box A => topB x A
  | Imp A B => topI x A B
  | _ => L
  end.
Definition prems (L : lay) (x : L) (C : form) : seq lay :=
  [seq Lay (@R F (top x C)) l | l <- semisat (@R F (top x C)) (@lb F (top x C))].

Lemma cl_refl (L : lay) (x : L) : cl x x.
Proof. by rewrite /cl eqxx. Qed.
Lemma cl_sym (L : lay) (x y : L) : cl x y = cl y x.
Proof. by rewrite /cl andbC eq_sym. Qed.
Lemma clE (L : lay) (x y : L) : nice L -> cl x y = re x y && re y x.
Proof.
move=> nL; rewrite /cl /re [y == x]eq_sym; by case: eqP.
Qed.
Lemma cl_trans (L : lay) (x y z : L) : nice L -> cl x y -> cl y z -> cl x z.
Proof.
by move=> nL; rewrite !clE // => /andP[a b] /andP[c d]; rewrite (reT nL a c) (reT nL d b).
Qed.
Lemma cl_re (L : lay) (x y : L) : nice L -> cl x y -> re x y.
Proof. by move=> nL; rewrite clE // => /andP[]. Qed.
(* sandwiched labels are in the cluster *)
Lemma cl_mid (L : lay) (x a b c : L) : nice L -> cl a x -> cl c x -> re a b -> re b c -> cl b x.
Proof.
move=> nL; rewrite !clE // => /andP[a1 a2] /andP[c1 c2] ab bc.
by rewrite (reT nL bc c1) (reT nL a2 ab).
Qed.
(* all pairs in a reflexive cluster are related *)
Lemma cl_R (L : lay) (x u v : L) : nice L -> cl u x -> cl v x -> R x x -> R u v.
Proof.
move=> nL cu cv xx; rewrite cl_sym in cv.
by apply: (reT1 nL (cl_re nL cu)); apply: (reT2 nL xx); apply: cl_re.
Qed.
(* two related labels in a cluster make it reflexive *)
Lemma cl_rfl (L : lay) (x u v : L) : nice L -> cl u x -> cl v x -> R u v -> R x x.
Proof.
move=> nL cu cv uv; rewrite cl_sym in cu.
by apply: (reT1 nL (cl_re nL cu)); apply: (reT2 nL uv); apply: cl_re.
Qed.

Lemma nice_topR (L : lay) (x : L) l : nice L -> nice (@Lay F (option L) (topR x) l).
Proof.
move=> nL; have [RT RL [r Rr]] := nL; split=> /=.
- by case=> [u|] [v|] [w|] //=; [apply: RT|move=> uv vx; apply/reR/(reT2 nL uv)].
- case=> [u|] [v|] [w|] //=; first exact: RL.
  by move=> ux vx; have := nLe nL ux vx.
- by exists (Some r); case=> [u|]; [have := Rr u|rewrite /re /= Rr].
Qed.

Lemma nice_topI (L : lay) (x : L) l : nice L -> nice (@Lay F {p | validI x p} (@topIR L x) l).
Proof.
move=> nL; have [RT RL [r Rr]] := nL.
(* underlying relation *)
have toR (p q : {p | validI x p}) : topIR p q -> R (val p).1 (val q).1.
  rewrite /topIR; case: ifP => // /andP[cp cq].
  case: p q cp cq => -[u i] vu [[v j] vv] /= cu cv; move: vu vv; rewrite /validI /= cu cv => vu vv h.
  apply: (cl_R nL cu cv); move: h vu vv.
  by case: i => -[|[|[|]]] //= ?; case: j => -[|[|[|]]] //= ?.
split; rewrite /=.
- move=> p q s pq qs; have := toR _ _ pq; have := toR _ _ qs.
  move: pq qs; rewrite /topIR => pq qs rqs rpq.
  case: ifP => [/andP[cp cs]|_]; last exact: RT rpq rqs.
  have cq := cl_mid nL cp cs (reR rpq) (reR rqs); move: pq qs; rewrite cp cq cs /=.
  case/orP=> [ij|/andP[/eqP-> ->]]; case/orP=> [jk|/andP[/eqP<- ?]]; rewrite ?eqxx ?ij ?jk ?orbT //.
  by rewrite (ltn_trans ij jk).
- move=> p q s ps qs; have := RL _ _ _ (toR _ _ ps) (toR _ _ qs).
  rewrite /re /topIR -(inj_eq val_inj) /=; case: p {ps} => -[u i] vu; case: q {qs} => -[v j] vv /=.
  rewrite (andbC (cl v x)); case: ifP => [/andP[cu cv] _|nc H].
    case: (ltngtP i j) => [||/val_inj E]; rewrite ?orbT // -E eqxx /=.
    have [ei|_] := boolP (i == i1); last by rewrite orbT.
    move: vu vv; rewrite /validI /= cu cv -E ei => /eqP-> /eqP->; by rewrite !eqxx.
  case/orP: H => [/orP[/eqP E|->]|->]; rewrite ?orbT //.
  subst v; rewrite andbb in nc; move: vu vv; rewrite /validI /= nc => /eqP-> /eqP->.
  by rewrite !eqxx.
- have mk p : validI x p -> (forall q, validI x q -> (p == q) ||
       (if cl p.1 x && cl q.1 x then (p.2 < q.2) || ((p.2 == q.2) && (p.2 != i1)) else R p.1 q.1)) ->
      exists r0 : @Lay F {p | validI x p} (@topIR L x) l, forall q, re r0 q.
    by move=> vp H; exists (exist _ p vp) => -[q vq]; rewrite /re -val_eqE /=; apply: H.
  have [cr|ncr] := boolP (cl r x); last first.
    apply: (mk (r, ord0)) => [|[q i] vq]; first by rewrite /validI /= (negbTE ncr).
    rewrite /= (negbTE ncr) /=; case/orP: (Rr q) => [/eqP E|->]; rewrite ?orbT //.
    by subst q; move: vq; rewrite /validI /= (negbTE ncr) => /eqP->; rewrite eqxx.
  have [xx|nxx] := boolP (R x x).
    apply: (mk (r, ord0)) => [|[q i] vq]; first by rewrite /validI /= cr.
    rewrite /= cr /=; case: ifP => cq.
      by case: i {vq} => -[|i] h /=; rewrite ?orbT //.
    case/orP: (Rr q) => [/eqP E|->]; rewrite ?orbT //.
    by subst q; rewrite cr in cq.
  have rx : r = x.
    move: cr; rewrite /cl => /orP[/eqP//|/andP[a b]]; case/negP: nxx; exact: RT b a.
  subst r; apply: (mk (x, i1)) => [|[q i] vq]; first by rewrite /validI /= cl_refl eqxx.
  rewrite /= cl_refl /=; move: vq; rewrite /validI /=; case: ifP => [cq|ncq _].
    by case: ifP => [/eqP-> /eqP->|_ h]; [rewrite !eqxx|rewrite h in nxx].
  by case/orP: (Rr q) => [/eqP E|->]; rewrite ?orbT //; subst q; rewrite cl_refl in ncq.
Qed.

Lemma nice_top (L : lay) (x : L) C : nice L -> nice (top x C).
Proof. by case: C => //= *; [apply: nice_topI|apply: nice_topR|apply: nice_topR]. Qed.

Lemma nice_relab (L : lay) l : nice L -> nice (@Lay F L (@R F L) l).
Proof. by case. Qed.

(** Lemma 3.15 for IK4 *)
Lemma serves_top (L : lay) (x : L) C : nice L -> demand x C -> pol C = out -> serves x C (top x C).
Proof.
move=> nL; have [RT RL _] := nL; case: C => //= [A B|A] /hasf_sub.
  move=> S _; have SA : A \in sub F by apply: sub_trans S; rewrite /= inE mem_cat sub_refl orbT.
  have SB : B \in sub F by apply: sub_trans S; rewrite /= inE mem_cat sub_refl !orbT.
  have vx : validI x (x, i1) by rewrite /validI /= cl_refl //= eqxx.
  pose xh : topI x A B := exist _ (x, i1) vx.
  have v0 u : ~~ cl u x || R x x -> validI x (u, ord0).
    by rewrite /validI /=; case: (cl u x).
  have v2 u : cl u x -> R x x -> validI x (u, i2) by rewrite /validI /= => ->.
  have irr u : ~~ R x x -> cl u x -> u = x.
    by move=> n /orP[/eqP//|/andP[a b]]; case/negP: n; apply: RT b a.
  exists (fun u (p : topI x A B) => (val p).1 == u).
    split=> [u p C /eqP <-|u v p uv /eqP Ep|u v p uv /eqP Ep].
    - by rewrite /lab /=; case: ifP => _ h; rewrite ?hasf_add ?hasf_inputs ?h ?orbT.
    - have [/andP[cu cv]|nc] := boolP (cl u x && cl v x).
        have xx := cl_rfl nL cu cv uv.
        exists (exist _ (v, i2) (v2 v cv xx)) => //=.
        rewrite /topIR /= Ep cu cv /=; case: (val p).2 => -[|[|[|//]]] ? //=.
      have [cv|ncv] := boolP (cl v x); last first.
        exists (exist _ (v, ord0) (v0 v (introT orP (or_introl ncv)))) => //=.
        by rewrite /topIR /= Ep uv (negbTE ncv) andbF.
      have ncu : cl u x = false by move: nc; rewrite cv andbT => /negbTE.
      have [xx|nxx] := boolP (R x x).
        exists (exist _ (v, ord0) (v0 v (introT orP (or_intror xx)))) => //=.
        by rewrite /topIR /= Ep uv ncu.
      have vx' := irr _ nxx cv; have uv' : R u x by rewrite -vx'.
      by exists xh; rewrite /= ?vx' // /topIR /= Ep ncu uv'.
    - have [/andP[cu cv]|nc] := boolP (cl u x && cl v x).
        have xx := cl_rfl nL cu cv uv.
        exists (exist _ (u, ord0) (v0 u (introT orP (or_intror xx)))) => //=.
        by rewrite /topIR /= Ep cu cv /=; case: (val p).2 => -[|i] ?.
      have [cu|ncu] := boolP (cl u x); last first.
        exists (exist _ (u, ord0) (v0 u (introT orP (or_introl ncu)))) => //=.
        by rewrite /topIR /= Ep uv (negbTE ncu).
      have ncv : cl v x = false by move: nc; rewrite cu /= => /negbTE.
      have [xx|nxx] := boolP (R x x).
        exists (exist _ (u, ord0) (v0 u (introT orP (or_intror xx)))) => //=.
        by rewrite /topIR /= Ep uv ncv andbF.
      have ux' := irr _ nxx cu; have uv' : R x v by rewrite -ux'.
      by exists xh; rewrite /= ?ux' // /topIR /= Ep ncv andbF uv'.
  by exists xh; split; rewrite /= ?eqxx // /lab /= !hasf_add // !xpair_eqE !eqxx ?orbT.
move=> S _; have SA : A \in sub F by apply: sub_trans S; rewrite /= inE sub_refl orbT.
exists (fun u (p : topB x A) => p == Some u).
  split=> [u p C /eqP ->|u v p uv /eqP ->|u v p uv /eqP ->].
  - by rewrite /lab /= hasf_inputs.
  - by exists (Some v).
  - by exists (Some u).
by exists (Some x), None; split; rewrite //= ?re_refl // /lab /= hasf_add // eqxx.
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
