(** * Unfolding clusters (Construction 3.27, Lemma 7.4) *)
From Stdlib Require List.
From mathcomp Require Import all_ssreflect.
From IS4 Require Import Syntax Layers Loops Premises Finite.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section Unfold.
Variable F : form.
Notation lay := (lay F).

Definition isImp (C : form) := if C is Imp _ _ then true else false.

Section Constr.
Variables (L : lay) (x : L) (C : form) (n' : nat).
Hypothesis nI : nice L.
(** We unfold with [n = n'+1] rounds, so that [n >= 1]. *)
Notation n := n'.+1.

(** In each round, the copy of [x] comes last. *)
Definition pos (u : L) : nat := if u == x then #|L| else enum_rank u.
Lemma pos_inj : injective pos.
Proof.
have lt (u : L) : enum_rank u < #|L| by apply: ltn_ord.
move=> u v; rewrite /pos; case: eqP => [->|_]; case: eqP => [->|_] // E.
- by have := lt v; rewrite -E ltnn.
- by have := lt u; rewrite E ltnn.
- by apply/enum_rank_inj/val_inj.
Qed.
Lemma pos_x u : pos u <= pos x.
Proof. by rewrite {2}/pos eqxx /pos; case: eqP => // _; apply/ltnW/ltn_ord. Qed.

(** Number of rounds for the cluster of [u] *)
Definition rounds (u : L) : nat :=
  if sgl u then 1 else if isImp C && cl u x then n + n else n.
Lemma rounds_max u : rounds u <= n + n.
Proof. by rewrite /rounds; case: ifP => // _; case: ifP => // _; apply: leq_addr. Qed.
Lemma sgl_cl (u v : L) : cl u v -> sgl u -> u = v.
Proof. by move=> c /forallP/(_ v); rewrite cl_sym c => /eqP. Qed.
Lemma sgl_eq (u v : L) : cl u v -> sgl u = sgl v.
Proof.
move=> c; apply/idP/idP => s; first by rewrite -(sgl_cl c s).
by rewrite cl_sym in c; rewrite -(sgl_cl c s).
Qed.
Lemma cl_eq (u v w : L) : cl u v -> cl u w = cl v w.
Proof. by move=> c; apply/idP/idP; apply: cl_trans nI _; rewrite // cl_sym. Qed.
Lemma rounds_cl (u v : L) : cl u v -> rounds u = rounds v.
Proof. by move=> c; rewrite /rounds (sgl_eq c) (cl_eq x c). Qed.

Definition unfV : finType := {p : L * 'I_(n + n) | p.2 < rounds p.1}.
Definition unfR : rel unfV := fun p q =>
  let: (u, i) := val p in let: (v, j) := val q in
  if cl u v then (i < j) || ((i == j) && (pos u <= pos v)) else R u v.
Definition unf : lay := @Lay F unfV unfR (fun p => lb (val p).1).

Lemma unfR_R (p q : unf) : R p q -> R (val p).1 (val q).1.
Proof. by case: p q => -[u i] ? [[v j] ?]; rewrite /= /unfR /=; case: ifP => // /andP[]. Qed.

(** [L^(n)] is below [L] *)
Lemma unf_hle : hle unf L.
Proof. by apply/hleP; exists (fun p => (val p).1); apply/homP; split=> // p q /unfR_R. Qed.

Lemma unf_proper : proper unf.
Proof.
move=> p q pq qp; have Rpq := unfR_R pq; have Rqp := unfR_R qp.
apply/val_inj; case: p q pq qp Rpq Rqp => -[u i] ? [[v j] ?] /=; rewrite /unfR /= => + + uv vu.
rewrite /cl uv vu /= => /orP[ij|/andP[/eqP-> uv']] /orP[ji|/andP[/eqP E vu']].
- by have := ltn_trans ij ji; rewrite ltnn.
- by rewrite E ltnn in ij.
- by rewrite ltnn in ji.
- by congr (_, _); apply: pos_inj; apply/eqP; rewrite eqn_leq uv' vu'.
Qed.

Lemma unf_nice : nice unf.
Proof.
split.
- by case=> -[u i] h; rewrite /= /unfR /= cl_refl // eqxx leqnn orbT.
- move=> p q s pq qs; have := unfR_R pq; have := unfR_R qs.
  case: p q s pq qs => -[u i] ? [[v j] ?] [[w k] ?]; rewrite /= /unfR /= => pq qs vw uv.
  have uw := nT nI uv vw; case: ifP => // cw.
  have cv : cl v u by apply: (cl_mid (x := u) nI _ _ uv vw); rewrite ?cl_refl // cl_sym.
  have cv' : cl v w := cl_trans nI cv cw.
  rewrite cl_sym in cv; rewrite cv in pq; rewrite cv' in qs.
  case/orP: pq => [ij|/andP[/eqP-> uv']]; case/orP: qs => [jk|/andP[/eqP E vw']].
  + by rewrite (ltn_trans ij jk).
  + by rewrite -E ij.
  + by rewrite jk.
  + by rewrite E eqxx (leq_trans uv' vw') orbT.
- move=> p q s ps qs; have := unfR_R ps; have := unfR_R qs.
  case: p q s ps qs => -[u i] ? [[v j] ?] [[w k] ?]; rewrite /= /unfR /= => _ _ vw uw.
  rewrite (cl_sym v u); case: ifP => c; last exact: (nL nI uw vw).
  case: (ltngtP i j) => [//|//|/val_inj->] /=; rewrite ?orbT //; rewrite eqxx /=; exact: leq_total.
- have [r Hr] := nr nI.
  case: (arg_minnP (P := fun u => cl u r) pos (cl_refl r nI)) => m cm mmin.
  have r0 : (m, ord0 : 'I_(n + n)).2 < rounds (m, ord0 : 'I_(n + n)).1.
    by rewrite /= /rounds; do 2?case: ifP.
  exists (exist _ (m, ord0) r0) => -[[u i] h]; rewrite /= /unfR /=.
  case: ifP => c; last by case/andP: cm => mr _; exact: (nT nI mr (Hr u)).
  have mu : pos m <= pos u by apply: mmin; apply: cl_trans nI _ cm; rewrite cl_sym.
  by rewrite mu andbT orbC -leq_eqVlt.
Qed.

(** The label [x*]: the last label of the first [n] rounds *)
Definition xsi : 'I_(n + n) := if sgl x then ord0 else inord n'.
Lemma xsi_val : xsi = (if sgl x then 0 else n') :> nat.
Proof. by rewrite /xsi; case: ifP => // _; rewrite inordK // ltnS leq_addr. Qed.
Lemma xs_ok : (x, xsi).2 < rounds (x, xsi).1.
Proof.
rewrite /= xsi_val /rounds; case: ifP => // _; rewrite cl_refl // andbT.
by case: ifP => _ //; rewrite addSn ltnS leq_addr.
Qed.
Definition xs : unf := exist _ (x, xsi) xs_ok.

(** The copy of [u] in round [i] *)
Definition cp (u : L) (i : nat) : unf := insubd xs (u, inord i).
Lemma cpE u i : i < rounds u -> val (cp u i) = (u, inord i) /\ (inord i : 'I_(n + n)) = i :> nat.
Proof.
move=> h; have E : (inord i : 'I_(n + n)) = i :> nat by apply: inordK; apply: leq_trans h (rounds_max u).
by rewrite /cp val_insubd /= E h.
Qed.

Lemma cp_lb u i : i < rounds u -> lb (cp u i) = lb u.
Proof. by move=> h; rewrite /= (cpE h).1. Qed.

Lemma cp_R (u v : L) i j : i < rounds u -> j < rounds v -> R u v ->
  (cl u v -> i < j) -> R (cp u i) (cp v j).
Proof.
move=> hu hv uv H; have [E1 E2] := cpE hu; have [E3 E4] := cpE hv.
by rewrite /= /unfR E1 E3 E2 E4; case: ifP => // /H ->.
Qed.

Lemma cp_xs (u : L) i : i < rounds u -> R u x -> (cl u x -> i <= xsi) -> R (cp u i) xs.
Proof.
move=> hu ux H; have [E1 E2] := cpE hu; rewrite /= /unfR E1 /= .
case: ifP => // /H le; have : (inord i : 'I_(n + n)) <= xsi by rewrite E2.
by rewrite leq_eqVlt pos_x andbT orbC -val_eqE.
Qed.

Lemma xs_cp (u : L) i : i < rounds u -> R x u -> (cl x u -> xsi < i) -> R xs (cp u i).
Proof.
move=> hu ux H; have [E1 E2] := cpE hu; rewrite /= /unfR E1 /= E2.
by case: ifP => // /H ->.
Qed.
End Constr.

(** ** The Unfolding Lemma *)
Section Main.
Variable P : seq lay.
Hypothesis Pn : forall K, List.In K P -> nice K /\ proper K.
Variables (L : lay) (x : L) (C : form).
Hypothesis nI : nice L.
Hypothesis Hd : dead P x C.
Notation N := (Nmax P).
Notation U := (unf x C N).

(** Quiet rounds: along [N+1] consecutive rounds through a cluster, there is
  at least one in which all labels are equivalent. *)
Definition quiet (M : lay) (f : L -> nat -> M) (u : L) (i : nat) :=
  [forall v, forall w, cl u v ==> cl u w ==> (Phi P (f v i) == Phi P (f w i))].

Lemma quiet_ex (M : lay) (f : L -> nat -> M) u s : nice M -> ss M ->
  (forall v w i j, cl u v -> cl u w -> s <= i -> i < j -> j < s + N.+1 -> R (f v i) (f w j)) ->
  has (quiet f u) (iota s N.+1).
Proof.
move=> nM sM H; apply: contraT => /hasPn nq.
suff [S lt _] : exists2 S : {set sform F + XP P}, N.+1 <= #|S| &
    forall i w, N.+1 <= i -> i < N.+1 -> cl u w -> S \subset Phi P (f w (s + i)).
  by move: lt; rewrite ltnNge max_card.
have : N.+1 <= N.+1 by [].
elim: {1 3 4}N.+1 => [_|j IH lt]; first by exists set0 => // *; apply: sub0set.
have [S cS HS] := IH (ltnW lt).
have : ~~ quiet f u (s + j) by apply: nq; rewrite mem_iota leq_addr ltn_add2l.
case/forallPn=> v /forallPn[w]; rewrite !negb_imply => /and3P[uv uw ne].
have next (v0 : L) : cl u v0 -> forall i w0, j.+1 <= i -> i < N.+1 -> cl u w0 ->
    Phi P (f v0 (s + j)) \subset Phi P (f w0 (s + i)).
  move=> c0 i w0 ji iN c1; apply: (leP_R P nM sM); apply: H => //; rewrite ?leq_addr ?ltn_add2l //.
have Sv := HS j v (leqnn _) lt uv; have Sw := HS j w (leqnn _) lt uw.
have [E|nv] := eqVneq S (Phi P (f v (s + j))); last first.
  exists (Phi P (f v (s + j))); last exact: next.
  by apply: leq_ltn_trans cS _; apply: proper_card; rewrite properEneq nv.
exists (Phi P (f w (s + j))); last exact: next.
by apply: leq_ltn_trans cS _; apply: proper_card; rewrite properEneq E ne -E.
Qed.

(** The first quiet round *)
Definition qr (M : lay) (f : L -> nat -> M) (s : nat) (u : L) : nat :=
  nth 0 [seq i <- iota s N.+1 | quiet f u i] 0.

Lemma qrP (M : lay) (f : L -> nat -> M) s u : has (quiet f u) (iota s N.+1) ->
  [/\ s <= qr f s u, qr f s u < s + N.+1 & quiet f u (qr f s u)].
Proof.
rewrite has_filter => ne; have : qr f s u \in [seq i <- iota s N.+1 | quiet f u i].
  by apply: mem_nth; rewrite lt0n size_eq0.
by rewrite mem_filter mem_iota => /and3P[? ? ?].
Qed.

Lemma qr_cl (M : lay) (f : L -> nat -> M) s u v : cl u v -> qr f s u = qr f s v.
Proof.
move=> c; rewrite /qr; congr nth; apply: eq_filter => i; rewrite /quiet.
by apply: eq_forallb => a; apply: eq_forallb => b; rewrite !(cl_eq nI _ c).
Qed.

(** Steps 4 and 5 of the proof: folding back *)
Lemma fold_back (M : lay) (m : top x C -> M) : good P M ->
  (forall z, lb z \subset lb (m z)) -> (forall z1 z2, R z1 z2 -> leP P (m z1) (m z2)) -> False.
Proof.
move=> [nM sM oM] Hl HR.
pose M' : lay := Lay (@R F (top x C)) (fun z => lb (m z)).
have nM' : nice M' by apply/nice_relab/nice_top.
have sM' : ss M' by apply: (copy_ss (P := P) (L := M') (M := M) (m := m) nM sM).
have oM' : ~~ blocked P M' by apply: (copy_open Pn (L := M') (M := M) (m := m) nM' nM).
have [k kin ksub] := semisat_min (l := @lb F (top x C)) Hl sM'.
case/negP: oM'; have [_ /(_ (Lay (@R F (top x C)) k)) B] := Hd.
apply: (@blocked_hom F P (Lay (@R F (top x C)) k) M' (fun z => z)); first by apply/homP; split.
apply: B; apply/List.in_map_iff; by exists k.
Qed.

(** The choice of rounds, for the copies of [U] in [M] given by [e] *)
Section Choice.
Variables (M : lay) (e : U -> M).
Hypotheses (nM : nice M) (sM : ss M).
Hypothesis eR : forall p q, R p q -> R (e p) (e q).
Notation f := (fun u i => e (cp x C N nI u i)).

Definition q0 (u : L) := if sgl u then 0 else qr f 0 u.
Definition q1 (u : L) := qr f N.+1 u.

Lemma rounds_ge u : ~~ sgl u -> N.+1 <= rounds x C N u.
Proof. by move=> /negbTE ns; rewrite /rounds ns; case: ifP => // _; apply: leq_addr. Qed.

Lemma q0P u : [/\ q0 u < rounds x C N u, ~~ sgl u -> q0 u < N.+1 &
  forall v, cl u v -> q0 u = q0 v /\ leP P (f u (q0 u)) (f v (q0 v))].
Proof.
have [su|nsu] := boolP (sgl u).
  split=> [||v c]; rewrite /q0 /rounds ?su //.
  by have <- := sgl_cl c su; rewrite su; split=> //; apply: leP_refl.
have rg := rounds_ge nsu.
have H : has (quiet f u) (iota 0 N.+1).
  apply: quiet_ex => // v w i j uv uw _ ij jN; apply: eR.
  have rv : rounds x C N v = rounds x C N u by rewrite (rounds_cl _ _ _ nI uv).
  have rw : rounds x C N w = rounds x C N u by rewrite (rounds_cl _ _ _ nI uw).
  apply: cp_R; rewrite ?rv ?rw //; first by apply: leq_trans rg; apply: ltn_trans ij jN.
    exact: leq_trans jN rg.
  by have /andP[] : cl v w by rewrite -(cl_eq nI _ uv).
have [_ lt qt] := qrP H; rewrite add0n in lt.
have Eu : q0 u = qr f 0 u by rewrite /q0 (negbTE nsu).
rewrite Eu; split=> // [|v c]; first exact: leq_trans lt rg.
have -> : q0 v = qr f 0 u by rewrite /q0 -(sgl_eq c) (negbTE nsu) (qr_cl _ _ c).
split=> //; move/forallP/(_ u)/forallP/(_ v): qt; rewrite c cl_refl //= => /eqP E.
by rewrite /leP E.
Qed.

Lemma q1P u : isImp C -> cl u x -> ~~ sgl u -> [/\ N.+1 <= q1 u, q1 u < rounds x C N u &
  forall v, cl u v -> leP P (f u (q1 u)) (f v (q1 v))].
Proof.
move=> iC ux nsu; have rg : rounds x C N u = N.+1 + N.+1 by rewrite /rounds (negbTE nsu) iC ux.
have H : has (quiet f u) (iota N.+1 N.+1).
  apply: quiet_ex => // v w i j uv uw _ ij jN; apply: eR.
  have rv : rounds x C N v = rounds x C N u by rewrite (rounds_cl _ _ _ nI uv).
  have rw : rounds x C N w = rounds x C N u by rewrite (rounds_cl _ _ _ nI uw).
  apply: cp_R; rewrite ?rv ?rw ?rg //; first exact: ltn_trans ij jN.
  by have /andP[] : cl v w by rewrite -(cl_eq nI _ uv).
have [ge lt qt] := qrP H; rewrite rg; split=> // v c.
rewrite /q1 -(qr_cl _ _ c).
move/forallP/(_ u)/forallP/(_ v): qt; rewrite c cl_refl //= => /eqP E.
by rewrite /leP E.
Qed.

(** [z1 R z2] in different clusters, or in the same quiet round *)
Lemma q0_le u v : R u v -> leP P (f u (q0 u)) (f v (q0 v)).
Proof.
move=> uv; have [r1 _ H] := q0P u; have [r2 _ _] := q0P v.
have [c|nc] := boolP (cl u v); first by have [] := H v c.
by apply: (leP_R P nM sM); apply/eR/cp_R => // c; rewrite c in nc.
Qed.

Lemma q0_xs u : R u x -> R (cp x C N nI u (q0 u)) (xs x C N nI).
Proof.
move=> ux; have [r1 lt _] := q0P u; apply: cp_xs => // c.
rewrite xsi_val -(sgl_eq c); case: ifP => su; first by rewrite /q0 su.
by rewrite -ltnS; apply: lt; rewrite su.
Qed.
End Choice.

End Main.

(** Lemma 7.4.  The bound on the number of rounds is
  [Nmax P + 1 = sub(F) + |X_P| + 1], as in (10). *)
Theorem unfolding (P : seq lay) (L : lay) (x : L) (C : form) (nI : nice L) :
  (forall K, List.In K P -> nice K /\ proper K) -> dead P x C ->
  forall M, List.In M (prems (xs x C (Nmax P) nI) C) -> blocked P M.
Proof.
move=> Pn Hd M MI; apply: contraT => oM; exfalso; move: Hd M MI oM.
case: C => [|a|A B|A B|A B|A|A] Hd M MI oM; try (by case: Hd).
- (* implication *)
  set C := Imp A B in Hd MI; pose x' := xs x C (Nmax P) nI.
  have nU := unf_nice x C (Nmax P) nI; have pU : proper (unf x C (Nmax P)) by exact: unf_proper.
  have [nM sM] := prem_nice nU MI.
  case: (in_prems MI) => l [EM _ Hl _]; subst M.
  pose U := unf x C (Nmax P).
  pose ph (p : U) : 'I_3 := if p == x' then i1 else ord0.
  have clx (p : U) : cl p x' = (p == x').
    apply/idP/eqP => [/andP[a b]|->]; [exact: pU|exact: cl_refl].
  have sx' : sgl x' by apply/forallP=> p; rewrite clx implybb.
  have vp (p : U) : validI x' (p, ph p).
    by rewrite /validI /= clx /ph; case: eqP => // _; rewrite eqxx.
  pose M := Lay (@R F (top x' C)) l.
  pose e (p : U) : M := exist _ (p, ph p) (vp p).
  have eR (p q : U) : R p q -> R (e p) (e q).
    move=> pq; apply/andP; split; first exact: pq.
    apply/implyP=> /=; rewrite !clx /ph => /andP[/eqP-> /eqP->].
    by rewrite eqxx.
  have lbe (p : U) : inputs (lb p) \subset lb (e p).
    apply: subset_trans (Hl (e p)); rewrite /= /ph; case: ifP => // _.
    apply/subfP=> b D h; have [dC _] := Hd; have SC := hasf_sub (proj2 (andP dC)).
    have SA : A \in sub F by apply: sub_trans SC; rewrite /= inE mem_cat sub_refl orbT.
    have SB : B \in sub F by apply: sub_trans SC; rewrite /= inE mem_cat sub_refl !orbT.
    by rewrite !hasf_add // h !orbT.
  pose r0 := q0 (P := P) nI e; pose r1 := q1 (P := P) nI e.
  pose f (u : L) i := e (cp x C (Nmax P) nI u i).
  pose m (z : top x C) : M := if (val z).2 == i1 then e x' else
     if (val z).2 == i2 then f (val z).1 (r1 (val z).1) else f (val z).1 (r0 (val z).1).
  have R0 := q0P nI nM sM eR; have R1 := q1P nI nM sM eR.
  have cc (u v : L) : cl u x -> cl v x -> cl u v.
    by move=> cu cv; apply: (cl_trans nI cu); rewrite cl_sym.
  apply: (@fold_back P Pn L x C nI Hd M m); first by split.
    move=> [[u i] vz]; rewrite /m /=; case: ifP => [/eqP Ei|n1].
      have ux : u = x by move: vz; rewrite /validI /= Ei eqxx; case: ifP => // _ /eqP.
      by apply: subset_trans (Hl (e x')); rewrite /= /ph eqxx /= ux.
    case: ifP => [/eqP Ei|n2].
      have [cu nsu] : cl u x /\ ~~ sgl u.
        move: vz; rewrite /validI /= Ei; case: ifP => // cu nsx; by rewrite (sgl_eq cu).
      have [_ rl _] := R1 u isT cu nsu.
      by rewrite -(cp_lb nI rl); apply: lbe.
    have [rl _ _] := R0 u; by rewrite -(cp_lb nI rl); apply: lbe.
  move=> [[u i] vu] [[v j] vv]; rewrite /= /topIR /m /= => /andP[uv /implyP phs].
  have vx1 (w : L) (k : 'I_3) : validI x (w, k) -> k == i1 -> w = x.
    by rewrite /validI /= => + /eqP Ek; rewrite Ek eqxx; case: ifP => // _ /eqP.
  have vx2 (w : L) (k : 'I_3) : validI x (w, k) -> k == i2 -> cl w x /\ ~~ sgl w.
    by rewrite /validI /= => + /eqP Ek; rewrite Ek /=; case: ifP => // cw nsx; rewrite (sgl_eq cw).
  have vx0 (w : L) (k : 'I_3) : k == i1 = false -> k == i2 = false -> k = ord0.
    by case: k => -[|[|[|k]]] h //= _ _; apply: val_inj.
  have xsN : xsi x (Nmax P) < (Nmax P).+1 by rewrite xsi_val; case: ifP.
  case: ifP => [i_1|i_n1].
    have ux := vx1 _ _ vu i_1; subst u.
    case: ifP => [_|j_n1]; first exact: leP_refl.
    case: ifP => [j_2|j_n2].
      have [cv nsv] := vx2 _ _ vv j_2; have [ge lt _] := R1 v isT cv nsv.
      apply: (leP_R P nM sM); apply: (eR); apply: xs_cp => // _; exact: leq_trans xsN ge.
    have Ej := vx0 v j j_n1 j_n2; have [lt _ _] := R0 v.
    apply: (leP_R P nM sM); apply: (eR); apply: xs_cp => // c; exfalso.
    move: phs; rewrite cl_refl // (cl_sym v x) c (eqP i_1) Ej /=; by move/(_ isT).
  case: ifP => [i_2|i_n2].
    have [cu nsu] := vx2 _ _ vu i_2; have [geu ltu Hu] := R1 u isT cu nsu.
    case: ifP => [j_1|j_n1].
      have vx := vx1 _ _ vv j_1; subst v; move: phs.
      by rewrite cu cl_refl // (eqP i_2) (eqP j_1) => /(_ isT).
    case: ifP => [j_2|j_n2].
      have [cv nsv] := vx2 _ _ vv j_2; exact: Hu (cc _ _ cu cv).
    have Ej := vx0 v j j_n1 j_n2; have [lt _ _] := R0 v.
    apply: (leP_R P nM sM); apply: (eR); apply: cp_R => // c; exfalso.
    have cv : cl v x by apply: (cl_trans nI _ cu); rewrite cl_sym.
    by move: phs; rewrite cu cv (eqP i_2) Ej => /(_ isT).
  have [ltu lu _] := R0 u.
  case: ifP => [j_1|j_n1].
    have vx := vx1 _ _ vv j_1; subst v.
    by apply: (leP_R P nM sM); apply: (eR); apply: (q0_xs nI nM sM eR).
  case: ifP => [j_2|j_n2].
    have [cv nsv] := vx2 _ _ vv j_2; have [ge lt _] := R1 v isT cv nsv.
    apply: (leP_R P nM sM); apply: (eR); apply: cp_R => // c.
    by apply: leq_trans ge; apply: lu; rewrite (sgl_eq c).
  exact: (q0_le nI nM sM eR).
- (* box *)
  set C := Box A in Hd MI; pose x' := xs x C (Nmax P) nI.
  have nU := unf_nice x C (Nmax P) nI.
  have [nM sM] := prem_nice nU MI.
  case: (in_prems MI) => l [EM _ Hl _]; subst M.
  pose U := unf x C (Nmax P); pose M := Lay (@R F (top x' C)) l.
  pose e : U -> M := Some.
  have eR (p q : U) : R p q -> R (e p) (e q) by [].
  pose r0 := q0 (P := P) nI e.
  pose m (z : top x C) : M := if z is Some u then e (cp x C (Nmax P) nI u (r0 u)) else None.
  have R0 := q0P nI nM sM eR.
  apply: (@fold_back P Pn L x C nI Hd M m); first by split.
    case=> [u|]; last exact: (Hl None).
    have [rl _ _] := R0 u; apply: subset_trans (Hl (m (Some u))).
    by rewrite /= (cpE nI rl).1.
  case=> [u|] [v|] //= uv; [exact: (q0_le nI nM sM eR)| |exact: leP_refl].
  by apply: (leP_R P nM sM); apply: (q0_xs nI nM sM eR).
- (* diamond *)
  set C := Dia A in Hd MI; pose x' := xs x C (Nmax P) nI.
  have nU := unf_nice x C (Nmax P) nI.
  have [nM sM] := prem_nice nU MI.
  case: (in_prems MI) => l [EM _ Hl _]; subst M.
  pose U := unf x C (Nmax P); pose M := Lay (@R F (top x' C)) l.
  pose e : U -> M := Some.
  have eR (p q : U) : R p q -> R (e p) (e q) by [].
  pose r0 := q0 (P := P) nI e.
  pose m (z : top x C) : M := if z is Some u then e (cp x C (Nmax P) nI u (r0 u)) else None.
  have R0 := q0P nI nM sM eR.
  apply: (@fold_back P Pn L x C nI Hd M m); first by split.
    case=> [u|]; last exact: (Hl None).
    have [rl _ _] := R0 u; apply: subset_trans (Hl (m (Some u))).
    by rewrite /= (cpE nI rl).1.
  case=> [u|] [v|] //= uv; [exact: (q0_le nI nM sM eR)| |exact: leP_refl].
  by apply: (leP_R P nM sM); apply: (q0_xs nI nM sM eR).
Qed.

(** What is learned from a dead end: the smallest unfolding that works
  (Definition 3.28). *)
Definition works (P : seq lay) (L : lay) (x : L) (C : form) (nI : nice L) (n' : nat) :=
  all (blocked P) (prems (xs x C n' nI) C).

Lemma works_ex (P : seq lay) (L : lay) (x : L) (C : form) (nI : nice L) :
  (forall K, List.In K P -> nice K /\ proper K) -> dead P x C -> exists n', works P x C nI n'.
Proof.
move=> Pn Hd; exists (Nmax P); have := unfolding (nI := nI) Pn Hd; rewrite /works.
by elim: (prems _ _) => //= M s IH H; rewrite (H M) ?IH //; [move=> N ?; apply: H; right|left].
Qed.

Definition learn (P : seq lay) (L : lay) (x : L) (C : form) (nI : nice L)
  (Pn : forall K, List.In K P -> nice K /\ proper K) (Hd : dead P x C) : lay :=
  unf x C (ex_minn (works_ex nI Pn Hd)).

Lemma learn_dead (P : seq lay) (L : lay) (x : L) (C : form) (nI : nice L)
  (Pn : forall K, List.In K P -> nice K /\ proper K) (Hd : dead P x C) :
  [/\ nice (learn nI Pn Hd), proper (learn nI Pn Hd), hle (learn nI Pn Hd) L &
    exists y : learn nI Pn Hd, dead P y C].
Proof.
rewrite /learn; case: ex_minnP => n' w _; split;
  [exact: unf_nice|exact: unf_proper|exact: unf_hle|exists (xs x C n' nI)].
split; first by have [] := Hd.
move: w; rewrite /works; elim: (prems _ _) => //= M s IH /andP[bM /IH H] N [<-//|]; exact: H.
Qed.

(** The number of rounds is at most [sub(F) + |X_P| + 1]. *)
Lemma learn_bound (P : seq lay) (L : lay) (x : L) (C : form) (nI : nice L)
  (Pn : forall K, List.In K P -> nice K /\ proper K) (Hd : dead P x C) :
  ex_minn (works_ex nI Pn Hd) <= Nmax P.
Proof.
case: ex_minnP => n' _; apply; have := unfolding (nI := nI) Pn Hd; rewrite /works.
by elim: (prems _ _) => //= M s IH H; rewrite (H M) ?IH //; [move=> N ?; apply: H; right|left].
Qed.
End Unfold.
