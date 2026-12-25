(** * Unfolding clusters for IK4 (Section 9.3, Lemma 9.8) *)
From Stdlib Require List.
From mathcomp Require Import all_ssreflect.
From IS4 Require Import Syntax Layers Loops Premises Finite Unfold
  K4Layers K4Loops K4Premises K4Finite.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section Unfold.
Variable F : form.
Notation lay := (lay F).

Section Constr.
Variables (L : lay) (x : L) (C : form) (n' : nat).
Hypothesis nI : nice L.
Notation n := n'.+1.
Notation pos := (pos x).

(** Every reflexive cluster becomes a chain of rounds, also if it has only one
  label. *)
Definition rounds (u : L) : nat :=
  if ~~ R u u then 1 else if isImp C && cl u x then n + n else n.
Lemma rounds_max u : rounds u <= n + n.
Proof. by rewrite /rounds; case: ifP => // _; case: ifP => // _; apply: leq_addr. Qed.
Lemma irr_cl (u v : L) : cl u v -> ~~ R u u -> u = v.
Proof. by move=> /orP[/eqP//|/andP[a b]] /negP[]; apply: (nT nI) a b. Qed.
Lemma rfl_eq (u v : L) : cl u v -> R u u = R v v.
Proof.
move=> c; apply/idP/idP => h; first by rewrite cl_sym in c; apply: (cl_R nI c c h).
exact: (cl_R nI c c h).
Qed.
Lemma cl_eq (u v w : L) : cl u v -> cl u w = cl v w.
Proof. by move=> c; apply/idP/idP; apply: cl_trans nI _; rewrite // cl_sym. Qed.
Lemma rounds_cl (u v : L) : cl u v -> rounds u = rounds v.
Proof. by move=> c; rewrite /rounds (rfl_eq c) (cl_eq x c). Qed.

Definition unfV : finType := {p : L * 'I_(n + n) | p.2 < rounds p.1}.
Definition unfR : rel unfV := fun p q =>
  let: (u, i) := val p in let: (v, j) := val q in
  if cl u v then (i < j) || ((i == j) && (pos u < pos v)) else R u v.
Definition unf : lay := @Lay F unfV unfR (fun p => lb (val p).1).

Lemma unfR_R (p q : unf) : R p q -> R (val p).1 (val q).1.
Proof.
case: p q => -[u i] /= hi [[v j] /= hj]; rewrite /= /unfR /=; case: ifP => // c.
have [uu _|nuu] := boolP (R u u); first by apply: (cl_R nI (x := u) _ _ uu); rewrite ?cl_refl // cl_sym.
have E := irr_cl c nuu; subst v; move: hi hj; rewrite /rounds nuu !ltnS !leqn0 => /eqP-> /eqP->.
by rewrite !ltnn andbF.
Qed.

Lemma unf_hle : hle unf L.
Proof. by apply/hleP; exists (fun p => (val p).1); apply/homP; split=> // p q /unfR_R. Qed.

Lemma unf_proper : proper unf.
Proof. by case=> -[u i] h; rewrite /= /unfR /= cl_refl !ltnn andbF. Qed.

Lemma unf_nice : nice unf.
Proof.
split.
- move=> p q s pq qs; have := unfR_R pq; have := unfR_R qs.
  case: p q s pq qs => -[u i] ? [[v j] ?] [[w k] ?]; rewrite /= /unfR /= => pq qs vw uv.
  have uw := nT nI uv vw; case: ifP => // cw.
  have cv : cl v u by apply: (cl_mid (x := u) nI _ _ (reR uv) (reR vw)); rewrite ?cl_refl // cl_sym.
  have cv' : cl v w := cl_trans nI cv cw.
  rewrite cl_sym in cv; rewrite cv in pq; rewrite cv' in qs.
  case/orP: pq => [ij|/andP[/eqP-> uv']]; case/orP: qs => [jk|/andP[/eqP E vw']].
  + by rewrite (ltn_trans ij jk).
  + by rewrite -E ij.
  + by rewrite jk.
  + by rewrite E eqxx (ltn_trans uv' vw') orbT.
- move=> p q s ps qs; have := unfR_R ps; have := unfR_R qs.
  rewrite /re -val_eqE; case: p q s ps qs => -[u i] ? [[v j] ?] [[w k] ?]; rewrite /= /unfR /= => _ _ vw uw.
  rewrite (cl_sym v u); case: ifP => c; last first.
    case/orP: (nL nI uw vw) => [/orP[/eqP E|->]|->]; rewrite ?orbT //.
    by rewrite E cl_refl in c.
  case: (ltngtP i j) => [//|//|/val_inj->] /=; rewrite ?orbT //; rewrite !eqxx /=.
  case: (ltngtP (pos u) (pos v)) => [//|//|/pos_inj->]; rewrite ?orbT //; by rewrite eqxx.
- have [r Hr] := nr nI.
  case: (arg_minnP (P := fun u => cl u r) pos (cl_refl r)) => m cm mmin.
  have r0 : (m, ord0 : 'I_(n + n)).2 < rounds (m, ord0 : 'I_(n + n)).1.
    by rewrite /= /rounds; do 2?case: ifP.
  exists (exist _ (m, ord0) r0) => -[[u i] h]; rewrite /re -val_eqE /= /unfR /=.
  case: ifP => c; last first.
    have : re m u by apply: (reT nI) (Hr u); apply: cl_re.
    by case/orP=> [/eqP E|->]; rewrite ?orbT //; rewrite E cl_refl in c.
  have mu : pos m <= pos u by apply: mmin; apply: cl_trans nI _ cm; rewrite cl_sym.
  case: i h => -[|i] hi h /=; last by rewrite orbT.
  move: mu; rewrite leq_eqVlt => /orP[/eqP/pos_inj->|->]; last by rewrite orbT.
  by rewrite xpair_eqE !eqxx.
Qed.

(** The label [x*]: the last label of the first [n] rounds *)
Definition xsi : 'I_(n + n) := if ~~ R x x then ord0 else inord n'.
Lemma xsi_val : xsi = (if ~~ R x x then 0 else n') :> nat.
Proof. by rewrite /xsi; case: ifP => // _; rewrite inordK // ltnS leq_addr. Qed.
Lemma xs_ok : (x, xsi).2 < rounds (x, xsi).1.
Proof.
rewrite /= xsi_val /rounds; case: ifP => // _; rewrite cl_refl // andbT.
by case: ifP => _ //; rewrite addSn ltnS leq_addr.
Qed.
Definition xs : unf := exist _ (x, xsi) xs_ok.

Definition cp (u : L) (i : nat) : unf := insubd xs (u, inord i).
Lemma cpE u i : i < rounds u -> val (cp u i) = (u, inord i) /\ (inord i : 'I_(n + n)) = i :> nat.
Proof.
move=> h; have E : (inord i : 'I_(n + n)) = i :> nat by apply: inordK; apply: leq_trans h (rounds_max u).
by rewrite /cp val_insubd /= E h.
Qed.

Lemma cp_lb u i : i < rounds u -> lb (cp u i) = lb u.
Proof. by move=> h; rewrite /= (cpE h).1. Qed.

Lemma cp_R (u v : L) i j : i < rounds u -> j < rounds v -> re u v ->
  (cl u v -> i < j) -> R (cp u i) (cp v j).
Proof.
move=> hu hv uv H; have [E1 E2] := cpE hu; have [E3 E4] := cpE hv.
rewrite /= /unfR E1 E3 E2 E4; case: ifP => [/H ->//|c].
by case/orP: uv => // /eqP E; rewrite E cl_refl in c.
Qed.

(** The copy of [x] in the last of the first rounds is [x*] itself. *)
Lemma cp_xs (u : L) i : i < rounds u -> re u x -> (cl u x -> i <= xsi) -> re (cp u i) xs.
Proof.
move=> hu ux H; have [E1 E2] := cpE hu; rewrite /re -val_eqE E1 /= /unfR E1 /=.
case: ifP => c; last by case/orP: ux => [/eqP E|->]; rewrite ?orbT //; rewrite E cl_refl in c.
have : (inord i : 'I_(n + n)) <= xsi by rewrite E2 H.
rewrite leq_eqVlt => /orP[E|->]; last by rewrite orbT.
have {}E : inord i = xsi by apply/val_inj/eqP.
have := pos_x x u; rewrite leq_eqVlt E eqxx => /orP[/eqP/pos_inj->|->]; by rewrite ?eqxx ?orbT.
Qed.

Lemma xs_cp (u : L) i : i < rounds u -> re x u -> (cl x u -> xsi < i) -> R xs (cp u i).
Proof.
move=> hu ux H; have [E1 E2] := cpE hu; rewrite /= /unfR E1 /= E2.
case: ifP => [/H ->//|c]; by case/orP: ux => // /eqP E; rewrite E cl_refl in c.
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

(** Quiet rounds (Lemma 9.7) *)
Definition quiet (M : lay) (f : L -> nat -> M) (u : L) (i : nat) :=
  [forall v, forall w, cl u v ==> cl u w ==> leP P (f v i) (f w i)].

Lemma quiet_ex (M : lay) (f : L -> nat -> M) u s : nice M -> ss M ->
  (forall v w i j, cl u v -> cl u w -> s <= i -> i < j -> j < s + N.+1 -> R (f v i) (f w j)) ->
  has (quiet f u) (iota s N.+1).
Proof.
move=> nM sM H; apply: contraT => /hasPn nq.
suff [S lt _] : exists2 S : {set sform F + XP P}, N.+1 <= #|S| &
    forall i w, N.+1 <= i -> i < N.+1 -> cl u w -> S \subset Have P (f w (s + i)).
  by move: lt; rewrite ltnNge max_card.
have : N.+1 <= N.+1 by [].
elim: {1 3 4}N.+1 => [_|j IH lt]; first by exists set0 => // *; apply: sub0set.
have [S cS HS] := IH (ltnW lt).
have : ~~ quiet f u (s + j) by apply: nq; rewrite mem_iota leq_addr ltn_add2l.
case/forallPn=> v /forallPn[w]; rewrite !negb_imply => /and3P[uv uw ne].
have Sv := HS j v (leqnn _) lt uv; have Sw := HS j w (leqnn _) lt uw.
exists (Need P (f v (s + j))).
  apply: leq_ltn_trans cS _; apply: proper_card; rewrite properEneq.
  rewrite (subset_trans Sv (Have_Need _ _)) andbT; apply: contraNneq ne => E.
  by rewrite /leP -E.
move=> i w0 ji iN c1; apply: (leP_R P nM sM); apply: H => //; by rewrite ?leq_addr ?ltn_add2l.
Qed.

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

Lemma fold_back (M : lay) (m : top x C -> M) : good P M ->
  (forall z, lb z \subset lb (m z)) -> (forall z1 z2, R z1 z2 -> leP P (m z1) (m z2)) -> False.
Proof.
move=> [nM sM oM] Hl HR.
pose M' : lay := Lay (@R F (top x C)) (fun z => lb (m z)).
have nM' : nice M' by apply/nice_relab/nice_top.
have sM' : ss M' by apply: (copy_ss (P := P) (L := M') (M := M) (m := m) sM).
have oM' : ~~ blocked P M' by apply: (copy_open Pn (L := M') (M := M) (m := m) nM' nM).
have [k kin ksub] := semisat_min (l := @lb F (top x C)) Hl sM'.
case/negP: oM'; have [_ /(_ (Lay (@R F (top x C)) k)) B] := Hd.
apply: (@blocked_hom F P (Lay (@R F (top x C)) k) M' (fun z => z)); first by apply/homP; split.
apply: B; apply/List.in_map_iff; by exists k.
Qed.

Section Choice.
Variables (M : lay) (e : U -> M).
Hypotheses (nM : nice M) (sM : ss M).
Hypothesis eR : forall p q, R p q -> R (e p) (e q).
Notation f := (fun u i => e (cp x C N u i)).

Definition q0 (u : L) := if ~~ R u u then 0 else qr f 0 u.
Definition q1 (u : L) := qr f N.+1 u.

Lemma rounds_ge u : R u u -> N.+1 <= rounds x C N u.
Proof. by move=> uu; rewrite /rounds uu /=; case: ifP => // _; apply: leq_addr. Qed.

Lemma q0P u : [/\ q0 u < rounds x C N u, R u u -> q0 u < N.+1 &
  R u u -> forall v, cl u v -> leP P (f u (q0 u)) (f v (q0 v))].
Proof.
have [uu|nuu] := boolP (R u u); last by split; rewrite /q0 /rounds ?nuu.
have rg := rounds_ge uu.
have H : has (quiet f u) (iota 0 N.+1).
  apply: quiet_ex => // v w i j uv uw _ ij jN; apply: eR.
  have rv : rounds x C N v = rounds x C N u by rewrite (rounds_cl _ _ _ nI uv).
  have rw : rounds x C N w = rounds x C N u by rewrite (rounds_cl _ _ _ nI uw).
  apply: cp_R; rewrite ?rv ?rw //; first by apply: leq_trans rg; apply: ltn_trans ij jN.
    exact: leq_trans jN rg.
  by apply: cl_re => //; rewrite -(cl_eq nI _ uv).
have [_ lt qt] := qrP H; rewrite add0n in lt.
have Eu : q0 u = qr f 0 u by rewrite /q0 uu.
rewrite Eu; split=> // [|_ v c]; first exact: leq_trans lt rg.
have -> : q0 v = qr f 0 u by rewrite /q0 -(rfl_eq nI c) uu (qr_cl _ _ c).
by move/forallP/(_ u)/forallP/(_ v): qt; rewrite c cl_refl.
Qed.

Lemma q1P u : isImp C -> cl u x -> R u u -> [/\ N.+1 <= q1 u, q1 u < rounds x C N u &
  forall v, cl u v -> leP P (f u (q1 u)) (f v (q1 v))].
Proof.
move=> iC ux uu; have rg : rounds x C N u = N.+1 + N.+1 by rewrite /rounds uu iC ux.
have H : has (quiet f u) (iota N.+1 N.+1).
  apply: quiet_ex => // v w i j uv uw _ ij jN; apply: eR.
  have rv : rounds x C N v = rounds x C N u by rewrite (rounds_cl _ _ _ nI uv).
  have rw : rounds x C N w = rounds x C N u by rewrite (rounds_cl _ _ _ nI uw).
  apply: cp_R; rewrite ?rv ?rw ?rg //; first exact: ltn_trans ij jN.
  by apply: cl_re => //; rewrite -(cl_eq nI _ uv).
have [ge lt qt] := qrP H; rewrite rg; split=> // v c.
rewrite /q1 -(qr_cl _ _ c).
by move/forallP/(_ u)/forallP/(_ v): qt; rewrite c cl_refl.
Qed.

Lemma q0_le u v : R u v -> leP P (f u (q0 u)) (f v (q0 v)).
Proof.
move=> uv; have [r1 _ H] := q0P u; have [r2 _ _] := q0P v.
have [c|nc] := boolP (cl u v).
  by apply: H => //; apply: (cl_rfl nI (cl_refl u) _ uv); rewrite cl_sym.
by apply: (leP_R P nM sM); apply/eR/cp_R; rewrite ?(reR uv) // => c; rewrite c in nc.
Qed.

Lemma q0_xs u : re u x -> re (cp x C N u (q0 u)) (xs x C N).
Proof.
move=> ux; have [r1 lt _] := q0P u; apply: cp_xs => // c.
rewrite xsi_val -(rfl_eq nI c); case: ifP => su; first by rewrite /q0 su.
by rewrite -ltnS; apply: lt; move/negbFE: su.
Qed.

(** The exception at the end of the proof of Lemma 9.8: [x*] can be the copy
  of [x] in the quiet round. *)
Lemma q0_xs_le u : R u x -> leP P (f u (q0 u)) (e (xs x C N)).
Proof.
move=> ux; have [r1 _ H] := q0P u.
case/orP: (q0_xs (reR ux)) => [/eqP E|h]; last by apply: (leP_R P nM sM); apply: eR.
have Eu : u = x by have := congr1 (fun p => (val p).1) E; rewrite /= (cpE r1).1.
by subst u; have := H ux x (cl_refl x); rewrite {2}E.
Qed.
End Choice.
End Main.

(** Lemma 9.8, with [n = sub(F) + |X_P| + 1] *)
Theorem unfolding (P : seq lay) (L : lay) (x : L) (C : form) (nI : nice L) :
  (forall K, List.In K P -> nice K /\ proper K) -> dead P x C ->
  forall M, List.In M (prems (xs x C (Nmax P)) C) -> blocked P M.
Proof.
move=> Pn Hd M MI; apply: contraT => oM; exfalso; move: Hd M MI oM.
case: C => [|a|A B|A B|A B|A|A] Hd M MI oM; try (by case: Hd).
- (* implication *)
  set C := Imp A B in Hd MI; pose x' := xs x C (Nmax P).
  have nU := unf_nice x C (Nmax P) nI; have pU : proper (unf x C (Nmax P)) by exact: unf_proper.
  have [nM sM] := prem_nice nU MI.
  case: (in_prems MI) => l [EM _ Hl _]; subst M.
  pose U := unf x C (Nmax P).
  pose ph (p : U) : 'I_3 := if p == x' then i1 else ord0.
  have clx (p : U) : cl p x' = (p == x').
    apply/orP/eqP => [[/eqP//|/andP[a b]]|->]; last by left.
    by case: (proper_anti nU pU a b).
  have vp (p : U) : validI x' (p, ph p).
    by rewrite /validI /= clx /ph; case: eqP => // _; rewrite eqxx.
  pose M := Lay (@R F (top x' C)) l.
  pose e (p : U) : M := exist _ (p, ph p) (vp p).
  have eR (p q : U) : R p q -> R (e p) (e q).
    move=> pq; rewrite /= /topIR /= !clx; case: ifP => // /andP[/eqP Ep /eqP Eq].
    by rewrite Ep Eq in pq; case/negP: (pU x').
  have lbe (p : U) : inputs (lb p) \subset lb (e p).
    apply: subset_trans (Hl (e p)); rewrite /= /ph; case: ifP => // _.
    apply/subfP=> b D h; have [dC _] := Hd; have SC := hasf_sub (proj2 (andP dC)).
    have SA : A \in sub F by apply: sub_trans SC; rewrite /= inE mem_cat sub_refl orbT.
    have SB : B \in sub F by apply: sub_trans SC; rewrite /= inE mem_cat sub_refl !orbT.
    by rewrite !hasf_add // h !orbT.
  pose r0 := q0 (P := P) e; pose r1 := q1 (P := P) e.
  pose f (u : L) i := e (cp x C (Nmax P) u i).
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
      have [cu uu] : cl u x /\ R u u.
        move: vz; rewrite /validI /= Ei; case: ifP => // cu xx; by rewrite (rfl_eq nI cu).
      have [_ rl _] := R1 u isT cu uu.
      by rewrite -(cp_lb rl); apply: lbe.
    have [rl _ _] := R0 u; by rewrite -(cp_lb rl); apply: lbe.
  move=> [[u i] vu] [[v j] vv]; rewrite /= /topIR /m /= => uv.
  have vx1 (w : L) (k : 'I_3) : validI x (w, k) -> k == i1 -> w = x.
    by rewrite /validI /= => + /eqP Ek; rewrite Ek eqxx; case: ifP => // _ /eqP.
  have vx2 (w : L) (k : 'I_3) : validI x (w, k) -> k == i2 -> cl w x /\ R w w.
    by rewrite /validI /= => + /eqP Ek; rewrite Ek /=; case: ifP => // cw xx; rewrite (rfl_eq nI cw).
  have vx0 (w : L) (k : 'I_3) : k == i1 = false -> k == i2 = false -> k = ord0.
    by case: k => -[|[|[|k]]] h //= _ _; apply: val_inj.
  have xsN : xsi x (Nmax P) < (Nmax P).+1 by rewrite xsi_val; case: ifP.
  have reuv : re u v.
    move: uv; case: ifP => [/andP[cu cv] _|_ /reR//]; exact: cl_re (cc _ _ cu cv).
  case: ifP => [i_1|i_n1].
    have ux := vx1 _ _ vu i_1; subst u; move: uv; rewrite cl_refl /= => uv.
    case: ifP => [j_1|j_n1].
      by have vx := vx1 _ _ vv j_1; subst v; move: uv; rewrite cl_refl (eqP i_1) (eqP j_1).
    case: ifP => [j_2|j_n2].
      have [cv vv'] := vx2 _ _ vv j_2; have [ge lt _] := R1 v isT cv vv'.
      apply: (leP_R P nM sM); apply: (eR); apply: xs_cp => // _; exact: leq_trans xsN ge.
    have Ej := vx0 v j j_n1 j_n2; have [lt _ _] := R0 v.
    apply: (leP_R P nM sM); apply: (eR); apply: xs_cp => // c; exfalso.
    by move: uv; rewrite (cl_sym v x) c (eqP i_1) Ej.
  case: ifP => [i_2|i_n2].
    have [cu uu] := vx2 _ _ vu i_2; have [geu ltu Hu] := R1 u isT cu uu.
    case: ifP => [j_1|j_n1].
      by have vx := vx1 _ _ vv j_1; subst v; move: uv; rewrite cu cl_refl (eqP i_2) (eqP j_1).
    case: ifP => [j_2|j_n2].
      have [cv _] := vx2 _ _ vv j_2; exact: Hu (cc _ _ cu cv).
    have Ej := vx0 v j j_n1 j_n2; have [lt _ _] := R0 v.
    apply: (leP_R P nM sM); apply: (eR); apply: cp_R => // c; exfalso.
    have cv : cl v x by apply: (cl_trans nI _ cu); rewrite cl_sym.
    by move: uv; rewrite cu cv (eqP i_2) Ej.
  have [ltu lu Hu] := R0 u.
  have Ei := vx0 u i i_n1 i_n2.
  case: ifP => [j_1|j_n1].
    have vx := vx1 _ _ vv j_1; subst v; apply: (q0_xs_le nI nM sM eR).
    move: uv vu; rewrite /validI /= cl_refl andbT Ei /=; case: ifP => // cu _ xx.
    exact: (cl_R nI cu (cl_refl x) xx).
  case: ifP => [j_2|j_n2].
    have [cv vv'] := vx2 _ _ vv j_2; have [ge lt _] := R1 v isT cv vv'.
    apply: (leP_R P nM sM); apply: (eR); apply: cp_R => // c.
    by apply: leq_trans ge; apply: lu; rewrite (rfl_eq nI c).
  apply: (q0_le nI nM sM eR); move: uv vu; rewrite /validI /=; case: ifP => // /andP[cu cv] _.
  rewrite cu Ei /= => xx; exact: (cl_R nI cu cv xx).
- (* box *)
  set C := Box A in Hd MI; pose x' := xs x C (Nmax P).
  have nU := unf_nice x C (Nmax P) nI.
  have [nM sM] := prem_nice nU MI.
  case: (in_prems MI) => l [EM _ Hl _]; subst M.
  pose U := unf x C (Nmax P); pose M := Lay (@R F (top x' C)) l.
  pose e : U -> M := Some.
  have eR (p q : U) : R p q -> R (e p) (e q) by [].
  pose r0 := q0 (P := P) e.
  pose m (z : top x C) : M := if z is Some u then e (cp x C (Nmax P) u (r0 u)) else None.
  have R0 := q0P nI nM sM eR.
  apply: (@fold_back P Pn L x C nI Hd M m); first by split.
    case=> [u|]; last exact: (Hl None).
    have [rl _ _] := R0 u; apply: subset_trans (Hl (m (Some u))).
    by rewrite /= (cpE rl).1.
  case=> [u|] [v|] //= uv; first exact: (q0_le nI nM sM eR).
  by apply: (leP_R P nM sM); apply: (q0_xs nI nM sM eR).
- (* diamond *)
  set C := Dia A in Hd MI; pose x' := xs x C (Nmax P).
  have nU := unf_nice x C (Nmax P) nI.
  have [nM sM] := prem_nice nU MI.
  case: (in_prems MI) => l [EM _ Hl _]; subst M.
  pose U := unf x C (Nmax P); pose M := Lay (@R F (top x' C)) l.
  pose e : U -> M := Some.
  have eR (p q : U) : R p q -> R (e p) (e q) by [].
  pose r0 := q0 (P := P) e.
  pose m (z : top x C) : M := if z is Some u then e (cp x C (Nmax P) u (r0 u)) else None.
  have R0 := q0P nI nM sM eR.
  apply: (@fold_back P Pn L x C nI Hd M m); first by split.
    case=> [u|]; last exact: (Hl None).
    have [rl _ _] := R0 u; apply: subset_trans (Hl (m (Some u))).
    by rewrite /= (cpE rl).1.
  case=> [u|] [v|] //= uv; first exact: (q0_le nI nM sM eR).
  by apply: (leP_R P nM sM); apply: (q0_xs nI nM sM eR).
Qed.

Definition works (P : seq lay) (L : lay) (x : L) (C : form) (n' : nat) :=
  all (blocked P) (prems (xs x C n') C).

Lemma works_ex (P : seq lay) (L : lay) (x : L) (C : form) (nI : nice L) :
  (forall K, List.In K P -> nice K /\ proper K) -> dead P x C -> exists n', works P x C n'.
Proof.
move=> Pn Hd; exists (Nmax P); have := unfolding nI Pn Hd; rewrite /works.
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
  [exact: unf_nice|exact: unf_proper|exact: unf_hle|exists (xs x C n')].
split; first by have [] := Hd.
move: w; rewrite /works; elim: (prems _ _) => //= M s IH /andP[bM /IH H] N [<-//|]; exact: H.
Qed.
End Unfold.
