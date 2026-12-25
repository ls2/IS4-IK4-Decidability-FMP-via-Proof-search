(** * Finitely many folded layers for IK4 (Lemma 9.9), layer saturation *)
From Stdlib Require List.
From mathcomp Require Import all_ssreflect.
From IS4 Require Import Syntax Layers Loops Premises Finite K4Layers K4Loops K4Premises.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section Finite.
Variable F : form.
Notation lay := (lay F).
Notation pf := (pf F).

(** ** Size of folded layers *)
Section Size.
Variable P : seq lay.

Notation Nmax := (Nmax P).
Definition mu (L : lay) (x : L) := #|Have P x| + #|Need P x|.

Section Folded.
Variable L : lay.
Hypotheses (gL : good P L) (fL : folded P L).
Let nI := let: And3 h _ _ := gL in h.
Let sL := let: And3 _ h _ := gL in h.

Lemma no_shrink (h : L -> L) : hom h -> (forall x, h (h x) = h x) -> forall x, h x = x.
Proof.
move=> /homP[h1 h2] hh x; apply/eqP/negPn/negP=> ne; case/andP: fL => _ /negP; apply.
apply/existsP; exists (finfun h); apply/and3P; split.
- by apply/homP; split=> [u|u v /h2]; rewrite !ffunE.
- by apply/forallP=> u; rewrite !ffunE hh.
- by apply/existsP; exists x; rewrite ffunE.
Qed.

(** Both parts of the measure grow along [R], and one of them strictly if the
  cluster changes. *)
Lemma mu_strict (x y : L) : R x y -> ~~ R y x -> mu x < mu y.
Proof.
move=> xy yx; have H1 := Have_Need P x; have H2 := leP_R P nI sL xy; have H3 := Have_Need P y.
have a := subset_leq_card (subset_trans H1 H2); have b := subset_leq_card (subset_trans H2 H3).
rewrite ltn_neqAle (leq_add a b) andbT; apply/negP=> E.
have [e1 e2] : #|Have P x| = #|Have P y| /\ #|Need P x| = #|Need P y|.
  move: E; rewrite /mu eqn_leq => /andP[_ E]; split; apply/eqP; rewrite eqn_leq ?a ?b /=.
    by rewrite -(leq_add2r #|Need P x|); apply: leq_trans E; rewrite leq_add2l.
  by rewrite -(leq_add2l #|Have P x|); apply: leq_trans E; rewrite leq_add2r.
case/andP: fL => /negP H _; apply: H.
apply/existsP; exists x; apply/existsP; exists y; rewrite /canloop xy yx /=.
have /eqP E3 : Have P x == Need P x.
  by rewrite eqEcard H1 e1 (subset_leq_card H2).
have /eqP E4 : Need P x == Need P y by rewrite eqEcard e2 leqnn (subset_trans H2 H3).
by rewrite /leP -E4 -E3.
Qed.

(** all labels in a cluster have different sets of formulas *)
Lemma cl_lb_inj (x y : L) : cl x y -> lb x = lb y -> x = y.
Proof.
move=> /orP[/eqP//|/andP[xy yx]] E; pose h z := if z == x then y else z.
suff H : h x = x by move: H; rewrite /h eqxx => ->.
apply: no_shrink => [|z]; last by rewrite /h; case: (eqVneq z x) => [_|/negbTE->//]; case: ifP.
apply/homP; split=> [u|u v uv]; rewrite /h; first by case: eqP => // ->; rewrite E.
case: (eqVneq u x) uv => [->|_]; case: (eqVneq v x) => [->|_] uv.
- exact: (nT nI) yx xy.
- exact: (nT nI) yx uv.
- exact: (nT nI) uv xy.
- by [].
Qed.

(** the trees directly ahead of a cluster are all different *)
Definition imm (x y : L) := [&& R x y, ~~ R y x &
  [forall z, R x z ==> R z y ==> (R z x || re y z)]].
Definition treeL (y : L) : lay :=
  @Lay F {z | re y z} (fun u v => R (val u) (val v)) (fun u => lb (val u)).

Lemma imm_iso (x y y' : L) : imm x y -> imm x y' -> iso (treeL y) (treeL y') -> cl y y'.
Proof.
move=> /and3P[xy yx /forallP Iy] /and3P[xy' yx' /forallP Iy'] [f [_ [_ _ /homP[f1 f2] _]]].
have sym a b : R a b -> re b a -> cl a b.
  by move=> ab /orP[/eqP->|ba]; rewrite /cl ?eqxx // ab ba orbT.
have dis z : re y z -> re y' z -> cl y y'.
  move=> yz y'z; case/orP: (nLe nI yz y'z) => [/orP[/eqP->|a]|a]; first exact: cl_refl.
    by have := Iy' y; rewrite xy a (negbTE yx) /=; apply: sym.
  by have := Iy y'; rewrite xy' a (negbTE yx') /= cl_sym; apply: sym.
have [//|nc] := boolP (cl y y').
have yy : re y y := re_refl y.
pose h z := if insub z is Some z' then val (f z') else z.
have hin z (yz : re y z) : h z = val (f (exist _ z yz)) by rewrite /h insubT.
have hout z : ~~ re y z -> h z = z by move=> nz; rewrite /h insubN.
have hy' z : re y z -> re y' (h z) by move=> yz; rewrite (hin _ yz); apply: valP (f _).
have hn z : re y z -> ~~ re y (h z).
  by move=> yz; apply: contra nc => /dis; apply; apply: hy'.
suff E : h y = y by have := hn _ yy; rewrite E yy.
apply: no_shrink => [|z]; last first.
  by have [yz|nz] := boolP (re y z); [rewrite (hout (h z)) ?hn|rewrite !hout].
apply/homP; split=> [u|u v uv].
  by have [yu|nu] := boolP (re y u); [rewrite (hin _ yu); apply: (f1 (exist _ u yu))|rewrite hout].
have [yu|nu] := boolP (re y u).
  have yv := reT nI yu (reR uv); rewrite (hin _ yu) (hin _ yv); exact: (f2 (exist _ u yu) (exist _ v yv)).
have [yv|nv] := boolP (re y v); last by rewrite !hout.
rewrite (hout u) //; have xhv : R x (h v) := reT2 nI xy' (hy' _ yv).
have uy : R u y.
  case/orP: (nLe nI (reR uv) yv) => [/orP[/eqP E|//]|yu]; first by rewrite E yy in nu.
  by rewrite (reR yu) in nu.
case/orP: (nL nI uy xy) => [/orP[/eqP->//|ux]|xu]; first exact: (nT nI) ux xhv.
have := Iy u; rewrite xu uy (negbTE nu) orbF => ux; exact: (nT nI) ux xhv.
Qed.

Lemma ex_imm (x z : L) : R x z -> ~~ R z x -> exists2 y, imm x y & re y z.
Proof.
move=> xz zx.
have H : [&& R x z, ~~ R z x & re z z] by rewrite xz zx re_refl.
case: (arg_minnP (P := fun y => [&& R x y, ~~ R y x & re y z]) (fun y => #|[set t | re t y]|) H).
move=> y /and3P[xy yx yz] ymin; exists y => //; rewrite /imm xy yx /=.
apply/forallP=> t; apply/implyP=> xt; apply/implyP=> ty; rewrite -implyNb; apply/implyP=> tx.
have := ymin t; rewrite xt tx (reT nI (reR ty) yz) => /(_ isT) le.
have sb : [set s | re s t] \subset [set s | re s y].
  by apply/subsetP=> s; rewrite !inE => st; apply: (reT nI) st (reR ty).
by have /eqP/setP/(_ y) : [set s | re s t] == [set s | re s y]; rewrite ?eqEcard ?sb // !inE re_refl.
Qed.
End Folded.

Notation Cd := (Cd F).
Fixpoint bd (k : nat) : nat :=
  if k is k.+1 then #|{: {set pf}}| + #|Cd (bd k)| * bd k else 0.

Lemma bd_tree k (L : lay) (x : L) : good P L -> folded P L ->
  Nmax + Nmax - mu x < k -> #|[set z | re x z]| <= bd k.
Proof.
move=> gL fL; have [nL0 sL _] := gL; elim: k x => // k IH x; rewrite ltnS => le /=.
pose U (c : Cd (bd k)) := \bigcup_(y | imm x y && (cd (bd k) (treeL y) == c)) [set z | re y z].
have sub : [set z | re x z] \subset [set z | cl x z] :|: \bigcup_c U c.
  apply/subsetP=> z; rewrite !inE => /orP[/eqP->|xz]; first by rewrite cl_refl.
  apply/orP; have [zx|zx] := boolP (R z x); first by left; rewrite /cl xz zx orbT.
  right; have [y iy yz] := ex_imm gL xz zx.
  apply/bigcupP; exists (cd (bd k) (treeL y)) => //.
  by apply/bigcupP; exists y; rewrite ?iy ?eqxx ?inE.
apply: leq_trans (subset_leq_card sub) _; apply: leq_trans (leq_card_setU _ _) _; apply: leq_add.
  rewrite -(card_in_imset (f := @lb F L)); first exact: max_card.
  move=> u v; rewrite !inE => xu xv; apply: (cl_lb_inj gL fL).
  by apply: cl_trans nL0 _ xv; rewrite cl_sym.
have small y : imm x y -> #|[set z | re y z]| <= bd k.
  case/and3P=> xy yx _; apply: IH; have lt := mu_strict gL fL xy yx.
  apply: leq_trans le; apply: ltn_sub2l (lt); apply: (leq_trans lt).
  by apply: leq_add; apply: max_card.
have small' y : imm x y -> #|treeL y| <= bd k.
  by move=> /small; rewrite card_sig; congr (_ <= _); apply: eq_card => z; rewrite !inE.
apply: card_bigcup => c; have [y0 /andP[i0 /eqP c0]|none] := pickP (fun y => imm x y && (cd (bd k) (treeL y) == c)); last first.
  by rewrite /U big_pred0 // cards0.
apply: leq_trans (small _ i0); apply: subset_leq_card; apply/bigcupsP=> y /andP[iy /eqP cy].
have y0y : cl y0 y.
  rewrite cl_sym.
  by apply: (imm_iso gL fL iy i0); apply: (cd_iso (small' _ iy) (small' _ i0)); rewrite cy c0.
by apply/subsetP=> z; rewrite !inE; apply: (reT nL0); apply: cl_re.
Qed.

Definition Bmax := bd (Nmax + Nmax).+1.
Lemma folded_size (L : lay) : good P L -> folded P L -> #|L| <= Bmax.
Proof.
move=> gL fL; have [nL _ _] := gL; have [r Hr] := nr nL.
have -> : #|L| = #|[set z | re r z]| by rewrite -cardsT; apply: eq_card => z; rewrite !inE Hr.
by apply: bd_tree => //; rewrite ltnS leq_subr.
Qed.

(** Lemma 5.1: the code [ccd L] determines an open folded layer up to
  renaming, and there are only finitely many codes. *)
Definition Codes : finType := Cd Bmax.
Definition ccd (L : lay) : Codes := cd Bmax L.
Theorem ccd_iso (K L : lay) : good P K -> folded P K -> good P L -> folded P L ->
  ccd K = ccd L -> iso K L.
Proof. by move=> *; apply: (cd_iso (b := Bmax)) => //; apply: folded_size. Qed.

(** ** Layer saturation (Algorithm 3.26, Lemma 5.2) *)
Definition diahappy (L : lay) (x : L) (A : form) := [exists y, R x y && lab y inp A].

(** The argument of Lemma 5.2: if [L] is folded, and there are homomorphisms
  from [L] to [L'] and back, then a diamond that is happy in [L'] was already
  happy in [L]. *)
Lemma no_return (L L' : lay) (h : L -> L') (h' : L' -> L) (x : L) (y : L') A :
  good P L -> folded P L -> hom h -> hom h' -> R (h x) y -> lab y inp A -> diahappy x A.
Proof.
move=> gL fL Hh Hh' xy yA; pose g := h' \o h; have Hg : hom g := hom_comp Hh Hh'.
have [[//|k] _ idem] := iter_idem g.
have Hk := iter_hom k Hg; have E := no_shrink fL (iter_hom k.+1 Hg) idem x.
apply/existsP; exists (iter k g (h' y)); have /homP[_ k2] := Hk; have /homP[_ h2] := Hh'.
apply/andP; split; last exact: lab_hom Hk (lab_hom Hh' yA).
by rewrite -{1}E iterSr; apply/k2/h2.
Qed.

Hypothesis Pn : forall K, List.In K P -> nice K /\ proper K.

Definition satisfied (L : lay) := forall (x : L) A, lab x inp (Dia A) -> diahappy x A.

Definition satspec (L : lay) : Type :=
  {L' : lay | [/\ good P L', folded P L', hle L L' & satisfied L']} +
  {L' : lay & {x : L' & {C | [/\ good P L', folded P L', hle L L' & dead P x C]}}}.

Lemma saturate_rec n (L : lay) (hist : seq Codes) : good P L -> folded P L ->
  uniq (ccd L :: hist) ->
  (forall c, c \in hist -> exists L0, [/\ good P L0, folded P L0, ccd L0 = c & hle L0 L]) ->
  #|Codes| < size hist + n -> satspec L.
Proof.
elim: n L hist => [|n IH] L hist gL fL un Hh lt.
  by exfalso; move: lt; rewrite addn0 ltnNge; case/andP: un => _ /card_uniqP <-; rewrite max_card.
have [/existsP/sigW[x /existsP/sigW[s]]|all] :=
    boolP [exists x : L, exists s : sform F,
      if val s is Dia A then lab x inp (val s) && ~~ diahappy x A else false]; last first.
  left; exists L; split=> //; first by apply/hleP; exists id; apply: hom_id.
  move=> x A xA; apply: contraT => nh; case/negP: all; apply/existsP; exists x.
  have [s E] := sformP (hasf_sub xA); apply/existsP; exists s; by rewrite E xA nh.
case E : (val s) => [|?|? ?|? ?|? ?|?|A] // /andP[xA nh].
have SA : A \in sub F by apply: (sub_trans _ (hasf_sub xA)); rewrite /= inE sub_refl orbT.
have dx : demand x (Dia A) by rewrite /demand.
have [[M MI oM]|bl] := prem_dec P x (Dia A); last first.
  right; exists L, x, (Dia A); split=> //; apply/hleP; exists id; exact: hom_id.
have [nL _ _] := gL; have [nM sM] := prem_nice nL MI.
have [L1 [g1 f1 h1]] := fold_ex Pn (And3 nM sM oM).
have HL1 : hle L L1 := hle_trans (hle_trans (topD_hle x A) (prem_hle MI)) h1.
have key : ~ hle L1 L.
  move=> /hleP[h' Hh']; case/negP: nh.
  have /hleP[h2 Hh2] : hle (topD x A) L1 := hle_trans (prem_hle MI) h1.
  have HS : hom (Some : L -> topD x A) by apply/homP.
  apply: (@no_return L L1 (h2 \o Some) h' x (h2 None) A) => //; first exact: (hom_comp HS Hh2).
    by have /homP[_] := Hh2; apply; rewrite /= re_refl.
  by apply: (lab_hom Hh2); rewrite /lab /= hasf_add // eqxx.
have Hh1 c : c \in ccd L :: hist -> exists L0, [/\ good P L0, folded P L0, ccd L0 = c & hle L0 L].
  by rewrite inE => /orP[/eqP->|/Hh//]; exists L; split=> //; apply/hleP; exists id; apply: hom_id.
have [|||[L' [? ? h ?]]|[L' [y [C [? ? h ?]]]]] := IH L1 (ccd L :: hist) g1 f1.
- rewrite cons_uniq un andbT; apply/negP=> /Hh1[L0 [g0 f0 E0 h0]].
  by apply: key; apply: hle_trans h0; apply/iso_hle/ccd_iso.
- by move=> c /Hh1[L0 [? ? ? h0]]; exists L0; split=> //; apply: hle_trans h0 HL1.
- by rewrite /= addSnnS.
- by left; exists L'; split=> //; apply: hle_trans HL1 h.
- by right; exists L', y, C; split=> //; apply: hle_trans HL1 h.
Qed.

Theorem saturate (L : lay) : good P L -> folded P L -> satspec L.
Proof. by move=> gL fL; apply: (@saturate_rec #|Codes|.+1 L [::]) => //; rewrite add0n. Qed.
End Size.
End Finite.
