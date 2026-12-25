(** * Finitely many folded layers, layer saturation (Lemmas 5.1 and 5.2) *)
From Stdlib Require List.
From mathcomp Require Import all_ssreflect.
From IS4 Require Import Syntax Layers Loops Premises.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section Finite.
Variable F : form.
Notation lay := (lay F).
Notation pf := (pf F).

(** ** Layers up to renaming *)
Definition iso (K L : lay) := exists (f : K -> L) (g : L -> K),
  [/\ cancel f g, cancel g f, hom f & hom g].

(** A code of a layer with at most [b] labels *)
Definition Cd (b : nat) : finType := ({set 'I_b} * {set 'I_b * 'I_b} * {set 'I_b * pf})%type.
Definition rk (L : lay) (x : L) : nat := enum_rank x.
Definition cd (b : nat) (L : lay) : Cd b :=
  ([set i : 'I_b | i < #|L|],
   [set p : 'I_b * 'I_b | [exists x : L, exists y : L, [&& rk x == p.1, rk y == p.2 & R x y]]],
   [set p : 'I_b * pf | [exists x : L, (rk x == p.1) && (p.2 \in lb x)]]).

Lemma rk_inj (L : lay) : injective (@rk L).
Proof. by move=> x y /val_inj/enum_rank_inj. Qed.

Lemma cd_iso b (K L : lay) : #|K| <= b -> #|L| <= b -> cd b K = cd b L -> iso K L.
Proof.
move=> bK bL [E1 E2 E3].
have aux (A B : lay) : #|A| <= b -> #|B| <= b -> [set i : 'I_b | i < #|A|] = [set i : 'I_b | i < #|B|] -> #|A| <= #|B|.
  move=> bA bB E; rewrite leqNgt; apply/negP=> lt.
  by have /setP/(_ (Ordinal (leq_trans lt bA))) := E; rewrite !inE /= lt ltnn.
have e : #|K| = #|L| by apply/eqP; rewrite eqn_leq !aux.
have hh (A B : lay) (h : A -> B) : #|A| <= b -> (forall x, rk (h x) = rk x) ->
    (cd b A).1.2 = (cd b B).1.2 -> (cd b A).2 = (cd b B).2 -> hom h.
  move=> bA H F1 F2; have lt (x : A) : rk x < b by apply: leq_trans bA; apply: ltn_ord.
  apply/homP; split.
    move=> u; apply/subsetP=> p pu; have /setP/(_ (Ordinal (lt u), p)) := F2.
    have -> : (Ordinal (lt u), p) \in (cd b A).2 by rewrite inE; apply/existsP; exists u; rewrite /= eqxx.
    move/esym; rewrite inE => /existsP[x /andP[/eqP /= E ?]].
    by have -> : h u = x by apply: rk_inj; rewrite H E.
  move=> u v uv; have /setP/(_ (Ordinal (lt u), Ordinal (lt v))) := F1.
  have -> : (Ordinal (lt u), Ordinal (lt v)) \in (cd b A).1.2.
    by rewrite inE; apply/existsP; exists u; apply/existsP; exists v; rewrite /= !eqxx.
  move/esym; rewrite inE => /existsP[x /existsP[y /and3P[/eqP /= Ex /eqP /= Ey ?]]].
  have -> : h u = x by apply: rk_inj; rewrite H Ex.
  by have -> : h v = y by apply: rk_inj; rewrite H Ey.
exists (fun x => enum_val (cast_ord e (enum_rank x))), (fun x => enum_val (cast_ord (esym e) (enum_rank x))).
split.
- by move=> x; rewrite enum_valK cast_ordK enum_rankK.
- by move=> x; rewrite enum_valK cast_ordKV enum_rankK.
- by apply: hh => // x; rewrite /rk enum_valK.
- by apply: hh => // x; rewrite /rk enum_valK.
Qed.

Lemma iso_sym K L : iso K L -> iso L K.
Proof. by move=> [f [g [? ? ? ?]]]; exists g, f. Qed.
Lemma iso_hle K L : iso K L -> hle K L.
Proof. by move=> [f [g [? ? ? ?]]]; apply/hleP; exists f. Qed.

(** ** Size of folded layers *)
Section Size.
Variable P : seq lay.

Definition Nmax := #|{: sform F + XP P}|.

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

Lemma Phi_strict (x y : L) : R x y -> ~~ R y x -> #|Phi P x| < #|Phi P y|.
Proof.
move=> xy yx; apply: proper_card; rewrite properEneq; apply/andP; split; last exact: leP_R.
apply/negP=> E; case/andP: fL => /negP H _; apply: H.
by apply/existsP; exists x; apply/existsP; exists y; rewrite /canloop xy yx.
Qed.

(** (b) all labels in a cluster have different sets of formulas *)
Lemma cl_lb_inj (x y : L) : cl x y -> lb x = lb y -> x = y.
Proof.
move=> /andP[xy yx] E; pose h z := if z == x then y else z.
suff H : h x = x by move: H; rewrite /h eqxx => ->.
apply: no_shrink => [|z]; last by rewrite /h; case: (eqVneq z x) => [_|/negbTE->//]; case: ifP.
apply/homP; split=> [u|u v uv]; rewrite /h; first by case: eqP => // ->; rewrite E.
case: (eqVneq u x) uv => [->|_]; case: (eqVneq v x) => [->|_] uv; first exact: nR.
- exact: (nT nI) yx uv.
- exact: (nT nI) uv xy.
- by [].
Qed.

(** (c) the trees directly ahead of a cluster are all different *)
Definition imm (x y : L) := [&& R x y, ~~ R y x &
  [forall z, R x z ==> R z y ==> (R z x || R y z)]].
Definition treeL (y : L) : lay :=
  @Lay F {z | R y z} (fun u v => R (val u) (val v)) (fun u => lb (val u)).

Lemma imm_iso (x y y' : L) : imm x y -> imm x y' -> iso (treeL y) (treeL y') -> cl y y'.
Proof.
move=> /and3P[xy yx /forallP Iy] /and3P[xy' yx' /forallP Iy'] [f [_ [_ _ /homP[f1 f2] _]]].
have dis z : R y z -> R y' z -> cl y y'.
  move=> yz y'z; case/orP: (nL nI yz y'z) => [a|a].
    have := Iy' y; rewrite xy a (negbTE yx) /= => b; by rewrite /cl a.
  have := Iy y'; rewrite xy' a (negbTE yx') /= => b; by rewrite /cl a b.
have [//|nc] := boolP (cl y y').
have yy : R y y := nR nI y.
pose h z := if insub z is Some z' then val (f z') else z.
have hin z (yz : R y z) : h z = val (f (exist _ z yz)) by rewrite /h insubT.
have hout z : ~~ R y z -> h z = z by move=> nz; rewrite /h insubN.
have hy' z : R y z -> R y' (h z) by move=> yz; rewrite (hin _ yz); apply: valP (f _).
have hn z : R y z -> ~~ R y (h z).
  by move=> yz; apply: contra nc => /dis; apply; apply: hy'.
suff E : h y = y by have := hn _ yy; rewrite E yy.
apply: no_shrink => [|z]; last first.
  by have [yz|nz] := boolP (R y z); [rewrite (hout (h z)) ?hn|rewrite !hout].
apply/homP; split=> [u|u v uv].
  by have [yu|nu] := boolP (R y u); [rewrite (hin _ yu); apply: (f1 (exist _ u yu))|rewrite hout].
have [yu|nu] := boolP (R y u).
  have yv := nT nI yu uv; rewrite (hin _ yu) (hin _ yv); exact: (f2 (exist _ u yu) (exist _ v yv)).
have [yv|nv] := boolP (R y v); last by rewrite !hout.
rewrite (hout u) //; apply: (nT nI) (hy' _ yv); apply: (nT nI) xy'.
have uy : R u y by case/orP: (nL nI uv yv) => // yu; rewrite yu in nu.
case/orP: (nL nI uy xy) => // xu.
by have := Iy u; rewrite xu uy (negbTE nu) orbF.
Qed.

Lemma ex_imm (x z : L) : R x z -> ~~ R z x -> exists2 y, imm x y & R y z.
Proof.
move=> xz zx.
have H : [&& R x z, ~~ R z x & R z z] by rewrite xz zx (nR nI).
case: (arg_minnP (P := fun y => [&& R x y, ~~ R y x & R y z]) (fun y => #|[set t | R t y]|) H).
move=> y /and3P[xy yx yz] ymin; exists y => //; rewrite /imm xy yx /=.
apply/forallP=> t; apply/implyP=> xt; apply/implyP=> ty; rewrite -implyNb; apply/implyP=> tx.
have := ymin t; rewrite xt tx (nT nI ty yz) => /(_ isT) le.
have sb : [set s | R s t] \subset [set s | R s y].
  by apply/subsetP=> s; rewrite !inE => st; apply: (nT nI) st ty.
by have /eqP/setP/(_ y) : [set s | R s t] == [set s | R s y]; rewrite ?eqEcard ?sb // !inE (nR nI).
Qed.
End Folded.

Fixpoint bd (k : nat) : nat :=
  if k is k.+1 then #|{: {set pf}}| + #|Cd (bd k)| * bd k else 0.

Lemma card_bigcup (I T : finType) (A : I -> {set T}) b : (forall i, #|A i| <= b) ->
  #|\bigcup_i A i| <= #|I| * b.
Proof.
move=> H; apply: (@leq_trans (\sum_(i : I) #|A i|)).
  elim/big_ind2: _ => // [|X n Y m h1 h2]; first by rewrite cards0.
  by apply: leq_trans (leq_card_setU _ _) _; apply: leq_add.
by rewrite -sum_nat_const; apply: leq_sum.
Qed.

Lemma bd_tree k (L : lay) (x : L) : good P L -> folded P L ->
  Nmax - #|Phi P x| < k -> #|[set z | R x z]| <= bd k.
Proof.
move=> gL fL; have [nL0 sL _] := gL; elim: k x => // k IH x; rewrite ltnS => le /=.
pose U (c : Cd (bd k)) := \bigcup_(y | imm x y && (cd (bd k) (treeL y) == c)) [set z | R y z].
have sub : [set z | R x z] \subset [set z | cl x z] :|: \bigcup_c U c.
  apply/subsetP=> z; rewrite !inE => xz; rewrite /cl xz /=.
  have [//|zx] := boolP (R z x); have [y iy yz] := ex_imm gL xz zx.
  apply/bigcupP; exists (cd (bd k) (treeL y)) => //.
  by apply/bigcupP; exists y; rewrite ?iy ?eqxx ?inE.
apply: leq_trans (subset_leq_card sub) _; apply: leq_trans (leq_card_setU _ _) _; apply: leq_add.
  rewrite -(card_in_imset (f := @lb F L)); first exact: max_card.
  move=> u v; rewrite !inE => xu xv; apply: (cl_lb_inj gL fL).
  by apply: cl_trans nL0 _ xv; rewrite cl_sym.
have small y : imm x y -> #|[set z | R y z]| <= bd k.
  case/and3P=> xy yx _; apply: IH; have lt := Phi_strict gL fL xy yx.
  apply: leq_trans le; exact: ltn_sub2l (leq_trans lt (max_card _)) lt.
have small' y : imm x y -> #|treeL y| <= bd k.
  by move=> /small; rewrite card_sig; congr (_ <= _); apply: eq_card => z; rewrite !inE.
apply: card_bigcup => c; have [y0 /andP[i0 /eqP c0]|none] := pickP (fun y => imm x y && (cd (bd k) (treeL y) == c)); last first.
  by rewrite /U big_pred0 // cards0.
apply: leq_trans (small _ i0); apply: subset_leq_card; apply/bigcupsP=> y /andP[iy /eqP cy].
have /andP[_ y0y] : cl y y0.
  by apply: (imm_iso gL fL iy i0); apply: (cd_iso (small' _ iy) (small' _ i0)); rewrite cy c0.
by apply/subsetP=> z; rewrite !inE; apply: (nT nL0).
Qed.

Definition Bmax := bd Nmax.+1.
Lemma folded_size (L : lay) : good P L -> folded P L -> #|L| <= Bmax.
Proof.
move=> gL fL; have [nL _ _] := gL; have [r Hr] := nr nL.
have -> : #|L| = #|[set z | R r z]| by rewrite -cardsT; apply: eq_card => z; rewrite !inE Hr.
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

Lemma iter_hom (L : lay) (g : L -> L) n : hom g -> hom (iter n g).
Proof.
move=> Hg; elim: n => [|n IH] /=; first exact: hom_id.
exact: (hom_comp IH Hg).
Qed.

Lemma iter_idem (T : finType) (g : T -> T) :
  exists2 k, 0 < k & forall x, iter k g (iter k g x) = iter k g x.
Proof.
pose c (i : 'I_(#|{ffun T -> T}|.+1)) := [ffun x => iter i g x].
have /injectivePn[i0 [j0 ne E0]] : ~~ injectiveb c.
  by apply/negP=> /injectiveP/leq_card; rewrite card_ord ltnn.
have [i [j [lt E]]] : exists i j, i < j /\ forall x, iter i g x = iter j g x.
  have E x : iter i0 g x = iter j0 g x by have /ffunP/(_ x) := E0; rewrite !ffunE.
  have := ne; rewrite -val_eqE neq_ltn => /orP[lt|lt]; first by exists i0, j0.
  by exists j0, i0; split.
pose p := j - i; have p0 : 0 < p by rewrite subn_gt0.
have per m x : i <= m -> iter (m + p) g x = iter m g x.
  move=> le; have -> : m + p = (m - i) + j by rewrite /p -{1}(subnK le) -addnA (subnKC (ltnW lt)).
  by rewrite iterD -E -iterD subnK.
have per' q m x : i <= m -> iter (m + q * p) g x = iter m g x.
  elim: q => [|q IH] le; first by rewrite addn0.
  by rewrite mulSn (addnC p) addnA per ?IH // (leq_trans le) ?leq_addr.
exists (i.+1 * p) => [|x]; first by rewrite muln_gt0.
by rewrite -iterD per' // (leq_trans (leqnSn i)) // leq_pmulr.
Qed.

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
    by have /homP[_] := Hh2; apply; rewrite /= (nR nL).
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
