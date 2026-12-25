(** * Provability of learned layers (Lemmas 7.2 and 7.3) *)
From Stdlib Require List.
From mathcomp Require Import all_ssreflect.
From IS4 Require Import Syntax Semantics Calculus Layers Loops Premises.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section Sound.
Variable F : form.
Notation lay := (lay F).
Notation prov := (prov true).

(** The sequent [G] contains the layer [L], with label names given by [f]. *)
Record emb (L : lay) (f : L -> nat) (G : sequent) : Prop := Emb {
  e_lb : forall x b A, lab x b A -> Fm (f x) b A \in G;
  e_R : forall x y, R x y -> RAt (f x) (f y) \in G;
  e_le : forall x, LAt (f x) (f x) \in G }.

(** The layer as a sequent (Notation 3.2) *)
Definition nm (L : lay) (x : L) : nat := enum_rank x.
Definition seq_of (L : lay) : sequent :=
  [seq RAt (nm p.1) (nm p.2) | p <- enum {: L * L} & R p.1 p.2] ++
  [seq LAt (nm x) (nm x) | x <- enum L] ++
  [seq Fm (nm p.1) p.2.1 (val p.2.2) | p <- enum {: L * pf F} & p.2 \in lb p.1].

Lemma emb_seq_of (L : lay) : emb (@nm L) (seq_of L).
Proof.
split=> [x b A xA|x y xy|x]; rewrite !mem_cat; apply/orP.
- right; apply/orP; right; have [s E] := sformP (hasf_sub xA); subst A.
  by apply/mapP; exists (x, (b, s)); rewrite // mem_filter mem_enum -hasfE [hasf _ _ _]xA.
- by left; apply/mapP; exists (x, y); rewrite // mem_filter mem_enum xy.
- by right; apply/orP; left; apply/mapP; exists x; rewrite // mem_enum.
Qed.

(** Lemma 7.2 (Transfer) *)
Lemma transfer (K L : lay) (f : L -> nat) G : prov (seq_of K) -> hle K L -> emb f (L := L) G -> prov G.
Proof.
move=> pK /hleP[h Hh] [E1 E2 E3]; have /homP[h1 h2] := Hh.
pose s i := if [pick x : K | nm x == i] is Some x then f (h x) else 0.
have sE x : s (nm x) = f (h x).
  rewrite /s; case: pickP => [y /eqP/val_inj/enum_rank_inj->//|/(_ x)]; by rewrite eqxx.
apply: (prov_subst pK (s := s)) => i /mapP[j + ->]; rewrite !mem_cat => /or3P[]/mapP[p + ->].
- by rewrite mem_filter => /andP[/h2 /E2 ? _] /=; rewrite !sE.
- by move=> _ /=; rewrite !sE.
- case: p => y [b t]; rewrite mem_filter => /andP[/= yt _]; rewrite sE; apply: E1.
  by apply: (lab_hom Hh); rewrite /lab hasfE.
Qed.

(** Blocked layers *)
Lemma blocked_prov (P : seq lay) (L : lay) (f : L -> nat) G :
  (forall K, List.In K P -> prov (seq_of K)) -> blocked P L -> emb f G -> prov G.
Proof.
move=> HP /orP[/axiomaticP[x H]|/hasIn[K /HP pK KL]] E; last exact: transfer pK KL E.
case: H => [h|[A [h1 h2]]]; first by apply: p_botL; apply: (e_lb E h).
exact: prov_ax (e_lb E h1) (e_lb E h2).
Qed.

(** Semi-saturation is derivable (Lemma 3.5) *)
Definition fitems (T : Type) (f : T -> nat) (a : seq (T * bool * form)) : sequent :=
  [seq Fm (f t.1.1) t.1.2 t.2 | t <- a].

Lemma semisat_prov (L : lay) (f : L -> nat) (l : L -> {set pf F}) :
  (forall m, List.In m (semisat (@R F L) l) -> forall G, @emb (Lay (@R F L) m) f G -> prov G) ->
  forall G, @emb (Lay (@R F L) l) f G -> prov G.
Proof.
apply: (@ssat_ind _ _ (@R F L) (fun l => forall G, @emb (Lay (@R F L) l) f G -> prov G)
   (fun m => forall G, @emb (Lay (@R F L) m) f G -> prov G)) => {}l // x y b A xA xy nh IH G E.
have [E1 E2 E3] := E.
have {}IH a : a \in alts x y b A -> prov (fitems f a ++ G).
  move=> ai; apply: (IH a ai); split=> [z c D|u v uv|u].
  - rewrite /lab /= hasf_adds; last exact: bad_adds_sub xA ai.
    rewrite mem_cat => /orP[h|h]; apply/orP; last by right; apply: E1.
    by left; apply/mapP; exists (z, c, D).
  - by rewrite mem_cat (E2 u v uv) orbT.
  - by rewrite mem_cat (E3 u) orbT.
have {}xA := E1 x b A xA; have {}xy := E2 x y xy.
have sw i j H : prov (i :: j :: H) -> prov (j :: i :: H).
  by apply: prov_weak => k; rewrite !inE orbCA.
case: b A xA IH {nh} => -[|a|A B|A B|A B|A|A] xA; rewrite /= => IH;
  try (exact: (IH [::] (mem_head _ _))).
- by apply: p_andL xA _; apply: (IH _ (mem_head _ _)).
- by apply: p_orL xA _ _; [apply: (IH [:: (x, inp, A)])|apply: (IH [:: (x, inp, B)])]; rewrite !inE eqxx ?orbT.
- by apply: p_impL xA _ _; [apply: (IH [:: (x, out, A)])|apply: (IH [:: (x, inp, B)])]; rewrite !inE eqxx ?orbT.
- by apply: p_boxL xy xA _; apply: sw; apply: (IH _ (mem_head _ _)).
- by apply: p_andR xA _ _; [apply: (IH [:: (x, out, A)])|apply: (IH [:: (x, out, B)])]; rewrite !inE eqxx ?orbT.
- by apply: p_orR xA _; apply: (IH _ (mem_head _ _)).
- by apply: p_diaR xy xA _; apply: sw; apply: (IH _ (mem_head _ _)).
Qed.

(** ** Adding several items that can be added one by one *)
Definition adm (G : sequent) (i : item) := forall G', {subset G <= G'} -> prov (i :: G') -> prov G'.

Lemma adm_list G s : (forall i, i \in s -> adm G i) -> prov (s ++ G) -> prov G.
Proof.
elim: s => //= i s IH H p; apply: IH => [j js|]; first by apply: H; rewrite inE js orbT.
by apply: (H i (mem_head _ _)) p => j jG; rewrite mem_cat jG orbT.
Qed.

Lemma adm_Rrf G x : adm G (RAt x x).
Proof. by move=> G' _; apply: p_Rrf. Qed.
Lemma adm_lrf G x : adm G (LAt x x).
Proof. by move=> G' _; apply: p_lrf. Qed.
Lemma adm_Rtr G x y z : RAt x y \in G -> RAt y z \in G -> adm G (RAt x z).
Proof. by move=> h1 h2 G' S; apply: p_Rtr (S _ h1) (S _ h2). Qed.
Lemma adm_mon G x y A : LAt x y \in G -> Fm x inp A \in G -> adm G (Fm y inp A).
Proof. by move=> h1 h2 G' S; apply: p_mon (S _ h1) (S _ h2). Qed.

(** ** Lifting a proper layer in the calculus (Lemma 3.15) *)
Section Lift.
Variables (L : lay) (x : L) (f : L -> nat).
Hypotheses (nI : nice L) (pI : proper L).

Record part (D : {set L}) (g : L -> nat) (G : sequent) : Prop := Part {
  pa_emb : emb f G;
  pa_le : forall u, u \in D -> LAt (f u) (g u) \in G;
  pa_R : forall u v, u \in D -> v \in D -> R u v -> RAt (g u) (g v) \in G }.

Lemma emb_sub (K : lay) (h : K -> nat) G G' : {subset G <= G'} -> emb h G -> emb h G'.
Proof. by move=> S [E1 E2 E3]; split=> *; apply: S; auto. Qed.

Definition done (g0 : L -> nat) (G : sequent) := forall G' g, {subset G <= G'} ->
  g x = g0 x -> part setT g G' -> prov G'.

(* adding one label to the part that is already lifted *)
Lemma part_add (D : {set L}) g G (u : L) w : part D g G -> u \notin D -> LAt (f u) w \in G ->
  RAt w w \in G ->
  (forall v, v \in D -> R v u -> RAt (g v) w \in G) ->
  (forall v, v \in D -> R u v -> RAt w (g v) \in G) ->
  part (u |: D) (fun z => if z == u then w else g z) G.
Proof.
move=> [E Le HR] nu Lu Rw H1 H2.
have nD v : v \in D -> (v == u) = false by move=> vD; apply: contraNF nu => /eqP <-.
split=> // [v|a b]; rewrite !inE; first by case: eqP => [->|_ /Le].
move=> /orP[/eqP->|aD] /orP[/eqP->|bD]; rewrite ?eqxx ?(nD a) ?(nD b) //; [exact: H2|exact: H1|exact: HR].
Qed.

(* futures of labels ahead: rule fc *)
Lemma lift_down (D : {set L}) g G : x \in D -> (forall u v, v \in D -> R u v -> u \in D) ->
  part D g G -> done g G -> prov G.
Proof.
have [n] := ubnP #|~: D|; elim: n D g G => [|n IH] D g G; first by rewrite ltn0.
rewrite ltnS => lt xD Dc pa dn.
have [r Hr] := nr nI; have rD : r \in D by apply: Dc xD (Hr x).
have [/existsP[u0 u0D]|none] := boolP [exists u, u \notin D]; last first.
  have DT : D = setT.
    by apply/setP=> u; rewrite inE; apply: contraNT none => nu; apply/existsP; exists u.
  by apply: (dn G g) => //; rewrite -DT.
case: (arg_minnP (P := fun u => u \notin D) (fun u => #|[set w | R w u]|) u0D) => u nuD umin.
have past w : R w u -> w != u -> w \in D.
  move=> wu ne; apply/negPn/negP=> nwD; have := umin w nwD.
  apply/negP; rewrite -ltnNge; apply: proper_card; apply/properP; split.
    by apply/subsetP=> t; rewrite !inE => tw; apply: (nT nI) tw wu.
  by exists u; rewrite !inE ?(nR nI) //; apply: contra ne => uw; apply/eqP/pI.
have ru : R r u && (r != u) by rewrite Hr; apply: contraNneq nuD => <-.
case: (arg_maxnP (P := fun w => R w u && (w != u)) (fun w => #|[set t | R t w]|) ru) => p /andP[pu npu] pmax.
have pD := past _ pu npu.
have below a : a \in D -> R a u -> R a p.
  move=> aD au; have na : a != u by apply: contraNneq nuD => <-.
  case/orP: (nL nI au pu) => // pa'; suff -> : a = p by apply: nR.
  apply/eqP/negPn/negP=> nap; have := pmax a; rewrite au na => /(_ isT).
  apply/negP; rewrite -ltnNge; apply: proper_card; apply/properP; split.
    by apply/subsetP=> t; rewrite !inE => tp; apply: (nT nI) tp pa'.
  by exists a; rewrite !inE ?(nR nI) //; apply: contra nap => ap; apply/eqP/pI.
have [E Le HR] := pa; pose w := fr G.
apply: (p_fc (e_R E pu) (Le p pD) (frP G)); rewrite -/w.
set G1 := [:: _, _ & G]; have S1 : {subset G <= G1} by move=> i iG; rewrite !inE iG !orbT.
have pw : RAt (g p) w \in G1 by rewrite !inE eqxx orbT.
apply: (adm_list (s := RAt w w :: [seq RAt (g a) w | a <- enum D & R a u])).
  move=> i; rewrite inE => /orP[/eqP->|/mapP[a]]; first exact: adm_Rrf.
  rewrite mem_filter mem_enum => /andP[au aD] ->; apply: adm_Rtr pw; apply/S1/HR => //; exact: below.
set G2 := _ ++ G1; have S2 : {subset G <= G2} by move=> i /S1 iG; rewrite mem_cat iG orbT.
have ne : (x == u) = false by apply: contraNF nuD => /eqP <-.
apply: (IH (u |: D) (fun z => if z == u then w else g z)).
- by apply: leq_trans lt; apply: proper_card; apply/properP; split;
    [rewrite setCS subsetUr|exists u; rewrite !inE ?eqxx].
- by rewrite !inE xD orbT.
- move=> a b; rewrite !inE => /orP[/eqP->|bD] ab; last by rewrite (Dc a b) ?orbT.
  by case: eqP => //= /eqP; apply: past.
- apply: part_add => //.
  + by split=> [|a /Le/S2//|a b aD bD /(HR _ _ aD bD)/S2//]; apply: emb_sub E.
  + by rewrite mem_cat !inE eqxx !orbT.
  + by rewrite mem_cat !inE eqxx.
  + move=> v vD vu; rewrite mem_cat inE; apply/orP; left; apply/orP; right.
    by apply/mapP; exists v; rewrite // mem_filter vu mem_enum.
  + by move=> v vD uv; case/negP: nuD; apply: Dc vD uv.
- by move=> G' g' S gx; apply: dn => [i /S2/S//|]; rewrite gx ne.
Qed.

(* futures of labels behind: rule bc *)
Lemma lift_up (c : L) g G : R c x -> part [set u | R c u && R u x] g G -> done g G -> prov G.
Proof.
have [n] := ubnP #|[set u | R u c]|; elim: n c g G => [|n IH] c g G; first by rewrite ltn0.
rewrite ltnS => lt cx pa dn; set D := [set u | _] in pa.
have xD : x \in D by rewrite inE cx nR.
have [r Hr] := nr nI; have [Er|nr0] := eqVneq r c.
  apply: (lift_down xD _ pa dn) => u v; rewrite !inE -Er !Hr /= => vx uv; exact: (nT nI uv vx).
have rc : R r c && (r != c) by rewrite Hr.
case: (arg_maxnP (P := fun w => R w c && (w != c)) (fun w => #|[set t | R t w]|) rc) => p /andP[pc npc] pmax.
have below a : R a c -> a != c -> R a p.
  move=> ac na; case/orP: (nL nI ac pc) => // pa'; suff -> : a = p by apply: nR.
  apply/eqP/negPn/negP=> nap; have := pmax a; rewrite ac na => /(_ isT).
  apply/negP; rewrite -ltnNge; apply: proper_card; apply/properP; split.
    by apply/subsetP=> t; rewrite !inE => tp; apply: (nT nI) tp pa'.
  by exists a; rewrite !inE ?(nR nI) //; apply: contra nap => ap; apply/eqP/pI.
have cD : c \in D by rewrite inE cx nR.
have ncp : ~~ R c p by apply: contra npc => cp; apply/eqP/pI.
have npD : p \notin D by rewrite inE (negbTE ncp).
have [E Le HR] := pa; pose w := fr G.
apply: (p_bc (e_R E pc) (Le c cD) (frP G)); rewrite -/w.
set G1 := [:: _, _ & G]; have S1 : {subset G <= G1} by move=> i iG; rewrite !inE iG !orbT.
have wc : RAt w (g c) \in G1 by rewrite !inE eqxx orbT.
apply: (adm_list (s := RAt w w :: [seq RAt w (g a) | a <- enum D])).
  move=> i; rewrite inE => /orP[/eqP->|/mapP[a]]; first exact: adm_Rrf.
  rewrite mem_enum => aD ->; apply: adm_Rtr wc _; apply/S1/HR => //; by move: aD; rewrite inE => /andP[].
set G2 := _ ++ G1; have S2 : {subset G <= G2} by move=> i /S1 iG; rewrite mem_cat iG orbT.
have px := nT nI pc cx.
have ED : [set u | R p u && R u x] = p |: D.
  apply/setP=> u; rewrite !inE; apply/andP/orP => [[pu ux]|[/eqP->|/andP[cu ux]]]; last 2 first.
  - by rewrite nR.
  - by rewrite (nT nI pc cu).
  case/orP: (nL nI ux cx) => [uc|cu]; last by right; rewrite cu.
  have [->|nuc] := eqVneq u c; first by right; rewrite nR.
  by left; apply/eqP/pI => //; apply: below.
have ne : (x == p) = false by apply: contraNF npD => /eqP <-.
apply: (IH p (fun z => if z == p then w else g z)) => //.
- apply: leq_trans lt; apply: proper_card; apply/properP; split.
    by apply/subsetP=> t; rewrite !inE => tp; apply: (nT nI) tp pc.
  by exists c; rewrite !inE ?(nR nI).
- rewrite ED; apply: part_add => //.
  + by split=> [|a /Le/S2//|a b aD bD /(HR _ _ aD bD)/S2//]; apply: emb_sub E.
  + by rewrite mem_cat !inE eqxx !orbT.
  + by rewrite mem_cat !inE eqxx.
  + move=> v; rewrite inE => /andP[cv _] vp; case/negP: ncp; exact: (nT nI cv vp).
  + move=> v vD _; rewrite mem_cat inE; apply/orP; left; apply/orP; right.
    by apply/mapP; exists v; rewrite // mem_enum.
- by move=> G' g' S gx; apply: dn => [i /S2/S//|]; rewrite gx ne.
Qed.

Lemma lift_all xh G : emb f G -> LAt (f x) xh \in G ->
  (forall G' g, {subset G <= G'} -> g x = xh -> part setT g G' -> prov G') -> prov G.
Proof.
move=> E xx dn; apply: (@p_Rrf _ _ xh isT).
have S : {subset G <= RAt xh xh :: G} by move=> i iG; rewrite inE iG orbT.
apply: (@lift_up x (fun _ => xh)); first exact: nR.
  have H u : u \in [set u | R x u && R u x] -> u = x by rewrite inE => /andP[? ?]; apply: pI.
  split=> [|u /H->|u v _ _ _]; [exact: emb_sub E|exact: S|exact: mem_head].
by move=> G' g S' gx; apply: dn => // i /S/S'.
Qed.
End Lift.

(** Lemma 7.3 *)
Theorem dead_prov (P : seq lay) (L : lay) (x : L) C :
  (forall K, List.In K P -> prov (seq_of K)) -> nice L -> proper L -> dead P x C ->
  prov (seq_of L).
Proof.
move=> HP nI pI [dC bl].
suff main (f : L -> nat) G : emb f G -> prov G by apply: main (emb_seq_of L).
move=> E; have [E1 E2 E3] := E; case/andP: dC => shC xC.
have leaves (h : top x C -> nat) G' : emb h G' -> prov G'.
  move=> Eh; have {Eh} : @emb (Lay (@R F (top x C)) (@lb F (top x C))) h G' by case: Eh => *; split.
  apply: (@semisat_prov (top x C) h (@lb F (top x C))) => m mi G2.
  apply: (@blocked_prov P (Lay (@R F (top x C)) m) h G2 HP).
  by apply: bl; apply/List.in_map_iff; exists m.
have SC := hasf_sub xC.
case: C shC xC bl leaves SC => //= [A B|A|A] _ xC _ leaves SC.
- (* implication *)
  apply: (p_impR (E1 _ _ _ xC) (frP G)); set xh := fr G; set G1 := [:: _, _, _ & G].
  have S1 : {subset G <= G1} by move=> i iG; rewrite !inE iG !orbT.
  apply: (@lift_all L x f nI pI xh G1); first exact: emb_sub E.
    by rewrite !inE eqxx.
  move=> G2 g S2 gx [E' Le HR].
  apply: (adm_list (s := [seq LAt (g u) (g u) | u <- enum L] ++
     [seq Fm (g p.1) inp (val p.2) | p <- enum {: L * sform F} & lab p.1 inp (val p.2)])).
    move=> i; rewrite mem_cat => /orP[]/mapP[p + ->]; first by move=> _; apply: adm_lrf.
    rewrite mem_filter => /andP[h _]; apply: adm_mon (Le p.1 _) (e_lb E' h); by rewrite inE.
  set G3 := _ ++ G2; have S3 : {subset G2 <= G3} by move=> i iG; rewrite mem_cat iG orbT.
  have in3 u D : lab u inp D -> Fm (g u) inp D \in G3.
    move=> uD; have [s Es] := sformP (hasf_sub uD); subst D; rewrite !mem_cat; apply/orP; left; apply/orP; right.
    by apply/mapP; exists (u, s); rewrite // mem_filter mem_enum uD.
  have SA : A \in sub F by apply: sub_trans SC; rewrite /= inE mem_cat sub_refl orbT.
  have SB : B \in sub F by apply: sub_trans SC; rewrite /= inE mem_cat sub_refl !orbT.
  apply: (leaves (fun p => g (val p).1)); split=> [[[u i] vu] b D|p q /andP[pq _]|p].
  + rewrite /lab /=; case: ifP => [/eqP Ei|_]; last by rewrite hasf_inputs => /andP[->]; apply: in3.
    have ux : u = x by move: vu; rewrite /validI /= Ei eqxx; case: ifP => // _ /eqP.
    rewrite !hasf_add // hasf_inputs ux => /or3P[/eqP[-> ->]|/eqP[-> ->]|/andP[->]]; last exact: in3.
      by rewrite gx; apply/S3/S2; rewrite !inE eqxx !orbT.
    by rewrite gx; apply/S3/S2; rewrite !inE eqxx !orbT.
  + by apply/S3/HR; rewrite ?inE.
  + by rewrite !mem_cat; apply/orP; left; apply/orP; left; apply/mapP; exists (val p).1; rewrite ?mem_enum.
- (* box *)
  pose zh := newlab (fr G :: labels G).
  have := newlab_notin (fr G :: labels G); rewrite inE eq_sym => /norP[ne Fz].
  apply: (p_boxR (E1 _ _ _ xC) (frP G) Fz ne); rewrite -/zh.
  set xh := fr G; set G1 := [:: _, _, _ & G].
  have S1 : {subset G <= G1} by move=> i iG; rewrite !inE iG !orbT.
  apply: (@lift_all L x f nI pI xh G1); first exact: emb_sub E.
    by rewrite !inE eqxx.
  move=> G2 g S2 gx [E' Le HR].
  have xz : RAt (g x) zh \in G2 by rewrite gx; apply: S2; rewrite !inE eqxx !orbT.
  apply: (adm_list (s := [:: LAt zh zh, RAt zh zh & [seq RAt (g u) zh | u <- enum L & R u x] ++
     [seq LAt (g u) (g u) | u <- enum L] ++
     [seq Fm (g p.1) inp (val p.2) | p <- enum {: L * sform F} & lab p.1 inp (val p.2)]])).
    move=> i; rewrite !inE !mem_cat => /orP[/eqP->|/orP[/eqP->|/or3P[]/mapP[p + ->]]].
    + exact: adm_lrf.
    + exact: adm_Rrf.
    + by rewrite mem_filter => /andP[h _]; apply: adm_Rtr xz; apply: HR; rewrite ?inE.
    + by move=> _; apply: adm_lrf.
    + rewrite mem_filter => /andP[h _]; apply: adm_mon (Le p.1 _) (e_lb E' h); by rewrite inE.
  set G3 := _ ++ G2; have S3 : {subset G2 <= G3} by move=> i iG; rewrite mem_cat iG orbT.
  have in3 u D : lab u inp D -> Fm (g u) inp D \in G3.
    move=> uD; have [s Es] := sformP (hasf_sub uD); subst D; rewrite /G3 !(inE, mem_cat).
    have -> : Fm (g u) inp (val s) \in [seq Fm (g p.1) inp (val p.2) | p <- enum {: L * sform F} & lab p.1 inp (val p.2)].
      by apply/mapP; exists (u, s); rewrite // mem_filter mem_enum uD.
    by rewrite !orbT.
  have SA : A \in sub F by apply: sub_trans SC; rewrite /= inE sub_refl orbT.
  apply: (leaves (fun p => if p is Some u then g u else zh)); split.
  + case=> [u|] b D; rewrite /lab /=; first by rewrite hasf_inputs => /andP[->]; apply: in3.
    by rewrite hasf_add // hasf0 orbF => /eqP[-> ->]; apply/S3/S2; rewrite !inE eqxx !orbT.
  + case=> [u|] [v|] //= uv; first by apply/S3/HR; rewrite ?inE.
      rewrite /G3 !(inE, mem_cat); have -> : RAt (g u) zh \in [seq RAt (g u) zh | u <- enum L & R u x].
        by apply/mapP; exists u; rewrite // mem_filter uv mem_enum.
      by rewrite !orbT.
    by rewrite /G3 !inE eqxx orbT.
  + case=> [u|]; last by rewrite /G3 !inE eqxx.
    rewrite /G3 !(inE, mem_cat); have -> : LAt (g u) (g u) \in [seq LAt (g u) (g u) | u <- enum L].
      by apply/mapP; exists u; rewrite ?mem_enum.
    by rewrite !orbT.
- (* diamond *)
  apply: (p_diaL (E1 _ _ _ xC) (frP G)); set y := fr G; set G1 := [:: _, _ & G].
  have S1 : {subset G <= G1} by move=> i iG; rewrite !inE iG !orbT.
  have xy : RAt (f x) y \in G1 by rewrite !inE eqxx.
  apply: (adm_list (s := [:: LAt y y, RAt y y & [seq RAt (f u) y | u <- enum L & R u x]])).
    move=> i; rewrite !inE => /orP[/eqP->|/orP[/eqP->|/mapP[p + ->]]]; [exact: adm_lrf|exact: adm_Rrf|].
    by rewrite mem_filter => /andP[h _]; apply: adm_Rtr xy; apply/S1/E2.
  set G2 := _ ++ G1; have S2 : {subset G1 <= G2} by move=> i iG; rewrite mem_cat iG orbT.
  have SA : A \in sub F by apply: sub_trans SC; rewrite /= inE sub_refl orbT.
  apply: (leaves (fun p => if p is Some u then f u else y)); split.
  + case=> [u|] b D; rewrite /lab /=; first by move=> h; apply/S2/S1/E1.
    by rewrite hasf_add // hasf0 orbF => /eqP[-> ->]; apply/S2; rewrite !inE eqxx !orbT.
  + case=> [u|] [v|] //= uv; first by apply/S2/S1/E2.
      rewrite /G2 !(inE, mem_cat); have -> : RAt (f u) y \in [seq RAt (f u) y | u <- enum L & R u x].
        by apply/mapP; exists u; rewrite // mem_filter uv mem_enum.
      by rewrite !orbT.
    by rewrite /G2 !inE eqxx orbT.
  + case=> [u|]; last by rewrite /G2 !inE eqxx.
    exact/S2/S1/E3.
Qed.
End Sound.
