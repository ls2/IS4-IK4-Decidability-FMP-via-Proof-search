(** * Layers for IK4: semi-saturation and trees (Sections 9.1 and 9.2)

  This file and the other [K4*.v] files redefine the notions of the files with
  the same names, without the reflexivity of [R]. The notions that do not
  change are used from there. *)
From Stdlib Require List.
From mathcomp Require Import all_ssreflect.
From IS4 Require Import Syntax Layers.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section Layers.
Variable F : form.
Notation lay := (lay F).
Notation pf := (pf F).
Notation sform := (sform F).

(** The reflexive closure of [R]: [y] is [x] or ahead of [x], i.e. [y] is in
  the tree T(x). *)
Definition re (L : lay) (x y : L) := (x == y) || R x y.

(** [R] is transitive, the labels behind any label form a chain (of clusters),
  and there is a root. *)
Record nice (L : lay) : Prop := Nice {
  nT : forall x y z : L, R x y -> R y z -> R x z;
  nL : forall x y z : L, R x z -> R y z -> re x y || R y x;
  nr : exists r : L, forall x, re r x }.

(** Definition 9.1: all labels are irreflexive. *)
Definition proper (L : lay) := forall x : L, ~~ R x x.

(** Same cluster *)
Definition cl (L : lay) (x y : L) := (x == y) || (R x y && R y x).

Lemma re_refl (L : lay) (x : L) : re x x. Proof. by rewrite /re eqxx. Qed.
Lemma reR (L : lay) (x y : L) : R x y -> re x y. Proof. by rewrite /re orbC => ->. Qed.
Lemma reT1 (L : lay) (x y z : L) : nice L -> re x y -> R y z -> R x z.
Proof. by move=> nL /orP[/eqP->//|]; apply: nT. Qed.
Lemma reT2 (L : lay) (x y z : L) : nice L -> R x y -> re y z -> R x z.
Proof. by move=> nL xy /orP[/eqP<-//|]; apply: nT. Qed.
Lemma reT (L : lay) (x y z : L) : nice L -> re x y -> re y z -> re x z.
Proof. by move=> nL /orP[/eqP->//|xy] yz; apply/reR/(reT2 nL xy). Qed.
Lemma nLe (L : lay) (x y z : L) : nice L -> re x z -> re y z -> re x y || R y x.
Proof.
move=> nI /orP[/eqP->|xz] /orP[/eqP->|yz]; rewrite ?re_refl ?yz ?orbT ?(reR xz) //.
exact: nL nI _ _ _ xz yz.
Qed.
Lemma proper_anti (L : lay) (x y : L) : nice L -> proper L -> R x y -> R y x -> False.
Proof. by move=> nI pI xy yx; case/negP: (pI x); apply: (nT nI) xy yx. Qed.

(** ** Semi-saturation

  The formulas that are passed on act on the labels ahead, which need not
  include the label itself; all other rules are local. *)
Definition passes (A : form) := match A with Box _ | Dia _ => true | _ => false end.
Definition pasb (A : form) := if A is Box _ then inp else out.
Definition rr (T : finType) (r : rel T) (b : bool) (A : form) : rel T := fun x y =>
  if passes A && (b == pasb A) then r x y else x == y.

Definition ssf (T : finType) (r : rel T) (l : T -> {set pf}) : bool :=
  [forall x, forall y, forall p : pf,
    hasf (l x) p.1 (val p.2) ==> rr r p.1 (val p.2) x y ==> has (altin l) (alts x y p.1 (val p.2))].
Definition ss (L : lay) := ssf (@R F L) (@lb F L).

Lemma ssfP (T : finType) (r : rel T) l : reflect
  (forall x y b A, hasf (l x) b A -> rr r b A x y -> has (altin l) (alts x y b A)) (ssf r l).
Proof.
apply: (iffP forallP) => H x.
  move=> y b A h; have [s E] := sformP (hasf_sub h).
  by have /forallP/(_ y)/forallP/(_ (b, s)) := H x; rewrite /= E h /= => /implyP.
by apply/forallP=> y; apply/forallP=> -[b s]; apply/implyP=> h; apply/implyP; apply: H.
Qed.

Section Semisat.
Variables (T : finType) (r : rel T).
Implicit Type l : T -> {set pf}.

Definition badi l (i : T * T * pf) : bool :=
  [&& hasf (l i.1.1) i.2.1 (val i.2.2), rr r i.2.1 (val i.2.2) i.1.1 i.1.2 &
     ~~ has (altin l) (alts i.1.1 i.1.2 i.2.1 (val i.2.2))].

(** The leaves of a semi-saturation tree, with a fixed strategy: some unhappy
  formula is chosen until there is none. *)
Fixpoint ssat (n : nat) l : seq (T -> {set pf}) :=
  match n with
  | 0 => [:: l]
  | n.+1 => if [pick i | badi l i] is Some i
            then flatten [seq ssat n (adds l a) | a <- alts i.1.1 i.1.2 i.2.1 (val i.2.2)]
            else [:: l]
  end.

Definition missing l := \sum_x #|~: l x|.
Definition semisat l := ssat (missing l).+1 l.

(** An induction principle for semi-saturation trees. *)
Lemma ssat_ind (P : (T -> {set pf}) -> Prop) (Q : (T -> {set pf}) -> Prop) :
  (forall l x y b A, hasf (l x) b A -> rr r b A x y -> ~~ has (altin l) (alts x y b A) ->
     (forall a, a \in alts x y b A -> P (adds l a)) -> P l) ->
  (forall l, Q l -> P l) ->
  forall n l, (forall m, List.In m (ssat n l) -> Q m) -> P l.
Proof.
move=> step leaf; elim=> [|n IH] l /= H; first by apply/leaf/H; left.
case: pickP H => [[[x y] [b s]] /and3P[/= h1 h2 h3] H|_ H]; last by apply/leaf/H; left.
apply: (step l x y b (val s)) => // a ain; apply: IH => m mi; apply: H.
elim: (alts _ _ _ _) ain => //= a' t IHt; rewrite inE => /orP[/eqP <-|/IHt h]; apply/List.in_app_iff; by [left|right].
Qed.

Lemma bad_adds_sub l x y b A a : hasf (l x) b A -> a \in alts x y b A ->
  forall t, t \in a -> t.2 \in sub F.
Proof. by move=> h ai t ta; apply: sub_trans (alts_sub ai ta) (hasf_sub h). Qed.

Lemma adds_sub l a : (forall t, t \in a -> t.2 \in sub F) -> forall z, l z \subset adds l a z.
Proof. by move=> H z; apply/subfP=> b A h; rewrite hasf_adds // h orbT. Qed.

Lemma missing_adds l x y b A a : hasf (l x) b A -> a \in alts x y b A ->
  ~~ has (altin l) (alts x y b A) -> missing (adds l a) < missing l.
Proof.
move=> h ai /hasPn/(_ a ai) /allPn[[[z c] C] ta /= nh].
have H := bad_adds_sub h ai; have S := adds_sub l H.
rewrite /missing (bigD1 z) //= [X in _ < X](bigD1 z) //= -addSn.
apply: leq_add; last by apply: leq_sum => w _; apply: subset_leq_card; rewrite setCS.
apply: proper_card; rewrite properC properE S /=.
by apply: contra nh => /subfP; apply; rewrite hasf_adds // ta.
Qed.

Lemma ssat_leafP n l : missing l < n -> forall m, List.In m (ssat n l) ->
  (forall z, l z \subset m z) /\ ssf r m.
Proof.
elim: n l => // n IH l lt m /=; case: pickP => [[[x y] [b s]] /and3P[/= h1 h2 h3]|H].
  move=> hm; have [a ai ma] : exists2 a, a \in alts x y b (val s) & List.In m (ssat n (adds l a)).
    elim: (alts _ _ _ _) hm => //= a t IHt /List.in_app_iff[|/IHt[a' ? ?]]; first by exists a; rewrite ?inE ?eqxx.
    by exists a'; rewrite // inE orbC; apply/orP; left.
  have [S ?] := IH _ (leq_trans (missing_adds h1 ai h3) lt) m ma.
  by split=> // z; apply: subset_trans (S z); exact: adds_sub (bad_adds_sub h1 ai) z.
case=> // <-; split=> //; apply/ssfP=> x y b A h rxy.
have [s E] := sformP (hasf_sub h); have := H (x, y, (b, s)); rewrite /badi /= E h rxy /=.
by move/negbFE.
Qed.

Lemma semisatP l m : List.In m (semisat l) -> (forall z, l z \subset m z) /\ ssf r m.
Proof. exact: ssat_leafP. Qed.

(** Lemma 3.7: semi-saturation adds only what is needed. *)
Lemma semisat_min l (m : T -> {set pf}) : (forall z, l z \subset m z) -> ssf r m ->
  exists2 k, List.In k (semisat l) & forall z, k z \subset m z.
Proof.
move=> S sm; rewrite /semisat; move: (missing l).+1 => n.
elim: n l S => [|n IH] l S /=; first by exists l; [left|].
case: pickP => [[[x y] [b s]] /and3P[/= h1 h2 h3]|_]; last by exists l; [left|].
have /hasP[a ai /allP am] := ssfP _ _ sm _ _ _ _ (hasfS (S x) h1) h2.
have [|k ki ks] := IH (adds l a); last first.
- exists k => //; elim: (alts _ _ _ _) ai => //= a' t IHt; rewrite inE => /orP[/eqP <-|/IHt h];
    apply/List.in_app_iff; by [left|right].
- by move=> z; apply/subfP=> c C; rewrite hasf_adds; [case/orP=> [/am//|/(hasfS (S z))]|exact: bad_adds_sub h1 ai].
Qed.
End Semisat.

(** ** Trees

  [subt v x] says T(v) ⊑ T(x), and [subp v x] says T(v) ⊑ T+(x): the
  homomorphism only uses labels strictly ahead of [x]. *)
Section Subt.
Variables (K L : lay).
Definition thom (q : rel L) (v : K) (x : L) (h : K -> L) : Prop :=
  forall u, re v u -> [/\ lb u \subset lb (h u), q x (h u) & forall w, R u w -> R (h u) (h w)].

Definition subq (q : rel L) (v : K) (x : L) : bool :=
  [exists h : {ffun K -> L}, forall u, re v u ==>
     [&& lb u \subset lb (h u), q x (h u) & [forall w, R u w ==> R (h u) (h w)]]].
Definition subt := subq (@re L).
Definition subp := subq (@R F L).

Lemma subqP (q : rel L) (v : K) (x : L) : reflect (exists h, thom q v x h) (subq q v x).
Proof.
apply: (iffP existsP) => -[h H].
  exists h => u Ru; have /forallP/(_ u) := H; rewrite Ru => /and3P[? ? /forallP G].
  by split=> // w; apply/implyP.
exists (finfun h); apply/forallP=> u; apply/implyP=> /H[h1 h2 h3]; rewrite !ffunE h1 h2 /=.
by apply/forallP=> w; apply/implyP=> /h3; rewrite !ffunE.
Qed.

(** T(v) can be mapped such that [v] goes to [y]. *)
Definition sat (v : K) (y : L) := lb v \subset lb y /\ forall w, R v w -> subp w y.

Hypotheses (nK : nice K) (pK : proper K) (nL0 : nice L).

(** A tree whose root goes to [y] is built from the trees strictly ahead. *)
Lemma subq_unfold (q : rel L) (v : K) (x : L) : (forall y z, q x y -> R y z -> q x z) ->
  subq q v x <-> exists2 y, q x y & sat v y.
Proof.
move=> qR; split.
  case/subqP=> h H; have [h1 h2 h3] := H v (re_refl v); exists (h v) => //; split=> // w vw.
  apply/subqP; exists h => u wu; have [g1 _ g3] := H u (reT nK (reR vw) wu); split=> //.
  by apply: h3; apply: (reT2 nK vw wu).
case=> y xy [ly H].
have fst (w : K) (z : L) : subp w z -> exists z', [/\ R z z', lb w \subset lb z' &
     forall w', R w w' -> subp w' z'].
  case/subqP=> h {}H; have [h1 h2 h3] := H w (re_refl w); exists (h w); split=> // w' ww.
  apply/subqP; exists h => u wu; have [g1 _ g3] := H u (reT nK (reR ww) wu); split=> //.
  by apply: h3; apply: (reT2 nK ww wu).
pose inv (D : {set K}) (h : K -> L) := [/\ v \in D, forall u, u \in D -> re v u,
  forall u w, u \in D -> re v w -> R w u -> w \in D,
  forall u, u \in D -> [/\ lb u \subset lb (h u), q x (h u) &
      forall w, R u w -> subp w (h u)] &
  forall u w, u \in D -> w \in D -> R u w -> R (h u) (h w)].
suff {H} main n (D : {set K}) h : #|[set u | re v u] :\: D| = n -> inv D h -> subq q v x.
  apply: (main _ [set v] (fun=> y) erefl); split.
  - by rewrite inE.
  - by move=> u; rewrite inE => /eqP->; apply: re_refl.
  - by move=> u w /set1P-> vw wv; case: (proper_anti nK pK (reT1 nK vw wv) (reT1 nK vw wv)).
  - by move=> u /set1P->; split.
  - by move=> u w /set1P-> /set1P-> vv; case/negP: (pK v).
elim: n D h => [|n IH] D h.
  move/cards0_eq=> E [vD Dv Dc h1 h2]; apply/subqP; exists h => u vu.
  have inD w : re v w -> w \in D.
    by move=> vw; apply/negPn/negP=> nD; have := in_set0 w; rewrite -E !inE nD vw.
  have [? ? _] := h1 u (inD _ vu); split=> // w uw.
  exact: h2 (inD _ vu) (inD _ (reT nK vu (reR uw))) uw.
move=> c [vD Dv Dc h1 h2].
have [u0 u0P] : exists u, (re v u) && (u \notin D).
  have /set0Pn[u] : [set u | re v u] :\: D != set0 by rewrite -card_gt0 c.
  by rewrite !inE andbC; exists u.
case: (arg_minnP (P := fun u => (re v u) && (u \notin D)) (fun u => #|[set w | R w u]|) u0P).
move=> u /andP[vu nuD] umin.
have past w : re v w -> R w u -> w \in D.
  move=> vw wu; apply/negPn/negP=> nwD; have := umin w; rewrite nwD vw => /(_ isT).
  apply/negP; rewrite -ltnNge; apply: proper_card; apply/properP; split.
    by apply/subsetP=> t; rewrite !inE => /(nT nK); apply.
  by exists w; rewrite !inE ?(negbTE (pK _)).
have ne : v != u by apply: contraNneq nuD => <-.
have vu' : R v u by move: vu; rewrite /re (negbTE ne).
have vP : re v v && R v u by rewrite re_refl vu'.
case: (arg_maxnP (fun w => #|[set t | R t w]|) (P := fun w => re v w && R w u) vP)
  => p /andP[vp pu] pmax.
have pD := past _ vp pu; have [_ xp hp] := h1 p pD.
have [z [pz lz hz]] := fst _ _ (hp u pu).
pose h' t := if t == u then z else h t.
have h'D t : t \in D -> h' t = h t by rewrite /h'; case: eqP => // ->; rewrite (negbTE nuD).
have h'u : h' u = z by rewrite /h' eqxx.
apply: (IH (u |: D) h').
  apply/eqP; rewrite -eqSS -c (cardsD1 u ([set _ | _] :\: D)) !inE nuD vu add1n eqSS; apply/eqP.
  by apply: eq_card => t; rewrite !inE negb_or andbA.
split.
- by rewrite !inE vD orbT.
- by move=> t; rewrite !inE => /orP[/eqP->//|/Dv].
- move=> t w; rewrite !inE => /orP[/eqP->|tD] vw wt; last by rewrite (Dc t w) ?orbT.
  by rewrite past ?orbT.
- move=> t; rewrite !inE => /orP[/eqP->|tD]; last by rewrite h'D //; apply: h1.
  by rewrite h'u; split=> //; apply: qR xp pz.
- move=> a b; rewrite !inE => /orP[/eqP->|aD] /orP[/eqP->|bD] ab.
  + by case/negP: (pK u).
  + by case/negP: nuD; apply: Dc bD vu ab.
  + rewrite h'u h'D //; have /orP[/orP[/eqP->//|ap]|pa] := nL nK ab pu; last first.
      have := pmax a; rewrite (Dv _ aD) ab => /(_ isT).
      move/negP; case; apply/negP; rewrite -ltnNge; apply: proper_card; apply/properP; split.
        by apply/subsetP=> t; rewrite !inE => tp; apply: (nT nK) tp pa.
      by exists p; rewrite !inE ?(negbTE (pK _)).
    exact: (nT nL0) (h2 _ _ aD pD ap) pz.
  + by rewrite !h'D //; apply: h2.
Qed.

Lemma subp_unfold (v : K) (x : L) : subp v x <-> exists2 y, R x y & sat v y.
Proof. by apply: subq_unfold => y z; apply: nT. Qed.
Lemma subt_unfold (v : K) (x : L) : subt v x <-> exists2 y, re x y & sat v y.
Proof. by apply: subq_unfold => y z xy yz; apply/reR/(reT1 nL0 xy). Qed.
End Subt.

Lemma subp_subt (K L : lay) (v : K) (x : L) : subp v x -> subt v x.
Proof. by case/subqP=> h H; apply/subqP; exists h => u /H[? /reR ? ?]. Qed.
Lemma subt_subp (K L : lay) (v : K) (x y : L) : nice L -> R x y -> subt v y -> subp v x.
Proof.
move=> nL0 xy /subqP[h H]; apply/subqP; exists h => u /H[? h2 ?]; split=> //; exact: reT2 xy h2.
Qed.

End Layers.
