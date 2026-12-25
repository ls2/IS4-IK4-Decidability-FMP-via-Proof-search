(** * Layers, homomorphisms, semi-saturation (Sections 2.5, 3.1, 3.5)

  All layers that occur in the search for a formula [F] are finite labelled
  R-structures.  The labels of a layer form a finite type; the formulas at a
  label form a set of polarised subformulas of [F]. *)
From Stdlib Require List.
From mathcomp Require Import all_ssreflect.
From IS4 Require Import Syntax.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section Layers.
Variable F : form.

Definition sform : finType := seq_sub (sub F).
Definition pf : finType := (bool * sform)%type.

(** ** Sets of polarised subformulas *)
Definition hasf (l : {set pf}) (b : bool) (A : form) : bool :=
  if insub A is Some s then (b, s) \in l else false.
Definition addf (l : {set pf}) (b : bool) (A : form) : {set pf} :=
  if insub A is Some s then (b, s) |: l else l.

Lemma hasfE l b (s : sform) : hasf l b (val s) = ((b, s) \in l).
Proof. by rewrite /hasf valK. Qed.
Lemma hasf_sub l b A : hasf l b A -> A \in sub F.
Proof. by rewrite /hasf; case: insubP. Qed.
Lemma sformP A : A \in sub F -> exists s : sform, val s = A.
Proof. by move=> h; exists (SeqSub h). Qed.
Lemma hasfS (l m : {set pf}) b A : l \subset m -> hasf l b A -> hasf m b A.
Proof. by rewrite /hasf; case: insubP => // s _ _ /subsetP; apply. Qed.
Lemma subfP (l m : {set pf}) :
  reflect (forall b A, hasf l b A -> hasf m b A) (l \subset m).
Proof.
apply: (iffP idP) => [H b A|H]; first exact: hasfS.
by apply/subsetP=> -[b s]; rewrite -!hasfE; apply: H.
Qed.
Lemma hasf_add l b A b' A' : A \in sub F ->
  hasf (addf l b A) b' A' = ((b', A') == (b, A)) || hasf l b' A'.
Proof.
case/sformP=> s <-; rewrite /addf valK /hasf; case: insubP => [t _ <-|n].
  by rewrite !inE !xpair_eqE (inj_eq val_inj).
rewrite orbF xpair_eqE; case: (A' =P val s) => [E|]; rewrite ?andbF //.
by case/negP: n; rewrite E; apply: valP.
Qed.

(** ** Layers *)
Record lay := Lay { V :> finType; R : rel V; lb : V -> {set pf} }.
Definition lab (L : lay) (x : L) b A := hasf (lb x) b A.

(** Definition 3.1 for one layer: [R] is a preorder, the clusters behind any
  label form a chain, and there is a root. So the clusters form a tree. *)
Record nice (L : lay) : Prop := Nice {
  nR : forall x : L, R x x;
  nT : forall x y z : L, R x y -> R y z -> R x z;
  nL : forall x y z : L, R x z -> R y z -> R x y || R y x;
  nr : exists r : L, forall x, R r x }.

(** All clusters are singletons. *)
Definition proper (L : lay) := forall x y : L, R x y -> R y x -> x = y.

(** Same cluster *)
Definition cl (L : lay) (x y : L) := R x y && R y x.

(** Definition 2.25 *)
Definition axiomatic (L : lay) :=
  [exists x : L, lab x inp Bot || [exists s : sform, lab x inp (val s) && lab x out (val s)]].

Lemma axiomaticP (L : lay) : reflect
  (exists x : L, lab x inp Bot \/ exists A, lab x inp A /\ lab x out A) (axiomatic L).
Proof.
apply: (iffP existsP) => -[x].
  by case/orP=> [|/existsP[s /andP[? ?]]]; exists x; [left|right; exists (val s)].
case=> [h|[A [h1 h2]]]; exists x; first by rewrite h.
have [s E] := sformP (hasf_sub h1); apply/orP; right; apply/existsP; exists s.
by rewrite E h1 h2.
Qed.

(** ** Semi-saturation (Definition 3.4)

  For a labelled formula [x:A] with polarity [b] and a label [y] ahead of [x],
  [alts x y b A] lists what the rules in {and, or, imp-left, box-left,
  dia-right} add: one list of labelled formulas for each premise.  For the
  shapes that these rules do not treat, nothing has to be added. *)
Definition alts (T : Type) (x y : T) (b : bool) (A : form) : seq (seq (T * bool * form)) :=
  match b, A with
  | true, And A B => [:: [:: (x, inp, A); (x, inp, B)]]
  | false, And A B => [:: [:: (x, out, A)]; [:: (x, out, B)]]
  | true, Or A B => [:: [:: (x, inp, A)]; [:: (x, inp, B)]]
  | false, Or A B => [:: [:: (x, out, A); (x, out, B)]]
  | true, Imp A B => [:: [:: (x, out, A)]; [:: (x, inp, B)]]
  | true, Box A => [:: [:: (y, inp, A); (y, inp, Box A)]]
  | false, Dia A => [:: [:: (y, out, A); (y, out, Dia A)]]
  | _, _ => [:: [::]]
  end.

Definition altin (T : finType) (l : T -> {set pf}) (a : seq (T * bool * form)) : bool :=
  all (fun t => hasf (l t.1.1) t.1.2 t.2) a.

Definition ssf (T : finType) (r : rel T) (l : T -> {set pf}) : bool :=
  [forall x, forall y, forall p : pf,
    hasf (l x) p.1 (val p.2) ==> r x y ==> has (altin l) (alts x y p.1 (val p.2))].
Definition ss (L : lay) := ssf (@R L) (@lb L).

Lemma ssfP (T : finType) (r : rel T) l : reflect
  (forall x y b A, hasf (l x) b A -> r x y -> has (altin l) (alts x y b A)) (ssf r l).
Proof.
apply: (iffP forallP) => H x.
  move=> y b A h; have [s E] := sformP (hasf_sub h).
  by have /forallP/(_ y)/forallP/(_ (b, s)) := H x; rewrite /= E h /= => /implyP.
by apply/forallP=> y; apply/forallP=> -[b s]; apply/implyP=> h; apply/implyP; apply: H.
Qed.

Lemma alts_sub (T : eqType) (x y : T) b A a t :
  a \in alts x y b A -> t \in a -> t.2 \in sub A.
Proof.
case: b A => -[|n|A B|A B|A B|A|A]; rewrite /alts ?inE => h ta; move: h;
  try (case/orP); move/eqP=> E; move: ta; rewrite E ?inE //;
  try (case/orP); move/eqP=> -> /=; by rewrite ?inE ?mem_cat ?sub_refl ?eqxx ?orbT.
Qed.

Lemma alts_neq0 (T : Type) (x y : T) b A : alts x y b A <> [::].
Proof. by case: b A => -[]. Qed.

(** Adding labelled formulas. *)
Definition adds (T : finType) (l : T -> {set pf}) (a : seq (T * bool * form)) : T -> {set pf} :=
  fun z => foldr (fun t s => if t.1.1 == z then addf s t.1.2 t.2 else s) (l z) a.

Lemma hasf_adds (T : finType) (l : T -> {set pf}) a z b A :
  (forall t, t \in a -> t.2 \in sub F) ->
  hasf (adds l a z) b A = ((z, b, A) \in a) || hasf (l z) b A.
Proof.
rewrite /adds; elim: a => //= -[[x c] C] a IH H.
have {}IH := IH (fun t h => H t (mem_behead (s := _ :: a) h)).
have HC : C \in sub F by apply: (H (x, c, C)); rewrite inE eqxx.
rewrite inE /=; case: eqP => [->|n].
  by rewrite hasf_add // IH !xpair_eqE eqxx orbA.
by rewrite IH !xpair_eqE; case: eqP n => [->|].
Qed.

Section Semisat.
Variables (T : finType) (r : rel T).
Implicit Type l : T -> {set pf}.

Definition badi l (i : T * T * pf) : bool :=
  [&& hasf (l i.1.1) i.2.1 (val i.2.2), r i.1.1 i.1.2 &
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
  (forall l x y b A, hasf (l x) b A -> r x y -> ~~ has (altin l) (alts x y b A) ->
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

(** ** Homomorphisms (Definition 3.19) *)
Definition hom (K L : lay) (h : K -> L) : bool :=
  [forall u, lb u \subset lb (h u)] && [forall u, forall v, R u v ==> R (h u) (h v)].

Lemma homP (K L : lay) (h : K -> L) : reflect
  ((forall u, lb u \subset lb (h u)) /\ (forall u v, R u v -> R (h u) (h v))) (hom h).
Proof.
apply: (iffP andP) => -[H1 H2]; split.
- exact/forallP.
- by move=> u v; have /forallP/(_ v)/implyP := forallP H2 u.
- exact/forallP.
- by apply/forallP=> u; apply/forallP=> v; apply/implyP/H2.
Qed.

Lemma hom_comp (K L M : lay) (h : K -> L) (g : L -> M) : hom h -> hom g -> hom (g \o h).
Proof.
move=> /homP[h1 h2] /homP[g1 g2]; apply/homP; split=> [u|u v /h2/g2//].
exact: subset_trans (h1 u) (g1 _).
Qed.
Lemma hom_id (L : lay) : hom (@id L). Proof. exact/homP. Qed.

(** There is a homomorphism from [K] to [L]. *)
Definition hle (K L : lay) : bool := [exists h : {ffun K -> L}, hom h].

Lemma hleP (K L : lay) : reflect (exists h : K -> L, hom h) (hle K L).
Proof.
apply: (iffP existsP) => -[h H]; first by exists h.
exists (finfun h); move/homP: H => [h1 h2].
by apply/homP; split=> [u|u v /h2]; rewrite !ffunE.
Qed.

Lemma hle_trans (K L M : lay) : hle K L -> hle L M -> hle K M.
Proof. by move=> /hleP[h H] /hleP[g G]; apply/hleP; exists (g \o h); apply: hom_comp. Qed.

(** [subt v x]: there is a homomorphism from the tree T(v) to the tree T(x)
  (Notation 3.3), where T(v) consists of all labels ahead of v. *)
Definition thom (K L : lay) (v : K) (x : L) (h : K -> L) : Prop :=
  forall u, R v u -> [/\ lb u \subset lb (h u), R x (h u) & forall w, R u w -> R (h u) (h w)].

Definition subt (K L : lay) (v : K) (x : L) : bool :=
  [exists h : {ffun K -> L}, forall u, R v u ==>
     [&& lb u \subset lb (h u), R x (h u) & [forall w, R u w ==> R (h u) (h w)]]].

Lemma subtP (K L : lay) (v : K) (x : L) : reflect (exists h, thom v x h) (subt v x).
Proof.
apply: (iffP existsP) => -[h H].
  exists h => u Ru; have /forallP/(_ u) := H; rewrite Ru => /and3P[? ? /forallP G].
  by split=> // w; apply/implyP.
exists (finfun h); apply/forallP=> u; apply/implyP=> /H[h1 h2 h3]; rewrite !ffunE h1 h2 /=.
by apply/forallP=> w; apply/implyP=> /h3; rewrite !ffunE.
Qed.

Lemma subt_behind (K L : lay) (v : K) (x y : L) : nice L -> R x y -> subt v y -> subt v x.
Proof.
move=> nL xy /subtP[h H]; apply/subtP; exists h => u /H[? h2 ?]; split=> //; exact: (nT nL) xy h2.
Qed.

(** A tree whose root goes to [y] is built from the trees strictly ahead. *)
Lemma subt_unfold (K L : lay) (v : K) (x : L) : nice K -> proper K -> nice L ->
  subt v x <-> exists y, [/\ R x y, lb v \subset lb y & forall w, R v w -> w != v -> subt w y].
Proof.
move=> nK pK nL0; split.
  case/subtP=> h H; have [h1 h2 h3] := H v (nR nK v); exists (h v); split=> // w vw _.
  apply/subtP; exists h => u wu; have vu := nT nK vw wu; have [g1 g2 g3] := H u vu.
  by split=> //; apply: h3.
case=> y [xy ly H].
have fst (w : K) (z : L) : subt w z -> exists z', [/\ R z z', lb w \subset lb z' &
     forall w', R w w' -> w' != w -> subt w' z'].
  case/subtP=> h {}H; have [h1 h2 h3] := H w (nR nK w); exists (h w); split=> // w' vw _.
  apply/subtP; exists h => u wu; have vu := nT nK vw wu; have [g1 g2 g3] := H u vu.
  by split=> //; apply: h3.
pose inv (D : {set K}) (h : K -> L) := [/\ v \in D, forall u, u \in D -> R v u,
  forall u w, u \in D -> R v w -> R w u -> w \in D,
  forall u, u \in D -> [/\ lb u \subset lb (h u), R x (h u) &
      forall w, R u w -> w != u -> subt w (h u)] &
  forall u w, u \in D -> w \in D -> R u w -> R (h u) (h w)].
suff {H} main n (D : {set K}) h : #|[set u | R v u] :\: D| = n -> inv D h -> subt v x.
  apply: (main _ [set v] (fun=> y) erefl); split.
  - by rewrite inE.
  - by move=> u; rewrite inE => /eqP->; apply: (nR nK).
  - by move=> u w /set1P-> vw wv; rewrite inE; apply/eqP; apply: pK.
  - by move=> u /set1P->; split.
  - by move=> *; apply: (nR nL0).
elim: n D h => [|n IH] D h.
  move/cards0_eq=> E [vD Dv Dc h1 h2]; apply/subtP; exists h => u vu.
  have inD w : R v w -> w \in D.
    by move=> vw; apply/negPn/negP=> nD; have := in_set0 w; rewrite -E !inE nD vw.
  have [? ? _] := h1 u (inD _ vu); split=> // w uw.
  exact: h2 (inD _ vu) (inD _ (nT nK vu uw)) uw.
move=> c [vD Dv Dc h1 h2].
have [u0 u0P] : exists u, (R v u) && (u \notin D).
  have /set0Pn[u] : [set u | R v u] :\: D != set0 by rewrite -card_gt0 c.
  by rewrite !inE andbC; exists u.
case: (arg_minnP (P := fun u => (R v u) && (u \notin D)) (fun u => #|[set w | R w u]|) u0P).
move=> u /andP[vu nuD] umin.
have past w : R v w -> R w u -> w != u -> w \in D.
  move=> vw wu ne; apply/negPn/negP=> nwD; have := umin w; rewrite nwD vw => /(_ isT).
  apply/negP; rewrite -ltnNge; apply: proper_card; apply/properP; split.
    by apply/subsetP=> t; rewrite !inE => /(nT nK); apply.
  by exists u; rewrite !inE ?(nR nK) //; apply: contra ne => uw; apply/eqP/pK.
have ne : v != u by apply: contraNneq nuD => <-.
have vP : [&& R v v, R v u & v != u] by rewrite (nR nK) vu ne.
case: (arg_maxnP (fun w => #|[set t | R t w]|) (P := fun w => [&& R v w, R w u & w != u]) vP)
  => p /and3P[vp pu npu] pmax.
have pD := past _ vp pu npu; have [_ xp hp] := h1 p pD.
have [|z [pz lz hz]] := fst _ _ (hp u pu _); first by rewrite eq_sym.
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
  by case: eqP => //= /eqP; apply: past.
- move=> t; rewrite !inE => /orP[/eqP->|tD]; last by rewrite h'D //; apply: h1.
  by rewrite h'u; split=> //; apply: (nT nL0) xp pz.
- move=> a b; rewrite !inE => /orP[/eqP->|aD] /orP[/eqP->|bD] ab.
  + exact: (nR nL0).
  + by case/negP: nuD; apply: Dc bD vu ab.
  + rewrite h'u h'D //; have au : a != u by apply: contraNneq nuD => <-.
    apply: (nT nL0) pz; case/orP: (nL nK ab pu) => [|pa]; first exact: h2.
    suff -> : a = p by apply: (nR nL0).
    apply/eqP/negPn/negP=> nap; have := pmax a; rewrite (Dv _ aD) ab au => /(_ isT).
    apply/negP; rewrite -ltnNge; apply: proper_card; apply/properP; split.
      by apply/subsetP=> t; rewrite !inE => tp; apply: (nT nK) tp pa.
    by exists a; rewrite !inE ?(nR nK) //; apply: contra nap => ap; apply/eqP/pK.
  + by rewrite !h'D //; apply: h2.
Qed.

End Layers.
