(** * The calculus labIS4 and its equivalence with labIS4^s
    (Section 2.3, Lemmas 2.14 and 2.15)

  labIS4 is the calculus of Marin, Morales and Straßburger (reference [10] of
  the paper) with Rrf and Rtr (Remark 2.13).  As in Lemma 2.15, a sequent is a
  set.  In a rule that is not cumulative, the conclusion is [G0] together with
  the principal formula, and the premises only contain [G0]. *)
From mathcomp Require Import all_ssreflect.
From IS4 Require Import Syntax Semantics Calculus.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Inductive lprov : sequent -> Prop :=
| l_id G x y a : LAt x y \in G -> Fm x inp (Atom a) \in G -> Fm y out (Atom a) \in G -> lprov G
| l_botL G x : Fm x inp Bot \in G -> lprov G
| l_andL G G0 x A B : G =i Fm x inp (And A B) :: G0 ->
    lprov (Fm x inp A :: Fm x inp B :: G0) -> lprov G
| l_andR G G0 x A B : G =i Fm x out (And A B) :: G0 ->
    lprov (Fm x out A :: G0) -> lprov (Fm x out B :: G0) -> lprov G
| l_orL G G0 x A B : G =i Fm x inp (Or A B) :: G0 ->
    lprov (Fm x inp A :: G0) -> lprov (Fm x inp B :: G0) -> lprov G
| l_orR G G0 x A B : G =i Fm x out (Or A B) :: G0 ->
    lprov (Fm x out A :: Fm x out B :: G0) -> lprov G
| l_impL G G0 x y A B : LAt x y \in G0 -> G =i Fm x inp (Imp A B) :: G0 ->
    lprov (Fm y out A :: G) -> lprov (Fm y inp B :: G0) -> lprov G
| l_impR G G0 x z A B : G =i Fm x out (Imp A B) :: G0 -> fresh z G ->
    lprov (LAt x z :: Fm z inp A :: Fm z out B :: G0) -> lprov G
| l_boxL G x y z A : LAt x y \in G -> RAt y z \in G -> Fm x inp (Box A) \in G ->
    lprov (Fm z inp A :: G) -> lprov G
| l_boxR G G0 x u z A : G =i Fm x out (Box A) :: G0 -> fresh u G -> fresh z G -> u != z ->
    lprov (LAt x u :: RAt u z :: Fm z out A :: G0) -> lprov G
| l_diaL G G0 x y A : G =i Fm x inp (Dia A) :: G0 -> fresh y G ->
    lprov (RAt x y :: Fm y inp A :: G0) -> lprov G
| l_diaR G x y A : RAt x y \in G -> Fm x out (Dia A) \in G ->
    lprov (Fm y out A :: G) -> lprov G
| l_lrf G x : lprov (LAt x x :: G) -> lprov G
| l_ltr G x y z : LAt x y \in G -> LAt y z \in G -> lprov (LAt x z :: G) -> lprov G
| l_fc G x y z u : RAt x y \in G -> LAt x z \in G -> fresh u G ->
    lprov (LAt y u :: RAt z u :: G) -> lprov G
| l_bc G x y z u : RAt x y \in G -> LAt y z \in G -> fresh u G ->
    lprov (LAt x u :: RAt u z :: G) -> lprov G
| l_Rrf G x : lprov (RAt x x :: G) -> lprov G
| l_Rtr G x y z : RAt x y \in G -> RAt y z \in G -> lprov (RAt x z :: G) -> lprov G.

Lemma cons_id i (G : sequent) : i \in G -> G =i i :: G.
Proof. by move=> iG j; rewrite inE; case: eqP => // ->. Qed.

Lemma cons_sub i (G G0 : sequent) : G =i i :: G0 -> i \in G /\ {subset G0 <= G}.
Proof. by move=> E; split=> [|j jG]; rewrite E inE ?eqxx // jG orbT. Qed.

(** ** Admissible rules

  [cov G i]: the item [i] is in [G], or it is a copy of a formula in [G] by
  monotonicity, or by one of the two rules of Lemma 2.14.  All such copies can
  be left out.  The substitution [s] is needed for the fresh labels. *)
Inductive cov (G : sequent) : item -> Prop :=
| c_in i : i \in G -> cov G i
| c_mon x y A : LAt x y \in G -> Fm x inp A \in G -> cov G (Fm y inp A)
| c_box x y A : RAt x y \in G -> Fm x inp (Box A) \in G -> cov G (Fm y inp (Box A))
| c_dia x y A : RAt x y \in G -> Fm x out (Dia A) \in G -> cov G (Fm y out (Dia A)).

Lemma cov_sub G G' i : {subset G <= G'} -> cov G i -> cov G' i.
Proof.
move=> S [j /S|x y A /S L /S h|x y A /S L /S h|x y A /S L /S h];
  [exact: c_in|exact: c_mon L h|exact: c_box L h|exact: c_dia L h].
Qed.
Lemma cov_R G x y : cov G (RAt x y) -> RAt x y \in G. Proof. by move=> h; inversion h. Qed.
Lemma cov_L G x y : cov G (LAt x y) -> LAt x y \in G. Proof. by move=> h; inversion h. Qed.
Lemma cov_out G x A : cov G (Fm x out A) -> (forall B, A <> Dia B) -> Fm x out A \in G.
Proof. by move=> h n; inversion h; subst => //; case: (n A0). Qed.

(** An input formula that is not a box has a copy at some label below. *)
Lemma cov_inp G y A : cov G (Fm y inp A) -> (forall B, A <> Box B) ->
  (forall G' x, {subset G <= G'} -> LAt x y \in G' -> Fm x inp A \in G' -> lprov G') -> lprov G.
Proof.
move=> h n H; inversion h; subst; last by case: (n A0).
  by apply: (l_lrf (x := y)); apply: (H _ y) => [i iG||]; rewrite inE ?eqxx // ?iG ?H0 orbT.
exact: (H G x).
Qed.

Theorem cov_adm G0 : lprov G0 -> forall s G, (forall i, i \in G0 -> cov G (isub s i)) -> lprov G.
Proof.
have c1 (i : item) l : i \in i :: l by rewrite inE eqxx.
have cs (i : item) l : {subset l <= i :: l} by move=> j h; rewrite inE h orbT.
have cs2 (i j : item) l : {subset l <= [:: i, j & l]} by move=> k h; rewrite !inE h !orbT.
have cs3 (i j j' : item) l : {subset l <= [:: i, j, j' & l]} by move=> k h; rewrite !inE h !orbT.
elim=> {G0} [G0 x y a I1 I2 I3|G0 x I|G0 K x A B /cons_sub[I SK] _ IH
  |G0 K x A B /cons_sub[I SK] _ IH1 _ IH2|G0 K x A B /cons_sub[I SK] _ IH1 _ IH2
  |G0 K x A B /cons_sub[I SK] _ IH|G0 K x y A B I1 /cons_sub[I SK] _ IH1 _ IH2
  |G0 K x z A B /cons_sub[I SK] F _ IH|G0 x y z A I1 I2 I3 _ IH
  |G0 K x u z A /cons_sub[I SK] Fu Fz ne _ IH|G0 K x y A /cons_sub[I SK] F _ IH
  |G0 x y A I1 I2 _ IH|G0 x _ IH|G0 x y z I1 I2 _ IH|G0 x y z u I1 I2 F _ IH
  |G0 x y z u I1 I2 F _ IH|G0 x _ IH|G0 x y z I1 I2 _ IH] s G H.
- have L := cov_L (H _ I1); have O := cov_out (H _ I3) (fun B => ltac:(by [])).
  apply: (cov_inp (H _ I2)) => // G' x' S L' h.
  by apply: (l_ltr L' (S _ L)); apply: (l_id (c1 _ _)); apply: cs; [exact: h|exact: S].
- by apply: (cov_inp (H _ I)) => // G' x' S L' h; apply: l_botL h.
- apply: (cov_inp (H _ I)) => // G' x' S L' h; apply: (l_andL (cons_id h)); apply: (IH s) => i.
  rewrite !inE => /orP[/eqP->|/orP[/eqP->|/SK iK]] /=.
  + by apply: (@c_mon _ x'); rewrite !inE ?L' ?eqxx ?orbT.
  + by apply: (@c_mon _ x'); rewrite !inE ?L' ?eqxx ?orbT.
  + by apply: cov_sub (H _ iK) => j /S; apply: cs2.
- have h := cov_out (H _ I) (fun B => ltac:(by [])).
  by apply: (l_andR (cons_id h)); [apply: (IH1 s)|apply: (IH2 s)] => i; rewrite inE => /orP[/eqP->|/SK iK];
    [exact/c_in/c1|apply: cov_sub (H _ iK); exact: cs|exact/c_in/c1|apply: cov_sub (H _ iK); exact: cs].
- apply: (cov_inp (H _ I)) => // G' x' S L' h; apply: (l_orL (cons_id h)); [apply: (IH1 s)|apply: (IH2 s)] => i;
    rewrite inE => /orP[/eqP->|/SK iK] /=; try (by apply: cov_sub (H _ iK) => j /S; apply: cs);
    by apply: (@c_mon _ x'); rewrite !inE ?L' ?eqxx ?orbT.
- have h := cov_out (H _ I) (fun B => ltac:(by [])).
  apply: (l_orR (cons_id h)); apply: (IH s) => i; rewrite !inE => /orP[/eqP->|/orP[/eqP->|/SK iK]].
  + by apply: c_in; rewrite !inE eqxx.
  + by apply: c_in; rewrite !inE eqxx ?orbT.
  + by apply: cov_sub (H _ iK); apply: cs2.
- have L := cov_L (H _ (SK _ I1)).
  apply: (cov_inp (H _ I)) => // G' x' S L' h; apply: (l_ltr L' (S _ L)).
  apply: (l_impL (c1 _ _) (cons_id (cs _ _ _ h))); [apply: (IH1 s)|apply: (IH2 s)] => i;
    rewrite inE => /orP[/eqP->|]; try exact/c_in/c1.
    by move=> /H; apply: cov_sub => j /S; apply: cs2.
  by move=> /SK/H; apply: cov_sub => j /S; apply: cs2.
- have h := cov_out (H _ I) (fun B => ltac:(by [])).
  apply: (l_impR (cons_id h) (frP G)); apply: (IH (upd s z (fr G))) => i.
  have nx : (x == z) = false by apply: (fresh_ne F I); rewrite inE.
  rewrite !inE => /or4P[/eqP->|/eqP->|/eqP->|/SK iK]; rewrite ?(isub_upd _ _ F iK) /= /upd ?eqxx ?nx;
    try (by apply: c_in; rewrite !inE eqxx ?orbT).
  by apply: cov_sub (H _ iK); apply: cs3.
- have L := cov_L (H _ I1); have r := cov_R (H _ I2); have := H _ I3; rewrite /= => h.
  have fin G1 : {subset G <= G1} -> lprov (Fm (s z) inp A :: G1) -> lprov (Fm (s z) inp A :: G1) by [].
  have step G1 : {subset G <= G1} -> lprov (Fm (s z) inp A :: G1).
    move=> S; apply: (IH s) => i; rewrite inE => /orP[/eqP->|/H]; first exact/c_in/c1.
    by apply: cov_sub => j /S; apply: cs.
  inversion h; subst.
  + exact: (l_boxL L r H0 (step G _)).
  + apply: (l_ltr H2 L); apply: (l_boxL (c1 _ _) (cs _ _ _ r) (cs _ _ _ H3)); exact: step.
  + apply: (l_bc H2 L (frP G)); set w := fr G.
    apply: (l_Rtr (x := w) (y := s y) (z := s z)); [by rewrite !inE eqxx orbT|exact: cs2|].
    apply: (l_boxL (x := x0) (y := w) (z := s z) (A := A)); [by rewrite !inE eqxx orbT|exact: c1|exact: cs3|].
    by apply: step; apply: cs3.
- have h := cov_out (H _ I) (fun B => ltac:(by [])).
  pose u' := fr G; pose z' := newlab (u' :: labels G).
  have Fz' : fresh z' G by have := newlab_notin (u' :: labels G); rewrite inE => /norP[].
  have ne' : u' != z' by have := newlab_notin (u' :: labels G); rewrite inE eq_sym => /norP[].
  apply: (l_boxR (cons_id h) (frP G) Fz' ne'); apply: (IH (upd (upd s u u') z z')) => i.
  have nxu : (x == u) = false by apply: (fresh_ne Fu I); rewrite inE.
  have nxz : (x == z) = false by apply: (fresh_ne Fz I); rewrite inE.
  rewrite !inE => /or4P[/eqP->|/eqP->|/eqP->|/SK iK];
    rewrite ?(isub_upd _ _ Fz iK) ?(isub_upd _ _ Fu iK) /= /upd ?eqxx ?nxu ?nxz ?(negbTE ne);
    try (by apply: c_in; rewrite !inE eqxx ?orbT).
  by apply: cov_sub (H _ iK); apply: cs3.
- apply: (cov_inp (H _ I)) => // G' x' S L' h; apply: (l_diaL (cons_id h) (frP G')); set v := fr G'.
  set G1 := [:: _, _ & G']; have S1 : {subset G' <= G1} by apply: cs2.
  apply: (l_fc (x := x') (y := v) (z := s x) (c1 _ _) (S1 _ L') (frP G1)); set w := fr G1.
  set G2 := [:: _, _ & G1]; have S2 : {subset G1 <= G2} by apply: cs2.
  apply: (IH (upd s y w)) => i.
  have nx : (x == y) = false by apply: (fresh_ne F I); rewrite inE.
  rewrite !inE => /orP[/eqP->|/orP[/eqP->|/SK iK]]; rewrite ?(isub_upd _ _ F iK) /= /upd ?eqxx ?nx.
  + by apply: c_in; rewrite !inE eqxx ?orbT.
  + by apply: (@c_mon _ v); rewrite !inE eqxx ?orbT.
  + by apply: cov_sub (H _ iK) => j /S/S1/S2.
- have r := cov_R (H _ I1); have := H _ I2; rewrite /= => h.
  have step G1 : {subset G <= G1} -> lprov (Fm (s y) out A :: G1).
    move=> S; apply: (IH s) => i; rewrite inE => /orP[/eqP->|/H]; first exact/c_in/c1.
    by apply: cov_sub => j /S; apply: cs.
  inversion h; subst; first exact: (l_diaR r H0 (step G _)).
  apply: (l_Rtr H2 r); apply: (l_diaR (c1 _ _) (cs _ _ _ H3)); exact: step.
- apply: (l_lrf (x := s x)); apply: (IH s) => i; rewrite inE => /orP[/eqP->|/H]; first exact/c_in/c1.
  exact: cov_sub.
- apply: (l_ltr (cov_L (H _ I1)) (cov_L (H _ I2))); apply: (IH s) => i.
  rewrite inE => /orP[/eqP->|/H]; [exact/c_in/c1|exact: cov_sub].
- apply: (l_fc (cov_R (H _ I1)) (cov_L (H _ I2)) (frP G)); apply: (IH (upd s u (fr G))) => i.
  have ny : (y == u) = false by apply: (fresh_ne F I1); rewrite !inE eqxx ?orbT.
  have nz : (z == u) = false by apply: (fresh_ne F I2); rewrite !inE eqxx ?orbT.
  rewrite !inE => /orP[/eqP->|/orP[/eqP->|iK]]; rewrite ?(isub_upd _ _ F iK) /= /upd ?eqxx ?ny ?nz;
    try (by apply: c_in; rewrite !inE eqxx ?orbT).
  by apply: cov_sub (H _ iK); apply: cs2.
- apply: (l_bc (cov_R (H _ I1)) (cov_L (H _ I2)) (frP G)); apply: (IH (upd s u (fr G))) => i.
  have ny : (x == u) = false by apply: (fresh_ne F I1); rewrite !inE eqxx ?orbT.
  have nz : (z == u) = false by apply: (fresh_ne F I2); rewrite !inE eqxx ?orbT.
  rewrite !inE => /orP[/eqP->|/orP[/eqP->|iK]]; rewrite ?(isub_upd _ _ F iK) /= /upd ?eqxx ?ny ?nz;
    try (by apply: c_in; rewrite !inE eqxx ?orbT).
  by apply: cov_sub (H _ iK); apply: cs2.
- apply: (l_Rrf (x := s x)); apply: (IH s) => i; rewrite inE => /orP[/eqP->|/H]; first exact/c_in/c1.
  exact: cov_sub.
- apply: (l_Rtr (cov_R (H _ I1)) (cov_R (H _ I2))); apply: (IH s) => i.
  rewrite inE => /orP[/eqP->|/H]; [exact/c_in/c1|exact: cov_sub].
Qed.

Lemma isub_id i : isub id i = i. Proof. by case: i. Qed.
Corollary cov_adm_id G0 G : lprov G0 -> (forall i, i \in G0 -> cov G i) -> lprov G.
Proof. by move=> p H; apply: (cov_adm p (s := id)) => i /H; rewrite isub_id. Qed.

(** Weakening in labIS4 *)
Corollary lprov_weak G G' : {subset G <= G'} -> lprov G -> lprov G'.
Proof. by move=> S p; apply: (cov_adm_id p) => i /S; apply: c_in. Qed.

(** The rule mon is admissible in labIS4. *)
Corollary mon_adm G x y A : LAt x y \in G -> Fm x inp A \in G -> lprov (Fm y inp A :: G) -> lprov G.
Proof.
move=> L h p; apply: (cov_adm_id p) => i; rewrite inE => /orP[/eqP->|]; [exact: c_mon L h|exact: c_in].
Qed.

(** Lemma 2.14 *)
Corollary box_copy G x y A : RAt x y \in G -> Fm x inp (Box A) \in G ->
  lprov (Fm y inp (Box A) :: G) -> lprov G.
Proof.
move=> L h p; apply: (cov_adm_id p) => i; rewrite inE => /orP[/eqP->|]; [exact: c_box L h|exact: c_in].
Qed.
Corollary dia_copy G x y A : RAt x y \in G -> Fm x out (Dia A) \in G ->
  lprov (Fm y out (Dia A) :: G) -> lprov G.
Proof.
move=> L h p; apply: (cov_adm_id p) => i; rewrite inE => /orP[/eqP->|]; [exact: c_dia L h|exact: c_in].
Qed.

(** Lemma 2.15 *)
Theorem labIS4_equiv G : lprov G <-> prov true G.
Proof.
have c1 (i : item) l : i \in i :: l by rewrite inE eqxx.
have cs (i : item) l : {subset l <= i :: l} by move=> j h; rewrite inE h orbT.
have sub1 (i : item) l l' : {subset l <= l'} -> {subset i :: l <= i :: l'}.
  by move=> S j; rewrite !inE => /orP[->//|/S->]; rewrite orbT.
have lrf x K : lprov (LAt x x :: K) -> lprov K by apply: l_lrf.
split; elim=> {G}.
- move=> G x y a L I O; apply: (p_mon L I); exact: p_id (c1 _ _) (cs _ _ _ O).
- by move=> G x; apply: p_botL.
- move=> G K x A B /cons_sub[I S] _ p; apply: (p_andL I); apply: prov_weak p; by do 2!apply: (sub1).
- move=> G K x A B /cons_sub[I S] _ p _ q; apply: (p_andR I); [apply: prov_weak p|apply: prov_weak q]; exact: sub1.
- move=> G K x A B /cons_sub[I S] _ p _ q; apply: (p_orL I); [apply: prov_weak p|apply: prov_weak q]; exact: sub1.
- move=> G K x A B /cons_sub[I S] _ p; apply: (p_orR I); apply: prov_weak p; by do 2!apply: (sub1).
- move=> G K x y A B L /cons_sub[I S] _ p _ q; apply: (p_mon (S _ L) I); apply: (p_impL (c1 _ _)).
    by apply: prov_weak p; apply/sub1/cs.
  by apply: prov_weak q; apply: sub1 => i /S; apply: cs.
- move=> G K x z A B /cons_sub[I S] f _ p; apply: (p_impR I f); apply: prov_weak p; by do 3!apply: (sub1).
- move=> G x y z A L r I _ p; apply: (p_mon L I); apply: (p_boxL (cs _ _ _ r) (c1 _ _)).
  by apply: prov_weak p => i; rewrite !inE => /orP[->|->]; rewrite ?orbT.
- move=> G K x u z A /cons_sub[I S] f1 f2 ne _ p; apply: (p_boxR I f1 f2 ne); apply: prov_weak p; by do 3!apply: (sub1).
- move=> G K x y A /cons_sub[I S] f _ p; apply: (p_diaL I f); apply: prov_weak p; by do 2!apply: (sub1).
- move=> G x y A r I _ p; apply: (p_diaR r I); apply: prov_weak p; exact: cs.
- by move=> G x _; apply: p_lrf.
- by move=> G x y z a b _; apply: p_ltr a b.
- by move=> G x y z u a b f _; apply: p_fc a b f.
- by move=> G x y z u a b f _; apply: p_bc a b f.
- by move=> G x _; apply: p_Rrf.
- by move=> G x y z a b _; apply: p_Rtr a b.
- move=> G x a I O; apply: (lrf x); exact: l_id (c1 _ _) (cs _ _ _ I) (cs _ _ _ O).
- by move=> G x; apply: l_botL.
- by move=> G x A B I _; apply: l_andL (cons_id I).
- by move=> G x A B I _ p _; apply: l_andR (cons_id I) p.
- by move=> G x A B I _ p _; apply: l_orL (cons_id I) p.
- by move=> G x A B I _; apply: l_orR (cons_id I).
- move=> G x A B I _ p _ q; apply: (lrf x).
  by apply: (l_impL (c1 _ _) (cons_id (cs _ _ _ I))); [apply: lprov_weak p|apply: lprov_weak q]; apply/sub1/cs.
- by move=> G x z A B I f _; apply: l_impR (cons_id I) f.
- move=> G x y A r I _ p; apply: (lrf x).
  apply: (l_boxL (c1 _ _) (cs _ _ _ r) (cs _ _ _ I)); apply: (box_copy (x := x) (y := y) (A := A)).
  + by do 2!apply: (cs).
  + by do 2!apply: (cs).
  + by apply: lprov_weak p; do 2!apply: (sub1); apply: cs.
- by move=> G x u z A I f1 f2 ne _; apply: l_boxR (cons_id I) f1 f2 ne.
- by move=> G x y A I f _; apply: l_diaL (cons_id I) f.
- move=> G x y A r I _ p; apply: (l_diaR r I); apply: (dia_copy (x := x) (y := y) (A := A)); by [apply: (cs)|].
- by move=> G x y A L I _; apply: mon_adm L I.
- by move=> G x _; apply: l_lrf.
- by move=> G x y z a b _; apply: l_ltr a b.
- by move=> G x y z u a b f _; apply: l_fc a b f.
- by move=> G x y z u a b f _; apply: l_bc a b f.
- by move=> G x _ _; apply: l_Rrf.
- by move=> G x y z a b _; apply: l_Rtr a b.
Qed.
