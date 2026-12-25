(** * The labelled calculi labIS4^s and labIK4^s (Figure 2) *)
From mathcomp Require Import all_ssreflect.
From IS4 Require Import Syntax Semantics.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** All rules are cumulative, so an instance of a rule with conclusion [G] is
  given by a principal formula (or principal relational atoms) that belongs to
  [G].  The flag [rfl] says whether the rule Rrf is present:
  [prov true] is labIS4^s, and [prov false] is labIK4^s (Section 9). *)
Section Calculus.
Variable rfl : bool.

Inductive prov : sequent -> Prop :=
| p_id G x a : Fm x inp (Atom a) \in G -> Fm x out (Atom a) \in G -> prov G
| p_botL G x : Fm x inp Bot \in G -> prov G
| p_andL G x A B : Fm x inp (And A B) \in G ->
    prov (Fm x inp A :: Fm x inp B :: G) -> prov G
| p_andR G x A B : Fm x out (And A B) \in G ->
    prov (Fm x out A :: G) -> prov (Fm x out B :: G) -> prov G
| p_orL G x A B : Fm x inp (Or A B) \in G ->
    prov (Fm x inp A :: G) -> prov (Fm x inp B :: G) -> prov G
| p_orR G x A B : Fm x out (Or A B) \in G ->
    prov (Fm x out A :: Fm x out B :: G) -> prov G
| p_impL G x A B : Fm x inp (Imp A B) \in G ->
    prov (Fm x out A :: G) -> prov (Fm x inp B :: G) -> prov G
| p_impR G x z A B : Fm x out (Imp A B) \in G -> fresh z G ->
    prov (LAt x z :: Fm z inp A :: Fm z out B :: G) -> prov G
| p_boxL G x y A : RAt x y \in G -> Fm x inp (Box A) \in G ->
    prov (Fm y inp (Box A) :: Fm y inp A :: G) -> prov G
| p_boxR G x u z A : Fm x out (Box A) \in G -> fresh u G -> fresh z G -> u != z ->
    prov (LAt x u :: RAt u z :: Fm z out A :: G) -> prov G
| p_diaL G x y A : Fm x inp (Dia A) \in G -> fresh y G ->
    prov (RAt x y :: Fm y inp A :: G) -> prov G
| p_diaR G x y A : RAt x y \in G -> Fm x out (Dia A) \in G ->
    prov (Fm y out (Dia A) :: Fm y out A :: G) -> prov G
| p_mon G x y A : LAt x y \in G -> Fm x inp A \in G ->
    prov (Fm y inp A :: G) -> prov G
| p_lrf G x : prov (LAt x x :: G) -> prov G
| p_ltr G x y z : LAt x y \in G -> LAt y z \in G ->
    prov (LAt x z :: G) -> prov G
| p_fc G x y z u : RAt x y \in G -> LAt x z \in G -> fresh u G ->
    prov (LAt y u :: RAt z u :: G) -> prov G
| p_bc G x y z u : RAt x y \in G -> LAt y z \in G -> fresh u G ->
    prov (LAt x u :: RAt u z :: G) -> prov G
| p_Rrf G x : rfl -> prov (RAt x x :: G) -> prov G
| p_Rtr G x y z : RAt x y \in G -> RAt y z \in G ->
    prov (RAt x z :: G) -> prov G.

(** ** Substitution and weakening (Lemma 2.11) *)
Definition isub (s : nat -> nat) (i : item) : item :=
  match i with
  | RAt x y => RAt (s x) (s y)
  | LAt x y => LAt (s x) (s y)
  | Fm x b A => Fm (s x) b A
  end.

Definition upd (s : nat -> nat) (x y : nat) := fun z => if z == x then y else s z.

Lemma isub_upd s x y G i : fresh x G -> i \in G -> isub (upd s x y) i = isub s i.
Proof.
move=> F /(fresh_ne F) {}F.
by case: i F => [a b|a b|a b A] F; rewrite /= /upd !F ?inE ?eqxx ?orbT.
Qed.

Definition fr (G : sequent) := newlab (labels G).
Lemma frP G : fresh (fr G) G. Proof. exact: newlab_notin. Qed.

(** If [G] is provable, then so is every superset of a substitution instance. *)
Lemma prov_subst G : prov G -> forall s G', {subset map (isub s) G <= G'} -> prov G'.
Proof.
have cons2 (s : nat -> nat) (G0 G' l : seq item) : {subset map (isub s) G0 <= G'} ->
    {subset map (isub s) (l ++ G0) <= map (isub s) l ++ G'}.
  move=> H i; rewrite map_cat !mem_cat => /orP[->//|/H ->]; exact: orbT.
have inG s (G0 G' : seq item) i : {subset map (isub s) G0 <= G'} -> i \in G0 -> isub s i \in G'.
  by move=> H h; apply: H; apply: map_f.
have fresh2 s (G0 G' l : seq item) x y : {subset map (isub s) G0 <= G'} -> fresh x G0 ->
    {subset map (isub (upd s x y)) (l ++ G0) <= map (isub (upd s x y)) l ++ G'}.
  move=> H F i; rewrite map_cat !mem_cat => /orP[->//|/mapP[j jG ->]].
  by rewrite (isub_upd _ _ F jG) (inG _ _ _ _ H jG) orbT.
elim=> {G} [G x a I1 I2|G x I|G x A B I _ IH|G x A B I _ IH1 _ IH2|G x A B I _ IH1 _ IH2
  |G x A B I _ IH|G x A B I _ IH1 _ IH2|G x z A B I F _ IH|G x y A I1 I2 _ IH
  |G x u z A I Fu Fz ne _ IH|G x y A I F _ IH|G x y A I1 I2 _ IH|G x y A I1 I2 _ IH
  |G x _ IH|G x y z I1 I2 _ IH|G x y z u I1 I2 F _ IH|G x y z u I1 I2 F _ IH
  |G x r _ IH|G x y z I1 I2 _ IH] s G' H.
- exact: p_id (inG _ _ _ _ H I1) (inG _ _ _ _ H I2).
- exact: p_botL (inG _ _ _ _ H I).
- apply: p_andL (inG _ _ _ _ H I) _; exact: IH _ _ (cons2 _ _ _ [:: _; _] H).
- apply: p_andR (inG _ _ _ _ H I) _ _; [apply: IH1 | apply: IH2]; exact: cons2 _ _ _ [:: _] H.
- apply: p_orL (inG _ _ _ _ H I) _ _; [apply: IH1 | apply: IH2]; exact: cons2 _ _ _ [:: _] H.
- apply: p_orR (inG _ _ _ _ H I) _; exact: IH _ _ (cons2 _ _ _ [:: _; _] H).
- apply: p_impL (inG _ _ _ _ H I) _ _; [apply: IH1 | apply: IH2]; exact: cons2 _ _ _ [:: _] H.
- apply: (p_impR (inG _ _ _ _ H I) (frP G')).
  have nx : (x == z) = false.
    by apply: (fresh_ne F (i := Fm x out (Imp A B))); rewrite // !inE eqxx ?orbT.
  have := IH _ _ (fresh2 s _ _ [:: LAt x z; Fm z inp A; Fm z out B] z (fr G') H F).
  by rewrite /= /upd eqxx nx.
- apply: p_boxL (inG _ _ _ _ H I1) (inG _ _ _ _ H I2) _; exact: IH _ _ (cons2 _ _ _ [:: _; _] H).
- pose u' := fr G'; pose z' := newlab (u' :: labels G').
  have Fz' : fresh z' G' by have := newlab_notin (u' :: labels G'); rewrite inE => /norP[].
  have ne' : u' != z' by have := newlab_notin (u' :: labels G'); rewrite inE eq_sym => /norP[].
  apply: (p_boxR (inG _ _ _ _ H I) (frP G') Fz' ne').
  have nxu : (x == u) = false.
    by apply: (fresh_ne Fu (i := Fm x out (Box A))); rewrite // !inE eqxx ?orbT.
  have nxz : (x == z) = false.
    by apply: (fresh_ne Fz (i := Fm x out (Box A))); rewrite // !inE eqxx ?orbT.
  have H1 : {subset map (isub (upd s u u')) G <= G'}.
    by have := fresh2 s _ _ [::] u u' H Fu.
  have := IH _ _ (fresh2 _ _ _ [:: LAt x u; RAt u z; Fm z out A] z z' H1 Fz).
  by rewrite /= /upd eqxx nxu nxz (negbTE ne) eqxx.
- apply: (p_diaL (inG _ _ _ _ H I) (frP G')).
  have nx : (x == y) = false.
    by apply: (fresh_ne F (i := Fm x inp (Dia A))); rewrite // !inE eqxx ?orbT.
  have := IH _ _ (fresh2 s _ _ [:: RAt x y; Fm y inp A] y (fr G') H F).
  by rewrite /= /upd eqxx nx.
- apply: p_diaR (inG _ _ _ _ H I1) (inG _ _ _ _ H I2) _; exact: IH _ _ (cons2 _ _ _ [:: _; _] H).
- apply: p_mon (inG _ _ _ _ H I1) (inG _ _ _ _ H I2) _; exact: IH _ _ (cons2 _ _ _ [:: _] H).
- apply: (@p_lrf _ (s x)); exact: IH _ _ (cons2 _ _ _ [:: _] H).
- apply: p_ltr (inG _ _ _ _ H I1) (inG _ _ _ _ H I2) _; exact: IH _ _ (cons2 _ _ _ [:: _] H).
- apply: (p_fc (inG _ _ _ _ H I1) (inG _ _ _ _ H I2) (frP G')).
  have ny : (y == u) = false.
    by apply: (fresh_ne F (i := RAt x y)); rewrite // !inE eqxx ?orbT.
  have nz : (z == u) = false.
    by apply: (fresh_ne F (i := LAt x z)); rewrite // !inE eqxx ?orbT.
  have := IH _ _ (fresh2 s _ _ [:: LAt y u; RAt z u] u (fr G') H F).
  by rewrite /= /upd eqxx ny nz.
- apply: (p_bc (inG _ _ _ _ H I1) (inG _ _ _ _ H I2) (frP G')).
  have nx : (x == u) = false.
    by apply: (fresh_ne F (i := RAt x y)); rewrite // !inE eqxx ?orbT.
  have nz : (z == u) = false.
    by apply: (fresh_ne F (i := LAt y z)); rewrite // !inE eqxx ?orbT.
  have := IH _ _ (fresh2 s _ _ [:: LAt x u; RAt u z] u (fr G') H F).
  by rewrite /= /upd eqxx nx nz.
- apply: (@p_Rrf _ (s x) r); exact: IH _ _ (cons2 _ _ _ [:: _] H).
- apply: p_Rtr (inG _ _ _ _ H I1) (inG _ _ _ _ H I2) _; exact: IH _ _ (cons2 _ _ _ [:: _] H).
Qed.

(** Weakening; in particular provability only depends on the set of items. *)
Lemma prov_weak G G' : {subset G <= G'} -> prov G -> prov G'.
Proof.
move=> H /prov_subst/(_ id); apply=> i /mapP[j /H jG ->].
by suff -> : isub id j = j by []; case: (j).
Qed.

(** ** Axiomatic sequents are provable (Lemma 7.1) *)
Lemma prov_ax A G x : Fm x inp A \in G -> Fm x out A \in G -> prov G.
Proof.
have cn (i : item) l : i \in i :: l by rewrite inE eqxx.
have cs (i j : item) l : i \in l -> i \in j :: l by rewrite inE => ->; rewrite orbT.
elim: A G x => [|a|A IA B IB|A IA B IB|A IA B IB|A IA|A IA] G x I O.
- exact: p_botL I.
- exact: p_id I O.
- apply: (p_andL I); apply: (p_andR (x := x) (A := A) (B := B)); first by do 2!apply: (cs).
    by apply: (IA _ x); [apply: (cs)|]; apply: (cn).
  by apply: (IB _ x); [do 2!apply: (cs)|]; apply: (cn).
- apply: (p_orR O); apply: (p_orL (x := x) (A := A) (B := B)); first by do 2!apply: (cs).
    by apply: (IA _ x); [|apply: (cs)]; apply: (cn).
  by apply: (IB _ x); [|do 2!apply: (cs)]; apply: (cn).
- apply: (p_impR O (frP G)); set z := fr G.
  apply: (p_mon (x := x) (y := z) (A := Imp A B)); [exact: cn|by do 3!apply: (cs)|].
  apply: (p_impL (x := z) (A := A) (B := B)); first exact: cn.
    by apply: (IA _ z); [do 3!apply: (cs)|]; apply: (cn).
  by apply: (IB _ z); [|do 4!apply: (cs)]; apply: (cn).
- pose z := newlab (fr G :: labels G).
  have := newlab_notin (fr G :: labels G); rewrite inE eq_sym => /norP[ne Fz].
  apply: (p_boxR O (frP G) Fz ne).
  apply: (p_mon (x := x) (y := fr G) (A := Box A)); [exact: cn|by do 3!apply: (cs)|].
  apply: (p_boxL (x := fr G) (y := z) (A := A)); [by do 2!apply: (cs); apply: (cn)|exact: cn|].
  by apply: (IA _ z); [apply: (cs)|do 5!apply: (cs)]; apply: (cn).
- apply: (p_diaL I (frP G)).
  apply: (p_diaR (x := x) (y := fr G) (A := A)); [exact: cn|by do 2!apply: (cs)|].
  by apply: (IA _ (fr G)); [do 3!apply: (cs)|apply: (cs)]; apply: (cn).
Qed.

(** ** Soundness with respect to birelational models

  [refutes rho G] says that the interpretation [rho] of the labels satisfies
  all relational atoms and input formulas of [G], and no output formula. *)
Section Sound.
Variable M : model.

Definition refutes_item (rho : nat -> M) (i : item) : Prop :=
  match i with
  | RAt x y => mR (rho x) (rho y)
  | LAt x y => mle (rho x) (rho y)
  | Fm x true A => forces (rho x) A
  | Fm x false A => ~ forces (rho x) A
  end.
Definition refutes rho (G : sequent) := forall i, i \in G -> refutes_item rho i.

Definition updw (rho : nat -> M) x w := fun z => if z == x then w else rho z.

Lemma refutes_upd rho x w G : fresh x G -> refutes rho G -> refutes (updw rho x w) G.
Proof.
move=> F H i iG; have {}F z := fresh_ne (y := z) F iG.
by case: i F iG => [a b|a b|a b A] F /H; rewrite /= /updw !F ?inE ?eqxx ?orbT.
Qed.

Lemma refutes_cons rho i G : refutes_item rho i -> refutes rho G -> refutes rho (i :: G).
Proof. by move=> h H j; rewrite inE => /orP[/eqP->|/H]. Qed.

Lemma refutes_cons2 rho i j G : refutes_item rho i -> refutes_item rho j -> refutes rho G ->
  refutes rho [:: i, j & G].
Proof. by move=> *; do 2!(apply: refutes_cons => //). Qed.

Hypothesis MR : ik4_model M.
Hypothesis dec : forall (w : M) A, forces w A \/ ~ forces w A.
Hypothesis Mr : rfl -> forall x : M, mR x x.

Lemma upd_eq rho x w : updw rho x w x = w. Proof. by rewrite /updw eqxx. Qed.
Lemma upd_ne rho x w G i y : i \in G -> y \in item_labels i -> fresh x G -> updw rho x w y = rho y.
Proof.
by move=> iG yi F; rewrite /updw (fresh_ne F iG yi).
Qed.

Theorem soundness G : prov G -> forall rho, ~ refutes rho G.
Proof.
have mem1 y A b : y \in item_labels (Fm y b A) by rewrite inE eqxx.
elim=> {G} [G x a I1 I2|G x I|G x A B I _ IH|G x A B I _ IH1 _ IH2|G x A B I _ IH1 _ IH2
  |G x A B I _ IH|G x A B I _ IH1 _ IH2|G x z A B I F _ IH|G x y A I1 I2 _ IH
  |G x u z A I Fu Fz ne _ IH|G x y A I F _ IH|G x y A I1 I2 _ IH|G x y A I1 I2 _ IH
  |G x _ IH|G x y z I1 I2 _ IH|G x y z u I1 I2 F _ IH|G x y z u I1 I2 F _ IH
  |G x r _ IH|G x y z I1 I2 _ IH] rho H.
- exact: (H _ I2) (H _ I1).
- exact: (H _ I).
- by have [/= ? ?] := H _ I; apply: (IH rho); apply: refutes_cons2.
- apply: (IH1 rho); apply: refutes_cons => //= a.
  apply: (IH2 rho); apply: refutes_cons => //= b; exact: (H _ I).
- by case: (H _ I) => /= ?; [apply: (IH1 rho)|apply: (IH2 rho)]; apply: refutes_cons.
- apply: (IH rho); apply: refutes_cons2 => //= h; apply: (H _ I); by [left|right].
- apply: (IH1 rho); apply: refutes_cons => //= a.
  apply: (IH2 rho); apply: refutes_cons => //=; exact: (H _ I) _ (mle_refl _) a.
- apply: (H _ I) => /= w L a; case: (dec w B) => // b; exfalso.
  have E : updw rho z w x = rho x by apply: (upd_ne _ _ I) => //; rewrite inE.
  apply: (IH (updw rho z w)); do 3!(apply: refutes_cons; first by rewrite /= ?upd_eq ?E).
  exact: refutes_upd.
- have [Rxy /= Hx] := (H _ I1, H _ I2); apply: (IH rho); apply: refutes_cons2 => //=.
    move=> w u L Rwu; have [v [Lv Rv]] := m_bc Rxy L; exact: Hx Lv (MR Rv Rwu).
  exact: Hx (mle_refl _) Rxy.
- apply: (H _ I) => /= w v L Rwv; case: (dec v A) => // a; exfalso.
  have E : updw (updw rho u w) z v x = rho x.
    by rewrite /updw (fresh_ne Fu I) ?inE // (fresh_ne Fz I) ?inE.
  have Eu : updw (updw rho u w) z v u = w by rewrite {1}/updw (negbTE ne) upd_eq.
  apply: (IH (updw (updw rho u w) z v)).
  do 3!(apply: refutes_cons; first by rewrite /= ?upd_eq ?Eu ?E).
  by do 2!apply: refutes_upd => //.
- have [w [Rw a]] := H _ I.
  have E : updw rho y w x = rho x by apply: (upd_ne _ _ I) => //; rewrite inE.
  apply: (IH (updw rho y w)); do 2!(apply: refutes_cons; first by rewrite /= ?upd_eq ?E).
  exact: refutes_upd.
- have [Rxy /= Hx] := (H _ I1, H _ I2); apply: (IH rho); apply: refutes_cons2 => //=.
    by move=> [w [Rw a]]; apply: Hx; exists w; split=> //; apply: MR Rxy Rw.
  by move=> a; apply: Hx; exists (rho y).
- apply: (IH rho); apply: refutes_cons => //; exact: monotonicity (H _ I1) (H _ I2).
- apply: (IH rho); apply: refutes_cons => //; exact: mle_refl.
- apply: (IH rho); apply: refutes_cons => //; exact: mle_trans (H _ I1) (H _ I2).
- have [w [Rw Lw]] := m_fc (H _ I2) (H _ I1).
  have E : updw rho u w y = rho y by apply: (upd_ne _ _ I1) => //; rewrite !inE eqxx orbT.
  have E2 : updw rho u w z = rho z by apply: (upd_ne _ _ I2) => //; rewrite !inE eqxx orbT.
  apply: (IH (updw rho u w)); do 2!(apply: refutes_cons; first by rewrite /= ?upd_eq ?E ?E2).
  exact: refutes_upd.
- have [w [Lw Rw]] := m_bc (H _ I1) (H _ I2).
  have E : updw rho u w x = rho x by apply: (upd_ne _ _ I1) => //; rewrite !inE eqxx.
  have E2 : updw rho u w z = rho z by apply: (upd_ne _ _ I2) => //; rewrite !inE eqxx orbT.
  apply: (IH (updw rho u w)); do 2!(apply: refutes_cons; first by rewrite /= ?upd_eq ?E ?E2).
  exact: refutes_upd.
- apply: (IH rho); apply: refutes_cons => //; exact: Mr.
- apply: (IH rho); apply: refutes_cons => //; exact: MR (H _ I1) (H _ I2).
Qed.
End Sound.
End Calculus.
