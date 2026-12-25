(** * The case of IK4, by translation into IS4 (Section 8) *)
From mathcomp Require Import all_ssreflect.
From IS4 Require Import Syntax Semantics Calculus Decidability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Fixpoint atoms (A : form) : seq nat :=
  match A with
  | Bot => [::]
  | Atom a => [:: a]
  | And A B | Or A B | Imp A B => atoms A ++ atoms B
  | Box A | Dia A => atoms A
  end.

(** Definition 8.2 *)
Section Translation.
Variable q : nat.
Notation Q := (Atom q).

Fixpoint tr (A : form) : form :=
  match A with
  | Bot => Bot
  | Atom a => Atom a
  | And A B => And (tr A) (tr B)
  | Or A B => Or (tr A) (tr B)
  | Imp A B => Imp (tr A) (tr B)
  | Box B => Box (Imp (Neg Q) (Box (Imp Q (tr B))))
  | Dia B => Dia (And (Neg Q) (Dia (And Q (tr B))))
  end.

(** Lemma 8.4, for any model [N] that consists of the worlds of [M] that force
  [q], with the relation of Construction 8.3. *)
Section Lemma84.
Variables (M N : model) (e : N -> M).
Hypothesis e_q : forall x, mV (e x) q.
Hypothesis e_onto : forall w : M, mV w q -> exists x, e x = w.
Hypothesis e_le : forall x y, mle x y <-> mle (e x) (e y).
Hypothesis e_V : forall x a, a != q -> (mV x a <-> mV (e x) a).
Hypothesis e_R : forall x y, mR x y <-> exists z, [/\ mR (e x) z, forces z (Neg Q) & mR z (e y)].

Lemma translation A : q \notin atoms A -> forall x, forces x A <-> forces (e x) (tr A).
Proof.
elim: A => [|a|A IA B IB|A IA B IB|A IA B IB|A IA|A IA] //=;
  rewrite ?mem_cat ?negb_or; try (move=> /andP[/IA{}IA /IB{}IB] x).
- by rewrite andbT => n x; apply: e_V; rewrite eq_sym.
- by rewrite IA IB.
- by rewrite IA IB.
- split=> H w L.
    move=> a; have [w' E] := e_onto (m_mon L (e_q x)); subst w.
    by apply/IB; apply: H; [apply/e_le|apply/IA].
  by move=> /IA a; apply/IB; apply: H a; apply/e_le.
- move=> /IA{}IA x; split=> H.
    move=> x1 z1 L1 R1 z2 L2 nq z3 y L3 R3 y' L4 qy.
    have [z [L5 R5]] := m_bc R3 L4; have [x' [L6 R6]] := m_bc R1 (mle_trans L2 (mle_trans L3 L5)).
    have Lx := mle_trans L1 L6.
    have [u Eu] := e_onto (m_mon Lx (e_q x)); have [v Ev] := e_onto qy; subst x' y'.
    apply/IA; apply: (H u v); first exact/e_le.
    by apply/e_R; exists z; split=> //; apply: (monotonicity (A := Neg Q) (mle_trans L3 L5)).
  move=> u v /e_le L /e_R[z [R1 nq R2]]; apply/IA.
  exact: (H _ _ L R1 _ (mle_refl _) nq _ _ (mle_refl _) R2 _ (mle_refl _) (e_q v)).
- move=> /IA{}IA x; split=> [[u [/e_R[z [R1 nq R2]] /IA a]]|[z [R1 [nq [u [R2 [qu a]]]]]]].
    by exists z; split=> //; split=> //; exists (e u).
  have [v Ev] := e_onto qu; subst u; exists v; split; last exact/IA.
  by apply/e_R; exists z.
Qed.
End Lemma84.

(** Construction 8.3 *)
Section Mq.
Variable M : model.
Definition Rq (x y : M) := exists z, [/\ mR x z, forces z (Neg Q) & mR z y].

Lemma Rq_fc (x y z : M) : mle x z -> Rq x y -> exists u, Rq z u /\ mle y u.
Proof.
move=> L [t [R1 nq R2]]; have [t' [R1' L']] := m_fc L R1; have [u [R2' L2]] := m_fc L' R2.
by exists u; split=> //; exists t'; split=> //; exact: (monotonicity (A := Neg Q) L').
Qed.
Lemma Rq_bc (x y z : M) : Rq x y -> mle y z -> exists u, mle x u /\ Rq u z.
Proof.
move=> [t [R1 nq R2]] L; have [t' [L' R2']] := m_bc R2 L; have [u [L2 R1']] := m_bc R1 L'.
by exists u; split=> //; exists t'; split=> //; exact: (monotonicity (A := Neg Q) L').
Qed.

Definition Mq : model.
Proof.
refine (@Model {x : M | mV x q} (fun x y => Rq (sval x) (sval y)) (fun x y => mle (sval x) (sval y))
  (fun x a => mV (sval x) a) _ _ _ _ _).
- by move=> x; apply: mle_refl.
- by move=> x y z; apply: mle_trans.
- move=> x y z L /(Rq_fc L)[u [R1 L1]]; by exists (exist _ u (m_mon L1 (proj2_sig y))).
- move=> x y z R1 /(Rq_bc R1)[u [L1 R2]]; by exists (exist _ u (m_mon L1 (proj2_sig x))).
- by move=> x y a; apply: m_mon.
Defined.

Lemma Mq_ik4 : ik4_model M -> ik4_model Mq.
Proof.
move=> tr0 x y z [t [R1 nq R2]] [t' [R1' nq' R2']]; exists t; split=> //.
exact: tr0 R2 (tr0 _ _ _ R1' R2').
Qed.

Lemma Mq_forces A (x : Mq) : q \notin atoms A -> forces x A <-> forces (sval x) (tr A).
Proof.
move=> qA; apply: (@translation M Mq (fun x => sval x)) => //; first by case.
by move=> w h; exists (exist _ w h).
Qed.
End Mq.

(** Construction 8.5: [(x,true)] is x, and [(x,false)] is its copy x-bar.  We
  change the valuation such that [q] is true exactly at the worlds [(x,true)]. *)
Section Hat.
Variable M : model.
Hypothesis MT : ik4_model M.
Definition hR (p r : M * bool) := mR p.1 r.1 \/ (p.1 = r.1 /\ (p.2 || ~~ r.2)).
Definition hV (p : M * bool) a := if a == q then is_true p.2 else mV p.1 a.

Definition Mhat : model.
Proof.
refine (@Model (M * bool)%type hR (fun p r => mle p.1 r.1 /\ p.2 = r.2) hV _ _ _ _ _).
- by move=> p; split=> //; apply: mle_refl.
- by move=> p r s [L1 E1] [L2 E2]; split; [apply: mle_trans L1 L2|rewrite E1].
- move=> [x b] [y c] [z d] /= [L E]; subst d; case=> /= [xy|[E h]].
    by have [u [? ?]] := m_fc L xy; exists (u, c); split=> //; left.
  by subst y; exists (z, c); split=> //; right.
- move=> [x b] [y c] [z d] /= [/= xy|[/= E h]] [L E']; subst d.
    by have [u [? ?]] := m_bc xy L; exists (u, b); split=> //; left.
  by subst y; exists (z, b); split=> //; right.
- by move=> [x b] [y c] a [/= L E]; rewrite /hV /= E; case: ifP => // _; apply: m_mon.
Defined.

(** Lemma 8.6 *)
Lemma Mhat_is4 : is4_model Mhat.
Proof.
split=> [[x b]|[x b] [y c] [z d]] /=; first by right; split=> //=; case: b.
case=> /= [xy|[E1 h1]] [/= yz|[/= E2 h2]].
- by left; apply: MT xy yz.
- by subst z; left.
- by subst y; left.
- by subst y z; right; split=> //=; move: h1 h2; case: b c d => -[] [].
Qed.

Lemma Mhat_forces A (x : M) : q \notin atoms A -> forces x A <-> @forces Mhat (x, true) (tr A).
Proof.
move=> qA; apply: (@translation Mhat M (fun x => (x, true))) => //=.
- by move=> x0; rewrite /hV eqxx.
- by move=> [w b]; rewrite /hV eqxx /= => ->; exists w.
- by move=> u v; split=> [|[]].
- by move=> u a /negbTE n; rewrite /hV n.
- move=> u v; split=> [uv|[[w b] [R1 nq R2]]].
    exists (u, false); split; [by right|by move=> [w b] [_ /= <-]; rewrite /hV eqxx|by left].
  have Eb : b = false by case: b nq {R1 R2} => // /(_ (w, true) (conj (mle_refl _) erefl)) h; case: h; rewrite /= /hV eqxx.
  subst b; case: R2 => /= [wv|[_ //]]; case: R1 => /= [uw|[-> _]//]; exact: MT uw wv.
Qed.
End Hat.

(** Theorem 8.7 (semantically; see [Hilbert.v] for theorems) *)
Theorem ik4_is4 A : q \notin atoms A -> valid_ik4 A <-> valid_is4 (Imp Q (tr A)).
Proof.
move=> qA; split=> H M hM w.
  move=> w' L qw; apply/(Mq_forces (exist _ w' qw : Mq M) qA); apply: H; apply: Mq_ik4; by case: hM.
apply/(Mhat_forces hM w qA); apply: (H _ (Mhat_is4 hM) (w, true)); first exact: mle_refl.
by rewrite /= /hV eqxx.
Qed.
End Translation.

(** ** Theorem 8.8: decidability and finite model property of IK4 *)
Section FinMq.
Variables (q : nat) (M : finmodel).
Definition fRq (x y : M) := [exists z, [&& fR x z, fforces z (Neg (Atom q)) & fR z y]].
Lemma fRqP (x y : M) : reflect (@Rq q M x y) (fRq x y).
Proof.
apply: (iffP existsP) => -[z]; first by case/and3P=> ? /fforcesP ? ?; exists z.
by case=> ? h ?; exists z; apply/and3P; split=> //; apply/fforcesP.
Qed.
Definition fMq : finmodel.
Proof.
refine (@FinModel {x : M | fV x q} (fun x y => fRq (val x) (val y)) (fun x y => fle (val x) (val y))
  (fun x a => fV (val x) a) _ _ _ _ _).
- by move=> x; apply: fle_refl.
- by move=> x y z; apply: fle_trans.
- move=> x y z L /fRqP h; have [u [/fRqP R1 L1]] := Rq_fc (M := M) L h.
  by exists (exist _ u (f_mon L1 (valP y))).
- move=> x y z /fRqP h L; have [u [L1 /fRqP R1]] := Rq_bc (M := M) h L.
  by exists (exist _ u (f_mon L1 (valP x))).
- by move=> x y a; apply: f_mon.
Defined.
Lemma fMq_ik4 : is4_model M -> ik4_model fMq.
Proof.
move=> [_ tr0] x y z /fRqP[t [R1 nq R2]] /fRqP[t' [R1' nq' R2']]; apply/fRqP; exists t; split=> //.
exact: tr0 R2 (tr0 _ _ _ R1' R2').
Qed.
Lemma fMq_forces A (x : fMq) : q \notin atoms A ->
  @forces fMq x A <-> @forces M (val x) (tr q A).
Proof.
move=> qA; apply: (@translation q M fMq (fun x => val x)) => //; first by case.
  by move=> w h; exists (exist _ w h).
by move=> u v; split=> /fRqP.
Qed.
End FinMq.

Section FinHat.
Variables (q : nat) (M : finmodel).
Hypothesis MT : ik4_model M.
Definition fhR (p r : M * bool) := fR p.1 r.1 || ((p.1 == r.1) && (p.2 || ~~ r.2)).
Lemma fhRP (p r : M * bool) : reflect (@hR M p r) (fhR p r).
Proof.
apply: (iffP orP) => -[]; try (by left); first by case/andP=> /eqP; right.
by case=> -> ->; right; rewrite eqxx.
Qed.
Definition fMhat : finmodel.
Proof.
refine (@FinModel (M * bool)%type fhR (fun p r => fle p.1 r.1 && (p.2 == r.2))
  (fun p a => if a == q then p.2 else fV p.1 a) _ _ _ _ _).
- by move=> p; rewrite fle_refl eqxx.
- by move=> p r s /andP[L1 /eqP->] /andP[L2 ->]; rewrite (fle_trans L1 L2).
- move=> x y z /andP[L /eqP E] /fhRP h.
  have [u [/fhRP R1 [L1 E1]]] := m_fc (m := Mhat q M) (conj L E) h.
  by exists u; rewrite R1 /= E1 eqxx andbT.
- move=> x y z /fhRP h /andP[L /eqP E].
  have [u [[L1 E1] /fhRP R1]] := m_bc (m := Mhat q M) h (conj L E).
  by exists u; rewrite R1 /= E1 eqxx andbT.
- by move=> x y a /andP[L /eqP->]; case: ifP => // _; apply: f_mon.
Defined.
Lemma fMhat_is4 : is4_model fMhat.
Proof.
have [H1 H2] := Mhat_is4 q MT; split=> [x|x y z /fhRP a /fhRP b]; apply/fhRP; first exact: H1.
exact: H2 a b.
Qed.
Lemma fMhat_forces A (x : M) : q \notin atoms A ->
  @forces M x A <-> @forces fMhat (x, true) (tr q A).
Proof.
move=> qA; apply: (@translation q fMhat M (fun x => (x, true))) => //=.
- by move=> x0; rewrite eqxx.
- by move=> [w b]; rewrite eqxx /= => ->; exists w.
- by move=> u v; rewrite eqxx andbT.
- by move=> u a /negbTE ->.
- move=> u v; split=> [uv|[[w b] [/fhRP R1 nq /fhRP R2]]].
    exists (u, false); split; [by apply/fhRP; right|by move=> [w b] /andP[_ /eqP /= <-]; rewrite eqxx|].
    by apply/fhRP; left.
  have Eb : b = false.
    case: b nq {R1 R2} => // /(_ (w, true)) h; case: h; rewrite /= ?eqxx ?fle_refl //.
  subst b; case: R2 => /= [wv|[_ //]]; case: R1 => /= [uw|[-> _]//]; exact: MT uw wv.
Qed.
End FinHat.

(** The formula of IS4 that expresses that [F] is a theorem of IK4 *)
Definition ik4_to_is4 (F : form) : form :=
  let q := newlab (atoms F) in Imp (Atom q) (tr q F).

Theorem ik4_decision (F : form) :
  prov true [:: Fm 0 out (ik4_to_is4 F)] +
  {M : finmodel & {w : M | ik4_model M /\ ~ @forces M w F}}.
Proof.
pose q := newlab (atoms F); have qF : q \notin atoms F := newlab_notin _.
case: (is4_decision (ik4_to_is4 F)) => [p|[M [w [h n]]]]; [by left|right].
exists (fMq q M).
have E : exists x : fMq q M, ~~ @fforces (fMq q M) x F.
  have : ~~ @fforces M w (ik4_to_is4 F) by apply/fforcesP.
  rewrite /= => /forallPn[w']; rewrite !negb_imply => /and3P[_ qw nF].
  exists (exist _ w' qw); apply/negP=> /fforcesP/(fMq_forces _ qF)/fforcesP; exact/negP.
have [x Hx] := sigW E; exists x; split; first exact: fMq_ik4.
by move/fforcesP; apply/negP.
Defined.

(** A formula that is true in all finite IK4-models has a proof certificate. *)
Theorem ik4_fmp (F : form) : prov true [:: Fm 0 out (ik4_to_is4 F)] <->
  (forall M : finmodel, ik4_model M -> forall w : M, @forces M w F).
Proof.
pose q := newlab (atoms F); have qF : q \notin atoms F := newlab_notin _.
split=> [p M h w|H]; last first.
  by case: (ik4_decision F) => // -[M [w [h n]]]; case: n; apply: H.
apply/(fMhat_forces h w qF).
apply: (sound_finite (fMhat_is4 q h) p (w, true)); first by rewrite /= fle_refl eqxx.
by rewrite /= eqxx.
Qed.

(** Provability of the translation decides validity in finite IK4-models. *)
Theorem ik4_decidable (F : form) :
  {forall M : finmodel, ik4_model M -> forall w : M, @forces M w F} +
  {~ forall M : finmodel, ik4_model M -> forall w : M, @forces M w F}.
Proof.
case: (ik4_decision F) => [/ik4_fmp p|[M [w [h n]]]]; [by left|right=> H].
exact: n (H M h w).
Defined.
