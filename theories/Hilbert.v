(** * The Hilbert systems for IS4 and IK4 (Section 2.1), and their equivalence
  with birelational validity (Theorem 2.5) and with labIS4^s (Theorem 2.16).

  The canonical model is infinite and its construction is classical. The axiom
  of excluded middle is only used in this file, in the results after the
  section [Lindenbaum]. *)
From mathcomp Require Import all_ssreflect.
From Stdlib Require Import Classical_Prop.
From IS4 Require Import Syntax Semantics Calculus Decidability IK4 LabIS4
  K4Decidability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** ** Theorems.  [thm true] is IS4 and [thm false] is IK4 (without axiom t). *)
Inductive thm (rfl : bool) : form -> Prop :=
| t_K A B : thm rfl (Imp A (Imp B A))
| t_S A B C : thm rfl (Imp (Imp A (Imp B C)) (Imp (Imp A B) (Imp A C)))
| t_andI A B : thm rfl (Imp A (Imp B (And A B)))
| t_andE1 A B : thm rfl (Imp (And A B) A)
| t_andE2 A B : thm rfl (Imp (And A B) B)
| t_orI1 A B : thm rfl (Imp A (Or A B))
| t_orI2 A B : thm rfl (Imp B (Or A B))
| t_orE A B C : thm rfl (Imp (Imp A C) (Imp (Imp B C) (Imp (Or A B) C)))
| t_botE A : thm rfl (Imp Bot A)
| t_k1 A B : thm rfl (Imp (Box (Imp A B)) (Imp (Box A) (Box B)))
| t_k2 A B : thm rfl (Imp (Box (Imp A B)) (Imp (Dia A) (Dia B)))
| t_k3 A B : thm rfl (Imp (Dia (Or A B)) (Or (Dia A) (Dia B)))
| t_k4 A B : thm rfl (Imp (Imp (Dia A) (Box B)) (Box (Imp A B)))
| t_k5 : thm rfl (Imp (Dia Bot) Bot)
| t_4 A : thm rfl (And (Imp (Dia (Dia A)) (Dia A)) (Imp (Box A) (Box (Box A))))
| t_t A : rfl -> thm rfl (And (Imp A (Dia A)) (Imp (Box A) A))
| t_nec A : thm rfl A -> thm rfl (Box A)
| t_mp A B : thm rfl A -> thm rfl (Imp A B) -> thm rfl B.

Definition thm_is4 := thm true.
Definition thm_ik4 := thm false.

(** ** Soundness (no axioms) *)
Lemma thm_sound rfl F : thm rfl F -> forall M : model, ik4_model M ->
  (rfl -> forall w : M, mR w w) -> forall w : M, forces w F.
Proof.
move=> p M tr0 rf; elim: p => {F}.
- by move=> A B w u L a v L' b; apply: monotonicity L' a.
- move=> A B C w w1 L1 f w2 L2 g w3 L3 a.
  by apply: (f w3 (mle_trans L2 L3) a w3 (mle_refl _)); apply: g.
- by move=> A B w w1 L1 a w2 L2 b; split=> //; apply: monotonicity L2 a.
- by move=> A B w w1 L1 [].
- by move=> A B w w1 L1 [].
- by move=> A B w w1 L1 a; left.
- by move=> A B w w1 L1 a; right.
- move=> A B C w w1 L1 f w2 L2 g w3 L3 [a|b]; last exact: g.
  by apply: f a; apply: mle_trans L3.
- by move=> A w w1 L1 [].
- move=> A B w w1 L1 f w2 L2 g w3 u L3 R; apply: (f w3 u (mle_trans L2 L3) R u (mle_refl _)).
  exact: g R.
- move=> A B w w1 L1 f w2 L2 [u [R a]]; exists u; split=> //.
  exact: (f w2 u L2 R u (mle_refl _)).
- by move=> A B w w1 L1 [u [R [a|b]]]; [left|right]; exists u.
- move=> A B w w1 L1 f w2 u L2 R v L3 a; have [t [L4 R4]] := m_bc R L3.
  by apply: (f t (mle_trans L2 L4) _ t v (mle_refl _) R4); exists v.
- by move=> w w1 L1 [u [_ []]].
- move=> A w; split.
    by move=> w1 L1 [u [R1 [v [R2 a]]]]; exists v; split=> //; apply: tr0 R1 R2.
  move=> w1 L1 a w2 u L2 R2 u' v L3 R3; have [t [L4 R4]] := m_bc R2 L3.
  by apply: (a t v (mle_trans L2 L4)); apply: tr0 R4 R3.
- move=> A /rf{}rf w; split=> [w1 L1 a|w1 L1 a]; first by exists w1.
  exact: a (mle_refl _) (rf _).
- by move=> A _ IH w w1 u _ _; apply: IH.
- by move=> A B _ IA _ IB w; apply: (IB w w (mle_refl _)); apply: IA.
Qed.

(** ** Derivations from a set of hypotheses *)
Section Derivations.
Variable rfl : bool.
Definition fset := form -> Prop.
Implicit Types (T X Y N : fset) (A B C D : form).

Inductive drv T : form -> Prop :=
| d_hyp A : T A -> drv T A
| d_thm A : thm rfl A -> drv T A
| d_mp A B : drv T A -> drv T (Imp A B) -> drv T B.

Definition add T A : fset := fun B => T B \/ B = A.

Lemma d_cut X Y B : (forall A, Y A -> drv X A) -> drv Y B -> drv X B.
Proof.
move=> H; elim=> {B} [A /H //|A p|A B _ a _ b]; [exact: d_thm|exact: d_mp a b].
Qed.
Lemma d_sub X Y B : (forall A, Y A -> X A) -> drv Y B -> drv X B.
Proof. by move=> H; apply: d_cut => A /H; apply: d_hyp. Qed.

Lemma d_id T A : drv T (Imp A A).
Proof.
apply: (d_mp (A := Imp A (Imp A A))); first exact/d_thm/t_K.
by apply: (d_mp (A := Imp A (Imp (Imp A A) A))); apply/d_thm; [apply: t_K|apply: t_S].
Qed.

Lemma d_ded T A B : drv (add T A) B -> drv T (Imp A B).
Proof.
elim=> {B} [B [h|->]|B p|C B _ c _ d].
- by apply: d_mp (d_hyp h) _; apply/d_thm/t_K.
- exact: d_id.
- by apply: d_mp (d_thm _ p) _; apply/d_thm/t_K.
- by apply: d_mp c _; apply: d_mp d _; apply/d_thm/t_S.
Qed.

Lemma d_last T A : drv (add T A) A. Proof. by apply: d_hyp; right. Qed.
Lemma d_wk T A B : drv T B -> drv (add T A) B.
Proof. by apply: d_sub => C; left. Qed.
Lemma d_app T A B : thm rfl (Imp A B) -> drv T A -> drv T B.
Proof. by move=> p a; apply: d_mp a (d_thm _ p). Qed.
Lemma d_comp T A B C : drv T (Imp A B) -> drv T (Imp B C) -> drv T (Imp A C).
Proof. by move=> f g; apply/d_ded/(d_mp _ (d_wk A g))/(d_mp (d_last _ _))/d_wk. Qed.

Lemma d_andI T A B : drv T A -> drv T B -> drv T (And A B).
Proof. by move=> a b; apply: d_mp b _; apply: d_app a; apply: t_andI. Qed.
Lemma d_orE T A B C : drv T (Imp A C) -> drv T (Imp B C) -> drv T (Imp (Or A B) C).
Proof. by move=> a b; apply: d_mp b _; apply: d_app a; apply: t_orE. Qed.

Lemma d_empty A : drv (fun _ => False) A -> thm rfl A.
Proof. by elim=> // {}A B _ a _ b; apply: t_mp a b. Qed.
Lemma t_comp A B C : thm rfl (Imp A B) -> thm rfl (Imp B C) -> thm rfl (Imp A C).
Proof. by move=> a b; apply: d_empty; apply: (d_comp (B := B)); apply: d_thm. Qed.

Lemma t_boxM A B : thm rfl (Imp A B) -> thm rfl (Imp (Box A) (Box B)).
Proof. by move=> /t_nec h; apply: t_mp h _; apply: t_k1. Qed.
Lemma t_diaM A B : thm rfl (Imp A B) -> thm rfl (Imp (Dia A) (Dia B)).
Proof. by move=> /t_nec h; apply: t_mp h _; apply: t_k2. Qed.

(** Derivations below a box *)
Definition unbox T : fset := fun A => T (Box A).
Lemma d_unbox T A : drv (unbox T) A -> drv T (Box A).
Proof.
elim=> {A} [A h|A p|A B _ a _ b]; [exact: d_hyp|exact/d_thm/t_nec|].
by apply: d_mp a _; apply: d_app b; apply: t_k1.
Qed.

(** Hypotheses from a set closed under conjunction can be replaced by one. *)
Definition conj_closed X := (exists A, X A) /\ (forall A B, X A -> X B -> X (And A B)).
Lemma d_one T X (f : form -> form) B :
  (forall C D, thm rfl (Imp C D) -> thm rfl (Imp (f C) (f D))) -> conj_closed X ->
  drv (fun A => T A \/ exists2 C, X C & A = f C) B -> exists2 C, X C & drv T (Imp (f C) B).
Proof.
move=> fM [[A0 h0] XI]; elim=> {B} [B [h|[C h ->]]|B p|A B _ [C hC c] _ [D hD d]].
- by exists A0 => //; apply: d_mp (d_hyp h) _; apply/d_thm/t_K.
- by exists C => //; apply: d_id.
- by exists A0 => //; apply: d_mp (d_thm _ p) _; apply/d_thm/t_K.
exists (And C D); first exact: XI.
have a : drv T (Imp (f (And C D)) A) by apply: d_comp c; apply/d_thm/fM/t_andE1.
have b : drv T (Imp (f (And C D)) (Imp A B)) by apply: d_comp d; apply/d_thm/fM/t_andE2.
by apply: d_mp a _; apply: d_app b; apply: t_S.
Qed.
End Derivations.

(** ** Prime theories and Lindenbaum's lemma *)
Section Lindenbaum.
Variable rfl : bool.
Notation drv := (drv rfl).
Notation thm := (thm rfl).

Record prime := Prime {
  pT :> form -> Prop;
  p_cl : forall A, drv pT A -> pT A;
  p_or : forall A B, pT (Or A B) -> pT A \/ pT B;
  p_bot : ~ pT Bot
}.

(** [N] is a set of formulas to be avoided. *)
Definition directed (N : fset) := (exists A, N A) /\
  forall A B, N A -> N B -> exists D, [/\ N D, thm (Imp A D) & thm (Imp B D)].
Definition avoids (T N : fset) := forall A, N A -> ~ drv T A.

Section Ext.
Variables (T N : fset).
Hypotheses (dN : directed N) (TN : avoids T N).

Fixpoint stage n : fset :=
  if n is k.+1 then
    fun B => stage k B \/ (unpickle k = Some B /\ avoids (add (stage k) B) N)
  else T.
Definition lim : fset := fun B => exists n, stage n B.

Lemma stage_mono m n A : m <= n -> stage m A -> stage n A.
Proof.
move=> /subnK <-; elim: (n - m) => //= k IH h; left; exact: IH.
Qed.
Lemma stage_avoids n : avoids (stage n) N.
Proof.
elim: n => //= n IH A NA d.
case: (classic (exists2 B, unpickle n = Some B & avoids (add (stage n) B) N)) => [[B E av]|no].
  by apply: (av A NA); apply: d_sub d => C [|[]]; [left|rewrite E => -[->]; right].
apply: (IH A NA); apply: d_sub d => C [//|[E av]]; by case: no; exists C.
Qed.
Lemma lim_drv A : drv lim A -> exists n, drv (stage n) A.
Proof.
elim=> {A} [A [n h]|A p|A B _ [m a] _ [n b]]; [by exists n; apply: d_hyp|by exists 0; apply: d_thm|].
exists (maxn m n); apply: (d_mp (A := A)); [apply: d_sub a|apply: d_sub b] => C; apply: stage_mono.
  exact: leq_maxl.
exact: leq_maxr.
Qed.
Lemma lim_avoids : avoids lim N.
Proof. by move=> A NA /lim_drv[n]; apply: stage_avoids. Qed.
Lemma lim_max A : avoids (add lim A) N -> lim A.
Proof.
move=> av; exists (pickle A).+1; right; split; first exact: pickleK.
move=> B NB d; apply: (av B NB); apply: d_sub d => C [h|->]; [by left; exists (pickle A)|by right].
Qed.
Lemma lim_not A : ~ lim A -> exists2 B, N B & drv lim (Imp A B).
Proof.
move=> h; apply: NNPP => no; apply: h; apply: lim_max => B NB /d_ded d; by apply: no; exists B.
Qed.

Lemma lindenbaum : exists P : prime, (forall A, T A -> P A) /\ (forall A, N A -> ~ P A).
Proof.
have cl A : drv lim A -> lim A.
  move=> a; apply: lim_max => B NB d; apply: (lim_avoids NB); apply: d_cut d => C [|->//]; exact: d_hyp.
have por A B : lim (Or A B) -> lim A \/ lim B.
  move=> h; case: (classic (lim A)) => [|/lim_not[C NC c]]; first by left.
  case: (classic (lim B)) => [|/lim_not[D ND d]]; first by right.
  have [E [NE e1 e2]] := dN.2 _ _ NC ND; case: (lim_avoids NE).
  apply: d_mp (d_hyp _ h) _; apply: d_orE; [apply: d_comp c _|apply: d_comp d _]; exact: d_thm.
have pb : ~ lim Bot.
  have [B NB] := dN.1 => h; apply: (lim_avoids NB); apply: d_app (d_hyp _ h); exact: t_botE.
exists (Prime cl por pb); split=> [A h|A NA h]; first by exists 0.
exact: lim_avoids NA (d_hyp _ h).
Qed.
End Ext.

(** ** The canonical model *)
Definition cR (P Q : prime) := (forall A, P (Box A) -> Q A) /\ (forall A, Q A -> P (Dia A)).
Definition cle (P Q : prime) := forall A, P A -> Q A.

Lemma pmp (P : prime) A B : thm (Imp A B) -> P A -> P B.
Proof. by move=> p a; apply: p_cl; apply: d_app p _; apply: d_hyp. Qed.

(** Extending to the left of [R]: for [bc] and for box *)
Lemma ext_left (P Q : prime) : (forall A, P (Box A) -> Q A) -> exists P', cle P P' /\ cR P' Q.
Proof.
move=> H; pose N B := exists2 A, ~ Q A & B = Box A.
have dN : directed N.
  split=> [|_ _ [A nA ->] [B nB ->]]; first by exists (Box Bot); exists Bot => //; apply: p_bot.
  exists (Box (Or A B)); split; [|exact/t_boxM/t_orI1|exact/t_boxM/t_orI2].
  by exists (Or A B) => // /p_or[].
have cQ : conj_closed Q.
  split=> [|A B a b]; first by exists (Imp Bot Bot); apply/p_cl/d_id.
  by apply: p_cl; apply: d_andI; apply: d_hyp.
have [|P' [PP nP]] := @lindenbaum (fun A => P A \/ exists2 C, Q C & A = Dia C) N dN.
  move=> _ [A nA ->] /(d_one (f := Dia) (@t_diaM _) cQ)[C qC d]; case: nA.
  have k : Q (Imp C A) by apply: H; apply: pmp (t_k4 _ _ _) _; apply: p_cl.
  by apply: p_cl; apply: d_mp (d_hyp _ qC) (d_hyp _ k).
exists P'; split=> [A h|]; first by apply: PP; left.
split=> A h; last by apply: PP; right; exists A.
by apply: NNPP => n; apply: (nP (Box A)) h; exists A.
Qed.

(** Extending to the right of [R]: for [fc] and for diamond *)
Lemma ext_right (P : prime) (X : fset) : conj_closed X -> (forall A, X A -> P (Dia A)) ->
  exists Q : prime, (forall A, X A -> Q A) /\ cR P Q.
Proof.
move=> cX H; pose N B := ~ P (Dia B).
have dN : directed N.
  split=> [|A B nA nB]; first by exists Bot => /(pmp (t_k5 _)); apply: p_bot.
  exists (Or A B); split; [|exact: t_orI1|exact: t_orI2].
  by move=> /(pmp (t_k3 _ _ _))/p_or[].
have [|Q [PQ nQ]] := @lindenbaum (fun A => unbox P A \/ exists2 C, X C & A = C) N dN.
  move=> A nA /(d_one (f := id) (fun _ _ h => h) cX)[C xC /d_unbox/p_cl d]; case: nA.
  apply: p_cl; apply: d_mp (d_hyp _ (H _ xC)) _; apply: d_app (d_hyp _ d); exact: t_k2.
exists Q; split=> [A h|]; first by apply: PQ; right; exists A.
split=> A h; first by apply: PQ; left.
by apply: NNPP => n; apply: (nQ A).
Qed.

Definition canon : model.
Proof.
refine (@Model prime cR cle (fun P a => P (Atom a)) _ _ _ _ _).
- by move=> P A.
- by move=> P Q S h k A /h/k.
- move=> P Q P' L [_ R2]; case: (@ext_right P' Q).
  + split=> [|A B a b]; first by exists (Imp Bot Bot); apply/p_cl/d_id.
    by apply: p_cl; apply: d_andI; apply: d_hyp.
  + by move=> A /R2/L.
  + by move=> Q' [? ?]; exists Q'.
- by move=> P Q Q' [R1 _] L; case: (@ext_left P Q') => [A /R1/L //|P' ?]; exists P'.
- by move=> P Q a L; apply: L.
Defined.

Lemma canon_truth A (P : canon) : forces P A <-> pT P A.
Proof.
elim: A P => [|a|A IA B IB|A IA B IB|A IA B IB|A IA|A IA] P /=.
- by split=> // /p_bot.
- by [].
- rewrite IA IB; split=> [[a b]|h]; last by split; [apply: pmp (t_andE1 _ _ _) h|apply: pmp (t_andE2 _ _ _) h].
  by apply: p_cl; apply: d_andI; apply: d_hyp.
- rewrite IA IB; split=> [[]|/p_or //]; [exact: pmp (t_orI1 _ _ _)|exact: pmp (t_orI2 _ _ _)].
- split=> [H|h Q L /IA a]; last first.
    by apply/IB; apply: p_cl; apply: d_mp (d_hyp _ a) (d_hyp _ (L _ h)).
  apply: NNPP => n; have [||Q [PQ nQ]] := @lindenbaum (add P A) (fun C => C = B).
  + by split=> [|_ _ -> ->]; exists B => //; split=> //; apply: d_empty; apply: d_id.
  + by move=> _ -> /d_ded/p_cl.
  apply: (nQ B) => //; apply/IB; apply: H; first by move=> C c; apply: PQ; left.
  by apply/IA; apply: PQ; right.
- split=> [H|h Q S L [R1 _]]; last by apply/IA/R1/L.
  apply: NNPP => n; have [||Q [PQ nQ]] := @lindenbaum (unbox P) (fun C => C = A).
  + by split=> [|_ _ -> ->]; exists A => //; split=> //; apply: d_empty; apply: d_id.
  + by move=> _ -> /d_unbox/p_cl.
  have [P' [L R]] := ext_left PQ.
  by apply: (nQ A) => //; apply/IA; apply: H L R.
- split=> [[Q [[_ R2] /IA a]]|h]; first exact: R2.
  have [||Q [XQ R]] := @ext_right P (fun C => thm (Imp A C)).
  + split=> [|C D c d]; first by exists A; apply: d_empty; apply: d_id.
    apply: d_empty; apply: d_ded; apply: d_andI; [apply: d_app c _|apply: d_app d _]; exact: d_last.
  + by move=> C /t_diaM c; apply: pmp c h.
  by exists Q; split=> //; apply/IA; apply: XQ; apply: d_empty; apply: d_id.
Qed.

Lemma canon_trans : ik4_model canon.
Proof.
move=> P Q S [R1 R2] [R3 R4]; split=> A h.
  by apply/R3/R1; apply: pmp h; apply: t_mp (t_4 _ A) (t_andE2 _ _ _).
by apply: (@pmp P (Dia (Dia A))); [apply: t_mp (t_4 _ A) (t_andE1 _ _ _)|apply/R2/R4].
Qed.
Lemma canon_refl : rfl -> forall P : canon, mR P P.
Proof.
move=> r P; split=> A; apply: pmp; [apply: t_mp (t_t A r) (t_andE2 _ _ _)|apply: t_mp (t_t A r) (t_andE1 _ _ _)].
Qed.

Lemma canon_complete F : (forall P : canon, forces P F) -> thm F.
Proof.
move=> H; apply: NNPP => n.
have [||P [_ nP]] := @lindenbaum (fun _ => False) (fun C => C = F).
- by split=> [|_ _ -> ->]; exists F => //; split=> //; apply: d_empty; apply: d_id.
- by move=> _ -> /d_empty.
by apply: (nP F) => //; apply/canon_truth.
Qed.
End Lindenbaum.

(** ** Theorem 2.5, for IS4 and for IK4 *)
Theorem hilbert_is4 F : thm_is4 F <-> valid_is4 F.
Proof.
split=> [p M [rf tr0]|H]; first exact: (thm_sound p tr0 (fun _ => rf)).
by apply: canon_complete; apply: H; split; [apply: canon_refl|apply: canon_trans].
Qed.
Theorem hilbert_ik4 F : thm_ik4 F <-> valid_ik4 F.
Proof.
split=> [p M tr0|H]; first by apply: (thm_sound p tr0).
by apply: canon_complete; apply: H; apply: canon_trans.
Qed.

(** ** Theorem 2.16 *)
(** This direction needs no axiom. *)
Theorem hilbert_to_lab F x : thm_is4 F -> prov true [:: Fm x out F].
Proof.
move=> p; apply: (@prov_label _ 0); apply/prov_iff_finite => M [rf tr0].
exact: (thm_sound p tr0 (fun _ => rf)).
Qed.
(** labIS4^s is sound for all birelational models. *)
Theorem prov_valid F x : prov true [:: Fm x out F] -> valid_is4 F.
Proof.
move=> p M [rf tr0] w; apply: (sound_model _ tr0 (fun _ => rf) p) => u A; exact: classic.
Qed.
Theorem hilbert_lab F : thm_is4 F <-> (forall x, prov true [:: Fm x out F]).
Proof.
split=> [p x|/(_ 0)/prov_valid/hilbert_is4 //]; exact: hilbert_to_lab.
Qed.

(** ** The main results, stated for theorems *)
(** Theorem 7.6: the decision is computed by the algorithm. *)
Theorem thm_is4_decidable F : {thm_is4 F} + {~ thm_is4 F}.
Proof.
case: (prov_decidable F) => p; [left|right=> /(hilbert_to_lab 0) //].
exact/hilbert_is4/prov_valid/p.
Defined.
(** Finite model property (Theorem 6.3) *)
Theorem thm_is4_fmp F : ~ thm_is4 F <-> exists M : finmodel, is4_model M /\ exists w : M, ~ @forces M w F.
Proof.
split=> [n|[M [h [w nF]]] /hilbert_is4 p]; last by apply: nF; apply: p.
case: (is4_decision F) => [/prov_valid/hilbert_is4 //|[M [w [h nF]]]]; exists M; split=> //; by exists w.
Qed.

(** Theorem 8.7 *)
Theorem thm_ik4_is4 q F : q \notin atoms F -> thm_ik4 F <-> thm_is4 (Imp (Atom q) (tr q F)).
Proof. by move=> h; rewrite hilbert_ik4 hilbert_is4; apply: ik4_is4. Qed.

(** Theorem 8.8 *)
Theorem thm_ik4_decidable F : {thm_ik4 F} + {~ thm_ik4 F}.
Proof.
have E := thm_ik4_is4 (newlab_notin (atoms F)).
by case: (thm_is4_decidable (ik4_to_is4 F)) => p; [left; apply/E|right=> /E].
Defined.
Theorem thm_ik4_fmp F : ~ thm_ik4 F <-> exists M : finmodel, ik4_model M /\ exists w : M, ~ @forces M w F.
Proof.
split=> [n|[M [h [w nF]]] /hilbert_ik4 p]; last by apply: nF; apply: p.
case: (ik4_decision F) => [/prov_valid/hilbert_is4 p|[M [w [h nF]]]]; last by exists M; split=> //; exists w.
by case: n; apply/(thm_ik4_is4 (newlab_notin (atoms F))).
Qed.

(** Theorem 2.12, for the set version of labIS4 in [LabIS4.v] *)
Theorem hilbert_labIS4 F : thm_is4 F <-> (forall x, lprov [:: Fm x out F]).
Proof. by rewrite hilbert_lab; split=> H x; apply/labIS4_equiv. Qed.

(** Theorem 9.10: labIK4^s is sound and complete for IK4. *)
Theorem hilbert_lab_ik4 F : thm_ik4 F <-> (forall x, prov false [:: Fm x out F]).
Proof.
split=> [p x|/(_ 0) p].
  apply: (@prov_label _ 0); apply/prov_ik4_iff_finite => M tr0; exact: (thm_sound p tr0).
apply/hilbert_ik4 => M tr0; apply: (sound_model _ tr0 _ p) => // w A; exact: classic.
Qed.
