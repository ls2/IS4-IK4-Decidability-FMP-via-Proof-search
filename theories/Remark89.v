(** * From IK4 to IS4 by reflexive closure (Remark 8.9)

  The translation [rc] replaces every box [Box B] by [B /\ Box B] and every
  diamond [Dia B] by [B \/ Dia B].  Then [A] is a theorem of IS4 iff [rc A] is
  a theorem of IK4.  Only [remark_8_9], the version for the Hilbert systems,
  uses excluded middle; [remark_8_9_prov] is the version for the calculi. *)
From mathcomp Require Import all_ssreflect.
From IS4 Require Import Syntax Semantics Calculus Decidability K4Decidability Hilbert.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Fixpoint rc (A : form) : form :=
  match A with
  | Bot => Bot
  | Atom a => Atom a
  | And A B => And (rc A) (rc B)
  | Or A B => Or (rc A) (rc B)
  | Imp A B => Imp (rc A) (rc B)
  | Box B => And (rc B) (Box (rc B))
  | Dia B => Or (rc B) (Dia (rc B))
  end.

(** ** The reflexive closure of a model *)
Definition Mrefl (M : model) : model.
Proof.
refine (@Model M (fun x y => x = y \/ mR x y) (@mle M) (@mV M) (@mle_refl M) (@mle_trans M) _ _ (@m_mon M)).
- move=> x y z L [<-|r]; first by exists z; split=> //; left.
  by have [u [r' L']] := m_fc L r; exists u; split=> //; right.
- move=> x y z [->|r] L; first by exists z; split=> //; left.
  by have [u [L' r']] := m_bc r L; exists u; split=> //; right.
Defined.

Lemma Mrefl_is4 (M : model) : ik4_model M -> is4_model (Mrefl M).
Proof.
move=> tr; split=> [x|x y z] /=; first by left.
by move=> [->//|xy] [<-|yz]; right=> //; apply: tr xy yz.
Qed.

(** The second statement of the remark: [rc A] is true at a world of [M] iff
  [A] is true at this world after replacing [R] by its reflexive closure. *)
Lemma rc_forces (M : model) A (w : M) : forces w (rc A) <-> @forces (Mrefl M) w A.
Proof.
elim: A w => [|a|A IA B IB|A IA B IB|A IA B IB|A IA|A IA] w //=.
- by rewrite IA IB.
- by rewrite IA IB.
- by split=> H w' L /IA a; apply/IB; apply: H.
- split=> [[a H] w' u L [<-|r]|H].
  + by apply/IA; apply: monotonicity L a.
  + by apply/IA; apply: H r.
  split=> [|w' u L r]; apply/IA; first by apply: (H w w (mle_refl _)); left.
  by apply: (H w' u L); right.
- split=> [[a|[u [r a]]]|[u [[<-|r] a]]].
  + by exists w; split; [left|apply/IA].
  + by exists u; split; [right|apply/IA].
  + by left; apply/IA.
  + by right; exists u; split=> //; apply/IA.
Qed.

(** If [R] is reflexive already, then nothing changes. *)
Lemma rc_refl (M : model) A : (forall x : M, mR x x) -> forall w : M, forces w (rc A) <-> forces w A.
Proof.
move=> rf; elim: A => [|a|A IA B IB|A IA B IB|A IA B IB|A IA|A IA] w //=.
- by rewrite IA IB.
- by rewrite IA IB.
- by split=> H w' L /IA a; apply/IB; apply: H.
- split=> [[_ H] w' u L r|H]; first by apply/IA; apply: H r.
  split=> [|w' u L r]; apply/IA; [exact: H (mle_refl _) (rf w)|exact: H r].
- split=> [[a|[u [r a]]]|[u [r a]]].
  + by exists w; split=> //; apply/IA.
  + by exists u; split=> //; apply/IA.
  + by right; exists u; split=> //; apply/IA.
Qed.

(** ** Validity *)
Theorem rc_valid A : valid_is4 A <-> valid_ik4 (rc A).
Proof.
split=> H M hM w; first by apply/rc_forces; apply: H; apply: Mrefl_is4.
by case: (hM) => rf tr; apply/(rc_refl _ rf); apply: H.
Qed.

(** ** The same for finite models *)
Definition fMrefl (M : finmodel) : finmodel.
Proof.
refine (@FinModel M (fun x y => (x == y) || fR x y) (@fle M) (@fV M) (@fle_refl M) (@fle_trans M) _ _ (@f_mon M)).
- move=> x y z L /orP[/eqP<-|r]; first by exists z; rewrite eqxx.
  by have [u [r' L']] := f_fc L r; exists u; rewrite r' orbT.
- move=> x y z /orP[/eqP->|r] L; first by exists z; rewrite eqxx.
  by have [u [L' r']] := f_bc r L; exists u; rewrite r' orbT.
Defined.

Lemma fMrefl_is4 (M : finmodel) : ik4_model M -> is4_model (fMrefl M).
Proof.
move=> tr; split=> [x|x y z] /=; first by rewrite eqxx.
move=> /orP[/eqP->//|xy] /orP[/eqP<-|yz]; first by rewrite xy orbT.
by rewrite (tr _ _ _ xy yz) orbT.
Qed.

Lemma fMrefl_forces (M : finmodel) A (w : M) :
  @forces (Mrefl M) w A <-> @forces (fMrefl M) w A.
Proof.
have E (x y : M) : @mR (Mrefl M) x y <-> @mR (fMrefl M) x y.
  by split=> /= [[->|->]|/orP[/eqP|]]; rewrite ?eqxx ?orbT //; [left|right].
elim: A w => [|a|A IA B IB|A IA B IB|A IA B IB|A IA|A IA] w //=.
- by rewrite IA IB.
- by rewrite IA IB.
- by split=> H w' L /IA a; apply/IB; apply: H.
- by split=> H w' u L /E r; apply/IA; apply: H L r.
- by split=> -[u [/E r /IA a]]; exists u.
Qed.

(** ** Remark 8.9 *)
(** for the calculi labIS4^s and labIK4^s, without axioms *)
Theorem remark_8_9_prov A : prov true [:: Fm 0 out A] <-> prov false [:: Fm 0 out (rc A)].
Proof.
rewrite prov_iff_finite prov_ik4_iff_finite; split=> H M hM w.
  by apply/rc_forces/fMrefl_forces; apply: H; apply: fMrefl_is4.
by case: (hM) => rf tr; apply/(rc_refl (M := M) _ rf); apply: H.
Qed.

(** for the Hilbert systems *)
Theorem remark_8_9 A : thm_is4 A <-> thm_ik4 (rc A).
Proof. by rewrite hilbert_is4 hilbert_ik4; apply: rc_valid. Qed.
