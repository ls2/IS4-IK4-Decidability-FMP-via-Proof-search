(** * Birelational models (Section 2.1) *)
From mathcomp Require Import all_ssreflect.
From IS4 Require Import Syntax.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** Definitions 2.1 and 2.2.  The relation [mR] is not required to be reflexive
  or transitive here; see [is4_model] and [ik4_model]. *)
Record model := Model {
  mW :> Type;
  mR : mW -> mW -> Prop;
  mle : mW -> mW -> Prop;
  mV : mW -> nat -> Prop;
  mle_refl : forall x, mle x x;
  mle_trans : forall x y z, mle x y -> mle y z -> mle x z;
  m_fc : forall x y z, mle x z -> mR x y -> exists u, mR z u /\ mle y u;
  m_bc : forall x y z, mR x y -> mle y z -> exists u, mle x u /\ mR u z;
  m_mon : forall x y a, mle x y -> mV x a -> mV y a
}.

Definition ik4_model (M : model) := forall x y z : M, mR x y -> mR y z -> mR x z.
Definition is4_model (M : model) := (forall x : M, mR x x) /\ ik4_model M.

Fixpoint forces (M : model) (w : M) (A : form) : Prop :=
  match A with
  | Bot => False
  | Atom a => mV w a
  | And A B => forces w A /\ forces w B
  | Or A B => forces w A \/ forces w B
  | Imp A B => forall w', mle w w' -> forces w' A -> forces w' B
  | Box A => forall w' u, mle w w' -> mR w' u -> forces u A
  | Dia A => exists u, mR w u /\ forces u A
  end.

(** Proposition 2.3 *)
Proposition monotonicity (M : model) (w w' : M) A :
  mle w w' -> forces w A -> forces w' A.
Proof.
elim: A w w' => [|a|A IA B IB|A IA B IB|A IA B IB|A IA|A IA] w w' L //=.
- exact: m_mon.
- by case=> /(IA _ _ L) ? /(IB _ _ L).
- by case=> [/(IA _ _ L)|/(IB _ _ L)]; [left|right].
- by move=> H v /(mle_trans L); apply: H.
- by move=> H v u /(mle_trans L); apply: H.
- case=> u [Ru /IA H]; have [v [Rv Lv]] := m_fc L Ru; exists v; split=> //; exact: H.
Qed.

(** Definition 2.4, for the two classes of models we are interested in. *)
Definition valid_is4 A := forall M : model, is4_model M -> forall w : M, forces w A.
Definition valid_ik4 A := forall M : model, ik4_model M -> forall w : M, forces w A.

(** Finite models are given by a finite type of worlds and Boolean relations,
  so that everything about them is decidable. *)
Record finmodel := FinModel {
  fW :> finType;
  fR : rel fW;
  fle : rel fW;
  fV : fW -> nat -> bool;
  fle_refl : forall x, fle x x;
  fle_trans : forall x y z, fle x y -> fle y z -> fle x z;
  f_fc : forall x y z, fle x z -> fR x y -> exists u, fR z u /\ fle y u;
  f_bc : forall x y z, fR x y -> fle y z -> exists u, fle x u /\ fR u z;
  f_mon : forall x y a, fle x y -> fV x a -> fV y a
}.

Definition model_of (M : finmodel) : model :=
  @Model M (@fR M) (@fle M) (@fV M) (@fle_refl M) (@fle_trans M) (@f_fc M) (@f_bc M) (@f_mon M).
Coercion model_of : finmodel >-> model.

(** In a finite model, forcing is decidable. *)
Fixpoint fforces (M : finmodel) (w : M) (A : form) : bool :=
  match A with
  | Bot => false
  | Atom a => fV w a
  | And A B => fforces w A && fforces w B
  | Or A B => fforces w A || fforces w B
  | Imp A B => [forall w' : M, fle w w' ==> fforces w' A ==> fforces w' B]
  | Box A => [forall w' : M, forall u : M, fle w w' ==> fR w' u ==> fforces u A]
  | Dia A => [exists u : M, fR w u && fforces u A]
  end.

Lemma fforcesP (M : finmodel) (w : M) A : reflect (@forces (model_of M) w A) (fforces w A).
Proof.
elim: A w => [|a|A IA B IB|A IA B IB|A IA B IB|A IA|A IA] w /=.
- exact: ReflectF.
- exact: idP.
- by apply: (iffP andP) => -[/IA ? /IB ?].
- by apply: (iffP orP) => -[/IA ?|/IB ?]; [left|right|left|right].
- apply: (iffP forallP) => H v; first by move=> L /IA h; move: (H v); rewrite L h => /IB.
  by apply/implyP=> L; apply/implyP=> /IA /(H _ L) /IB.
- apply: (iffP forallP) => H v.
    by move=> u L Ru; have /forallP/(_ u) := H v; rewrite L Ru => /IA.
  by apply/forallP=> u; apply/implyP=> L; apply/implyP=> /(H _ _ L) /IA.
- apply: (iffP existsP) => -[u]; first by case/andP=> ? /IA; exists u.
  by case=> ? /IA ?; exists u; apply/andP.
Qed.
