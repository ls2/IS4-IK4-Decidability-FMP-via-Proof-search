(** * Main results for labIK4^s (Theorem 9.10). No axioms are used. *)
From mathcomp Require Import all_ssreflect.
From IS4 Require Import Syntax Semantics Calculus Decidability IK4 K4Algorithm.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** The direct proof search: a proof of [F] in labIK4^s, or a finite
  IK4-model with a world where [F] does not hold. *)
Theorem ik4_search (F : form) :
  prov false [:: Fm 0 out F] +
  {M : finmodel & {w : M | ik4_model M /\ ~ @forces M w F}}.
Proof. by case: (decide F) => ?; [right|left]. Defined.

Theorem sound_finite_ik4 (M : finmodel) F : ik4_model M -> prov false [:: Fm 0 out F] ->
  forall w : M, @forces M w F.
Proof. by move=> tr p; apply: (@sound_model false (model_of M) 0 F (@fin_dec M) tr _ p). Qed.

(** Soundness, completeness and the finite model property *)
Theorem prov_ik4_iff_finite (F : form) : prov false [:: Fm 0 out F] <->
  (forall M : finmodel, ik4_model M -> forall w : M, @forces M w F).
Proof.
split=> [p M h w|H]; first exact: sound_finite_ik4.
by case: (ik4_search F) => // -[M [w [h n]]]; case: n; apply: H.
Qed.

Theorem completeness_ik4 (F : form) : valid_ik4 F -> prov false [:: Fm 0 out F].
Proof. by move=> H; apply/prov_ik4_iff_finite => M h w; apply: H. Qed.

Theorem prov_ik4_decidable (F : form) :
  {prov false [:: Fm 0 out F]} + {~ prov false [:: Fm 0 out F]}.
Proof.
case: (ik4_search F) => [p|[M [w [h n]]]]; [by left|right=> p]; apply: n; exact: sound_finite_ik4.
Defined.

(** The two decision procedures for IK4 agree. *)
Theorem search_vs_translation (F : form) :
  prov false [:: Fm 0 out F] <-> prov true [:: Fm 0 out (ik4_to_is4 F)].
Proof. by rewrite prov_ik4_iff_finite ik4_fmp. Qed.
