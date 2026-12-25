(** * Main results for labIS4^s (Theorems 5.5, 6.3, 7.5, 7.6) *)
From mathcomp Require Import all_ssreflect.
From IS4 Require Import Syntax Semantics Calculus Algorithm.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** The algorithm: either a proof of [x:F] (output) in labIS4^s, or a finite
  birelational model with a world where [F] does not hold. No axioms. *)
Theorem is4_decision (F : form) :
  prov true [:: Fm 0 out F] +
  {M : finmodel & {w : M | is4_model M /\ ~ @forces M w F}}.
Proof. by case: (decide F) => ?; [right|left]. Defined.

(** The label does not matter. *)
Lemma prov_label r x y F : prov r [:: Fm x out F] -> prov r [:: Fm y out F].
Proof.
by move=> /prov_subst/(_ (fun _ => y)); apply=> i; rewrite /= !inE.
Qed.

(** Forcing in a finite model is decidable, so soundness needs no axiom. *)
Lemma fin_dec (M : finmodel) (w : M) A : @forces M w A \/ ~ @forces M w A.
Proof. by case: (fforcesP w A); [left|right]. Qed.

Lemma sound_model (r : bool) (M : model) x F :
  (forall (w : M) A, forces w A \/ ~ forces w A) -> ik4_model M -> (r -> forall w : M, mR w w) ->
  prov r [:: Fm x out F] -> forall w : M, forces w F.
Proof.
move=> dec tr rf p w; case: (dec w F) => // n; exfalso.
apply: (soundness tr dec rf p (rho := fun _ => w)) => i; by rewrite inE => /eqP->.
Qed.

Theorem sound_finite (M : finmodel) F : is4_model M -> prov true [:: Fm 0 out F] ->
  forall w : M, @forces M w F.
Proof. by move=> [rf tr] p; exact: (@sound_model true (model_of M) 0 F (@fin_dec M) tr (fun _ => rf) p). Qed.

(** Completeness and the finite model property *)
Theorem prov_iff_finite (F : form) : prov true [:: Fm 0 out F] <->
  (forall M : finmodel, is4_model M -> forall w : M, @forces M w F).
Proof.
split=> [p M h w|H]; first exact: sound_finite.
by case: (is4_decision F) => // -[M [w [h n]]]; case: n; apply: H.
Qed.

(** labIS4^s is complete for all birelational models *)
Theorem completeness (F : form) : valid_is4 F -> prov true [:: Fm 0 out F].
Proof. by move=> H; apply/prov_iff_finite => M h w; apply: H. Qed.

(** Provability in labIS4^s is decidable. *)
Theorem prov_decidable (F : form) : {prov true [:: Fm 0 out F]} + {~ prov true [:: Fm 0 out F]}.
Proof.
case: (is4_decision F) => [p|[M [w [h n]]]]; [by left|right=> p]; apply: n; exact: sound_finite.
Defined.
