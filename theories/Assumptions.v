(** * The main theorems and the axioms that they depend on

  Everything about the calculi and the algorithms is free of axioms. Only the
  completeness of the Hilbert systems uses excluded middle. *)
From IS4 Require Import Decidability IK4 LabIS4 K4Decidability Examples Hilbert Remark89.

(* closed under the global context *)
Print Assumptions is4_decision.
Print Assumptions prov_iff_finite.
Print Assumptions prov_decidable.
Print Assumptions labIS4_equiv.
Print Assumptions ik4_decision.
Print Assumptions ik4_decidable.
Print Assumptions ik4_search.
Print Assumptions prov_ik4_iff_finite.
Print Assumptions search_vs_translation.
Print Assumptions Kurucz_not_provable.
Print Assumptions hilbert_to_lab.
Print Assumptions rc_forces.
Print Assumptions rc_valid.
Print Assumptions remark_8_9_prov.

(* excluded middle *)
Print Assumptions hilbert_is4.
Print Assumptions hilbert_lab.
Print Assumptions thm_is4_decidable.
Print Assumptions thm_is4_fmp.
Print Assumptions thm_ik4_is4.
Print Assumptions thm_ik4_decidable.
Print Assumptions hilbert_lab_ik4.
Print Assumptions remark_8_9.
