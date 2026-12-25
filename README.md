# IS4 and IK4 are decidable: Rocq formalization

A formalization of "A decision procedure for intuitionistic modal logic IS4 (and IK4)" by Girlando, Kuznets, Marin and Straßburger. All numbers refer to the version of the paper of 25 December 2026.

There is no `Admitted` and no declared axiom. The results about the calculi and the two algorithms (termination, soundness, completeness, finite model property) depend on no axiom. Only the completeness of the Hilbert systems uses excluded middle, through `Classical_Prop.classic` in `Hilbert.v`. `Assumptions.v` prints this for each main theorem.

## Build

Checked with Rocq 9.0.1 and MathComp 2.5.0 (ssreflect only).

    rocq makefile -f _CoqProject -o Makefile
    make -j4

## Main theorems

| Paper | Rocq | File |
|---|---|---|
| Algorithm 3.31 stops for every F with a proof or a finite countermodel (Theorems 5.5, 6.3, 7.5) | `is4_decision` | Decidability |
| Soundness, completeness, finite model property of labIS4^s | `prov_iff_finite`, `completeness` | Decidability |
| Theorem 7.6, IS4 is decidable | `prov_decidable`, `thm_is4_decidable`, `thm_is4_fmp` | Decidability, Hilbert |
| Theorem 2.5, 8.1 (Hilbert systems and birelational models) | `hilbert_is4`, `hilbert_ik4` | Hilbert |
| Theorem 2.12, 2.16 | `hilbert_labIS4`, `hilbert_lab` | Hilbert |
| Theorem 8.7, 8.8 (IK4 by translation) | `thm_ik4_is4`, `thm_ik4_decidable`, `thm_ik4_fmp`; without axioms `ik4_decision`, `ik4_fmp`, `ik4_decidable` | Hilbert, IK4 |
| Remark 8.9 (IS4 by translation into IK4) | `remark_8_9`; without axioms `remark_8_9_prov`, `rc_valid`; second sentence `rc_forces` | Remark89 |
| Theorem 9.10 (direct search for IK4) | `ik4_search`, `prov_ik4_iff_finite`, `hilbert_lab_ik4` | K4Decidability, Hilbert |
| The two procedures for IK4 agree (not stated in the paper) | `search_vs_translation` | K4Decidability |

## Correspondence, section by section

| Paper | Rocq | File |
|---|---|---|
| 2.1 formulas, models, Proposition 2.3 | `form`, `model`, `forces`, `monotonicity` | Syntax, Semantics |
| Figure 2, Lemma 2.11, Lemma 7.1 | `prov`, `prov_weak`, `prov_ax` | Calculus |
| Lemmas 2.14, 2.15 | `box_copy`, `dia_copy`, `labIS4_equiv` | LabIS4 |
| Definitions 2.18 to 2.22, Theorem 2.23 | `seq_model`, `happy`, `happy_truth` | Countermodel |
| Section 2.5, Propositions 2.29 to 2.37 | `layer_unique`, `fbc`, `lle_*`, `topmost_*`, `cR_order`, `cle_order` | SeqLayers |
| Definition 3.1 (one layer), 3.4, Lemma 3.7 | `nice`, `semisat`, `semisat_min` | Layers |
| Lemma 3.5 | `semisat_prov` | Sound |
| Constructions 3.9 to 3.11, Lemma 3.15, Definition 3.17 | `topB`, `topI`, `nice_top`, `serves_top`, `prems` | Premises |
| Definitions 3.19 to 3.24, Lemmas 3.22, 3.23, 3.25 | `hom`, `blocked`, `leP`, `leP_R`, `copy_ss`, `copy_open`, `fold_ex` | Layers, Loops |
| Algorithm 3.26, Lemmas 5.1, 5.2 | `ccd_iso`, `folded_size`, `saturate` | Finite |
| Construction 3.27, Definition 3.28, Lemma 7.4, bound (10) | `unf`, `learn`, `unfolding`, `learn_bound` | Unfold |
| Definition 3.29, Proposition 3.30 | `simb`, `sim_lifting` | Countermodel |
| Lemma 3.32, Lemma 5.3 | `inv`, `prune_inv`, `extend` | Algorithm |
| Lemma 5.4 | `kruskal`, `kruskal_seq` | Kruskal |
| Construction 6.1, Lemma 6.2 | `cmodel`, `cmodel_truth`, `countermodel` | Countermodel |
| Lemmas 7.2, 7.3 | `transfer`, `dead_prov` | Sound |
| 8.2 to 8.6 | `tr`, `Mq`, `translation`, `Mhat`, `Mhat_is4`, `Mhat_forces` | IK4 |
| Remark 8.9 | `rc` (translation), `Mrefl` (reflexive closure), `Mrefl_is4`, `rc_forces` | Remark89 |
| Lemmas 9.5, 9.6, 9.8, 9.9 | `leP_R`, `leP_trans`, `copy_open`, `unfolding`, `folded_size` | K4Loops, K4Unfold, K4Finite |
| Kruskal for irreflexive layers | `kruskal` | K4Kruskal |
| Examples 2.6, 3.14, 3.35, 3.36, 9.2, Figure 3, Kurucz's formula | see file | Examples |

The files `K4X.v` are the IK4 versions of `X.v`.

## Where the formalization differs from the paper

1. **≤ between layers.** The search does not store the ≤-atoms between layers. It keeps the tree of layers, and an output formula counts as happy if some relation that satisfies (mon), (fc) and (bc) connects its layer to one that serves it. The countermodel takes x ≤ y iff some such relation connects x and y. It is a finite countermodel, but its ≤ can be larger than in the model of G* in Construction 6.1.
2. **Order of the search.** The paper picks any unhappy formula. Here they are treated depth first. After a dead end during layer saturation, the unfinished layer is dropped at once.
3. **Kruskal's Theorem.** Homomorphisms need not be injective, so a weaker statement suffices. It is proved directly, constructively, as well-foundedness of the learning process. The version with infinite sequences for IS4 is `kruskal_seq`.
4. **labIS4** is formalized on sets, as in Lemma 2.15, not on multisets as in reference [10]. The admissibility of mon, which the paper takes from [10], is proved here (`mon_adm`).
5. **Theorems 2.5, 2.12 and 8.1** are citations in the paper. Here they are proved: 2.5 and 8.1 by a canonical model, 2.12 from 2.16.
6. **Lemma 2.11** is proved as admissibility of weakening. The preservation of height is not formalized, and is not used.

## Not covered

- The step-by-step runs of the algorithm in the figures and tables. The formulas in them are only shown to be provable or not provable.
- An efficient program. The decision functions are defined in Rocq, but they are not meant to be run there.
