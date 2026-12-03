import StationaryHarmonic
import StationaryHarmonic.Homogenization
import StationaryHarmonic.Lattice
import StationaryHarmonic.Planarity
import StationaryHarmonic.Elliptic

/-!
# Axiom report

`#print axioms` for every statement listed in `CORRESPONDENCE.md` and for the main statements of
the files they use: the polynomial and determinant tools of `StationaryHarmonic/` and `LSA/`, the
statements of `Homogenization/`, `Lattice/` and `Planarity/`, Section 5 (`Elliptic/`) and the
extensions of Section 1.6. Each report must list exactly `propext`, `Classical.choice` and
`Quot.sound`; `scripts/check_axioms.py` fails on any other axiom, on `sorryAx`, and on a missing,
unexpected or repeated report.

This module is not imported by the library root, because a `#print axioms` command runs again
whenever the module that contains it is rebuilt. To reproduce the reports:

```
lake env lean StationaryHarmonic/Meta/AxiomsAudit.lean > axioms.log
python3 scripts/check_axioms.py axioms.log
```
-/

-- Determinants of periodic networks (`Determinant.lean`)
#print axioms StationaryHarmonic.Network.D_apply_eq_zero
#print axioms StationaryHarmonic.Network.D_isSymm
#print axioms StationaryHarmonic.Network.D_symbol_zero
-- Polynomial multipliers (`Mask.lean`, `PolyDeg.lean`)
#print axioms StationaryHarmonic.mask_exists
#print axioms StationaryHarmonic.apply_pow_mul_eq_zero
-- Large-scale analyticity and the Remez inequality (`LSA/`)
#print axioms StationaryHarmonic.LSA.lemma_2_1
#print axioms StationaryHarmonic.LSA.cauchyBinet
#print axioms StationaryHarmonic.LSA.energy_bound
#print axioms StationaryHarmonic.LSA.caccioppoli
#print axioms StationaryHarmonic.LSA.norm_pow_le
#print axioms StationaryHarmonic.LSA.estimate_3_3
#print axioms StationaryHarmonic.LSA.pointwise_bound
#print axioms StationaryHarmonic.LSA.diff_bound
#print axioms StationaryHarmonic.LSA.newton
#print axioms StationaryHarmonic.LSA.analyticity
#print axioms StationaryHarmonic.LSA.card_sign_changes_le
#print axioms StationaryHarmonic.LSA.remez
#print axioms StationaryHarmonic.LSA.remez_discrete
#print axioms StationaryHarmonic.LSA.isPolyDeg_eval
#print axioms StationaryHarmonic.LSA.exists_vanishing_poly
#print axioms StationaryHarmonic.LSA.few_small_values
#print axioms StationaryHarmonic.LSA.few_small_sites
#print axioms StationaryHarmonic.LSA.steps_2_to_4
#print axioms StationaryHarmonic.LSA.crossing_prob_zero
#print axioms StationaryHarmonic.LSA.stationary_const
#print axioms StationaryHarmonic.LSA.harmonic_const_of_irreducible
#print axioms StationaryHarmonic.LSA.orbitTransition_irreducible
#print axioms StationaryHarmonic.LSA.caccioppoli_real
-- `Homogenization/`, by file
-- Homogenization/Analyticity.lean
#print axioms StationaryHarmonic.Homogenization.taylorPoly_totalDegree
#print axioms StationaryHarmonic.Homogenization.taylor_diff_zero
#print axioms StationaryHarmonic.Homogenization.taylor_remainder
#print axioms StationaryHarmonic.Homogenization.eq_2_2_of_interior
#print axioms StationaryHarmonic.Homogenization.lemma_2_1_of_interior
#print axioms StationaryHarmonic.Homogenization.eq_2_2
#print axioms StationaryHarmonic.Homogenization.lemma_2_1
#print axioms StationaryHarmonic.Homogenization.weak_growth
-- Homogenization/Construction.lean
#print axioms StationaryHarmonic.Homogenization.mu_add_inv
#print axioms StationaryHarmonic.Homogenization.plane_harmonic
#print axioms StationaryHarmonic.Homogenization.construction_exponent
#print axioms StationaryHarmonic.Homogenization.eq_6_5
#print axioms StationaryHarmonic.Homogenization.construction_eq_6_4
#print axioms StationaryHarmonic.Homogenization.construction_shift
-- Homogenization/Correction.lean
#print axioms StationaryHarmonic.Homogenization.lemma_6_6
-- Homogenization/Correctors.lean
#print axioms StationaryHarmonic.Homogenization.joint_stationary_reduction
#print axioms StationaryHarmonic.Homogenization.corrector
#print axioms StationaryHarmonic.Homogenization.sublinear_upgrade
#print axioms StationaryHarmonic.Homogenization.eq_6_3
-- Homogenization/Defs.lean
#print axioms StationaryHarmonic.Homogenization.exists_maxDir
-- Homogenization/Edges.lean
#print axioms StationaryHarmonic.Homogenization.exists_dir_of_allEdgesIn
#print axioms StationaryHarmonic.Homogenization.theorem_1_2_edges
#print axioms StationaryHarmonic.Homogenization.theorem_1_3_edges
-- Homogenization/FaceGraph.lean
#print axioms StationaryHarmonic.Homogenization.face_graph_three_connected
#print axioms StationaryHarmonic.Homogenization.face_graph_no_K33
-- Homogenization/Growth.lean
#print axioms StationaryHarmonic.Homogenization.lemma_4_1
#print axioms StationaryHarmonic.Homogenization.eq_4_1
#print axioms StationaryHarmonic.Homogenization.vanishing_poly
#print axioms StationaryHarmonic.Homogenization.few_small_F
#print axioms StationaryHarmonic.Homogenization.growth_of_approx
#print axioms StationaryHarmonic.Homogenization.theorem_1_2
-- Homogenization/Harnack.lean
#print axioms StationaryHarmonic.Homogenization.delmotte_harnack
#print axioms StationaryHarmonic.Homogenization.delmotte_6_2
-- Homogenization/Interior.lean
#print axioms StationaryHarmonic.Homogenization.lapOp_apply
#print axioms StationaryHarmonic.Homogenization.condLap_one
#print axioms StationaryHarmonic.Homogenization.bdcky_prop_12
#print axioms StationaryHarmonic.Homogenization.abs_subsolution
#print axioms StationaryHarmonic.Homogenization.pow_subsolution
#print axioms StationaryHarmonic.Homogenization.sobolev_box
#print axioms StationaryHarmonic.Homogenization.caccioppoli_subsolution
#print axioms StationaryHarmonic.Homogenization.moser_step
#print axioms StationaryHarmonic.Homogenization.delmotte_5_3
#print axioms StationaryHarmonic.Homogenization.eq_2_1_caccioppoli
#print axioms StationaryHarmonic.Homogenization.eq_2_1_linfty
#print axioms StationaryHarmonic.Homogenization.eq_2_1
-- Homogenization/Lattice.lean
#print axioms StationaryHarmonic.Homogenization.deduction
#print axioms StationaryHarmonic.Homogenization.theorem_1_1
-- Homogenization/Periodic.lean
#print axioms StationaryHarmonic.Homogenization.lemma_5_1
#print axioms StationaryHarmonic.Homogenization.symbolBound_lift_add
#print axioms StationaryHarmonic.Homogenization.interior_periodic
#print axioms StationaryHarmonic.Homogenization.cheb_S_harmonic
#print axioms StationaryHarmonic.Homogenization.cheb_contraction_S
#print axioms StationaryHarmonic.Homogenization.extension_bound_S
#print axioms StationaryHarmonic.Homogenization.lemma_3_1_S
#print axioms StationaryHarmonic.Homogenization.theorem_1_3
#print axioms StationaryHarmonic.Homogenization.corollary_1_4
-- Homogenization/Planar.lean
#print axioms StationaryHarmonic.Homogenization.lemma_6_1_count
#print axioms StationaryHarmonic.Homogenization.lemma_6_1_stationary
-- Homogenization/Products.lean
#print axioms StationaryHarmonic.Homogenization.eq_3_1
#print axioms StationaryHarmonic.Homogenization.chebExt_zero
#print axioms StationaryHarmonic.Homogenization.eq_3_2
#print axioms StationaryHarmonic.Homogenization.chebExt_harmonic
#print axioms StationaryHarmonic.Homogenization.cheb_degree
#print axioms StationaryHarmonic.Homogenization.cheb_contraction
#print axioms StationaryHarmonic.Homogenization.cheb_truncation
#print axioms StationaryHarmonic.Homogenization.slice_bound
#print axioms StationaryHarmonic.Homogenization.eq_3_3
#print axioms StationaryHarmonic.Homogenization.lemma_3_1
-- Homogenization/Operators.lean
#print axioms StationaryHarmonic.Homogenization.pow_apply_mul_eq_zero
#print axioms StationaryHarmonic.Homogenization.theorem_1_2_laplacian_powers
#print axioms StationaryHarmonic.Homogenization.theorem_1_1_laplacian_powers
#print axioms StationaryHarmonic.Homogenization.symbol_bound_mul
#print axioms StationaryHarmonic.Homogenization.theorem_1_2_operator
-- Homogenization/Stationary.lean
#print axioms StationaryHarmonic.Homogenization.symbol_criterion
#print axioms StationaryHarmonic.Homogenization.symbol_criterion_example
#print axioms StationaryHarmonic.Homogenization.symbol_criterion_compactness
#print axioms StationaryHarmonic.Homogenization.symbol_criterion_growth
#print axioms StationaryHarmonic.Homogenization.markov_chain_det
#print axioms StationaryHarmonic.Homogenization.corollary_1_4_markov
#print axioms StationaryHarmonic.Homogenization.deterministic_shift_eq
#print axioms StationaryHarmonic.Homogenization.theorem_1_5_deterministic
#print axioms StationaryHarmonic.Homogenization.theorem_1_5_independent
-- Homogenization/SquareLattice.lean
#print axioms StationaryHarmonic.Homogenization.recurrence_liouville
#print axioms StationaryHarmonic.Homogenization.lemma_6_2_det
#print axioms StationaryHarmonic.Homogenization.lemma_6_2
#print axioms StationaryHarmonic.Homogenization.lemma_6_3_det
#print axioms StationaryHarmonic.Homogenization.lemma_6_3
#print axioms StationaryHarmonic.Homogenization.lemma_6_4
#print axioms StationaryHarmonic.Homogenization.theorem_1_5_a_corrector
-- Homogenization/Counterexample.lean
#print axioms StationaryHarmonic.Homogenization.haar2_add_int
#print axioms StationaryHarmonic.Homogenization.construction_ae
#print axioms StationaryHarmonic.Homogenization.P3_shift
#print axioms StationaryHarmonic.Homogenization.theorem_1_5_ii_three
#print axioms StationaryHarmonic.Homogenization.extend_dim
#print axioms StationaryHarmonic.Homogenization.theorem_1_6_construction
-- Homogenization/ThomeeWestergren.lean
#print axioms StationaryHarmonic.Homogenization.thomeeWestergren
#print axioms StationaryHarmonic.Homogenization.lemma_2_1_tw
-- `Lattice/`: Sections 1–4 and Appendix A, another proof of Theorem 1.5(a), the construction of
-- Theorem 1.6
-- Lattice/Analyticity.lean: Section 2: Lemmas 2.1, 2.2, (2.1), (2.2), Steps 1–3
#print axioms StationaryHarmonic.Lattice.lapN_apply
#print axioms StationaryHarmonic.Lattice.lemma_2_1
#print axioms StationaryHarmonic.Lattice.chebExt_eq
#print axioms StationaryHarmonic.Lattice.phi_poly
#print axioms StationaryHarmonic.Lattice.phi_contraction
#print axioms StationaryHarmonic.Lattice.phi_remez
#print axioms StationaryHarmonic.Lattice.eq_2_2
#print axioms StationaryHarmonic.Lattice.step_3_approx
#print axioms StationaryHarmonic.Lattice.lemma_2_2
#print axioms StationaryHarmonic.Lattice.eq_2_2_avg
#print axioms StationaryHarmonic.Lattice.lemma_2_2_avg
-- Lattice/Growth.lean: Theorems 1.1, 1.2; Section 3: Lemma 3.1, (3.1), (3.2), Steps 1–2
#print axioms StationaryHarmonic.Lattice.lemma_3_1
#print axioms StationaryHarmonic.Lattice.growth_step_1
#print axioms StationaryHarmonic.Lattice.growth_step_2
#print axioms StationaryHarmonic.Lattice.growth_of_approx
#print axioms StationaryHarmonic.Lattice.theorem_1_2
#print axioms StationaryHarmonic.Lattice.deduction_edges
#print axioms StationaryHarmonic.Lattice.theorem_1_1
-- Lattice/Coercive.lean: Section 4: Lemma 4.1, (4.1), Steps 1–3
#print axioms StationaryHarmonic.Lattice.eq_4_1
#print axioms StationaryHarmonic.Lattice.pairing_crsf
#print axioms StationaryHarmonic.Lattice.D_selfAdjoint
#print axioms StationaryHarmonic.Lattice.cycle_bound
#print axioms StationaryHarmonic.Lattice.closed_walk_cycles
#print axioms StationaryHarmonic.Lattice.energy_identity
#print axioms StationaryHarmonic.Lattice.lemma_4_1_step_1
#print axioms StationaryHarmonic.Lattice.lemma_4_1_step_2
#print axioms StationaryHarmonic.Lattice.fhat_transl
#print axioms StationaryHarmonic.Lattice.fhat_D
#print axioms StationaryHarmonic.Lattice.parseval_torus
#print axioms StationaryHarmonic.Lattice.lemma_4_1_step_3
#print axioms StationaryHarmonic.Lattice.lemma_4_1
-- Lattice/ExtraDim.lean: Section 4: Lemma 4.2, Steps 1–3
#print axioms StationaryHarmonic.Lattice.neg_lap_pairing
#print axioms StationaryHarmonic.Lattice.extraL_nonneg
#print axioms StationaryHarmonic.Lattice.extraM_bounds
#print axioms StationaryHarmonic.Lattice.extQ_zero
#print axioms StationaryHarmonic.Lattice.extra_step_1
#print axioms StationaryHarmonic.Lattice.extra_step_2_harmonic
#print axioms StationaryHarmonic.Lattice.extra_step_2_bound
#print axioms StationaryHarmonic.Lattice.lemma_4_2_of_coercive
#print axioms StationaryHarmonic.Lattice.lemma_4_2
-- Lattice/Periodic.lean: Theorem 1.3, Corollary 1.4
#print axioms StationaryHarmonic.Lattice.theorem_1_3
#print axioms StationaryHarmonic.Lattice.corollary_1_4
-- Lattice/Signs.lean: another proof of Theorem 1.5(a): signs
#print axioms StationaryHarmonic.Lattice.score4_eq
#print axioms StationaryHarmonic.Lattice.scoreSite_nonneg
#print axioms StationaryHarmonic.Lattice.scoreFace_nonneg
#print axioms StationaryHarmonic.Lattice.scoreSite_of_alt
#print axioms StationaryHarmonic.Lattice.scoreFace_of_alt
#print axioms StationaryHarmonic.Lattice.score_sum_le
#print axioms StationaryHarmonic.Lattice.lemma_5_1_count
#print axioms StationaryHarmonic.Lattice.lemma_5_1_stationary
-- Lattice/Superlevel.lean: another proof of Theorem 1.5(a): superlevel sets
#print axioms StationaryHarmonic.Lattice.lemma_5_2
#print axioms StationaryHarmonic.Lattice.superlevel_linear_bound
#print axioms StationaryHarmonic.Lattice.superlevel_step_1
#print axioms StationaryHarmonic.Lattice.superlevel_step_2
#print axioms StationaryHarmonic.Lattice.superlevel_step_3
#print axioms StationaryHarmonic.Lattice.lemma_5_3_det
#print axioms StationaryHarmonic.Lattice.lemma_5_3
-- Lattice/Polygon.lean: another proof of Theorem 1.5(a): polygons
#print axioms StationaryHarmonic.Lattice.polygon_step_1
#print axioms StationaryHarmonic.Lattice.polygon_step_2
#print axioms StationaryHarmonic.Lattice.polygon_step_2_sets
#print axioms StationaryHarmonic.Lattice.lemma_5_4_det
#print axioms StationaryHarmonic.Lattice.lemma_5_4
-- Lattice/Affine.lean: another proof of Theorem 1.5(a): the affine relation, the theorem
#print axioms StationaryHarmonic.Lattice.no_alt_of_rat
#print axioms StationaryHarmonic.Lattice.no_alt_ae
#print axioms StationaryHarmonic.Lattice.affine_step_1
#print axioms StationaryHarmonic.Lattice.affine_step_2
#print axioms StationaryHarmonic.Lattice.lemma_5_5
#print axioms StationaryHarmonic.Lattice.theorem_1_5_step_2
#print axioms StationaryHarmonic.Lattice.theorem_1_5_a_polygons
-- Lattice/Correction.lean: Lemma 5.3
#print axioms StationaryHarmonic.Lattice.parent_parent_ne
#print axioms StationaryHarmonic.Lattice.card_children_le
#print axioms StationaryHarmonic.Lattice.corrJ_eq
#print axioms StationaryHarmonic.Lattice.corrJ_bound
#print axioms StationaryHarmonic.Lattice.corrCond_bound
#print axioms StationaryHarmonic.Lattice.corrCond_harmonic
#print axioms StationaryHarmonic.Lattice.corrCond_shift
#print axioms StationaryHarmonic.Lattice.corrCond_measurable
#print axioms StationaryHarmonic.Lattice.lemma_5_6
-- Lattice/Levels.lean: the construction of Theorem 1.6
#print axioms StationaryHarmonic.Lattice.marked_zero
#print axioms StationaryHarmonic.Lattice.hasTop_ae
#print axioms StationaryHarmonic.Lattice.mem_piece
#print axioms StationaryHarmonic.Lattice.piece_coord_bound
#print axioms StationaryHarmonic.Lattice.hLev_bounds
#print axioms StationaryHarmonic.Lattice.one_le_abs_hLev
#print axioms StationaryHarmonic.Lattice.eq_5_5
#print axioms StationaryHarmonic.Lattice.hLev_shift
#print axioms StationaryHarmonic.Lattice.PU_shiftU
#print axioms StationaryHarmonic.Lattice.hLev_measurable
#print axioms StationaryHarmonic.Lattice.hLev_stationary
-- Lattice/Theorem16.lean: the construction of Theorem 1.6; Theorem 1.6
#print axioms StationaryHarmonic.Lattice.levels_step_3
#print axioms StationaryHarmonic.Lattice.levels_step_4
#print axioms StationaryHarmonic.Lattice.theorem_1_6_three
#print axioms StationaryHarmonic.Lattice.theorem_1_6
-- Lattice/Appendix.lean: Appendix A: Lemma A.1, (A.1)
#print axioms StationaryHarmonic.Lattice.eq_A_1
#print axioms StationaryHarmonic.Lattice.lemma_A_1
-- `Planarity/`: the Jordan curve theorem, Euler's formula, another proof of Theorem 1.5(a)
-- Planarity/Jordan.lean: the Jordan curve theorem
#print axioms StationaryHarmonic.Planarity.jordan_faces
-- Planarity/Euler.lean: Euler's formula for the contracted graph (Lemma 5.1, Step 1)
#print axioms StationaryHarmonic.Planarity.planar_bipartite_bound
-- Planarity/LevelSets.lean: connected level sets
#print axioms StationaryHarmonic.Planarity.liouville_subharmonic
#print axioms StationaryHarmonic.Planarity.lemma_5_1_step_1
#print axioms StationaryHarmonic.Planarity.lemma_5_1_step_2_count
#print axioms StationaryHarmonic.Planarity.lemma_5_1_step_2_prob
#print axioms StationaryHarmonic.Planarity.lemma_5_1_step_2
#print axioms StationaryHarmonic.Planarity.lemma_5_1_step_3
#print axioms StationaryHarmonic.Planarity.lemma_5_1
-- Planarity/Rectangles.lean: rectangles
#print axioms StationaryHarmonic.Planarity.lemma_5_2_dual
#print axioms StationaryHarmonic.Planarity.dual_balanced
#print axioms StationaryHarmonic.Planarity.rect_vertical
#print axioms StationaryHarmonic.Planarity.lemma_5_2_det
#print axioms StationaryHarmonic.Planarity.lemma_5_2
-- Planarity/Theorem15.lean, Planarity/Theorem15Geom.lean: Theorem 1.5(a) through rectangles
#print axioms StationaryHarmonic.Planarity.theorem_1_5_reduction
#print axioms StationaryHarmonic.Planarity.theorem_1_5_normalization
#print axioms StationaryHarmonic.Planarity.marked_separation
#print axioms StationaryHarmonic.Planarity.theorem_1_5_step_1
#print axioms StationaryHarmonic.Planarity.theorem_1_5_step_2
#print axioms StationaryHarmonic.Planarity.theorem_1_5_step_3
#print axioms StationaryHarmonic.Planarity.theorem_1_5_contradiction
#print axioms StationaryHarmonic.Planarity.theorem_1_5_a_rectangles
-- Planarity/Higher.lean: Section 5.3 (restated in Elliptic/Higher.lean)
#print axioms StationaryHarmonic.Planarity.lemma_5_3_step_1
#print axioms StationaryHarmonic.Planarity.lemma_5_3_step_2
#print axioms StationaryHarmonic.Planarity.lemma_5_3
#print axioms StationaryHarmonic.Planarity.eq_5_3
#print axioms StationaryHarmonic.Planarity.theorem_1_6_item_a
#print axioms StationaryHarmonic.Planarity.eq_5_4
#print axioms StationaryHarmonic.Planarity.theorem_1_6_stationary
#print axioms StationaryHarmonic.Planarity.theorem_1_6_step_1
#print axioms StationaryHarmonic.Planarity.eq_5_5
#print axioms StationaryHarmonic.Planarity.theorem_1_6_step_2
#print axioms StationaryHarmonic.Planarity.theorem_1_6_step_3
#print axioms StationaryHarmonic.Planarity.theorem_1_6_three
#print axioms StationaryHarmonic.Planarity.theorem_1_6
-- Extensions of Section 1.6: nonplanar Cayley graphs
#print axioms StationaryHarmonic.Lattice.theorem_1_5_fails_nonplanar
-- Planar periodic graphs: the extension as stated, the reduction, and the main steps
-- (Lattice/PlanarMultigraph, Lattice/PlanarPeriodic*, Lattice/PlanarReduction*)
#print axioms StationaryHarmonic.Lattice.theorem_1_5_planar_multigraph
#print axioms StationaryHarmonic.Lattice.theorem_1_5_planar_multigraph_total
#print axioms StationaryHarmonic.Lattice.theorem_1_5_planar_embedded
#print axioms StationaryHarmonic.Lattice.periodicPlaneGraph_of_embedding
#print axioms StationaryHarmonic.Lattice.theorem_1_5_planar
#print axioms StationaryHarmonic.Lattice.PlanarPeriodic.planar_joint_reduction
#print axioms StationaryHarmonic.Lattice.PlanarPeriodic.planar_step_2
#print axioms StationaryHarmonic.Lattice.PlanarPeriodic.planar_affine
#print axioms StationaryHarmonic.Lattice.PlanarPeriodic.planar_harmonic_coordinates
#print axioms StationaryHarmonic.Lattice.PlanarPeriodic.RotationSystem.genus0_of_separatesCycles
#print axioms StationaryHarmonic.Lattice.PlanarPeriodic.no_K33_subdivision
#print axioms StationaryHarmonic.Lattice.PlanarPeriodic.no_K33_face
#print axioms StationaryHarmonic.Lattice.PlanarPeriodic.menger_three
#print axioms StationaryHarmonic.Lattice.PlanarPeriodic.drawingRotation_separatesCycles
#print axioms StationaryHarmonic.Lattice.PlanarPeriodic.drawingRotation_faceLength
#print axioms StationaryHarmonic.Lattice.PlanarPeriodic.core_reduction
#print axioms StationaryHarmonic.Lattice.PlanarPeriodic.reduced_superlevel
#print axioms StationaryHarmonic.Lattice.PlanarPeriodic.reduced_noncollinear
#print axioms StationaryHarmonic.Lattice.PlanarPeriodic.reduced_no_alt
#print axioms StationaryHarmonic.Lattice.PlanarPeriodic.reduced_polygon
#print axioms StationaryHarmonic.Lattice.PlanarPeriodic.reduced_propagate
#print axioms StationaryHarmonic.Lattice.PlanarPeriodic.reduced_affine

-- Section 5: StationaryHarmonic/Elliptic/
-- Elliptic/Walk.lean: the stopped random walk
#print axioms StationaryHarmonic.Elliptic.condSum_pos
#print axioms StationaryHarmonic.Elliptic.walkMean_eq_iff
#print axioms StationaryHarmonic.Elliptic.stopProb_mem_Icc
#print axioms StationaryHarmonic.Elliptic.stopProb_of_notMem
#print axioms StationaryHarmonic.Elliptic.stopProb_harmonic
#print axioms StationaryHarmonic.Elliptic.min_principle
-- Elliptic/Crossing.lean, Elliptic/Hitting.lean: the crossing estimate (Chelkak, Lemma 2.10) and Lemma 5.2
#print axioms StationaryHarmonic.Elliptic.crossing_estimate
#print axioms StationaryHarmonic.Elliptic.lemma_5_2
-- Elliptic/Planar.lean: Lemma 5.1
#print axioms StationaryHarmonic.Elliptic.comps_infinite
#print axioms StationaryHarmonic.Elliptic.lemma_5_1_step_1
#print axioms StationaryHarmonic.Elliptic.lemma_5_1_step_2
#print axioms StationaryHarmonic.Elliptic.lemma_5_1
-- Elliptic/Step1.lean, Elliptic/Step2.lean, Elliptic/Theorem15.lean: the proof of Theorem 1.5(a); Theorem 1.5(a)
#print axioms StationaryHarmonic.Elliptic.theorem_1_5_a_step_1_w
#print axioms StationaryHarmonic.Elliptic.theorem_1_5_a_step_1_arc
#print axioms StationaryHarmonic.Elliptic.theorem_1_5_a_step_1
#print axioms StationaryHarmonic.Elliptic.theorem_1_5_a_step_2_w
#print axioms StationaryHarmonic.Elliptic.theorem_1_5_a_step_2
#print axioms StationaryHarmonic.Elliptic.theorem_1_5_a_tmax
#print axioms StationaryHarmonic.Elliptic.theorem_1_5_a_suffices
#print axioms StationaryHarmonic.Elliptic.theorem_1_5_a
-- Elliptic/Sharp.lean: Theorem 1.5(b), Steps 1–4
#print axioms StationaryHarmonic.Elliptic.theorem_1_5_b_step_1_mono
#print axioms StationaryHarmonic.Elliptic.theorem_1_5_b_step_1
#print axioms StationaryHarmonic.Elliptic.theorem_1_5_b_step_2_signs
#print axioms StationaryHarmonic.Elliptic.theorem_1_5_b_step_2_acyclic
#print axioms StationaryHarmonic.Elliptic.theorem_1_5_b_step_2_count
#print axioms StationaryHarmonic.Elliptic.theorem_1_5_b_step_2_bounds
#print axioms StationaryHarmonic.Elliptic.theorem_1_5_b_step_2_opp
#print axioms StationaryHarmonic.Elliptic.theorem_1_5_b_step_2
#print axioms StationaryHarmonic.Elliptic.theorem_1_5_b_step_3_stationary
#print axioms StationaryHarmonic.Elliptic.theorem_1_5_b_step_3_nonconst
#print axioms StationaryHarmonic.Elliptic.theorem_1_5_b_le_one
#print axioms StationaryHarmonic.Elliptic.theorem_1_5_b_step_2_current
#print axioms StationaryHarmonic.Elliptic.theorem_1_5_b_step_4_phi
#print axioms StationaryHarmonic.Elliptic.theorem_1_5_b_step_4
#print axioms StationaryHarmonic.Elliptic.theorem_1_5_b_step_4_stationary
#print axioms StationaryHarmonic.Elliptic.theorem_1_5_b_one_le
-- Elliptic/Higher.lean: Section 5.3: Lemma 5.3, (5.1)–(5.4), Theorem 1.6
#print axioms StationaryHarmonic.Elliptic.lemma_5_3_step_1
#print axioms StationaryHarmonic.Elliptic.lemma_5_3_step_2
#print axioms StationaryHarmonic.Elliptic.lemma_5_3
#print axioms StationaryHarmonic.Elliptic.eq_5_2
#print axioms StationaryHarmonic.Elliptic.theorem_1_6_item_a
#print axioms StationaryHarmonic.Elliptic.eq_5_3
#print axioms StationaryHarmonic.Elliptic.theorem_1_6_stationary
#print axioms StationaryHarmonic.Elliptic.theorem_1_6_step_1
#print axioms StationaryHarmonic.Elliptic.eq_5_4
#print axioms StationaryHarmonic.Elliptic.theorem_1_6_step_2
#print axioms StationaryHarmonic.Elliptic.theorem_1_6_step_3
#print axioms StationaryHarmonic.Elliptic.theorem_1_6_three
#print axioms StationaryHarmonic.Elliptic.theorem_1_6

-- Lemma 4.1 for free lattice actions with finitely many vertex orbits
#print axioms StationaryHarmonic.OrbitIndex
#print axioms StationaryHarmonic.orbitIndex
#print axioms StationaryHarmonic.orbitIndex_vadd
#print axioms StationaryHarmonic.orbitCoordinates
#print axioms StationaryHarmonic.orbitCoordinates_apply
#print axioms StationaryHarmonic.orbitCoordinates_add
#print axioms StationaryHarmonic.orbitIndex_out
#print axioms StationaryHarmonic.finite_orbitIndex_of_covers
#print axioms StationaryHarmonic.nonempty_orbitIndex
#print axioms StationaryHarmonic.orbitCoordinates_symm_snd
#print axioms StationaryHarmonic.LatticeL2
#print axioms StationaryHarmonic.translateL2
#print axioms StationaryHarmonic.translateL2_apply
#print axioms StationaryHarmonic.translateL2CLM
#print axioms StationaryHarmonic.translateL2CLM_apply
#print axioms StationaryHarmonic.translateL2_zero
#print axioms StationaryHarmonic.translateL2_add
#print axioms StationaryHarmonic.translateL2_neg_translateL2
#print axioms StationaryHarmonic.translateL2_translateL2_neg
#print axioms StationaryHarmonic.norm_translateL2CLM_le_one
#print axioms StationaryHarmonic.translateL2CLM_adjoint
#print axioms StationaryHarmonic.Op.toL2
#print axioms StationaryHarmonic.Op.toL2_apply
#print axioms StationaryHarmonic.Op.norm_toL2_le
#print axioms StationaryHarmonic.Op.isSelfAdjoint_toL2
#print axioms StationaryHarmonic.Network.isSelfAdjoint_D_toL2
#print axioms StationaryHarmonic.conductanceNeighborShifts
#print axioms StationaryHarmonic.conductanceRange
#print axioms StationaryHarmonic.mem_conductanceNeighborShifts_of_ne_zero
#print axioms StationaryHarmonic.nonzero_conductance_shift_mem_cube
#print axioms StationaryHarmonic.Lattice.Multigraph.exists_edge_of_totalCond_ne_zero
#print axioms StationaryHarmonic.Lattice.Multigraph.finite_totalCond_support
#print axioms StationaryHarmonic.Lattice.Multigraph.totalCond_nonneg
#print axioms StationaryHarmonic.Lattice.Multigraph.totalCond_pos_iff_adj
#print axioms StationaryHarmonic.Lattice.ip_eq_inner
#print axioms StationaryHarmonic.Lattice.finsum_sq_translate_sub_eq_norm_sq
#print axioms StationaryHarmonic.Lattice.lemma_4_1_l2_coercivity
#print axioms StationaryHarmonic.networkOfAction
#print axioms StationaryHarmonic.networkOfAction_c_sub
#print axioms StationaryHarmonic.networkOfAction_connected_iff
#print axioms StationaryHarmonic.finite_support_conductance_mul
#print axioms StationaryHarmonic.finsum_conductance_mul_eq_sum
#print axioms StationaryHarmonic.finsum_conductance_eq_sum
#print axioms StationaryHarmonic.finsum_laplacian_eq_networkOfAction_lap
#print axioms StationaryHarmonic.Network.normLap_eq_zero_iff_lap_eq_zero
#print axioms StationaryHarmonic.actionNormLap
#print axioms StationaryHarmonic.actionNormLap_eq_networkOfAction_normLap
#print axioms StationaryHarmonic.networkOfAction_L_apply
#print axioms StationaryHarmonic.actionHarmonic_iff_sum_L_apply
#print axioms StationaryHarmonic.actionHarmonic_D_apply_eq_zero
#print axioms StationaryHarmonic.latticeL2OfFinSupp
#print axioms StationaryHarmonic.networkOfMultigraphAction
#print axioms StationaryHarmonic.networkOfMultigraphAction_connected
#print axioms StationaryHarmonic.lemma_4_1_of_multigraph_action

-- Theorem 1.3 and Corollary 1.4 for periodic multigraph actions
#print axioms StationaryHarmonic.theorem_1_3_of_multigraph_action
#print axioms StationaryHarmonic.corollary_1_4_of_multigraph_action
