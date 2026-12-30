/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import MooreGraph57

/-!
# Pure-Kernel Axiom & Type Verification for `MooreGraph57`

Checks `#check @...` and `#print axioms ...` on the 271 declarations explicitly listed in
`MooreGraph57/Verify.lean` across `MooreGraph57.Defs`, `MooreGraph57.Basic`,
`MooreGraph57.WreathImprimitivity`, `MooreGraph57.SubgraphRigidity`,
`MooreGraph57.BrauerAutomorphisms`, `MooreGraph57.BrauerTraceRank`, `MooreGraph57.Extensions`,
`MooreGraph57.TableIdentities`, `MooreGraph57.FourCell`, `MooreGraph57.SemiprimeCensus`, and
`MooreGraph57.PetersenWitness`
(additional public helper declarations live in `TableIdentitiesCore` and `SemiprimeCert`).
-/

-- === MooreGraph57.Basic (119 declarations) ===
#check @MooreGraph57.IsMooreGraph
#print axioms MooreGraph57.IsMooreGraph
#check @MooreGraph57.IsMoore57
#print axioms MooreGraph57.IsMoore57
#check @MooreGraph57.Moore57Nonexistence
#print axioms MooreGraph57.Moore57Nonexistence
#check @MooreGraph57.edgeSubconstituent
#print axioms MooreGraph57.edgeSubconstituent
#check @MooreGraph57.card_commonNeighbors_eq_card_filter
#print axioms MooreGraph57.card_commonNeighbors_eq_card_filter
#check @MooreGraph57.IsMooreGraph.triangle_free
#print axioms MooreGraph57.IsMooreGraph.triangle_free
#check @MooreGraph57.IsMooreGraph.c4_free
#print axioms MooreGraph57.IsMooreGraph.c4_free
#check @MooreGraph57.IsMooreGraph.existsUnique_commonNeighbor
#print axioms MooreGraph57.IsMooreGraph.existsUnique_commonNeighbor
#check @MooreGraph57.IsMooreGraph.card_eq
#print axioms MooreGraph57.IsMooreGraph.card_eq
#check @MooreGraph57.IsMooreGraph.toIsSRGWith
#print axioms MooreGraph57.IsMooreGraph.toIsSRGWith
#check @MooreGraph57.IsMooreGraph.two_mul_card_edgeFinset
#print axioms MooreGraph57.IsMooreGraph.two_mul_card_edgeFinset
#check @MooreGraph57.IsMoore57.card_eq
#print axioms MooreGraph57.IsMoore57.card_eq
#check @MooreGraph57.IsMoore57.card_edgeFinset
#print axioms MooreGraph57.IsMoore57.card_edgeFinset
#check @MooreGraph57.IsMoore57.toIsSRGWith
#print axioms MooreGraph57.IsMoore57.toIsSRGWith
#check @MooreGraph57.IsMoore57.exists_nonadj_ne
#print axioms MooreGraph57.IsMoore57.exists_nonadj_ne
#check @MooreGraph57.Cycle5
#print axioms MooreGraph57.Cycle5
#check @MooreGraph57.instDecidableRelCycle5
#print axioms MooreGraph57.instDecidableRelCycle5
#check @MooreGraph57.cycle5_isMooreGraph
#print axioms MooreGraph57.cycle5_isMooreGraph
#check @MooreGraph57.petersenAdjBool
#print axioms MooreGraph57.petersenAdjBool
#check @MooreGraph57.Petersen
#print axioms MooreGraph57.Petersen
#check @MooreGraph57.instDecidableRelPetersen
#print axioms MooreGraph57.instDecidableRelPetersen
#check @MooreGraph57.petersen_isMooreGraph
#print axioms MooreGraph57.petersen_isMooreGraph
#check @MooreGraph57.adjQ
#print axioms MooreGraph57.adjQ
#check @MooreGraph57.allOnes
#print axioms MooreGraph57.allOnes
#check @MooreGraph57.allOnes_apply
#print axioms MooreGraph57.allOnes_apply
#check @MooreGraph57.adjQ_isSymm
#print axioms MooreGraph57.adjQ_isSymm
#check @MooreGraph57.allOnes_isSymm
#print axioms MooreGraph57.allOnes_isSymm
#check @MooreGraph57.adjQ_diag
#print axioms MooreGraph57.adjQ_diag
#check @MooreGraph57.adjQ_trace
#print axioms MooreGraph57.adjQ_trace
#check @MooreGraph57.allOnes_trace
#print axioms MooreGraph57.allOnes_trace
#check @MooreGraph57.one_trace
#print axioms MooreGraph57.one_trace
#check @MooreGraph57.allOnes_mul_allOnes
#print axioms MooreGraph57.allOnes_mul_allOnes
#check @MooreGraph57.adjQ_mul_allOnes
#print axioms MooreGraph57.adjQ_mul_allOnes
#check @MooreGraph57.allOnes_mul_adjQ
#print axioms MooreGraph57.allOnes_mul_adjQ
#check @MooreGraph57.IsMooreGraph.adjQ_sq
#print axioms MooreGraph57.IsMooreGraph.adjQ_sq
#check @MooreGraph57.IsMoore57.adjQ_sq
#print axioms MooreGraph57.IsMoore57.adjQ_sq
#check @MooreGraph57.IsMoore57.adjQ_mul_adjQ
#print axioms MooreGraph57.IsMoore57.adjQ_mul_adjQ
#check @MooreGraph57.N7
#print axioms MooreGraph57.N7
#check @MooreGraph57.Nm8
#print axioms MooreGraph57.Nm8
#check @MooreGraph57.E57
#print axioms MooreGraph57.E57
#check @MooreGraph57.E7
#print axioms MooreGraph57.E7
#check @MooreGraph57.Em8
#print axioms MooreGraph57.Em8
#check @MooreGraph57.N7_isSymm
#print axioms MooreGraph57.N7_isSymm
#check @MooreGraph57.Nm8_isSymm
#print axioms MooreGraph57.Nm8_isSymm
#check @MooreGraph57.E57_isSymm
#print axioms MooreGraph57.E57_isSymm
#check @MooreGraph57.E7_isSymm
#print axioms MooreGraph57.E7_isSymm
#check @MooreGraph57.Em8_isSymm
#print axioms MooreGraph57.Em8_isSymm
#check @MooreGraph57.E57_sq
#print axioms MooreGraph57.E57_sq
#check @MooreGraph57.E7_sq
#print axioms MooreGraph57.E7_sq
#check @MooreGraph57.Em8_sq
#print axioms MooreGraph57.Em8_sq
#check @MooreGraph57.E57_mul_E7
#print axioms MooreGraph57.E57_mul_E7
#check @MooreGraph57.E7_mul_E57
#print axioms MooreGraph57.E7_mul_E57
#check @MooreGraph57.E57_mul_Em8
#print axioms MooreGraph57.E57_mul_Em8
#check @MooreGraph57.Em8_mul_E57
#print axioms MooreGraph57.Em8_mul_E57
#check @MooreGraph57.E7_mul_Em8
#print axioms MooreGraph57.E7_mul_Em8
#check @MooreGraph57.Em8_mul_E7
#print axioms MooreGraph57.Em8_mul_E7
#check @MooreGraph57.E57_add_E7_add_Em8
#print axioms MooreGraph57.E57_add_E7_add_Em8
#check @MooreGraph57.adjQ_mul_E57
#print axioms MooreGraph57.adjQ_mul_E57
#check @MooreGraph57.adjQ_mul_E7
#print axioms MooreGraph57.adjQ_mul_E7
#check @MooreGraph57.adjQ_mul_Em8
#print axioms MooreGraph57.adjQ_mul_Em8
#check @MooreGraph57.adjQ_spectral_decomp
#print axioms MooreGraph57.adjQ_spectral_decomp
#check @MooreGraph57.trace_E57
#print axioms MooreGraph57.trace_E57
#check @MooreGraph57.trace_E7
#print axioms MooreGraph57.trace_E7
#check @MooreGraph57.trace_Em8
#print axioms MooreGraph57.trace_Em8
#check @MooreGraph57.IsZpIntegralMat
#print axioms MooreGraph57.IsZpIntegralMat
#check @MooreGraph57.denom_factorizations
#print axioms MooreGraph57.denom_factorizations
#check @MooreGraph57.E57_nonadj_entry
#print axioms MooreGraph57.E57_nonadj_entry
#check @MooreGraph57.E7_nonadj_entry
#print axioms MooreGraph57.E7_nonadj_entry
#check @MooreGraph57.Em8_nonadj_entry
#print axioms MooreGraph57.Em8_nonadj_entry
#check @MooreGraph57.E7_isZpIntegral_iff
#print axioms MooreGraph57.E7_isZpIntegral_iff
#check @MooreGraph57.Em8_isZpIntegral_iff
#print axioms MooreGraph57.Em8_isZpIntegral_iff
#check @MooreGraph57.E57_isZpIntegral_iff
#print axioms MooreGraph57.E57_isZpIntegral_iff
#check @MooreGraph57.zpIntegral_scope_summary
#print axioms MooreGraph57.zpIntegral_scope_summary
#check @MooreGraph57.permMatrix
#print axioms MooreGraph57.permMatrix
#check @MooreGraph57.permMatrix_mul_apply
#print axioms MooreGraph57.permMatrix_mul_apply
#check @MooreGraph57.trace_permMatrix_mul
#print axioms MooreGraph57.trace_permMatrix_mul
#check @MooreGraph57.petersenE1
#print axioms MooreGraph57.petersenE1
#check @MooreGraph57.petersenEm2
#print axioms MooreGraph57.petersenEm2
#check @MooreGraph57.petersenAut3Fun
#print axioms MooreGraph57.petersenAut3Fun
#check @MooreGraph57.petersenAut3Inv
#print axioms MooreGraph57.petersenAut3Inv
#check @MooreGraph57.petersenAut3
#print axioms MooreGraph57.petersenAut3
#check @MooreGraph57.petersenAut5Fun
#print axioms MooreGraph57.petersenAut5Fun
#check @MooreGraph57.petersenAut5Inv
#print axioms MooreGraph57.petersenAut5Inv
#check @MooreGraph57.petersenAut5
#print axioms MooreGraph57.petersenAut5
#check @MooreGraph57.petersen_p3_counterexample
#print axioms MooreGraph57.petersen_p3_counterexample
#check @MooreGraph57.petersen_p5_counterexample
#print axioms MooreGraph57.petersen_p5_counterexample
#check @MooreGraph57.moore57_p13_trace_Em8_eq_neg_one
#print axioms MooreGraph57.moore57_p13_trace_Em8_eq_neg_one
#check @MooreGraph57.symm_idemp_quadForm_eq_sum_sq
#print axioms MooreGraph57.symm_idemp_quadForm_eq_sum_sq
#check @MooreGraph57.symm_idemp_quadForm_nonneg
#print axioms MooreGraph57.symm_idemp_quadForm_nonneg
#check @MooreGraph57.symm_idemp_quadForm_eq_zero_iff
#print axioms MooreGraph57.symm_idemp_quadForm_eq_zero_iff
#check @MooreGraph57.N7_quadForm_nonneg
#print axioms MooreGraph57.N7_quadForm_nonneg
#check @MooreGraph57.N7_quadForm_eq_zero_iff
#print axioms MooreGraph57.N7_quadForm_eq_zero_iff
#check @MooreGraph57.Nm8_quadForm_nonneg
#print axioms MooreGraph57.Nm8_quadForm_nonneg
#check @MooreGraph57.Nm8_quadForm_eq_zero_iff
#print axioms MooreGraph57.Nm8_quadForm_eq_zero_iff
#check @MooreGraph57.quadForm_A_add_eight_nonneg
#print axioms MooreGraph57.quadForm_A_add_eight_nonneg
#check @MooreGraph57.indVec
#print axioms MooreGraph57.indVec
#check @MooreGraph57.directedEdgesIn
#print axioms MooreGraph57.directedEdgesIn
#check @MooreGraph57.edgesBetween
#print axioms MooreGraph57.edgesBetween
#check @MooreGraph57.edgesBetween_comm
#print axioms MooreGraph57.edgesBetween_comm
#check @MooreGraph57.directedEdgesIn_eq_edgesBetween
#print axioms MooreGraph57.directedEdgesIn_eq_edgesBetween
#check @MooreGraph57.directedEdgesIn_eq_two_mul_induce_edges
#print axioms MooreGraph57.directedEdgesIn_eq_two_mul_induce_edges
#check @MooreGraph57.even_directedEdgesIn
#print axioms MooreGraph57.even_directedEdgesIn
#check @MooreGraph57.dotProduct_indVec_self
#print axioms MooreGraph57.dotProduct_indVec_self
#check @MooreGraph57.mulVec_allOnes_indVec
#print axioms MooreGraph57.mulVec_allOnes_indVec
#check @MooreGraph57.dotProduct_indVec_allOnes_indVec
#print axioms MooreGraph57.dotProduct_indVec_allOnes_indVec
#check @MooreGraph57.mulVec_adjQ_indVec
#print axioms MooreGraph57.mulVec_adjQ_indVec
#check @MooreGraph57.dotProduct_indVec_adjQ_indVec
#print axioms MooreGraph57.dotProduct_indVec_adjQ_indVec
#check @MooreGraph57.dotProduct_indVec_adjQ_indVec_two
#print axioms MooreGraph57.dotProduct_indVec_adjQ_indVec_two
#check @MooreGraph57.N7_quadForm_indVec
#print axioms MooreGraph57.N7_quadForm_indVec
#check @MooreGraph57.Nm8_quadForm_indVec
#print axioms MooreGraph57.Nm8_quadForm_indVec
#check @MooreGraph57.E7_subset_ineq_nat
#print axioms MooreGraph57.E7_subset_ineq_nat
#check @MooreGraph57.Em8_subset_ineq_nat
#print axioms MooreGraph57.Em8_subset_ineq_nat
#check @MooreGraph57.IsCoclique
#print axioms MooreGraph57.IsCoclique
#check @MooreGraph57.IsCoclique.directedEdgesIn_eq_zero
#print axioms MooreGraph57.IsCoclique.directedEdgesIn_eq_zero
#check @MooreGraph57.hoffman_coclique_bound
#print axioms MooreGraph57.hoffman_coclique_bound
#check @MooreGraph57.hoffman_coclique_eq_N7_zero
#print axioms MooreGraph57.hoffman_coclique_eq_N7_zero
#check @MooreGraph57.hoffman_coclique_eq_deg_eight
#print axioms MooreGraph57.hoffman_coclique_eq_deg_eight
#check @MooreGraph57.hoffman_coclique_card_eq_400_of_deg_eight
#print axioms MooreGraph57.hoffman_coclique_card_eq_400_of_deg_eight
#check @MooreGraph57.induced_regular_card_le_linear
#print axioms MooreGraph57.induced_regular_card_le_linear

-- === MooreGraph57.WreathImprimitivity (23 declarations) ===
#check @MooreGraph57.Depth2MatchingSystem
#print axioms MooreGraph57.Depth2MatchingSystem
#check @MooreGraph57.Depth2MatchingSystem.off_diag_ne_self
#print axioms MooreGraph57.Depth2MatchingSystem.off_diag_ne_self
#check @MooreGraph57.Depth2MatchingSystem.two_step_image
#print axioms MooreGraph57.Depth2MatchingSystem.two_step_image
#check @MooreGraph57.IsMooreGraph.exists_depth2MatchingSystem
#print axioms MooreGraph57.IsMooreGraph.exists_depth2MatchingSystem
#check @MooreGraph57.IsBalancedPartition
#print axioms MooreGraph57.IsBalancedPartition
#check @MooreGraph57.InWreathProduct
#print axioms MooreGraph57.InWreathProduct
#check @MooreGraph57.no_wreath_matching_of_surj_comm
#print axioms MooreGraph57.no_wreath_matching_of_surj_comm
#check @MooreGraph57.exists_surj_nontrivial_comm_of_not_isPerfect
#print axioms MooreGraph57.exists_surj_nontrivial_comm_of_not_isPerfect
#check @MooreGraph57.no_wreath_matching_of_not_isPerfect
#print axioms MooreGraph57.no_wreath_matching_of_not_isPerfect
#check @MooreGraph57.no_regular_matching_of_not_isPerfect
#print axioms MooreGraph57.no_regular_matching_of_not_isPerfect
#check @MooreGraph57.not_isPerfect_of_isSolvable
#print axioms MooreGraph57.not_isPerfect_of_isSolvable
#check @MooreGraph57.not_isPerfect_of_prime_pow
#print axioms MooreGraph57.not_isPerfect_of_prime_pow
#check @MooreGraph57.not_isPerfect_of_quotient_not_isPerfect
#print axioms MooreGraph57.not_isPerfect_of_quotient_not_isPerfect
#check @MooreGraph57.not_isPerfect_of_card_14
#print axioms MooreGraph57.not_isPerfect_of_card_14
#check @MooreGraph57.not_isPerfect_of_card_28
#print axioms MooreGraph57.not_isPerfect_of_card_28
#check @MooreGraph57.not_isPerfect_of_card_56
#print axioms MooreGraph57.not_isPerfect_of_card_56
#check @MooreGraph57.not_isPerfect_of_dvd_56
#print axioms MooreGraph57.not_isPerfect_of_dvd_56
#check @MooreGraph57.moore57_no_wreath_dvd_56
#print axioms MooreGraph57.moore57_no_wreath_dvd_56
#check @MooreGraph57.moore57_no_regular_order_56
#print axioms MooreGraph57.moore57_no_regular_order_56
#check @MooreGraph57.no_half_fiber_bipartition
#print axioms MooreGraph57.no_half_fiber_bipartition
#check @MooreGraph57.moore57_no_per_fiber_half_bipartition
#print axioms MooreGraph57.moore57_no_per_fiber_half_bipartition
#check @MooreGraph57.nonregular_S3_sign_ambiguity
#print axioms MooreGraph57.nonregular_S3_sign_ambiguity
#check @MooreGraph57.gauge_stabilizer_card
#print axioms MooreGraph57.gauge_stabilizer_card

-- === MooreGraph57.SubgraphRigidity (20 declarations) ===
#check @MooreGraph57.isAcyclic_card_edgeFinset_add_one_le
#print axioms MooreGraph57.isAcyclic_card_edgeFinset_add_one_le
#check @MooreGraph57.induced_forest_card_le_499
#print axioms MooreGraph57.induced_forest_card_le_499
#check @MooreGraph57.induced_bipartite_edges_le
#print axioms MooreGraph57.induced_bipartite_edges_le
#check @MooreGraph57.induced_bipartite_card_le_800
#print axioms MooreGraph57.induced_bipartite_card_le_800
#check @MooreGraph57.induced_bipartite_pin_800
#print axioms MooreGraph57.induced_bipartite_pin_800
#check @MooreGraph57.induced_bipartite_pin_799
#print axioms MooreGraph57.induced_bipartite_pin_799
#check @MooreGraph57.disjoint_400_cocliques_le_seven
#print axioms MooreGraph57.disjoint_400_cocliques_le_seven
#check @MooreGraph57.coclique_400_sdiff_deg_eight
#print axioms MooreGraph57.coclique_400_sdiff_deg_eight
#check @MooreGraph57.coclique_400_inter_le_343
#print axioms MooreGraph57.coclique_400_inter_le_343
#check @MooreGraph57.coclique_343_projective_plane_axioms
#print axioms MooreGraph57.coclique_343_projective_plane_axioms
#check @MooreGraph57.coclique_343_equitable_quotient
#print axioms MooreGraph57.coclique_343_equitable_quotient
#check @MooreGraph57.coclique_343_antiflag_bijection
#print axioms MooreGraph57.coclique_343_antiflag_bijection
#check @MooreGraph57.induced_regular_degree_sum_and_parity
#print axioms MooreGraph57.induced_regular_degree_sum_and_parity
#check @MooreGraph57.nPSD
#print axioms MooreGraph57.nPSD
#check @MooreGraph57.induced_regular_card_le_nPSD
#print axioms MooreGraph57.induced_regular_card_le_nPSD
#check @MooreGraph57.induced_56_regular_card_le_3192
#print axioms MooreGraph57.induced_56_regular_card_le_3192
#check @MooreGraph57.secondNeighborhood_is_56_regular_3192
#print axioms MooreGraph57.secondNeighborhood_is_56_regular_3192
#check @MooreGraph57.induced_56_regular_eq_3192_iff
#print axioms MooreGraph57.induced_56_regular_eq_3192_iff
#check @MooreGraph57.chromatic_number_ge_nine
#print axioms MooreGraph57.chromatic_number_ge_nine
#check @MooreGraph57.proper_9_coloring_seven_400_rigidity
#print axioms MooreGraph57.proper_9_coloring_seven_400_rigidity

-- === MooreGraph57.BrauerAutomorphisms and MooreGraph57.BrauerTraceRank (48 declarations, including the wrapper) ===
#check @MooreGraph57.Fix
#print axioms MooreGraph57.Fix
#check @MooreGraph57.a0
#print axioms MooreGraph57.a0
#check @MooreGraph57.dispSet
#print axioms MooreGraph57.dispSet
#check @MooreGraph57.a1
#print axioms MooreGraph57.a1
#check @MooreGraph57.permMat
#print axioms MooreGraph57.permMat
#check @MooreGraph57.instFiniteIso
#print axioms MooreGraph57.instFiniteIso
#check @MooreGraph57.iso_pow_toEquiv
#print axioms MooreGraph57.iso_pow_toEquiv
#check @MooreGraph57.permMatrix_eq_permMat
#print axioms MooreGraph57.permMatrix_eq_permMat
#check @MooreGraph57.permMat_one
#print axioms MooreGraph57.permMat_one
#check @MooreGraph57.permMatrix_one
#print axioms MooreGraph57.permMatrix_one
#check @MooreGraph57.permMat_mul
#print axioms MooreGraph57.permMat_mul
#check @MooreGraph57.permMat_pow
#print axioms MooreGraph57.permMat_pow
#check @MooreGraph57.permMatrix_pow
#print axioms MooreGraph57.permMatrix_pow
#check @MooreGraph57.permMatrix_comm_adjQ
#print axioms MooreGraph57.permMatrix_comm_adjQ
#check @MooreGraph57.permMatrix_comm_allOnes
#print axioms MooreGraph57.permMatrix_comm_allOnes
#check @MooreGraph57.permMatrix_comm_E57
#print axioms MooreGraph57.permMatrix_comm_E57
#check @MooreGraph57.permMatrix_comm_E7
#print axioms MooreGraph57.permMatrix_comm_E7
#check @MooreGraph57.permMatrix_comm_Em8
#print axioms MooreGraph57.permMatrix_comm_Em8
#check @MooreGraph57.trace_perm_E57
#print axioms MooreGraph57.trace_perm_E57
#check @MooreGraph57.trace_perm_E7
#print axioms MooreGraph57.trace_perm_E7
#check @MooreGraph57.trace_perm_Em8
#print axioms MooreGraph57.trace_perm_Em8
#check @MooreGraph57.irred_annihilated_data
#print axioms MooreGraph57.irred_annihilated_data
#check @MooreGraph57.coprime_ker_splitting
#print axioms MooreGraph57.coprime_ker_splitting
#check @MooreGraph57.finite_order_trace_int
#print axioms MooreGraph57.finite_order_trace_int
#check @MooreGraph57.trace_mul_idemp_eq_trace_restrict
#print axioms MooreGraph57.trace_mul_idemp_eq_trace_restrict
#check @MooreGraph57.trace_perm_E7_Em8_int
#print axioms MooreGraph57.trace_perm_E7_Em8_int
#check @MooreGraph57.prime_order_splitting_data
#print axioms MooreGraph57.prime_order_splitting_data
#check @MooreGraph57.order49_sub_trace_pow7_dvd
#print axioms MooreGraph57.order49_sub_trace_pow7_dvd
#check @MooreGraph57.prime_order_brauer_trace_rank_core
#print axioms MooreGraph57.prime_order_brauer_trace_rank_core
#check @MooreGraph57.prime_order_brauer_trace_rank
#print axioms MooreGraph57.prime_order_brauer_trace_rank
#check @MooreGraph57.IsGeodesicallyClosed
#print axioms MooreGraph57.IsGeodesicallyClosed
#check @MooreGraph57.fixSet_isGeodesicallyClosed
#print axioms MooreGraph57.fixSet_isGeodesicallyClosed
#check @MooreGraph57.fix_isGeodesicallyClosed
#print axioms MooreGraph57.fix_isGeodesicallyClosed
#check @MooreGraph57.geodesicallyClosed_minDeg_ge_two_isMoore
#print axioms MooreGraph57.geodesicallyClosed_minDeg_ge_two_isMoore
#check @MooreGraph57.hoffman_singleton_degree
#print axioms MooreGraph57.hoffman_singleton_degree
#check @MooreGraph57.geodesicallyClosed_classification
#print axioms MooreGraph57.geodesicallyClosed_classification
#check @MooreGraph57.neighborhood_faithful
#print axioms MooreGraph57.neighborhood_faithful
#check @MooreGraph57.order7_fix_is_star
#print axioms MooreGraph57.order7_fix_is_star
#check @MooreGraph57.order7_spectral_traces
#print axioms MooreGraph57.order7_spectral_traces
#check @MooreGraph57.no_order_49_aut
#print axioms MooreGraph57.no_order_49_aut
#check @MooreGraph57.order_49_subgroup_fix_card_two
#print axioms MooreGraph57.order_49_subgroup_fix_card_two
#check @MooreGraph57.no_subgroup_card_343
#print axioms MooreGraph57.no_subgroup_card_343
#check @MooreGraph57.not_343_dvd_card_aut
#print axioms MooreGraph57.not_343_dvd_card_aut
#check @MooreGraph57.dispSet_two_regular
#print axioms MooreGraph57.dispSet_two_regular
#check @MooreGraph57.odd_order_a1_le_500
#print axioms MooreGraph57.odd_order_a1_le_500
#check @MooreGraph57.p5_a1_500_equitability
#print axioms MooreGraph57.p5_a1_500_equitability
#check @MooreGraph57.frobenius_fix_disjoint_dispSet
#print axioms MooreGraph57.frobenius_fix_disjoint_dispSet
#check @MooreGraph57.frobenius_all_four_disjoint
#print axioms MooreGraph57.frobenius_all_four_disjoint

-- === MooreGraph57.Extensions (33 declarations) ===
#check @MooreGraph57.IsSymmDerangementFamily
#print axioms MooreGraph57.IsSymmDerangementFamily
#check @MooreGraph57.gaugeAct
#print axioms MooreGraph57.gaugeAct
#check @MooreGraph57.c15SchurAdmissible
#print axioms MooreGraph57.c15SchurAdmissible
#check @MooreGraph57.edgeSubconstituent_card_and_regular
#print axioms MooreGraph57.edgeSubconstituent_card_and_regular
#check @MooreGraph57.coclique_edge_subconstituent_le_398
#print axioms MooreGraph57.coclique_edge_subconstituent_le_398
#check @MooreGraph57.coclique_secondNeighborhood_le_399
#print axioms MooreGraph57.coclique_secondNeighborhood_le_399
#check @MooreGraph57.edge_subconstituent_delsarte_farkas
#print axioms MooreGraph57.edge_subconstituent_delsarte_farkas
#check @MooreGraph57.edge_subconstituent_krein_exact_values
#print axioms MooreGraph57.edge_subconstituent_krein_exact_values
#check @MooreGraph57.terwilliger_bordered_psd_trace_le_400
#print axioms MooreGraph57.terwilliger_bordered_psd_trace_le_400
#check @MooreGraph57.terwilliger_400_primal_barrier_witnesses
#print axioms MooreGraph57.terwilliger_400_primal_barrier_witnesses
#check @MooreGraph57.edge_disjoint_400_coclique_48x48_rigidity
#print axioms MooreGraph57.edge_disjoint_400_coclique_48x48_rigidity
#check @MooreGraph57.order3_fix_card_10_a1_0
#print axioms MooreGraph57.order3_fix_card_10_a1_0
#check @MooreGraph57.order5_fix_card_cases
#print axioms MooreGraph57.order5_fix_card_cases
#check @MooreGraph57.c15_fixed_point_collapse
#print axioms MooreGraph57.c15_fixed_point_collapse
#check @MooreGraph57.no_commuting_order3_and_order25
#print axioms MooreGraph57.no_commuting_order3_and_order25
#check @MooreGraph57.no_commuting_order5_and_order13
#print axioms MooreGraph57.no_commuting_order5_and_order13
#check @MooreGraph57.c15_e7_cut_24_to_17
#print axioms MooreGraph57.c15_e7_cut_24_to_17
#check @MooreGraph57.exists_petersen_p3_p5_brauer_counterexamples
#print axioms MooreGraph57.exists_petersen_p3_p5_brauer_counterexamples
#check @MooreGraph57.proper_9_coloring_seven_400_full_rigidity
#print axioms MooreGraph57.proper_9_coloring_seven_400_full_rigidity
#check @MooreGraph57.gauge_action_stabilizer_exact
#print axioms MooreGraph57.gauge_action_stabilizer_exact
#check @MooreGraph57.exists_depth2MatchingSystem_of_isMooreGraph
#print axioms MooreGraph57.exists_depth2MatchingSystem_of_isMooreGraph
#check @MooreGraph57.no_wreath_matching_exists_of_not_isPerfect
#print axioms MooreGraph57.no_wreath_matching_exists_of_not_isPerfect
#check @MooreGraph57.moore57_no_wreath_exists_dvd_56
#print axioms MooreGraph57.moore57_no_wreath_exists_dvd_56
#check @MooreGraph57.no_half_fiber_bipartition_exists
#print axioms MooreGraph57.no_half_fiber_bipartition_exists
#check @MooreGraph57.moore57_no_per_fiber_half_bipartition_exists
#print axioms MooreGraph57.moore57_no_per_fiber_half_bipartition_exists
#check @MooreGraph57.moore57_spectral_and_hoffman_rigidity
#print axioms MooreGraph57.moore57_spectral_and_hoffman_rigidity
#check @MooreGraph57.moore57_automorphism_order7_49_343
#print axioms MooreGraph57.moore57_automorphism_order7_49_343
#check @MooreGraph57.moore57_odd_order_and_p5_equitability
#print axioms MooreGraph57.moore57_odd_order_and_p5_equitability
#check @MooreGraph57.moore57_c15_c65_automorphism_obstructions
#print axioms MooreGraph57.moore57_c15_c65_automorphism_obstructions
#check @MooreGraph57.moore57_edge_disjoint_400_coclique_rigidity
#print axioms MooreGraph57.moore57_edge_disjoint_400_coclique_rigidity
#check @MooreGraph57.moore57_subgraph_and_packing_bounds
#print axioms MooreGraph57.moore57_subgraph_and_packing_bounds
#check @MooreGraph57.moore57_coclique_343_rigidity
#print axioms MooreGraph57.moore57_coclique_343_rigidity
#check @MooreGraph57.moore57_regular_and_coloring_rigidity
#print axioms MooreGraph57.moore57_regular_and_coloring_rigidity

-- === MooreGraph57.TableIdentities (10 declarations, incl. 8 scheme defs in Defs) ===
#check @MooreGraph57.vertexSchemeVal
#print axioms MooreGraph57.vertexSchemeVal
#check @MooreGraph57.vertexSchemeMult
#print axioms MooreGraph57.vertexSchemeMult
#check @MooreGraph57.vertexSchemeP
#print axioms MooreGraph57.vertexSchemeP
#check @MooreGraph57.vertexSchemePijk
#print axioms MooreGraph57.vertexSchemePijk
#check @MooreGraph57.edgeSchemeVal
#print axioms MooreGraph57.edgeSchemeVal
#check @MooreGraph57.edgeSchemeMult
#print axioms MooreGraph57.edgeSchemeMult
#check @MooreGraph57.edgeSchemeP
#print axioms MooreGraph57.edgeSchemeP
#check @MooreGraph57.edgeSchemePijk
#print axioms MooreGraph57.edgeSchemePijk
#check @MooreGraph57.vertexSubconstituent_scheme_structure_identities
#print axioms MooreGraph57.vertexSubconstituent_scheme_structure_identities
#check @MooreGraph57.edgeSubconstituent_scheme_structure_identities
#print axioms MooreGraph57.edgeSubconstituent_scheme_structure_identities

-- === MooreGraph57.FourCell (5 declarations, incl. 4 four-cell defs in Defs) ===
#check @MooreGraph57.fourCellSize
#print axioms MooreGraph57.fourCellSize
#check @MooreGraph57.fourCellEdges
#print axioms MooreGraph57.fourCellEdges
#check @MooreGraph57.fourCellGram
#print axioms MooreGraph57.fourCellGram
#check @MooreGraph57.fourCellPrincipalMinor
#print axioms MooreGraph57.fourCellPrincipalMinor
#check @MooreGraph57.four_cell_rational_psd_scan_0_to_343
#print axioms MooreGraph57.four_cell_rational_psd_scan_0_to_343

-- === MooreGraph57.SemiprimeCensus (7 declarations, incl. 6 semiprime defs in Defs) ===
#check @MooreGraph57.moore57PrimeProfile
#print axioms MooreGraph57.moore57PrimeProfile
#check @MooreGraph57.fixedSubgraphCompat
#print axioms MooreGraph57.fixedSubgraphCompat
#check @MooreGraph57.cyclicSchurMultsOk
#print axioms MooreGraph57.cyclicSchurMultsOk
#check @MooreGraph57.frobeniusSchurMultsOk
#print axioms MooreGraph57.frobeniusSchurMultsOk
#check @MooreGraph57.cyclicSemiprimeAdmissible
#print axioms MooreGraph57.cyclicSemiprimeAdmissible
#check @MooreGraph57.frobeniusSemiprimeAdmissible
#print axioms MooreGraph57.frobeniusSemiprimeAdmissible
#check @MooreGraph57.semiprime_19_displacement_census
#print axioms MooreGraph57.semiprime_19_displacement_census

-- === MooreGraph57.PetersenWitness (6 declarations) ===
#check @MooreGraph57.petersenGraph
#print axioms MooreGraph57.petersenGraph
#check @MooreGraph57.PetersenBrauerFacts
#print axioms MooreGraph57.PetersenBrauerFacts
#check @MooreGraph57.petersen_brauerFacts
#print axioms MooreGraph57.petersen_brauerFacts
#check @MooreGraph57.petersenGraph_eq_Petersen
#print axioms MooreGraph57.petersenGraph_eq_Petersen
#check @MooreGraph57.petersenBrauerFacts_of_eq
#print axioms MooreGraph57.petersenBrauerFacts_of_eq
#check @MooreGraph57.petersenGraph_p3_p5_brauer_counterexamples
#print axioms MooreGraph57.petersenGraph_p3_p5_brauer_counterexamples
