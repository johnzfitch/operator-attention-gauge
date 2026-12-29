/-
Prints the axioms each main theorem depends on. `propext`, `Classical.choice` and
`Quot.sound` are Lean's standard axioms. In Lean 4.35 each `native_decide` check adds its own
axiom, named `<theorem>._native.native_decide.ax_1_1`, asserting that the compiled check
returned `true`; those appear exactly where `native_decide` was used, which trusts the
compiled evaluator as well as the kernel.
-/
import OAG

-- Sections 4 and 5
#print axioms OAG.residual_eq_pathCurv
#print axioms OAG.pathCurv_eq_holonomy
#print axioms OAG.residual_zero_iff
#print axioms OAG.flat_of_factor
#print axioms OAG.flat_iff_holonomy
#print axioms OAG.keyResidual_eq
#print axioms OAG.keyResidual_flat
#print axioms OAG.pathCurv_vertexGauge
#print axioms OAG.flat_vertexGauge_iff
#print axioms OAG.holonomy_vertexGauge
#print axioms OAG.vertexGauge_direct
#print axioms OAG.pathCurv_leftOnly
#print axioms OAG.pathCurv_leftOnly_flat
#print axioms OAG.leftOnly_curved
#print axioms OAG.twoVertex_not_factor
#print axioms OAG.fourCycle_not_factor
#print axioms OAG.complete_graph_factor
-- Proposition 4.3
#print axioms OAG.gauge_reduction
#print axioms OAG.factor_reciprocal_flat
-- Section 3
#print axioms OAG.roleHol_biGauge
#print axioms OAG.starflat_tfae
#print axioms OAG.starflat_explicit
#print axioms OAG.starflat_scalar_attention
#print axioms OAG.starproj_tfae
#print axioms OAG.starproj_scalar_attention
#print axioms OAG.collapsedHol_biGauge
#print axioms OAG.collapsedHol_not_covariant
#print axioms OAG.selfEdge_curvature
#print axioms OAG.ordinary_role_flat
#print axioms OAG.ordinary_single_fiber_curvature
#print axioms OAG.ordinary_factor_only_identity
#print axioms OAG.roleHol_leftOnly
#print axioms OAG.roleHol_leftOnly_flat
#print axioms OAG.roleHol_vertexGauge
#print axioms OAG.role_leading
#print axioms OAG.exp_expansion
#print axioms OAG.quartic_score
#print axioms OAG.base_twist
-- Section 6
#print axioms OAG.alternating_access
#print axioms OAG.symmetric_access
#print axioms OAG.alt_feature
#print axioms OAG.readout_coeff
#print axioms OAG.no_symmetric_from_alternating
#print axioms OAG.no_alternating_from_symmetric
-- Albert
#print axioms OAG.Albert.sc_comm
#print axioms OAG.Albert.sc_unit
#print axioms OAG.Albert.Lmat_mulVec
#print axioms OAG.Albert.rank_beta
#print axioms OAG.Albert.ker_beta
#print axioms OAG.Albert.jordan_basis
#print axioms OAG.Albert.beta_der
-- Proposition 6.1, dimensions
#print axioms OAG.linaccess_dims
#print axioms OAG.finrank_symT
#print axioms OAG.finrank_altT
#print axioms OAG.finrank_range_dm
#print axioms OAG.finrank_symT_orth
-- Example 3.9, the two-head instance
#print axioms OAG.TwoHead.loop_value
#print axioms OAG.TwoHead.not_scalar_attention
#print axioms OAG.Albert.finrank_der
#print axioms OAG.Albert.sc_eq_H3
#print axioms OAG.Albert.oct_alternative
#print axioms OAG.Albert.oct_not_assoc
#print axioms OAG.Albert.jmul_basis
#print axioms OAG.flat_of_factor_routed
-- Proposition 3.6
#print axioms OAG.nfLoop_eq_roleHol
#print axioms OAG.nfLoop_root
#print axioms OAG.nfLoop_self
#print axioms OAG.nf_factor
#print axioms OAG.nfQ_biGauge
#print axioms OAG.nfK_biGauge
#print axioms OAG.nfLoop_biGauge
#print axioms OAG.nf_complete_explicit
#print axioms OAG.nf_complete
#print axioms OAG.nf_complete_routed
-- Corollary 3.5
#print axioms OAG.symm_apply_of_smul₀
#print axioms OAG.roleHol_of_smulFactor
#print axioms OAG.starpos_iff
#print axioms OAG.negEdge_loop
#print axioms OAG.negEdge_not_pos
-- Example 3.10
#print axioms OAG.ThreeHead.det_E
#print axioms OAG.ThreeHead.det_E_ne_zero
#print axioms OAG.ThreeHead.Hh_21
#print axioms OAG.ThreeHead.Hh_31
#print axioms OAG.ThreeHead.Hh_32
#print axioms OAG.ThreeHead.det_comm_Hh
#print axioms OAG.ThreeHead.det_commutator_eq_zero
#print axioms OAG.ThreeHead.no_common_eigenvector
#print axioms OAG.ThreeHead.no_common_eigenvector_Hh
-- Proposition 3.8, matrix form
#print axioms OAG.HeadWidth.inv_ODP
#print axioms OAG.HeadWidth.headWidth_loop
#print axioms OAG.HeadWidth.headWidth_gauge
#print axioms OAG.HeadWidth.headWidth_transported
-- Corollary 3.7 and the paragraph after it
#print axioms OAG.exists_equiv_extension
#print axioms OAG.IsDirectSumOn.congr
#print axioms OAG.IsSumOfTwo.congr
#print axioms OAG.IsScalarSum.congr
#print axioms OAG.isDirectSumOn_iff_fiberSplitting
#print axioms OAG.classify
#print axioms OAG.classify_finrank
#print axioms OAG.classify_scalar
#print axioms OAG.classify_real
#print axioms OAG.classify_complex
#print axioms OAG.isSumOfTwo_iff
#print axioms OAG.not_isSumOfTwo_of_irreducible
#print axioms OAG.not_isSumOfTwo_complexify_of_irreducible
#print axioms OAG.isScalarSum_iff_bases
#print axioms OAG.scalarSum_layer
#print axioms OAG.IsScalarSum.isSumOfTwo
#print axioms OAG.nfLoop_complexify
#print axioms OAG.irreducible_of_det
#print axioms OAG.not_split_of_det
#print axioms OAG.not_isSumOfTwo_of_unipotent
#print axioms OAG.not_isSumOfTwo_complexify_of_unipotent
-- Remark 3.11
#print axioms OAG.classify_root_indep
-- Proposition 3.8 and the paragraph on ranks
#print axioms OAG.HeadSum.edge_factor
#print axioms OAG.HeadSum.bijective_of_edge
#print axioms OAG.HeadSum.headSum_directSum
#print axioms OAG.HeadSum.headSum_layer
#print axioms OAG.HeadSum.headSum_real
#print axioms OAG.HeadSum.headSum_loops
#print axioms OAG.HeadSum.finrank_le_sum_rank
#print axioms OAG.HeadSum.isScalarSum_of_sum_rank
#print axioms OAG.HeadSum.lt_sum_rank_of_not_isScalarSum
-- Layers given by matrices
#print axioms OAG.nfLoop_matrix
#print axioms OAG.not_split_matrix
#print axioms OAG.not_split_of_disc
#print axioms OAG.isScalarSum_complexify
-- Example 3.9, heads of rank one
#print axioms OAG.RankOne.E_eq
#print axioms OAG.RankOne.rows
#print axioms OAG.RankOne.loop_value
#print axioms OAG.RankOne.not_scalar_attention
#print axioms OAG.RankOne.directSum
-- Example 3.9, two heads of full width
#print axioms OAG.TwoHead.matLoop_value
#print axioms OAG.TwoHead.fullWidth_not_split
#print axioms OAG.TwoHead.layer_complex
#print axioms OAG.TwoHead.loop_complex
#print axioms OAG.TwoHead.fullWidth_complex
#print axioms OAG.TwoHead.fullWidth_nearby
#print axioms OAG.TwoHead.fullWidth_positive_weights
-- Example 3.10, conclusion
#print axioms OAG.ThreeHead.Hh_eq_matLoop
#print axioms OAG.ThreeHead.Hh_eq_nfLoop
#print axioms OAG.ThreeHead.threeHead_not_split
#print axioms OAG.ThreeHead.threeHead_nearby
-- Two heads, three tokens, `I + 5N`, the Jordan block, and Section 8
#print axioms OAG.TwoHeadGeneral.twoHead_span
#print axioms OAG.TwoHeadGeneral.twoHead_adjoin
#print axioms OAG.TwoHeadGeneral.twoHead_commute
#print axioms OAG.TwoHeadGeneral.twoHead_eigenvector
#print axioms OAG.TwoHeadGeneral.twoHead_invariant
#print axioms OAG.TwoHeadGeneral.twoHead_scalarSum
#print axioms OAG.TwoHeadGeneral.twoHead_scalarSum_complex
#print axioms OAG.TwoHeadGeneral.threeToken_loops
#print axioms OAG.TwoHeadGeneral.threeToken_eigenvector
#print axioms OAG.TwoHeadGeneral.threeToken_scalarSum
#print axioms OAG.TwoHeadGeneral.threeToken_scalarSum_complex
#print axioms OAG.TwoHeadGeneral.uniform_nilpotent
#print axioms OAG.TwoHeadGeneral.jordan_block
#print axioms OAG.TwoHeadGeneral.needs_four_tokens_three_heads
-- Generic head maps
#print axioms OAG.generic_invertible
#print axioms OAG.generic_twoHead
#print axioms OAG.loop_dichotomy
#print axioms OAG.generic_threeToken
-- Section 2 and Corollary 3.5, softmax
#print axioms OAG.softmax_shift
#print axioms OAG.softmax_layer
#print axioms OAG.positive_iff_softmax
#print axioms OAG.scalar_loop_biGauge
#print axioms OAG.not_softmax_of_neg_loop
#print axioms OAG.negEdge_not_softmax
#print axioms OAG.scalarHeads_factor_iff
#print axioms OAG.scalarHeads_layer
#print axioms OAG.scalarHeads_generic
-- Proposition 3.12, Lemma 3.15 and Remark 3.16
#print axioms OAG.exp_logOne
#print axioms OAG.logOne_exp
#print axioms OAG.logOne_unique
#print axioms OAG.exp2_iff_logOne
#print axioms OAG.role_leading_pq
#print axioms OAG.role_leading_log
#print axioms OAG.role_leading_exp
#print axioms OAG.leading_tensor
#print axioms OAG.base_twist_bilin
#print axioms OAG.base_twist_wedge
#print axioms OAG.role_twist_eq_zero
-- Remark 3.14 and the projective leading term
#print axioms OAG.frobenius_sq
#print axioms OAG.ker_proj0_comp
#print axioms OAG.projScore_eq_zero_iff
#print axioms OAG.projScore_smul
#print axioms OAG.score_orthogonal
#print axioms OAG.idScore_leading
#print axioms OAG.idScore_eight
#print axioms OAG.projScore_leading
#print axioms OAG.projScore_eight
#print axioms OAG.invariant_closure
#print axioms OAG.dil_conj
#print axioms OAG.invariant_shear
#print axioms OAG.no_invariant_score
#print axioms OAG.scores_not_invariant
-- Section 4, single-fiber statements
#print axioms OAG.rooted_iff
#print axioms OAG.roleHol_of_flat
#print axioms OAG.gauge_reduction_iff
#print axioms OAG.complete_graph_iff
#print axioms OAG.cycle_removable_iff
#print axioms OAG.threeCycle_triangle
#print axioms OAG.twoToken_removable_iff
#print axioms OAG.ker_pathCurv
#print axioms OAG.residual_of_fixed
#print axioms OAG.residual_eq_iff_span
#print axioms OAG.determined_iff_span
#print axioms OAG.keyTest_iff
#print axioms OAG.keyTest_iff_self
-- Section 6, the two placements
#print axioms OAG.range_dm_eq_ker
#print axioms OAG.range_dp_eq_ker
#print axioms OAG.range_dm_inf
#print axioms OAG.range_dp_inf
#print axioms OAG.placements_26
#print axioms OAG.alternating_determines
#print axioms OAG.alternating_vanish
-- Section 2, Example 2.1, Lemmas 3.2 and 4.2, Remark 3.11, Section 5 and Section 1
#print axioms OAG.gauge_layer
#print axioms OAG.ordinary_factor
#print axioms OAG.roleHol_frames
#print axioms OAG.roleHol_biGauge_iff
#print axioms OAG.collapsedHol_covariant_iff
#print axioms OAG.flat_of_factor_triangle
#print axioms OAG.vertexGauge_layer
#print axioms OAG.holonomy_vertexGauge_eq
#print axioms OAG.vertexGauge_eq_biGauge
#print axioms OAG.nfLoop_root_dep
#print axioms OAG.rotary_flat
#print axioms OAG.rotary_score
-- Corollary 3.7 for submodules of the root fiber, Remark 3.11 for part (2)
#print axioms OAG.isSumOfTwo_iff_directSum
#print axioms OAG.loopsDiagonalizable_root_indep
-- Corollary 3.5, gauges from any common space
#print axioms OAG.softmax_common_space
-- Remark 3.14, conjugation with a multiple of an orthogonal map
#print axioms OAG.score_similarity
-- The parameter count after Proposition 3.6 and the ranks of Section 8
#print axioms OAG.generic_of_line
#print axioms OAG.generic_injective
#print axioms OAG.generic_ker
#print axioms OAG.hasDerivAt_gauge
#print axioms OAG.conjTangent_apply
#print axioms OAG.scalar_of_commute
#print axioms OAG.exists_injective_real
#print axioms OAG.generic_conj_ker
#print axioms OAG.generic_commutant
#print axioms OAG.generic_conj_rank
#print axioms OAG.nfLoop_of_normalized
#print axioms OAG.gaugeTangent_apply
#print axioms OAG.card_freeEdges
#print axioms OAG.generic_gauge_ker
#print axioms OAG.generic_layer_parameters
#print axioms OAG.generic_invertible_of_ranks
#print axioms OAG.det_eq_zero_of_ranks
-- Proposition 6.1 on the features, the isotypes and the ceilings of Section 6
#print axioms OAG.ext_prodT
#print axioms OAG.dm_symm
#print axioms OAG.dp_symm
#print axioms OAG.realized_alt
#print axioms OAG.realized_sym
#print axioms OAG.realized_alt_both
#print axioms OAG.realized_sym_both
#print axioms OAG.permOn_mul
#print axioms OAG.trace_permOn
#print axioms OAG.finrank_map_dm
#print axioms OAG.finrank_range_dm_s23
#print axioms OAG.dm_isotypes
#print axioms OAG.mem_stdT_iff
#print axioms OAG.two_mul_finrank_map_dm
#print axioms OAG.finrank_map_dm_of_two
#print axioms OAG.permT_mem_stdT
#print axioms OAG.range_dm_eq_sup
#print axioms OAG.inner_permT
#print axioms OAG.ceiling_eq
#print axioms OAG.starProjection_dm
#print axioms OAG.starProjection_dp
#print axioms OAG.starProjection_altT
#print axioms OAG.ceilings
#print axioms OAG.only_symmetric
#print axioms OAG.frames_example
-- Section 6, the canonical form of an antisymmetric matrix
#print axioms OAG.orthonormal_fin_cons
#print axioms OAG.skew_plane
#print axioms OAG.skew_canonical_aux
#print axioms OAG.skew_canonical
#print axioms OAG.antisymmetric_canonical
#print axioms OAG.canonical_mulVec
#print axioms OAG.canonical_gram
#print axioms OAG.antisymmetric_spectrum
-- Section 6, the ceilings on a population
#print axioms OAG.integral_sub_sq
#print axioms OAG.integral_sub_const_sq
#print axioms OAG.tri_apply
#print axioms OAG.continuous_tri
#print axioms OAG.tri_memLp
#print axioms OAG.integral_tri_sq
#print axioms OAG.integral_tri
#print axioms OAG.tri_sub
#print axioms OAG.rSq_white
#print axioms OAG.white_ceiling
#print axioms OAG.stdGaussian_white
#print axioms OAG.gaussian_ceilings
#print axioms OAG.integral_even_mul_odd
#print axioms OAG.rSq_odd
#print axioms OAG.rSq_even
#print axioms OAG.zero_ceiling_alt
#print axioms OAG.zero_ceiling_no_intercept
#print axioms OAG.zero_ceiling_sym
-- Example 3.13, the octonions and the traceless part
#print axioms OAG.Albert.oNorm_mk
#print axioms OAG.Albert.oReal_eq
#print axioms OAG.Albert.oct_norm_mk
#print axioms OAG.Albert.oct_norm
#print axioms OAG.Albert.oct_norm_mul_mk
#print axioms OAG.Albert.oct_norm_mul
#print axioms OAG.Albert.oNorm_eq_zero
#print axioms OAG.Albert.oct_no_zero_divisors
#print axioms OAG.Albert.tr27_apply
#print axioms OAG.Albert.vbasis_traceless
