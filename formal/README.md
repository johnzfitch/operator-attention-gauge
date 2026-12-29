# Lean formalization: "When is operator-valued attention more than scalar attention?"

A Lake project (Lean 4.35.0, Mathlib v4.35.0) that proves the note's general statements for
all fibers, maps and routings, rather than checking them on sampled maps as the scripts in
`../code/` do, and that checks the Albert-algebra numbers the note uses by computation.
`CORRESPONDENCE.md` prints each Lean statement next to the note's statement and says where
the two differ.

## Building

    lake exe cache get              # once: download compiled Mathlib
    lake build                      # builds every file below
    lake env lean OAG/Axioms.lean   # prints the axioms of each main theorem (axioms-round6.log)

The toolchain is installed by `elan` (`~/.elan`). A full build of an earlier version from a warm
Mathlib cache took 42 minutes on an 8-core Windows machine, almost all of it in the
Jordan-identity check of `OAG/AlbertDer.lean` (27 `native_decide` checks, about 3,650 basis
triples), and everything else built in a few minutes. Each file added since then compiles in about
a minute or less.

## What is proved, and where

Fibers are modules over a commutative ring (a field or `ℝ` where a statement needs one);
edge maps are `LinearMap`s, or `LinearEquiv`s where the note assumes invertibility. Edge
maps are given on all pairs of tokens, and every hypothesis and conclusion is restricted to
routed edges or routed triangles, so the values on unrouted pairs play no role. The numbers
are those of the PDF.

| note | Lean | file |
|---|---|---|
| Section 1, rotary positions | `rotary_flat`, `rotary_score` | `OAG/GaugedLayer.lean` |
| Section 2, the layer under a gauge change | `gauge_layer` | `OAG/GaugedLayer.lean` |
| Section 2, softmax weights with positive scalars; two scalar heads | `softmax_shift`; `scalarHeads_layer`, `scalarHeads_factor_iff`, `scalarHeads_generic` | `OAG/Softmax.lean` |
| Example 2.1, one head | `ordinary_role_flat`, `ordinary_single_fiber_curvature`, `ordinary_factor_only_identity`; the factorization `ordinary_factor` | `OAG/RoleComplete.lean`, `OAG/GaugedLayer.lean` |
| Lemma 3.2 | `roleHol_biGauge`; non-covariance of the collapsed loop: `collapsedHol_biGauge`, `collapsedHol_not_covariant`; frames in other spaces `roleHol_frames`, the exact condition `collapsedHol_covariant_iff`, triviality `roleHol_biGauge_iff` | `OAG/RoleComplete.lean`, `OAG/GaugedLayer.lean` |
| Theorem 3.3 (Theorem A) | `starflat_tfae`, `starflat_explicit`, `starflat_scalar_attention` | `OAG/RoleComplete.lean` |
| Corollary 3.4 | `starproj_tfae`, `starproj_scalar_attention` | `OAG/RoleComplete.lean` |
| Corollary 3.5 | `starpos_iff`; the loop of a scalar factorization `roleHol_of_smulFactor`; the three-token counterexample `negEdge_loop`, `negEdge_not_pos`; softmax: `softmax_layer`, `positive_iff_softmax`, `scalar_loop_biGauge`, `not_softmax_of_neg_loop`, `negEdge_not_softmax`, `softmax_common_space` | `OAG/NormalForm.lean`, `OAG/Softmax.lean` |
| Proposition 3.6 | `nfQ`, `nfK`, `nfLoop` (the root gauges and the transported root loop); (1) `nfLoop_eq_roleHol`, `nf_factor`, `nfLoop_root`, `nfLoop_self`; (2) `nfLoop_biGauge` (with `nfQ_biGauge`, `nfK_biGauge`); (3) `nf_complete_routed` (routed edges), `nf_complete` and `nf_complete_explicit` (all pairs, explicit gauges) | `OAG/NormalForm.lean` |
| parameter count after Proposition 3.6 | `card_freeEdges`, `nfLoop_of_normalized`, `generic_commutant`, `generic_conj_rank`, `generic_layer_parameters` (with `hasDerivAt_gauge`) | `OAG/ParameterCount.lean` |
| Corollary 3.7 | definitions `IsDirectSumOn`, `IsFiberSplitting`, `IsSumOfTwo`, `IsScalarSum`; (1) `classify`, `classify_finrank`; (2) `classify_real`, `classify_complex`; (3) `not_isSumOfTwo_of_irreducible`, `isSumOfTwo_iff`, `isSumOfTwo_iff_directSum` | `OAG/Classify.lean` |
| paragraph after Corollary 3.7 | `det_commutator_eq_zero`, `no_common_eigenvector`; `not_split_of_det`; the Jordan block `not_isSumOfTwo_of_unipotent`, `jordan_block` | `OAG/ThreeHead.lean`, `OAG/Classify.lean`, `OAG/TwoHeadGeneral.lean` |
| Proposition 3.8 | `edge_factor`, `bijective_of_edge`, `headSum_directSum`, `headSum_layer`, `headSum_real`, `headSum_loops`; for matrices `headWidth_gauge`, `headWidth_transported`, `headWidth_loop` | `OAG/HeadSum.lean`, `OAG/HeadWidth.lean` |
| paragraphs after Proposition 3.8 | ranks: `finrank_le_sum_rank`, `lt_sum_rank_of_not_isScalarSum`; two heads: `twoHead_adjoin`, `twoHead_commute`, `twoHead_eigenvector`, `twoHead_scalarSum_complex`; three tokens: `threeToken_eigenvector`, `threeToken_scalarSum_complex`; the loop `I + 5N`: `uniform_nilpotent`; generic head maps: `generic_twoHead`, `generic_threeToken` | `OAG/HeadSum.lean`, `OAG/TwoHeadGeneral.lean`, `OAG/Generic.lean` |
| Example 3.9, heads of rank one | `RankOne.loop_value` (`diag(1,12)`), `RankOne.not_scalar_attention`, `RankOne.directSum` | `OAG/TwoHeadSplit.lean` |
| Example 3.9, two heads of full width | `loop_value` (the loop is `-5I + 5Ω`), `not_scalar_attention`; `fullWidth_not_split`, `fullWidth_complex`, `loop_complex`, `fullWidth_nearby`, `fullWidth_positive_weights` | `OAG/TwoHead.lean`, `OAG/TwoHeadSplit.lean` |
| Example 3.10 | `E_00` … `E_33`, `det_E`, `det_E_ne_zero`, `Hh_21`, `Hh_31`, `Hh_32`, `det_comm_Hh`, `no_common_eigenvector_Hh`; `Hh_eq_nfLoop`, `threeHead_not_split`, `threeHead_nearby` | `OAG/ThreeHead.lean`, `OAG/ThreeHeadSplit.lean` |
| Remark 3.11 | `classify_root_indep`, `loopsDiagonalizable_root_indep`; the loops depend on the root: `nfLoop_root_dep` | `OAG/Classify.lean`, `OAG/GaugedLayer.lean` |
| Proposition 3.12 | `role_leading_log` (as stated), `role_leading_exp`, `role_leading_pq`, `role_leading` (product forms), `leading_tensor`; the logarithm `logOne`, `exp2_iff_logOne`; `exp_expansion`; the projective leading term `ker_proj0_comp` | `OAG/LeadingLog.lean`, `OAG/Leading.lean`, `OAG/Scores.lean` |
| Example 3.13 (Albert facts) | `sc_eq_H3`, `oct_alternative`, `oct_not_assoc`; `sc_comm`, `sc_unit`, `jordan_basis`; `rank_beta`, `ker_beta`; `beta_der`; `finrank_der`; `oct_norm`, `oct_norm_mul`, `oct_no_zero_divisors`, `vbasis_traceless` | `OAG/AlbertFromOctonions.lean`, `OAG/Albert.lean`, `OAG/AlbertDer.lean`, `OAG/AlbertDerDim.lean`, `OAG/AlbertNorm.lean` |
| Remark 3.14 | `idScore_leading`, `idScore_eight`, `projScore_leading`, `projScore_eight`, `projScore_eq_zero_iff`, `projScore_smul`, `score_orthogonal`, `score_similarity`, `scores_not_invariant`, `invariant_closure`, `no_invariant_score`; `quartic_score` | `OAG/Scores.lean`, `OAG/Leading.lean` |
| Lemma 3.15 | `base_twist`; any tokens and the wedge form: `base_twist_bilin`, `base_twist_wedge` | `OAG/Leading.lean`, `OAG/LeadingLog.lean` |
| Remark 3.16 | `role_twist_eq_zero` | `OAG/LeadingLog.lean` |
| Section 4, the criterion with a root | `rooted_iff`, `roleHol_of_flat` | `OAG/SingleFiber.lean` |
| Definition 4.1 | `pathCurv`, `cochain`, `residual`, `FlatAt`, `pathCurv_eq_holonomy` | `OAG/Curvature.lean` |
| Lemma 4.2 | `residual_eq_pathCurv`, `residual_zero_iff`, `flat_iff_holonomy`, `flat_of_factor`; one triangle: `flat_of_factor_triangle` | `OAG/Curvature.lean`, `OAG/GaugedLayer.lean` |
| Proposition 4.3 | `gauge_reduction_iff` (as stated, edge maps on the routed edges); `gauge_reduction` (⇒), `flat_of_factor_routed` (⇐) | `OAG/RoutedOnly.lean`, `OAG/GaugeReduction.lean` |
| Corollary 4.4 | `complete_graph_iff`; `complete_graph_factor` (⇒) | `OAG/RoutedOnly.lean`, `OAG/Curvature.lean` |
| Remark 4.5 | `cycle_removable_iff` (every length `n ≥ 4`, every `A`), `threeCycle_triangle`, `twoToken_removable_iff`; instances over `ℚ`: `twoVertex_not_factor`, `fourCycle_not_factor` | `OAG/SingleFiber.lean`, `OAG/Curvature.lean` |
| Remark 4.7 | `selfEdge_curvature` | `OAG/RoleComplete.lean` |
| Remark 4.8 | `ker_pathCurv`, `residual_of_fixed`, `residual_eq_iff_span`, `determined_iff_span` | `OAG/SingleFiber.lean` |
| Remark 4.10 | `keyResidual_eq`, `keyResidual_flat`; on the routed edges `keyTest_iff`, `keyTest_iff_self` | `OAG/Curvature.lean`, `OAG/SingleFiber.lean` |
| Construction 5.1, Lemma 5.2 | `vertexGauge`, `pathCurv_vertexGauge`, `flat_vertexGauge_iff`, `holonomy_vertexGauge`, `vertexGauge_direct`; the layer `vertexGauge_layer`, the holonomy in one statement `holonomy_vertexGauge_eq` | `OAG/Curvature.lean`, `OAG/GaugedLayer.lean` |
| paragraph after Lemma 5.2 | `roleHol_vertexGauge`, `vertexGauge_eq_biGauge`, `roleHol_biGauge_iff` | `OAG/RoleComplete.lean`, `OAG/GaugedLayer.lean` |
| Proposition 5.3 | `pathCurv_leftOnly`, `pathCurv_leftOnly_flat`, `leftOnly_curved` | `OAG/Curvature.lean` |
| Remark 5.4 | `roleHol_leftOnly`, `roleHol_leftOnly_flat` | `OAG/RoleComplete.lean` |
| Proposition 6.1, spans | `alternating_access`, `symmetric_access`, `alt_feature`, `readout_coeff`, `no_symmetric_from_alternating`, `no_alternating_from_symmetric`; readouts of the features: `realized_alt`, `realized_sym`, `realized_alt_both`, `realized_sym_both` | `OAG/LinearAccess.lean`, `OAG/Isotypes.lean` |
| Proposition 6.1, dimensions | `linaccess_dims`, `finrank_symT`, `finrank_altT`, `finrank_range_dm`, `finrank_symT_orth`; the other placement `finrank_range_dm_s23` | `OAG/LinearAccessDim.lean`, `OAG/Isotypes.lean` |
| Section 6, the case `n = 26` and the two placements | `placements_26`, `range_dm_inf`, `range_dp_inf`, `alternating_determines`, `alternating_vanish` | `OAG/Placements.lean` |
| Section 6, `I - s` on the isotypes and the `R²` ceilings | `dm_isotypes`, `mem_stdT_iff`, `finrank_map_dm_of_two`, `range_dm_eq_sup`; `ceiling_eq`, `ceilings`; on a population: `white_ceiling`, `gaussian_ceilings`, `zero_ceiling_alt`, `zero_ceiling_no_intercept`, `zero_ceiling_sym` | `OAG/Isotypes.lean`, `OAG/Ceilings.lean` |
| Section 6, last paragraph | the canonical form `antisymmetric_canonical`, `skew_canonical`; eigenvalues, singular values and planes `antisymmetric_spectrum`; `only_symmetric`, `frames_example` | `OAG/Antisymmetric.lean`, `OAG/Isotypes.lean` |
| Section 8, at least four tokens and three heads | `needs_four_tokens_three_heads` | `OAG/TwoHeadGeneral.lean` |
| Section 8, generic invertibility once the ranks add up | `generic_invertible_of_ranks`; the condition is needed: `det_eq_zero_of_ranks` | `OAG/ParameterCount.lean` |

### What is not proved

- Examples 2.2 and 5.5 and Remark 4.6, which describe the Albert layer or are discussion.
- Example 4.9, in this project. It is proved over `ℝ` in `lean/RotationSeparation/FixedFrame.lean` of the
  repository `lean-proofs` (`exists_fixed_frame`, `three_le_finrank_fixJ`, `three_le_finrank_ker_of_holonomy`, `generic_payload`).
- For Example 3.13: that `Λ²V` is the sum of the irreducible `F₄`-modules `𝟓𝟐` and `𝟐𝟕𝟑`, that
  `Der J` is the Lie algebra of `F₄`, the small-loop law `b(u, v) = ½[L_u, L_v]`, and the Cartan
  parity used in Remark 3.14. The note cites these.
- Proposition 4.3: that the condition on edge paths is simple connectivity of the 2-complex of
  routed triangles.
- Section 6: the facts about `F₄` (its invariant trilinear forms, and the parts of the `𝟐𝟕𝟑` in
  the isotypes) and the training check.
- Section 1: the reading of Theorem 3.3 on a bipartite graph.
- Remark 3.14: that no gauges other than those that preserve the inner product up to a factor leave
  the two scores unchanged. The note proves this in one line; Lean has the other direction
  (`score_similarity`).
- The numerical checks of Section 7.

## Where the formal statement differs from the note

- **Proposition 4.3.** The note states the hypothesis in the form Lean uses: every
  vertex is reachable from `r` along routed edges, and any two edge paths with the same
  endpoints are related by inserting or deleting backtracks and by replacing the two-step
  side of a routed triangle by its direct edge (`Move`, `Relation.EqvGen`). That is the
  edge-path form of simple connectivity of the 2-complex whose 2-cells are the routed
  triangles; the bridge to the topological notion is not formalized.
- **Corollary 3.7.** `IsDirectSumOn` is the definition in the text before the corollary: after a
  change of frames, every fiber is one space `U = ⨁ U_a` and every routed edge map preserves
  every `U_a`. `isDirectSumOn_iff_fiberSplitting` proves that this is the same as a splitting of
  every query fiber and every key fiber that the routed edge maps respect. The complex layer in
  part (2) is the real one, tensored with `ℂ`. "A direct sum of two nonzero layers"
  (`IsSumOfTwo`) counts a layer as nonzero when one of its fibers is; with a root, self-edges and
  invertible edge maps this is `U = U_1 ⊕ U_2` with both `U_a` nonzero
  (`isSumOfTwo_iff_directSum`).
- **Generic head maps** (the paragraphs after Proposition 3.8, and Section 8). "Generic" is an
  open dense set in the space of families of real `d × d` head maps, for fixed weights that do not
  all vanish on any routed edge.
- **The parameter count after Proposition 3.6.** "Parameters that no gauge change removes" is the
  codimension of the tangent space of the gauge orbit at a generic layer
  (`generic_layer_parameters`); "generic" is again an open dense set.
- **Proposition 3.12 and Remark 3.14.** Mathlib defines a logarithm on Banach algebras
  (`NormedSpace.log`) but does not yet prove the near-identity estimates relating it to
  `exp`, and has no Baker–Campbell–Hausdorff formula. `OAG/LeadingLog.lean` takes the logarithm
  near the identity to be the local inverse of `exp` from the inverse function theorem
  (`logOne`), and proves that `log T_ε = ε² a + O(ε⁴)` is the same as `T_ε = 1 + ε² a + O(ε⁴)` for
  families that tend to the identity (`exp2_iff_logOne`). `role_leading_log` is the proposition
  in the note's form, in any complete normed ℝ-algebra; that `T_ε(x, y)` tends to the identity is
  an explicit hypothesis. `role_leading_pq` is the product form, which Section 7 of the note
  describes. The scores of Remark 3.14 are stated for real matrices with the Frobenius norm.
- **Proposition 6.1.** `V = ℝⁿ` with the standard inner product, and `V ⊗ V ⊗ V` is
  `EuclideanSpace ℝ (Fin 3 → Fin n)`. The isotypes are the totally symmetric tensors
  (`symT`), the totally alternating ones (`altT`) and the orthogonal complement of their sum
  (`stdT`); the dimension formulas are proved through traces of projections (the trace of a
  slot permutation counts the index maps it fixes). `mem_stdT_iff` describes `stdT` by the
  slot permutations: the tensors killed by `1 + c + c²`, `c` the three-cycle. The worked case
  `n = 26` is `placements_26`.
- **The Albert example.** The table is albert-engine's exact `H₃(𝕆)` over `ℚ`
  (`OAG/AlbertData.lean`, generated by `data/make_beta_certificate.py`), and
  `sc_eq_H3` proves it equal to the structure-constant table of `H₃(𝕆)` built in Lean from
  three Cayley–Dickson doublings of `ℚ` and the product `(XY + YX)/2` of Hermitian octonion
  matrices. So the table is the Albert algebra by construction, up to reading the 60 lines
  of definitions in `OAG/AlbertFromOctonions.lean` against the textbook construction;
  `OAG/AlbertNorm.lean` shows that these octonions are the division algebra (`oct_norm`,
  `oct_no_zero_divisors`). On the traceless part `V`, `β(u ∧ v) = [L_u, L_v]` has rank 52 on
  `Λ²V` (dimension 325), so its kernel has dimension 273 (`rank_beta`, `ker_beta`); every
  `[L_u, L_v]` is a derivation (`beta_der`); and the derivation algebra has dimension exactly 52
  and equals the image of `β` (`finrank_der`). The note cites the finer statement that the kernel
  and a complement are the irreducible `𝟐𝟕𝟑` and `𝟓𝟐` of `F₄`; irreducibility is not formalized
  here, nor are the other Albert facts the note cites (the small-loop law and Cartan parity). They
  are proved over `ℝ` in my other Lean project, the repository [`lean-proofs`](https://github.com/johnzfitch/lean-proofs): `irreducible_273` in
  `lean/AlbertCarrier` and `irreducible_f4` in `lean/WeightFourDatum` for the two summands, and
  `small_loop` and `parity` in `lean/AlbertPairChannels`. That `Der J` is the Lie algebra `𝔣₄` is
  cited. That every element of `F₄` fixes a Jordan frame is proved in `lean/RotationSeparation`,
  which is not part of this project either.
- **Edge maps on unrouted pairs.** Several theorems take an isomorphism `T i j` for every pair.
  `exists_equiv_extension` shows that with self-edges and a root a family that is bijective on
  the routed edges extends to all pairs, so nothing is lost. `gauge_reduction_iff` and
  `complete_graph_iff` are stated for maps on the routed edges.

`CORRESPONDENCE.md` lists the smaller differences.

## Trust

`lake env lean OAG/Axioms.lean` prints the axioms of every main theorem. Every theorem
outside the Albert files depends only on Lean's standard axioms `propext`,
`Classical.choice` and `Quot.sound`; that includes Theorem 3.3, Corollary 3.7, Proposition
4.3, the expansions of Section 3, Proposition 6.1 with its dimension formulas, and Examples
3.9 and 3.10, which are checked by the kernel with `norm_num` over `ℝ`. The printout is saved
in `axioms-round6.log`.

The Albert theorems also use `native_decide` for their finite computations on the
27-dimensional table: the octonion construction and its comparison with the table, the rank
certificate, the Jordan identity, the derivation checks, and the rank certificate for the
derivation equations. `native_decide` evaluates the check with compiled code instead of
reducing it in the kernel, so it trusts Lean's compiler and runtime as well as the kernel.
In this Lean version each such check adds its own axiom, named
`<theorem>._native.native_decide.ax_1_1`, and `#print axioms` lists exactly those.

The numbers 52 and 273 are also proved without `native_decide`, in two folders of my other Lean project, the repository [`lean-proofs`](https://github.com/johnzfitch/lean-proofs), on models built from the octonions and not on this table. In
`lean/WeightFourDatum`, over `ℝ`, `finrank_f4` is `dim Der J = 52` for the Albert algebra `J`,
`D2_surjective` and `finrank_W273` say that `a ∧ b ↦ D_{a,b}` maps `Λ²V` onto `Der J` with a kernel
of dimension 273, `irreducible_f4` says that `Der J` is an irreducible representation of the
automorphism group, and `not_assoc` is the nonassociativity of the octonions. In
`lean/AlbertCarrier`, `irreducible_273` says the same of the kernel. In
`lean/EiconalAlgebra`, `four_rows_occur` has the dimensions 26 and 52 over every field of
characteristic zero. Nothing here imports that project.

The certificates are witnesses, not assumptions. For `rank_beta`, Lean recomputes the matrix
of `β` from the structure constants and checks that every row is the stated combination of
52 pivot rows and that the stated inverse inverts the 52 × 52 pivot minor. For
`finrank_der`, it checks that a 677 × 677 minor of the derivation equations is block lower
triangular, with a 565 × 565 lower-triangular block with nonzero diagonal and a 112 × 112
block whose stated inverse is checked (`data/make_der_certificate.py` writes the data). A
wrong certificate makes the check fail; it cannot make a false statement pass.

Removing the compiler from the trusted base would mean running these checks in the kernel
(`decide +kernel`). That is not done. As the data is stored now (structure constants parsed
from a string, matrices as functions with `Finset` sums) kernel reduction is impractical;
it would need the table in a kernel-friendly form, and the Jordan check alone is a few
hundred million rational operations. The same numbers are confirmed independently in
exact rational arithmetic in Python (`data/make_beta_certificate.py`,
`data/make_der_certificate.py`, and the scripts in `../code/`).
