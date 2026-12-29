/-
The softmax reading of positive loops, Corollary 3.5 of "When is operator-valued attention more
than scalar attention?" with the paragraph after it, and the two statements of Section 2 that
prepare it: the absorption of the row sums into the receiver gauge, and the two scalar heads.

The sources of token `i` are the finite set `src i`; an edge `j → i` is routed when `j ∈ src i`.
`softmax s ℓ j = exp (ℓ j) / Σ_{k ∈ s} exp (ℓ k)`.

`softmax_shift`: with `μ > 0`, `softmax(ℓ)_j μ_j = Z softmax(ℓ + log μ)_j`, `Z` the row sum.
`softmax_layer`: so a positive factorization turns softmax attention with logits `ℓ` into softmax
attention with logits `ℓ + log μ`, and `Z_i` goes into the receiver gauge.
`positive_iff_softmax`: for softmax weights, every loop through the root is a positive scalar if
and only if the layer is, in some query and key gauges, softmax attention for some logits.
`scalar_loop_biGauge`, `not_softmax_of_neg_loop`: the scalar of a scalar loop is the same in every
gauge, and one negative loop excludes softmax attention for all logits and all gauges.

`scalarHeads_factor_iff`, `scalarHeads_generic`: the two heads `I` and `2 I` of Section 2 on three
causal tokens.
-/
import OAG.NormalForm

namespace OAG

open Finset

/-- Softmax over a finite set of sources. -/
noncomputable def softmax {ι : Type*} (s : Finset ι) (ℓ : ι → ℝ) (j : ι) : ℝ :=
  Real.exp (ℓ j) / ∑ k ∈ s, Real.exp (ℓ k)

section softmax

variable {ι : Type*}

theorem sum_exp_pos {s : Finset ι} {j : ι} (hj : j ∈ s) (ℓ : ι → ℝ) :
    0 < ∑ k ∈ s, Real.exp (ℓ k) :=
  sum_pos (fun _ _ => Real.exp_pos _) ⟨j, hj⟩

theorem softmax_pos {s : Finset ι} {j : ι} (hj : j ∈ s) (ℓ : ι → ℝ) : 0 < softmax s ℓ j :=
  div_pos (Real.exp_pos _) (sum_exp_pos hj ℓ)

theorem sum_softmax {s : Finset ι} (hs : s.Nonempty) (ℓ : ι → ℝ) :
    ∑ j ∈ s, softmax s ℓ j = 1 := by
  obtain ⟨j, hj⟩ := hs
  simp only [softmax]
  rw [← sum_div, div_self (sum_exp_pos hj ℓ).ne']

/-- Section 2: if the scalars `μ_j` are positive, the coefficients `softmax(ℓ)_j μ_j`, divided by
their row sum `Z = Σ_k softmax(ℓ)_k μ_k`, are `softmax(ℓ + log μ)_j`. -/
theorem softmax_shift {s : Finset ι} (ℓ μ : ι → ℝ) (hμ : ∀ j ∈ s, 0 < μ j) {j : ι} (hj : j ∈ s) :
    0 < ∑ k ∈ s, softmax s ℓ k * μ k ∧
      softmax s ℓ j * μ j =
        (∑ k ∈ s, softmax s ℓ k * μ k) * softmax s (fun k => ℓ k + Real.log (μ k)) j := by
  have h1 : ∀ k ∈ s, Real.exp (ℓ k + Real.log (μ k)) = Real.exp (ℓ k) * μ k := fun k hk => by
    rw [Real.exp_add, Real.exp_log (hμ k hk)]
  have h2 : ∑ k ∈ s, softmax s ℓ k * μ k =
      (∑ k ∈ s, Real.exp (ℓ k) * μ k) / ∑ k ∈ s, Real.exp (ℓ k) := by
    rw [sum_div]
    exact sum_congr rfl fun k _ => by rw [softmax]; ring
  have h3 : 0 < ∑ k ∈ s, Real.exp (ℓ k) * μ k :=
    sum_pos (fun k hk => mul_pos (Real.exp_pos _) (hμ k hk)) ⟨j, hj⟩
  have h4 := sum_exp_pos hj ℓ
  refine ⟨by rw [h2]; positivity, ?_⟩
  rw [h2, softmax, softmax, h1 j hj, sum_congr rfl h1]
  field_simp

variable {WQ WK : ι → Type*} [∀ i, AddCommGroup (WQ i)] [∀ i, Module ℝ (WQ i)]
  [∀ i, AddCommGroup (WK i)] [∀ i, Module ℝ (WK i)]

/-- **Corollary 3.5**, second sentence: let the weights be `softmax(ℓ_i)` over the sources of `i`
and let the edge maps be `μ_ij C^Q_i (C^K_j)⁻¹` with `μ_ij > 0`. Then in the receiver gauge
`Z_i C^Q_i`, `Z_i = Σ_j softmax(ℓ_i)_j μ_ij`, which does not depend on the source gauges, the layer
is softmax attention with logits `ℓ_ij + log μ_ij` on the payloads `(C^K_j)⁻¹ w_j`. -/
theorem softmax_layer {U : Type*} [AddCommGroup U] [Module ℝ U] (src : ι → Finset ι)
    (hne : ∀ i, (src i).Nonempty) (ℓ μ : ι → ι → ℝ) (hμ : ∀ i, ∀ j ∈ src i, 0 < μ i j)
    (T : ∀ i j, WK j ≃ₗ[ℝ] WQ i) (CQ : ∀ i, U ≃ₗ[ℝ] WQ i) (CK : ∀ j, U ≃ₗ[ℝ] WK j)
    (hT : ∀ i, ∀ j ∈ src i, ∀ x, T i j x = μ i j • CQ i ((CK j).symm x)) :
    ∃ CQ' : ∀ i, U ≃ₗ[ℝ] WQ i,
      (∀ i u, CQ' i u = (∑ k ∈ src i, softmax (src i) (ℓ i) k * μ i k) • CQ i u) ∧
      ∀ i (w : ∀ j, WK j),
        (CQ' i).symm (∑ j ∈ src i, softmax (src i) (ℓ i) j • T i j (w j)) =
          ∑ j ∈ src i, softmax (src i) (fun k => ℓ i k + Real.log (μ i k)) j •
            (CK j).symm (w j) := by
  have hZ : ∀ i, (∑ k ∈ src i, softmax (src i) (ℓ i) k * μ i k) ≠ 0 := fun i => by
    obtain ⟨j, hj⟩ := hne i
    exact (softmax_shift (ℓ i) (μ i) (hμ i) hj).1.ne'
  refine ⟨fun i => (CQ i).trans (LinearEquiv.smulOfNeZero ℝ (WQ i) _ (hZ i)), fun i u => rfl,
    fun i w => ?_⟩
  have h1 : ∀ u, (CQ i).trans (LinearEquiv.smulOfNeZero ℝ (WQ i) _ (hZ i)) u =
      (∑ k ∈ src i, softmax (src i) (ℓ i) k * μ i k) • CQ i u := fun u => rfl
  rw [LinearEquiv.symm_apply_eq, map_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [hT i j hj, smul_smul, (softmax_shift (ℓ i) (μ i) (hμ i) hj).2, map_smul, h1, smul_smul,
    mul_comm]

/-- **Corollary 3.5** for softmax weights: assume every token is among its own sources and the
root `r` is a source of every token. For the weights `softmax(ℓ_i)`, every role-complete loop
through the root on a routed edge is a positive multiple of the identity if and only if there are
query and key gauges in which the layer is softmax attention for some logits `ℓ'`. -/
theorem positive_iff_softmax [DecidableEq ι] (src : ι → Finset ι) (hself : ∀ t, t ∈ src t) (r : ι)
    (hroot : ∀ i, r ∈ src i) (ℓ : ι → ι → ℝ) (T : ∀ i j, WK j ≃ₗ[ℝ] WQ i) :
    (∀ i, ∀ j ∈ src i, ∃ c : ℝ, 0 < c ∧ ∀ y, roleHol T i j r y = c • y) ↔
      ∃ (ℓ' : ι → ι → ℝ) (CQ : ∀ i, WK r ≃ₗ[ℝ] WQ i) (CK : ∀ j, WK r ≃ₗ[ℝ] WK j),
        ∀ i (w : ∀ j, WK j),
          (CQ i).symm (∑ j ∈ src i, softmax (src i) (ℓ i) j • T i j (w j)) =
            ∑ j ∈ src i, softmax (src i) (ℓ' i) j • (CK j).symm (w j) := by
  have hpos := starpos_iff (fun j i => j ∈ src i) hself r hroot T
  constructor
  · intro h
    obtain ⟨μ, CQ, CK, hμ, hT⟩ := hpos.mp fun i j hj => h i j hj
    obtain ⟨CQ', -, h'⟩ := softmax_layer src (fun i => ⟨r, hroot i⟩) ℓ μ hμ T CQ CK hT
    exact ⟨_, CQ', CK, h'⟩
  · rintro ⟨ℓ', CQ, CK, h⟩ i j hj
    refine hpos.mpr ⟨fun i j => softmax (src i) (ℓ' i) j / softmax (src i) (ℓ i) j, CQ, CK,
      fun i j hj => div_pos (softmax_pos hj _) (softmax_pos hj _), fun i j hj x => ?_⟩ i j hj
    have h1 := h i (Pi.single j x)
    rw [sum_eq_single_of_mem j hj fun k _ hk => by rw [Pi.single_eq_of_ne hk]; simp,
      sum_eq_single_of_mem j hj fun k _ hk => by rw [Pi.single_eq_of_ne hk]; simp,
      Pi.single_eq_same, LinearEquiv.symm_apply_eq, map_smul] at h1
    have h2 := (softmax_pos hj (ℓ i)).ne'
    change T i j x = (softmax (src i) (ℓ' i) j / softmax (src i) (ℓ i) j) • CQ i ((CK j).symm x)
    rw [div_eq_inv_mul, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ h2, one_smul]

/-- In `positive_iff_softmax` the gauges start from the root fiber. Nothing is lost: gauges from any
common space `U`, as in Section 2, give gauges from the root fiber with the same logits. -/
theorem softmax_common_space (src : ι → Finset ι) (r : ι) (ℓ ℓ' : ι → ι → ℝ)
    (T : ∀ i j, WK j ≃ₗ[ℝ] WQ i) {U : Type*} [AddCommGroup U] [Module ℝ U]
    (CQ : ∀ i, U ≃ₗ[ℝ] WQ i) (CK : ∀ j, U ≃ₗ[ℝ] WK j)
    (h : ∀ i (w : ∀ j, WK j), (CQ i).symm (∑ j ∈ src i, softmax (src i) (ℓ i) j • T i j (w j)) =
      ∑ j ∈ src i, softmax (src i) (ℓ' i) j • (CK j).symm (w j)) :
    ∃ (CQ' : ∀ i, WK r ≃ₗ[ℝ] WQ i) (CK' : ∀ j, WK r ≃ₗ[ℝ] WK j), ∀ i (w : ∀ j, WK j),
      (CQ' i).symm (∑ j ∈ src i, softmax (src i) (ℓ i) j • T i j (w j)) =
        ∑ j ∈ src i, softmax (src i) (ℓ' i) j • (CK' j).symm (w j) := by
  refine ⟨fun i => (CK r).symm.trans (CQ i), fun j => (CK r).symm.trans (CK j), fun i w => ?_⟩
  have h1 := congrArg (CK r) (h i w)
  rw [map_sum] at h1
  simpa using h1

/-- The paragraph after Corollary 3.5: the scalar of a scalar loop, and so its sign, is the same
in every gauge. -/
theorem scalar_loop_biGauge {K : Type*} [CommRing K] {ι : Type*} {WQ WK : ι → Type*}
    [∀ i, AddCommGroup (WQ i)] [∀ i, Module K (WQ i)] [∀ i, AddCommGroup (WK i)]
    [∀ i, Module K (WK i)] (T : ∀ i j, WK j ≃ₗ[K] WQ i) (gQ : ∀ i, WQ i ≃ₗ[K] WQ i)
    (gK : ∀ i, WK i ≃ₗ[K] WK i) (i j k : ι) (c : K) :
    (∀ y, roleHol (biGauge T gQ gK) i j k y = c • y) ↔ ∀ y, roleHol T i j k y = c • y := by
  have key : ∀ y, roleHol (biGauge T gQ gK) i j k (gQ i y) = gQ i (roleHol T i j k y) := by
    intro y; rw [roleHol_biGauge]; simp
  constructor
  · intro h y
    apply (gQ i).injective
    rw [← key, h, map_smul]
  · intro h y
    obtain ⟨x, rfl⟩ := (gQ i).surjective y
    rw [key, h, map_smul]

/-- The paragraph after Corollary 3.5: if one loop through the root on a routed edge is a negative
multiple of the identity of a nonzero fiber, then for no softmax weights, no logits and no query
and key gauges is the layer softmax attention. -/
theorem not_softmax_of_neg_loop [DecidableEq ι] (src : ι → Finset ι) (hself : ∀ t, t ∈ src t)
    (r : ι) (hroot : ∀ i, r ∈ src i) (ℓ : ι → ι → ℝ) (T : ∀ i j, WK j ≃ₗ[ℝ] WQ i) {i j : ι}
    (hj : j ∈ src i) [Nontrivial (WQ i)] (c : ℝ) (hc : c < 0)
    (h : ∀ y, roleHol T i j r y = c • y) :
    ¬ ∃ (ℓ' : ι → ι → ℝ) (CQ : ∀ i, WK r ≃ₗ[ℝ] WQ i) (CK : ∀ j, WK r ≃ₗ[ℝ] WK j),
        ∀ i (w : ∀ j, WK j),
          (CQ i).symm (∑ j ∈ src i, softmax (src i) (ℓ i) j • T i j (w j)) =
            ∑ j ∈ src i, softmax (src i) (ℓ' i) j • (CK j).symm (w j) := by
  intro h1
  obtain ⟨d, hd, hd'⟩ := (positive_iff_softmax src hself r hroot ℓ T).mpr h1 i j hj
  obtain ⟨y, hy⟩ := exists_ne (0 : WQ i)
  have h2 : (c - d) • y = 0 := by rw [sub_smul, ← h, ← hd', sub_self]
  rcases smul_eq_zero.mp h2 with h3 | h3
  · linarith
  · exact hy h3

/-- The paragraph after Corollary 3.5, the example: on three causal tokens with every edge map
`I` except `T_{3←2} = -I`, no gauge makes the layer softmax attention with shifted logits. -/
theorem negEdge_not_softmax (M : Type*) [AddCommGroup M] [Module ℝ M] [Nontrivial M]
    (ℓ : Fin 3 → Fin 3 → ℝ) :
    ¬ ∃ (ℓ' : Fin 3 → Fin 3 → ℝ) (CQ CK : Fin 3 → M ≃ₗ[ℝ] M), ∀ i (w : Fin 3 → M),
      (CQ i).symm (∑ j ∈ Iic i, softmax (Iic i) (ℓ i) j • negEdge (K := ℝ) M i j (w j)) =
        ∑ j ∈ Iic i, softmax (Iic i) (ℓ' i) j • (CK j).symm (w j) :=
  not_softmax_of_neg_loop (WQ := fun _ => M) (WK := fun _ => M) (fun i => Iic i)
    (fun t => mem_Iic.mpr le_rfl) 0 (fun i => mem_Iic.mpr (Fin.zero_le i)) ℓ
    (negEdge (K := ℝ) M) (i := 2) (j := 1) (by decide) (-1) (by norm_num)
    fun y => by rw [negEdge_loop, neg_one_smul]

end softmax

/-! ### The two scalar heads of Section 2 -/

section scalarHeads

/-- On three causal tokens the family `c_ij I` with nonzero `c_ij` on the routed edges is
`C^Q_i (C^K_j)⁻¹` there if and only if `c₃₂ c₂₁ = c₂₂ c₃₁` (the text's numbering; the tokens are
`0, 1, 2` here). -/
theorem scalarHeads_factor_iff {K : Type*} [Field K] (M : Type*) [AddCommGroup M] [Module K M]
    [Nontrivial M] (c : Fin 3 → Fin 3 → K) (hc : ∀ i j, j ≤ i → c i j ≠ 0) :
    (∃ CQ CK : Fin 3 → M ≃ₗ[K] M, ∀ i j, j ≤ i → ∀ x, c i j • x = CQ i ((CK j).symm x)) ↔
      c 2 1 * c 1 0 = c 1 1 * c 2 0 := by
  constructor
  · rintro ⟨CQ, CK, h⟩
    obtain ⟨x, hx⟩ := exists_ne (0 : M)
    have hu : c 1 1 • CK 1 ((CQ 1).symm x) = x := by
      rw [h 1 1 le_rfl, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
    have hu' : c 2 1 • CK 1 ((CQ 1).symm x) = CQ 2 ((CQ 1).symm x) := by
      rw [h 2 1 (by decide), LinearEquiv.symm_apply_apply]
    have h1 : c 1 1 • CQ 2 ((CQ 1).symm x) = c 2 1 • x := by rw [← hu', smul_comm, hu]
    have h2 : ∀ y, c 2 0 • y = CQ 2 ((CQ 1).symm (c 1 0 • y)) := by
      intro y
      rw [h 1 0 (by decide), LinearEquiv.symm_apply_apply, h 2 0 (by decide)]
    have h3 := h2 x
    rw [map_smul, map_smul] at h3
    have h4 : (c 2 1 * c 1 0 - c 1 1 * c 2 0) • x = 0 := by
      rw [sub_smul, mul_smul, mul_smul, h3, smul_comm (c 1 1), h1, smul_comm (c 2 1), sub_self]
    rcases smul_eq_zero.mp h4 with h5 | h5
    · exact sub_eq_zero.mp h5
    · exact absurd h5 hx
  · intro h
    have h0 : ∀ i, c i 0 ≠ 0 := fun i => hc i 0 (Fin.zero_le i)
    have h1 : ∀ i, c i 0 / c i i ≠ 0 := fun i => div_ne_zero (h0 i) (hc i i le_rfl)
    refine ⟨fun i => LinearEquiv.smulOfNeZero K M _ (h0 i),
      fun j => LinearEquiv.smulOfNeZero K M _ (h1 j), fun i j hji x => ?_⟩
    have h2 : (LinearEquiv.smulOfNeZero K M _ (h1 j)).symm x = (c j 0 / c j j)⁻¹ • x := by
      rw [LinearEquiv.symm_apply_eq]
      change x = (c j 0 / c j j) • ((c j 0 / c j j)⁻¹ • x)
      rw [smul_smul, mul_inv_cancel₀ (h1 j), one_smul]
    rw [h2]
    change _ = c i 0 • ((c j 0 / c j j)⁻¹ • x)
    rw [smul_smul]
    congr 1
    have ha := h0 i; have hb := h0 j; have hd := hc j j le_rfl
    by_cases hj : j = 0
    · subst hj; field_simp
    · by_cases hij : i = j
      · subst hij; field_simp
      · have hj1 : j = 1 := by
          have := i.isLt; have h3 : (j : ℕ) ≤ i := hji
          have h4 : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
          have h5 : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
          exact Fin.ext (by simp; omega)
        have hi2 : i = 2 := by
          have := i.isLt; have h3 : (j : ℕ) ≤ i := hji
          have h4 : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
          have h5 : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
          exact Fin.ext (by simp; omega)
        subst hj1 hi2
        field_simp
        linear_combination h

/-- The effective scalars `c_ij = α¹_ij + 2 α²_ij` of the two heads `M₁ = I` and `M₂ = 2 I`, with
softmax weights on the causal sources given by the logits `ℓ 0` and `ℓ 1`. -/
noncomputable def headScalar (ℓ : Fin 2 → Fin 3 → Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  softmax (Iic i) (ℓ 0 i) j + 2 * softmax (Iic i) (ℓ 1 i) j

theorem headScalar_pos (ℓ : Fin 2 → Fin 3 → Fin 3 → ℝ) {i j : Fin 3} (h : j ≤ i) :
    0 < headScalar ℓ i j := by
  have h1 := softmax_pos (mem_Iic.mpr h) (ℓ 0 i)
  have h2 := softmax_pos (mem_Iic.mpr h) (ℓ 1 i)
  rw [headScalar]; positivity

/-- Section 2: the layer of the two heads `I` and `2 I` is scalar attention with the weights
`c_ij`. -/
theorem scalarHeads_layer (M : Type*) [AddCommGroup M] [Module ℝ M]
    (ℓ : Fin 2 → Fin 3 → Fin 3 → ℝ) (i : Fin 3) (w : Fin 3 → M) :
    ∑ j ∈ Iic i, softmax (Iic i) (ℓ 0 i) j • w j +
        ∑ j ∈ Iic i, softmax (Iic i) (ℓ 1 i) j • ((2 : ℝ) • w j) =
      ∑ j ∈ Iic i, headScalar ℓ i j • w j := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [headScalar, add_smul, smul_smul, mul_comm]

theorem continuous_softmax {s : Finset (Fin 3)} {j : Fin 3} (hj : j ∈ s) (h : Fin 2) (i : Fin 3) :
    Continuous fun ℓ : Fin 2 → Fin 3 → Fin 3 → ℝ => softmax s (ℓ h i) j := by
  have h1 : ∀ k, Continuous fun ℓ : Fin 2 → Fin 3 → Fin 3 → ℝ => Real.exp (ℓ h i k) := fun k =>
    Real.continuous_exp.comp
      ((continuous_apply k).comp ((continuous_apply i).comp (continuous_apply h)))
  exact (h1 j).div (continuous_finsetSum s fun k _ => h1 k) fun ℓ => (sum_exp_pos hj _).ne'

/-- Section 2: for generic weights the edge maps `c_ij I` of the two heads `I` and `2 I` are not of
the form `C^Q_i (C^K_j)⁻¹`. With softmax weights on three causal tokens, the logits for which there
is no such factorization form an open dense set. -/
theorem scalarHeads_generic (M : Type*) [AddCommGroup M] [Module ℝ M] [Nontrivial M] :
    IsOpen {ℓ : Fin 2 → Fin 3 → Fin 3 → ℝ | ¬ ∃ CQ CK : Fin 3 → M ≃ₗ[ℝ] M,
        ∀ i j, j ≤ i → ∀ x, headScalar ℓ i j • x = CQ i ((CK j).symm x)} ∧
      Dense {ℓ : Fin 2 → Fin 3 → Fin 3 → ℝ | ¬ ∃ CQ CK : Fin 3 → M ≃ₗ[ℝ] M,
        ∀ i j, j ≤ i → ∀ x, headScalar ℓ i j • x = CQ i ((CK j).symm x)} := by
  have hset : {ℓ : Fin 2 → Fin 3 → Fin 3 → ℝ | ¬ ∃ CQ CK : Fin 3 → M ≃ₗ[ℝ] M,
      ∀ i j, j ≤ i → ∀ x, headScalar ℓ i j • x = CQ i ((CK j).symm x)} =
      {ℓ | headScalar ℓ 2 1 * headScalar ℓ 1 0 ≠ headScalar ℓ 1 1 * headScalar ℓ 2 0} := by
    ext ℓ
    exact not_congr (scalarHeads_factor_iff M (headScalar ℓ) fun i j h => (headScalar_pos ℓ h).ne')
  have hcont : ∀ {i j : Fin 3}, j ≤ i → Continuous fun ℓ => headScalar ℓ i j := fun h =>
    (continuous_softmax (mem_Iic.mpr h) 0 _).add
      (continuous_const.mul (continuous_softmax (mem_Iic.mpr h) 1 _))
  rw [hset]
  refine ⟨isOpen_ne_fun ((hcont (by decide)).mul (hcont (by decide)))
    ((hcont (by decide)).mul (hcont (by decide))), fun ℓ => ?_⟩
  by_cases hℓ : headScalar ℓ 2 1 * headScalar ℓ 1 0 ≠ headScalar ℓ 1 1 * headScalar ℓ 2 0
  · exact subset_closure hℓ
  rw [not_not] at hℓ
  let g : ℝ → Fin 2 → Fin 3 → Fin 3 → ℝ := fun t h i j =>
    ℓ h i j + if h = 0 ∧ i = 1 ∧ j = 0 then t else 0
  have hg0 : g 0 = ℓ := by funext h i j; simp [g]
  have hg : Continuous g := by
    refine continuous_pi fun h => continuous_pi fun i => continuous_pi fun j => ?_
    by_cases hh : h = 0 ∧ i = 1 ∧ j = 0
    · simp only [g, hh, and_self, ite_true]; exact continuous_const.add continuous_id
    · simp only [g, hh, ite_false]; exact continuous_const
  have hrow2 : ∀ t j, headScalar (g t) 2 j = headScalar ℓ 2 j := by
    intro t j
    have : ∀ h, g t h 2 = ℓ h 2 := fun h => by funext k; simp [g]
    simp only [headScalar, this]
  have hrow1 : ∀ ℓ : Fin 2 → Fin 3 → Fin 3 → ℝ, headScalar ℓ 1 1 = 3 - headScalar ℓ 1 0 := by
    intro ℓ
    have hI : (Iic 1 : Finset (Fin 3)) = {0, 1} := by decide
    have h0 := sum_softmax (s := Iic (1 : Fin 3)) ⟨0, by decide⟩ (ℓ 0 1)
    have h1 := sum_softmax (s := Iic (1 : Fin 3)) ⟨0, by decide⟩ (ℓ 1 1)
    nth_rewrite 1 [hI] at h0 h1
    rw [sum_pair (by decide)] at h0 h1
    rw [headScalar, headScalar]
    linarith
  have hinj : ∀ t, headScalar (g t) 1 0 = headScalar ℓ 1 0 → t = 0 := by
    intro t ht
    have hI : (Iic 1 : Finset (Fin 3)) = {0, 1} := by decide
    have h1 : g t 1 1 = ℓ 1 1 := by funext k; simp [g]
    have h2 : g t 0 1 0 = ℓ 0 1 0 + t := by simp [g]
    have h3 : g t 0 1 1 = ℓ 0 1 1 := by simp [g]
    simp only [headScalar, h1, add_left_inj] at ht
    simp only [softmax, hI, sum_pair (show (0 : Fin 3) ≠ 1 by decide), h2, h3] at ht
    have p0 := Real.exp_pos (ℓ 0 1 0); have p1 := Real.exp_pos (ℓ 0 1 1)
    have p2 := Real.exp_pos (ℓ 0 1 0 + t)
    rw [div_eq_div_iff (by positivity) (by positivity)] at ht
    have h4 : Real.exp (ℓ 0 1 0 + t) = Real.exp (ℓ 0 1 0) := by
      apply mul_right_cancel₀ p1.ne'
      linarith
    have h5 := Real.exp_injective h4
    linarith
  have hS : ∀ t, t ≠ 0 → headScalar (g t) 2 1 * headScalar (g t) 1 0 ≠
      headScalar (g t) 1 1 * headScalar (g t) 2 0 := by
    intro t ht h
    apply ht
    apply hinj
    rw [hrow2, hrow2, hrow1] at h
    rw [hrow1] at hℓ
    have p := add_pos (headScalar_pos ℓ (show (1 : Fin 3) ≤ 2 by decide))
      (headScalar_pos ℓ (show (0 : Fin 3) ≤ 2 by decide))
    apply mul_left_cancel₀ p.ne'
    linear_combination h - hℓ
  have htend : Filter.Tendsto g (nhdsWithin 0 {0}ᶜ) (nhds ℓ) := by
    have := hg.tendsto 0
    rw [hg0] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto htend (eventually_mem_nhdsWithin.mono fun t ht => hS t ht)

end scalarHeads

end OAG
