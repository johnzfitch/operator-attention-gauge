/-
Short facts of Sections 1, 2, 3 and 5 of "When is operator-valued attention more than scalar
attention?" that the text states in words.

`gauge_layer`: after a gauge change the layer computes the same thing in new coordinates.
`ordinary_factor`: one head `M` factors with `C^Q_i = M`, `C^K_j = I` (Example 2.1).
`roleHol_frames`: Lemma 3.2 for isomorphisms onto other spaces. `collapsedHol_covariant_iff`: the
single-fiber loop is covariant exactly when the two gauges agree at the intermediate token.
`nfLoop_root_dep`: the transported loops depend on the root (Remark 3.11).
`flat_of_factor_triangle`: the last clause of Lemma 4.2, with the factorization on the three edges
of the triangle only. `vertexGauge_layer`: the aggregated form of Construction 5.1.
`holonomy_vertexGauge_eq`: Lemma 5.2 for the holonomies in one statement.
`roleHol_biGauge_iff`: a loop is the identity in one gauge if and only if it is in every other.
`rotary_flat`, `rotary_score`: the two facts on rotary positions in Section 1.
-/
import OAG.NormalForm

namespace OAG

section roles

variable {K : Type*} [CommRing K] {ι : Type*}
variable {WQ WK : ι → Type*} [∀ i, AddCommGroup (WQ i)] [∀ i, Module K (WQ i)]
  [∀ i, AddCommGroup (WK i)] [∀ i, Module K (WK i)]

/-- Section 2: under a gauge change `T_ij ↦ g^Q_i T_ij (g^K_j)⁻¹`, `w_j ↦ g^K_j w_j` the output
becomes `g^Q_i y_i`, for all weights. -/
theorem gauge_layer (T : ∀ i j, WK j ≃ₗ[K] WQ i) (gQ : ∀ i, WQ i ≃ₗ[K] WQ i)
    (gK : ∀ i, WK i ≃ₗ[K] WK i) (i : ι) (s : Finset ι) (α : ι → K) (w : ∀ j, WK j) :
    ∑ j ∈ s, α j • biGauge T gQ gK i j (gK j (w j)) = gQ i (∑ j ∈ s, α j • T i j (w j)) := by
  simp [biGauge]

/-- **Example 2.1** (a): the constant family `M` factors as `C^Q_i (C^K_j)⁻¹` with `C^Q_i = M` and
`C^K_j = I`, on every routing. -/
theorem ordinary_factor {W : Type*} [AddCommGroup W] [Module K W] (M : W ≃ₗ[K] W) :
    let CQ : ι → (W ≃ₗ[K] W) := fun _ => M
    let CK : ι → (W ≃ₗ[K] W) := fun _ => LinearEquiv.refl K W
    ∀ i j : ι, M = (CK j).symm.trans (CQ i) := by
  intro CQ CK i j
  ext x
  simp [CQ, CK]

/-- **Lemma 3.2** for changes of frame between different spaces: with isomorphisms
`g^Q_i : W^Q_i → W'^Q_i` and `g^K_j : W^K_j → W'^K_j`, the family `g^Q_i T_ij (g^K_j)⁻¹` has the
loops `g^Q_i H_ijk (g^Q_i)⁻¹`. -/
theorem roleHol_frames {WQ' WK' : ι → Type*} [∀ i, AddCommGroup (WQ' i)] [∀ i, Module K (WQ' i)]
    [∀ i, AddCommGroup (WK' i)] [∀ i, Module K (WK' i)] (T : ∀ i j, WK j ≃ₗ[K] WQ i)
    (gQ : ∀ i, WQ i ≃ₗ[K] WQ' i) (gK : ∀ i, WK i ≃ₗ[K] WK' i) (i j k : ι) :
    roleHol (fun i j => (gK j).symm.trans ((T i j).trans (gQ i))) i j k =
      (gQ i).symm.trans ((roleHol T i j k).trans (gQ i)) := by
  ext x
  simp [roleHol]

/-- A role-complete loop is the identity after a gauge change if and only if it was before. So
Theorem 3.3 gives the same verdict for a family and for its gauge transforms, vertex gauges
included (the paragraph after Lemma 5.2). -/
theorem roleHol_biGauge_iff (T : ∀ i j, WK j ≃ₗ[K] WQ i) (gQ : ∀ i, WQ i ≃ₗ[K] WQ i)
    (gK : ∀ i, WK i ≃ₗ[K] WK i) (i j k : ι) :
    roleHol (biGauge T gQ gK) i j k = LinearEquiv.refl K (WQ i) ↔
      roleHol T i j k = LinearEquiv.refl K (WQ i) := by
  rw [roleHol_biGauge]
  constructor
  · intro h
    ext x
    have h1 := LinearEquiv.congr_fun h (gQ i x)
    simpa using h1
  · intro h
    ext x
    simp [h]

end roles

section single

variable {K : Type*} [CommRing K] {ι : Type*} {W : ι → Type*} [∀ i, AddCommGroup (W i)]
  [∀ i, Module K (W i)]

/-- **Lemma 3.2**, last clause: the collapsed single-fiber loop of a gauged family is the
conjugated loop `g^Q_i H (g^Q_i)⁻¹` if and only if the two gauges agree at the intermediate
token. -/
theorem collapsedHol_covariant_iff (T : ∀ i j, W j ≃ₗ[K] W i) (gQ gK : ∀ i, W i ≃ₗ[K] W i)
    (i j k : ι) :
    collapsedHol (biGauge T gQ gK) i j k =
        (gQ i).symm.trans ((collapsedHol T i j k).trans (gQ i)) ↔ gQ j = gK j := by
  have key : ∀ x, collapsedHol (biGauge T gQ gK) i j k (gQ i (T i k ((T j k).symm x))) =
      gQ i (T i j ((gK j).symm (gQ j x))) := by
    intro x; simp [collapsedHol, biGauge]
  constructor
  · intro h
    ext x
    have h1 := (key x).symm.trans (LinearEquiv.congr_fun h _)
    simp only [collapsedHol, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.apply_symm_apply] at h1
    have h2 := (T i j).injective ((gQ i).injective h1)
    rwa [LinearEquiv.symm_apply_eq] at h2
  · intro h
    ext x
    simp [collapsedHol, biGauge, h]

/-- **Lemma 4.2**, last clause: if `T = C_i C_j⁻¹` on the three edges of a triangle, its curvature
vanishes, and so does the residual of every payload; if `e` is the direct edge as an isomorphism,
the holonomy is the identity. -/
theorem flat_of_factor_triangle {W₀ : Type*} [AddCommGroup W₀] [Module K W₀]
    (C : ∀ i, W₀ ≃ₗ[K] W i) (T : ∀ i j, W j →ₗ[K] W i) (i j k : ι)
    (hij : T i j = (C i : W₀ →ₗ[K] W i) ∘ₗ ((C j).symm : W j →ₗ[K] W₀))
    (hjk : T j k = (C j : W₀ →ₗ[K] W j) ∘ₗ ((C k).symm : W k →ₗ[K] W₀))
    (hik : T i k = (C i : W₀ →ₗ[K] W i) ∘ₗ ((C k).symm : W k →ₗ[K] W₀)) :
    FlatAt T i j k ∧ (∀ u, residual T u i j k = 0) ∧
      ∀ e : W k ≃ₗ[K] W i, T i k = e →
        T i j ∘ₗ T j k ∘ₗ (e.symm : W i →ₗ[K] W k) = LinearMap.id := by
  have h : FlatAt T i j k := by
    ext x
    simp [pathCurv, hij, hjk, hik]
  exact ⟨h, (residual_zero_iff T i j k).mpr h, fun e he => (flat_iff_holonomy T i j k e he).mp h⟩

/-- **Construction 5.1**, aggregated: `Σ_j α_ij E_ij w_j = G_i Σ_j α_ij B_ij (G_j⁻¹ w_j)`. -/
theorem vertexGauge_layer (B : ∀ i j, W j →ₗ[K] W i) (G : ∀ i, W i ≃ₗ[K] W i) (i : ι)
    (s : Finset ι) (α : ι → K) (w : ∀ j, W j) :
    ∑ j ∈ s, α j • vertexGauge B G i j (w j) = G i (∑ j ∈ s, α j • B i j ((G j).symm (w j))) := by
  simp [vertexGauge]

/-- **Lemma 5.2** in one statement: if the direct edges of `B` and of `E = G_i B G_j⁻¹` are the
isomorphisms `e` and `e'`, then `H^E_ijk = G_i H^B_ijk G_i⁻¹`. -/
theorem holonomy_vertexGauge_eq (B : ∀ i j, W j →ₗ[K] W i) (G : ∀ i, W i ≃ₗ[K] W i)
    (i j k : ι) (e e' : W k ≃ₗ[K] W i) (he : B i k = e) (he' : vertexGauge B G i k = e') :
    vertexGauge B G i j ∘ₗ vertexGauge B G j k ∘ₗ (e'.symm : W i →ₗ[K] W k) =
      (G i : W i →ₗ[K] W i) ∘ₗ (B i j ∘ₗ B j k ∘ₗ (e.symm : W i →ₗ[K] W k)) ∘ₗ
        ((G i).symm : W i →ₗ[K] W i) := by
  have h : e' = (G k).symm.trans (e.trans (G i)) :=
    LinearEquiv.toLinearMap_injective (he'.symm.trans (vertexGauge_direct B G i k e he))
  rw [h, holonomy_vertexGauge]

/-- The vertex gauge of Construction 5.1 is the gauge change with `g^Q_t = g^K_t = G_t` (the
paragraph after Lemma 5.2). -/
theorem vertexGauge_eq_biGauge (B : ∀ i j, W j ≃ₗ[K] W i) (G : ∀ i, W i ≃ₗ[K] W i) (i j : ι) :
    vertexGauge (fun i j => (B i j : W j →ₗ[K] W i)) G i j =
      (biGauge B G G i j : W j →ₗ[K] W i) := rfl

end single

/-! ### The root -/

/-- Two tokens, every token routed to every token, fiber `ℝ`: every edge map is `1` except
`T_{2←1} = 2`. -/
noncomputable def twoRoots (i j : Fin 2) : ℝ ≃ₗ[ℝ] ℝ :=
  if i = 1 ∧ j = 0 then LinearEquiv.smulOfNeZero ℝ ℝ 2 two_ne_zero else LinearEquiv.refl ℝ ℝ

/-- **Remark 3.11**: the transported loops depend on the root. In the family `twoRoots` both tokens
can serve as the root; on the edge `2 → 1` the transported loop is `2` for the first root and `1`
for the second, so the two are not conjugate. -/
theorem nfLoop_root_dep :
    (∀ x, nfLoop (WQ := fun _ => ℝ) (WK := fun _ => ℝ) twoRoots 0 0 1 x = 2 * x) ∧
      ∀ x, nfLoop (WQ := fun _ => ℝ) (WK := fun _ => ℝ) twoRoots 1 0 1 x = x := by
  constructor <;> intro x <;> simp [nfLoop, nfQ, nfK, twoRoots]

/-! ### Rotary positions -/

/-- Section 1: the family `R_i⁻¹ R_j` of invertible maps attached to the tokens factors with
`C^Q_i = C^K_i = R_i⁻¹`, and all its role-complete loops are the identity. -/
theorem rotary_flat {K ι W : Type*} [CommRing K] [AddCommGroup W] [Module K W]
    (R : ι → (W ≃ₗ[K] W)) (i j k : ι) :
    roleHol (WQ := fun _ => W) (WK := fun _ => W) (fun i j => (R j).trans (R i).symm) i j k =
      LinearEquiv.refl K W := by
  ext x
  simp [roleHol]

/-- Section 1: `e₁ᵀ R(θ)ᵀ R(θ') e₁ = cos(θ' - θ)`. -/
theorem rotary_score (θ θ' : ℝ) :
    let R : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t =>
      !![Real.cos t, -Real.sin t; Real.sin t, Real.cos t]
    ((R θ).transpose * R θ') 0 0 = Real.cos (θ' - θ) := by
  intro R
  rw [Real.cos_sub]
  simp [R, Matrix.mul_apply, Fin.sum_univ_two]
  ring

end OAG
