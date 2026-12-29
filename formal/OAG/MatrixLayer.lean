/-
Layers given by matrices, as in Examples 3.9 and 3.10 of "When is operator-valued attention
more than scalar attention?".

An edge family of square matrices `E i j` defines the layer `matEdge E` with all fibers `n → K`.
When the matrices on the routed edges are invertible, the transported root loops of
Proposition 3.6 are the matrices `matLoop E r i j = (E i r)⁻¹ E i j (E j j)⁻¹ E j r`
(`nfLoop_matrix`). `not_split_matrix` is the determinant test of the paragraph after
Corollary 3.7 for such a family; `irreducible_of_disc` is the test for a single real loop with
no real eigenvalue.
-/
import OAG.Classify

namespace OAG

open Matrix Module

section field

variable {K : Type*} [Field K] {ι n : Type*} [Fintype n] [DecidableEq n]

/-- The layer whose edge maps are the matrices `E i j`. -/
def matEdge (E : ι → ι → Matrix n n K) (i j : ι) : (n → K) →ₗ[K] (n → K) := toLin' (E i j)

/-- The transported root loop of a matrix family, `Ĥ_ij = E_ir⁻¹ E_ij E_jj⁻¹ E_jr`. -/
noncomputable def matLoop (E : ι → ι → Matrix n n K) (r i j : ι) : Matrix n n K :=
  (E i r)⁻¹ * E i j * (E j j)⁻¹ * E j r

/-- Matrices that are invertible on the routed edges extend to a family of isomorphisms. -/
theorem exists_equiv_matrix {routed : ι → ι → Prop} {E : ι → ι → Matrix n n K}
    (hE : ∀ i j, routed j i → (E i j).det ≠ 0) :
    ∃ T : ι → ι → (n → K) ≃ₗ[K] (n → K), ∀ i j, routed j i →
      (T i j : (n → K) →ₗ[K] (n → K)) = matEdge E i j := by
  classical
  refine ⟨fun i j => if h : routed j i then LinearMap.equivOfDetNeZero (toLin' (E i j))
    (by rw [LinearMap.det_toLin']; exact hE i j h) else LinearEquiv.refl K _, fun i j h => ?_⟩
  simp only [h, dite_true]
  rfl

/-- For a family of isomorphisms that agrees with the matrices on the routed edges, the
transported root loops of Proposition 3.6 are the matrices `matLoop E r i j`. -/
theorem nfLoop_matrix {routed : ι → ι → Prop} (hself : ∀ t, routed t t) {r : ι}
    (hroot : ∀ i, routed r i) {E : ι → ι → Matrix n n K}
    (hE : ∀ i j, routed j i → (E i j).det ≠ 0) (T : ι → ι → (n → K) ≃ₗ[K] (n → K))
    (hT : ∀ i j, routed j i → (T i j : (n → K) →ₗ[K] (n → K)) = matEdge E i j)
    {i j : ι} (hji : routed j i) :
    (nfLoop (WQ := fun _ => n → K) (WK := fun _ => n → K) T r i j :
      (n → K) →ₗ[K] (n → K)) = toLin' (matLoop E r i j) := by
  have h1 : ∀ i j, routed j i → ∀ x, T i j x = E i j *ᵥ x := fun i j h x =>
    congrArg (fun f => f x) (hT i j h)
  have h2 : ∀ i j, routed j i → ∀ x, (T i j).symm x = (E i j)⁻¹ *ᵥ x := by
    intro i j h x
    rw [LinearEquiv.symm_apply_eq, h1 i j h, mulVec_mulVec,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hE i j h)), one_mulVec]
  refine LinearMap.ext fun x => ?_
  rw [LinearEquiv.coe_coe, nfLoop_apply, h1 j r (hroot j), h2 j j (hself j), h1 i j hji,
    h2 i r (hroot i), toLin'_apply, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, matLoop]

variable {WQ WK : ι → Type*} [∀ i, AddCommGroup (WQ i)] [∀ i, Module K (WQ i)]
  [∀ i, AddCommGroup (WK i)] [∀ i, Module K (WK i)]

omit [Fintype n] [DecidableEq n] in
/-- Scalar attention in some query and key gauges is a direct sum of scalar attentions, with
the same weights on every coordinate. -/
theorem isScalarSum_of_scalar {routed : ι → ι → Prop} {T : ∀ i j, WK j →ₗ[K] WQ i}
    {U : Type*} [AddCommGroup U] [Module K U] [FiniteDimensional K U] (β : ι → ι → K)
    (CQ : ∀ i, U ≃ₗ[K] WQ i) (CK : ∀ j, U ≃ₗ[K] WK j)
    (h : ∀ i j, routed j i → ∀ w, T i j w = β i j • CQ i ((CK j).symm w)) :
    IsScalarSum routed T := by
  let b := Module.finBasis K U
  refine (isScalarSum_iff_bases routed T).mpr ⟨_, fun i => b.map (CQ i), fun j => b.map (CK j),
    fun i j _ => β i j, fun i j hji a => ?_⟩
  rw [h i j hji, Basis.map_apply, Basis.map_apply, LinearEquiv.symm_apply_apply]

/-- A linear operator of a plane without eigenvectors has no invariant subspace other than `0`
and the plane. -/
theorem irreducible_of_no_eigenvector {W : Type*} [AddCommGroup W] [Module K W]
    (h2 : finrank K W = 2) (A : W →ₗ[K] W) (hA : ∀ v, v ≠ 0 → ∀ c : K, A v ≠ c • v)
    (S : Submodule K W) (hS : ∀ x ∈ S, A x ∈ S) : S = ⊥ ∨ S = ⊤ := by
  by_contra h
  rw [not_or] at h
  have : FiniteDimensional K W := Module.finite_of_finrank_pos (by omega)
  have hlt : finrank K S < 2 := h2 ▸ Submodule.finrank_lt h.2
  have hpos : 1 ≤ finrank K S := Submodule.one_le_finrank_iff.mpr h.1
  obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.mp (show finrank K S = 1 by omega)
  obtain ⟨a, ha⟩ := hv ⟨A v, hS v v.2⟩
  exact hA v (fun h => hv0 (Subtype.ext h)) a (congrArg Subtype.val ha).symm

end field

section real

variable {ι : Type*} {routed : ι → ι → Prop} (hself : ∀ t, routed t t) {r : ι}
  (hroot : ∀ i, routed r i)

include hself hroot in
/-- The determinant test of the paragraph after Corollary 3.7 for real `2 × 2` edge matrices,
invertible on the routed edges. If the commutator of two transported loops has nonzero
determinant, the loops have no common invariant subspace over `ℂ` other than `0` and `ℂ²`, and
the layer is neither a direct sum of two nonzero layers nor a direct sum of scalar attentions,
over `ℝ` or, after complexification, over `ℂ`, in any query and key gauge. -/
theorem not_split_matrix {E : ι → ι → Matrix (Fin 2) (Fin 2) ℝ}
    (hE : ∀ i j, routed j i → (E i j).det ≠ 0) {i j i' j' : ι} (hji : routed j i)
    (hji' : routed j' i')
    (hdet : (matLoop E r i j * matLoop E r i' j' -
      matLoop E r i' j' * matLoop E r i j).det ≠ 0) :
    (∀ S : Submodule ℂ (Fin 2 → ℂ), (∀ i j, routed j i → ∀ x ∈ S,
      (matLoop E r i j).map ((↑) : ℝ → ℂ) *ᵥ x ∈ S) → S = ⊥ ∨ S = ⊤) ∧
      ¬ IsSumOfTwo routed (matEdge E) ∧ ¬ IsSumOfTwo routed (complexify (matEdge E)) ∧
      ¬ IsScalarSum routed (matEdge E) ∧ ¬ IsScalarSum routed (complexify (matEdge E)) := by
  obtain ⟨T, hT⟩ := exists_equiv_matrix hE
  have hl := fun i j (h : routed j i) => nfLoop_matrix hself hroot hE T hT h
  have h1 := not_split_of_det routed hself r hroot (WQ := fun _ => Fin 2 → ℝ)
    (WK := fun _ => Fin 2 → ℝ) T (by simp) hji hji' (by
      rw [hl i j hji, hl i' j' hji', ← toLin'_mul, ← toLin'_mul, ← map_sub,
        LinearMap.det_toLin']
      exact hdet)
  have hT' : ∀ i j, routed j i →
      complexify (fun i j => (T i j : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))) i j =
        complexify (matEdge E) i j := complexify_congr hT
  refine ⟨fun S hS => ?_, fun h => h1.2.1 (h.congr fun i j hh => (hT i j hh).symm),
    fun h => h1.2.2.1 (h.congr fun i j hh => (hT' i j hh).symm),
    fun h => h1.2.2.2.1 (h.congr fun i j hh => (hT i j hh).symm),
    fun h => h1.2.2.2.2 (h.congr fun i j hh => (hT' i j hh).symm)⟩
  refine irreducible_of_det (by simp) (toLin' ((matLoop E r i j).map ((↑) : ℝ → ℂ)))
    (toLin' ((matLoop E r i' j').map ((↑) : ℝ → ℂ))) ?_ S (hS i j hji) (hS i' j' hji')
  rw [← toLin'_mul, ← toLin'_mul, ← map_sub, LinearMap.det_toLin']
  have hmap : ∀ A B : Matrix (Fin 2) (Fin 2) ℝ, A.map ((↑) : ℝ → ℂ) * B.map ((↑) : ℝ → ℂ) -
      B.map ((↑) : ℝ → ℂ) * A.map ((↑) : ℝ → ℂ) =
        Complex.ofRealHom.mapMatrix (A * B - B * A) := by
    intro A B
    simp only [map_sub, map_mul]
    rfl
  rw [hmap, ← RingHom.map_det]
  exact Complex.ofReal_ne_zero.mpr hdet

/-- A real `2 × 2` matrix with negative discriminant `tr² - 4 det` has no real eigenvector. -/
theorem no_eigenvector_of_disc {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.trace ^ 2 - 4 * A.det < 0) (v : Fin 2 → ℝ) (hv : v ≠ 0) (c : ℝ) :
    A *ᵥ v ≠ c • v := by
  intro h
  have h0 : (A - c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 := by
    rw [← exists_mulVec_eq_zero_iff]
    exact ⟨v, hv, by rw [sub_mulVec, h, smul_mulVec, one_mulVec, sub_self]⟩
  rw [det_fin_two] at h0 hA
  rw [trace_fin_two] at hA
  simp only [Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, ne_eq,
    zero_ne_one, one_ne_zero, not_false_eq_true, one_apply_ne, mul_zero, sub_zero] at h0
  nlinarith [sq_nonneg (A 0 0 + A 1 1 - 2 * c)]

include hself hroot in
/-- If one transported loop of a real `2 × 2` family has negative discriminant, the layer is not
a direct sum of two nonzero real layers, not a direct sum of real scalar attentions, and not
scalar attention for any real weights and gauges. -/
theorem not_split_of_disc {E : ι → ι → Matrix (Fin 2) (Fin 2) ℝ}
    (hE : ∀ i j, routed j i → (E i j).det ≠ 0) {i j : ι} (hji : routed j i)
    (hd : (matLoop E r i j).trace ^ 2 - 4 * (matLoop E r i j).det < 0) :
    ¬ IsSumOfTwo routed (matEdge E) ∧ ¬ IsScalarSum routed (matEdge E) ∧
      ¬ ∃ (β : ι → ι → ℝ) (CQ CK : ι → (Matrix (Fin 2) (Fin 2) ℝ)ˣ),
        ∀ i j, routed j i → E i j = β i j • ((CQ i).val * ((CK j)⁻¹).val) := by
  obtain ⟨T, hT⟩ := exists_equiv_matrix hE
  have hl := nfLoop_matrix hself hroot hE T hT hji
  have h1 : ¬ IsSumOfTwo routed (matEdge E) := by
    refine fun h => not_isSumOfTwo_of_irreducible routed hself r hroot
      (WQ := fun _ => Fin 2 → ℝ) (WK := fun _ => Fin 2 → ℝ) T (fun S hS => ?_)
      (h.congr fun i j hh => (hT i j hh).symm)
    refine irreducible_of_no_eigenvector (by simp) (toLin' (matLoop E r i j))
      (fun v hv c => no_eigenvector_of_disc hd v hv c) S fun x hx => ?_
    rw [← hl]
    exact hS i j hji x hx
  have h2 : ¬ IsScalarSum routed (matEdge E) := by
    refine fun h => h1 (IsSumOfTwo.congr hT ?_)
    exact (h.congr fun i j hh => (hT i j hh).symm).isSumOfTwo routed hself r hroot
      (WQ := fun _ => Fin 2 → ℝ) (WK := fun _ => Fin 2 → ℝ) T (by simp)
  refine ⟨h1, h2, ?_⟩
  rintro ⟨β, CQ, CK, h⟩
  let e : (Matrix (Fin 2) (Fin 2) ℝ)ˣ → (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) := fun u =>
    LinearEquiv.ofLinearMap (toLin' u.val) (toLin' (u⁻¹).val)
      (by rw [← toLin'_mul, Units.mul_inv, toLin'_one])
      (by rw [← toLin'_mul, Units.inv_mul, toLin'_one])
  refine h2 (isScalarSum_of_scalar β (fun i => e (CQ i)) (fun j => e (CK j))
    fun i j hji w => ?_)
  change E i j *ᵥ w = β i j • ((CQ i).val *ᵥ (((CK j)⁻¹).val *ᵥ w))
  rw [h i j hji, smul_mulVec, mulVec_mulVec]

end real

/-! ### Complexified matrix layers -/

section complexified

open scoped TensorProduct

variable {ι n : Type*} [Fintype n] [DecidableEq n]

/-- The identification `ℂ ⊗ ℝⁿ ≅ ℂⁿ`. -/
noncomputable def cPi (n : Type*) [Fintype n] [DecidableEq n] :
    ℂ ⊗[ℝ] (n → ℝ) ≃ₗ[ℂ] (n → ℂ) := TensorProduct.piScalarRight ℝ ℂ ℂ n

/-- Under `ℂ ⊗ ℝⁿ ≅ ℂⁿ` the complexified edge map of a real matrix is the same matrix, read
over `ℂ`. -/
theorem cPi_complexify (E : ι → ι → Matrix n n ℝ) (i j : ι) (x : ℂ ⊗[ℝ] (n → ℝ)) :
    cPi n (complexify (matEdge E) i j x) = (E i j).map ((↑) : ℝ → ℂ) *ᵥ cPi n x := by
  induction x using TensorProduct.inductionOn with
  | tmul z x =>
    funext a
    simp only [cPi, complexify, LinearMap.baseChange_tmul, TensorProduct.piScalarRight_apply,
      TensorProduct.piScalarRightHom_tmul, matEdge, toLin'_apply, mulVec, dotProduct, map_apply,
      Complex.real_smul, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, mul_assoc]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, mulVec_add]

/-- If all edge matrices are diagonal in one basis of `ℂⁿ`, the complexified layer is a direct
sum of complex scalar attentions. -/
theorem isScalarSum_complexify {routed : ι → ι → Prop} {E : ι → ι → Matrix n n ℝ} {m : ℕ}
    (b : Basis (Fin m) ℂ (n → ℂ)) (c : ι → ι → Fin m → ℂ)
    (h : ∀ i j, routed j i → ∀ a, (E i j).map ((↑) : ℝ → ℂ) *ᵥ b a = c i j a • b a) :
    IsScalarSum routed (complexify (matEdge E)) := by
  refine (isScalarSum_iff_bases _ _).mpr ⟨m, fun _ => b.map (cPi n).symm,
    fun _ => b.map (cPi n).symm, c, fun i j hji a => (cPi n).injective ?_⟩
  rw [cPi_complexify, Basis.map_apply, LinearEquiv.apply_symm_apply, h i j hji, map_smul,
    LinearEquiv.apply_symm_apply]

end complexified

/-! ### Continuity in the weights -/

section continuity

variable {ι n : Type*} [Fintype n] [DecidableEq n]

/-- If the edge matrices depend continuously on a parameter and are invertible at `w₀`, the
transported loops are continuous at `w₀`. -/
theorem continuousAt_matLoop {P : Type*} [TopologicalSpace P] {E : P → ι → ι → Matrix n n ℝ}
    {w₀ : P} (hc : ∀ i j, ContinuousAt (fun w => E w i j) w₀) (r i j : ι)
    (h1 : (E w₀ i r).det ≠ 0) (h2 : (E w₀ j j).det ≠ 0) :
    ContinuousAt (fun w => matLoop (E w) r i j) w₀ := by
  have hinv : ∀ i j, (E w₀ i j).det ≠ 0 → ContinuousAt (fun w => (E w i j)⁻¹) w₀ := by
    intro i j h
    refine ContinuousAt.comp (g := Inv.inv) (continuousAt_matrix_inv _ ?_) (hc i j)
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ h
  exact (((hinv i r h1).mul (hc i j)).mul (hinv j j h2)).mul (hc j r)

/-- Matrices that are invertible at `w₀` stay invertible for nearby parameters. -/
theorem eventually_det_ne_zero {P : Type*} [TopologicalSpace P] [Finite ι]
    {E : P → ι → ι → Matrix n n ℝ} {w₀ : P}
    (hc : ∀ i j, ContinuousAt (fun w => E w i j) w₀) {routed : ι → ι → Prop}
    (h : ∀ i j, routed j i → (E w₀ i j).det ≠ 0) :
    ∀ᶠ w in nhds w₀, ∀ i j, routed j i → (E w i j).det ≠ 0 := by
  rw [Filter.eventually_all]; intro i
  rw [Filter.eventually_all]; intro j
  by_cases hji : routed j i
  · have hd : ContinuousAt (fun w => (E w i j).det) w₀ :=
      (continuous_id.matrix_det.continuousAt).comp (hc i j)
    exact (hd.eventually_ne (h i j hji)).mono fun w hw _ => hw
  · exact Filter.Eventually.of_forall fun w hw => absurd hw hji

end continuity

end OAG
