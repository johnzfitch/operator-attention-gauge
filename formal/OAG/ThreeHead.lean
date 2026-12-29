/-
**Example (four tokens, three heads)** (paper label `ex:threehead`).

Four tokens under a causal mask (the note's tokens 1, 2, 3, 4 are `0, 1, 2, 3` here), fibers
`ℝ²`, and three heads: a uniform head (token `i` gives weight `1/i` to each visible token)
with value map `I`, a previous-token head (the first token attending to itself) with value
map `Ω` (the rotation by a right angle), and a first-token head with value map
`D = diag(1, 2)`. The effective edge map is `E_ij = (1/i) I + p_ij Ω + f_ij D`.

With root the first token, the transported loops of the normal form
(`OAG/NormalForm.lean`) are `Ĥ_ij = E_{i1}⁻¹ E_ij E_jj⁻¹ E_j1`. They are the identity on the
edges into the root and on the self-edges, and on the three remaining edges they are
`Ĥ₃₂`, `Ĥ₄₂`, `Ĥ₄₃` below. Every pairwise commutator has nonzero determinant, so no two of
them have a common eigenvector, even over `ℂ`. Everything is checked by the kernel with
`norm_num`; no `native_decide`.
-/
import Mathlib

namespace OAG.ThreeHead

open Matrix

/-- The rotation by a right angle. -/
noncomputable def Om : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

/-- The value map of the first-token head. -/
noncomputable def Dm : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 2]

/-- The previous-token head; the first token attends to itself. -/
noncomputable def p (i j : Fin 4) : ℝ := if j.val + 1 = i.val ∨ (i = 0 ∧ j = 0) then 1 else 0

/-- The first-token head. -/
noncomputable def f (_i j : Fin 4) : ℝ := if j = 0 then 1 else 0

/-- The effective edge map `E_{i ← j} = (1/i) I + p_ij Ω + f_ij D` (note's numbering). -/
noncomputable def E (i j : Fin 4) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / ((i : ℝ) + 1)) • 1 + p i j • Om + f i j • Dm

theorem E_00 : E 0 0 = !![2, -1; 1, 3] := by
  ext a b; fin_cases a <;> fin_cases b <;> norm_num [E, p, f, Om, Dm]
theorem E_10 : E 1 0 = !![3/2, -1; 1, 5/2] := by
  ext a b; fin_cases a <;> fin_cases b <;> norm_num [E, p, f, Om, Dm]
theorem E_11 : E 1 1 = !![1/2, 0; 0, 1/2] := by
  ext a b; fin_cases a <;> fin_cases b <;> norm_num [E, p, f, Om, Dm]
theorem E_20 : E 2 0 = !![4/3, 0; 0, 7/3] := by
  ext a b; fin_cases a <;> fin_cases b <;> norm_num [E, p, f, Om, Dm]
theorem E_21 : E 2 1 = !![1/3, -1; 1, 1/3] := by
  ext a b; fin_cases a <;> fin_cases b <;> norm_num [E, p, f, Om, Dm]
theorem E_22 : E 2 2 = !![1/3, 0; 0, 1/3] := by
  ext a b; fin_cases a <;> fin_cases b <;> norm_num [E, p, f, Om, Dm]
theorem E_30 : E 3 0 = !![5/4, 0; 0, 9/4] := by
  ext a b; fin_cases a <;> fin_cases b <;> norm_num [E, p, f, Om, Dm]
theorem E_31 : E 3 1 = !![1/4, 0; 0, 1/4] := by
  ext a b; fin_cases a <;> fin_cases b <;> norm_num [E, p, f, Om, Dm]
theorem E_32 : E 3 2 = !![1/4, -1; 1, 1/4] := by
  ext a b; fin_cases a <;> fin_cases b <;> norm_num [E, p, f, Om, Dm]
theorem E_33 : E 3 3 = !![1/4, 0; 0, 1/4] := by
  ext a b; fin_cases a <;> fin_cases b <;> norm_num [E, p, f, Om, Dm]

/-- The ten determinants on the routed edges `j ≤ i`. -/
theorem det_E :
    (E 0 0).det = 7 ∧ (E 1 0).det = 19/4 ∧ (E 1 1).det = 1/4 ∧ (E 2 0).det = 28/9 ∧
      (E 2 1).det = 10/9 ∧ (E 2 2).det = 1/9 ∧ (E 3 0).det = 45/16 ∧ (E 3 1).det = 1/16 ∧
      (E 3 2).det = 17/16 ∧ (E 3 3).det = 1/16 := by
  rw [E_00, E_10, E_11, E_20, E_21, E_22, E_30, E_31, E_32, E_33]
  simp only [det_fin_two_of]
  norm_num

/-- Every edge map on a routed edge `j ≤ i` is invertible. -/
theorem det_E_ne_zero : ∀ i j : Fin 4, j ≤ i → (E i j).det ≠ 0 := by
  obtain ⟨h00, h10, h11, h20, h21, h22, h30, h31, h32, h33⟩ := det_E
  intro i j hji
  fin_cases i <;> fin_cases j <;> simp_all

/-- The transported loop `Ĥ_ij = E_{i1}⁻¹ E_ij E_jj⁻¹ E_j1` (root the first token). -/
noncomputable def Hh (i j : Fin 4) : Matrix (Fin 2) (Fin 2) ℝ :=
  (E i 0)⁻¹ * E i j * (E j j)⁻¹ * E j 0

theorem E_11_inv : (E 1 1)⁻¹ = !![2, 0; 0, 2] := by
  rw [E_11]; apply inv_eq_right_inv
  ext a b; fin_cases a <;> fin_cases b <;> norm_num [mul_apply, Fin.sum_univ_two]
theorem E_20_inv : (E 2 0)⁻¹ = !![3/4, 0; 0, 3/7] := by
  rw [E_20]; apply inv_eq_right_inv
  ext a b; fin_cases a <;> fin_cases b <;> norm_num [mul_apply, Fin.sum_univ_two]
theorem E_22_inv : (E 2 2)⁻¹ = !![3, 0; 0, 3] := by
  rw [E_22]; apply inv_eq_right_inv
  ext a b; fin_cases a <;> fin_cases b <;> norm_num [mul_apply, Fin.sum_univ_two]
theorem E_30_inv : (E 3 0)⁻¹ = !![4/5, 0; 0, 4/9] := by
  rw [E_30]; apply inv_eq_right_inv
  ext a b; fin_cases a <;> fin_cases b <;> norm_num [mul_apply, Fin.sum_univ_two]

/-- `Ĥ₃₂` (note's numbering). -/
theorem Hh_21 : Hh 2 1 = !![-3/4, -17/4; 11/7, -1/7] := by
  rw [Hh, E_20_inv, E_11_inv, E_21, E_10]
  ext a b; fin_cases a <;> fin_cases b <;> norm_num [mul_apply, Fin.sum_univ_two]

/-- `Ĥ₄₂` (note's numbering). -/
theorem Hh_31 : Hh 3 1 = !![3/5, -2/5; 2/9, 5/9] := by
  rw [Hh, E_30_inv, E_11_inv, E_31, E_10]
  ext a b; fin_cases a <;> fin_cases b <;> norm_num [mul_apply, Fin.sum_univ_two]

/-- `Ĥ₄₃` (note's numbering). -/
theorem Hh_32 : Hh 3 2 = !![4/5, -28/5; 16/9, 7/9] := by
  rw [Hh, E_30_inv, E_22_inv, E_32, E_20]
  ext a b; fin_cases a <;> fin_cases b <;> norm_num [mul_apply, Fin.sum_univ_two]

/-- The determinants of the three pairwise commutators. -/
theorem det_comm_Hh :
    (Hh 2 1 * Hh 3 1 - Hh 3 1 * Hh 2 1).det = -74689/396900 ∧
      (Hh 2 1 * Hh 3 2 - Hh 3 2 * Hh 2 1).det = -308587/56700 ∧
      (Hh 3 1 * Hh 3 2 - Hh 3 2 * Hh 3 1).det = -68/225 := by
  rw [Hh_21, Hh_31, Hh_32]
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [det_fin_two]
    simp
    norm_num

/-- Over a field, two square matrices with a common eigenvector have a singular commutator:
if `A v = a v`, `B v = b v` and `v ≠ 0`, then `det (A B - B A) = 0`. -/
theorem det_commutator_eq_zero {F n : Type*} [Field F] [Fintype n] [DecidableEq n]
    (A B : Matrix n n F) (v : n → F) (hv : v ≠ 0) (a b : F)
    (hA : A *ᵥ v = a • v) (hB : B *ᵥ v = b • v) : (A * B - B * A).det = 0 := by
  rw [← exists_mulVec_eq_zero_iff]
  refine ⟨v, hv, ?_⟩
  rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hA, hB, mulVec_smul, mulVec_smul, hA, hB,
    smul_smul, smul_smul, mul_comm, sub_self]

/-- If the commutator of two real matrices has nonzero determinant, they have no common
eigenvector over `ℂ`. -/
theorem no_common_eigenvector {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) (h : (A * B - B * A).det ≠ 0) :
    ¬ ∃ (v : n → ℂ) (a b : ℂ), v ≠ 0 ∧
      A.map ((↑) : ℝ → ℂ) *ᵥ v = a • v ∧ B.map ((↑) : ℝ → ℂ) *ᵥ v = b • v := by
  rintro ⟨v, a, b, hv, hA, hB⟩
  have h0 := det_commutator_eq_zero _ _ v hv a b hA hB
  have hmap : A.map ((↑) : ℝ → ℂ) * B.map ((↑) : ℝ → ℂ) - B.map ((↑) : ℝ → ℂ) *
      A.map ((↑) : ℝ → ℂ) = Complex.ofRealHom.mapMatrix (A * B - B * A) := by
    simp only [map_sub, map_mul]
    rfl
  rw [hmap, ← RingHom.map_det] at h0
  exact h (Complex.ofReal_eq_zero.mp h0)

/-- **Example (four tokens, three heads)**, conclusion: no two of `Ĥ₃₂`, `Ĥ₄₂`, `Ĥ₄₃` have a
common eigenvector over `ℂ`. -/
theorem no_common_eigenvector_Hh :
    (¬ ∃ (v : Fin 2 → ℂ) (a b : ℂ), v ≠ 0 ∧
      (Hh 2 1).map ((↑) : ℝ → ℂ) *ᵥ v = a • v ∧ (Hh 3 1).map ((↑) : ℝ → ℂ) *ᵥ v = b • v) ∧
    (¬ ∃ (v : Fin 2 → ℂ) (a b : ℂ), v ≠ 0 ∧
      (Hh 2 1).map ((↑) : ℝ → ℂ) *ᵥ v = a • v ∧ (Hh 3 2).map ((↑) : ℝ → ℂ) *ᵥ v = b • v) ∧
    (¬ ∃ (v : Fin 2 → ℂ) (a b : ℂ), v ≠ 0 ∧
      (Hh 3 1).map ((↑) : ℝ → ℂ) *ᵥ v = a • v ∧ (Hh 3 2).map ((↑) : ℝ → ℂ) *ᵥ v = b • v) := by
  obtain ⟨h1, h2, h3⟩ := det_comm_Hh
  exact ⟨no_common_eigenvector _ _ (by rw [h1]; norm_num),
    no_common_eigenvector _ _ (by rw [h2]; norm_num),
    no_common_eigenvector _ _ (by rw [h3]; norm_num)⟩

end OAG.ThreeHead
