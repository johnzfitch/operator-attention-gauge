/-
The two-head instance of Example 3.9: plain multi-head attention that is not scalar attention
in any query and key gauges.

Three tokens under a causal mask (the note's tokens 1, 2, 3 are `0, 1, 2` here), fibers `ℝ²`,
a head that attends uniformly to the visible tokens with value map `I`, and a previous-token
head (the first token attending to itself) with value map `J`, the rotation by a right angle.
The effective edge map is `E i j = α¹ i j • I + α² i j • J`.

`loop_value` computes the role-complete loop through the first token on the edge `2 → 3`,
`E₃₂ E₂₂⁻¹ E₂₁ E₃₁⁻¹ = -5 I + 5 J`. `not_scalar_attention` proves the conclusion directly:
there are no nonzero scalar weights `β` and invertible `C^Q`, `C^K` with
`E i j = β i j • C^Q_i (C^K_j)⁻¹` on the routed edges `j ≤ i`. Everything is checked by the
kernel; no `native_decide`.
-/
import Mathlib

namespace OAG.TwoHead

open Matrix

/-- The rotation by a right angle. -/
noncomputable def Jm : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

/-- The uniform head: token `i` attends with weight `1 / (i + 1)` to each visible token. -/
noncomputable def wUni (i j : Fin 3) : ℝ := if j ≤ i then 1 / ((i : ℝ) + 1) else 0

/-- The previous-token head; the first token attends to itself. -/
noncomputable def wPrev (i j : Fin 3) : ℝ :=
  if i = 0 then (if j = 0 then 1 else 0) else if j.val + 1 = i.val then 1 else 0

/-- The effective edge map `E_{i ← j} = α¹_{ij} I + α²_{ij} J`. -/
noncomputable def E (i j : Fin 3) : Matrix (Fin 2) (Fin 2) ℝ := wUni i j • 1 + wPrev i j • Jm

theorem E_00 : E 0 0 = !![1, -1; 1, 1] := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [E, wUni, wPrev, Jm]
theorem E_10 : E 1 0 = !![1/2, -1; 1, 1/2] := by
  ext a b; fin_cases a <;> fin_cases b <;> norm_num [E, wUni, wPrev, Jm]
theorem E_11 : E 1 1 = !![1/2, 0; 0, 1/2] := by
  ext a b; fin_cases a <;> fin_cases b <;> norm_num [E, wUni, wPrev, Jm]
theorem E_20 : E 2 0 = !![1/3, 0; 0, 1/3] := by
  ext a b; fin_cases a <;> fin_cases b <;> norm_num [E, wUni, wPrev, Jm]
theorem E_21 : E 2 1 = !![1/3, -1; 1, 1/3] := by
  ext a b; fin_cases a <;> fin_cases b <;> norm_num [E, wUni, wPrev, Jm]
theorem E_22 : E 2 2 = !![1/3, 0; 0, 1/3] := by
  ext a b; fin_cases a <;> fin_cases b <;> norm_num [E, wUni, wPrev, Jm]

/-- The role-complete loop through the first token on the edge `2 → 3` (note's numbering) is
`-5 I + 5 J`. -/
theorem loop_value : E 2 1 * (E 1 1)⁻¹ * E 1 0 * (E 2 0)⁻¹ = !![-5, -5; 5, -5] := by
  have h11 : (E 1 1)⁻¹ = !![2, 0; 0, 2] := by
    rw [E_11]; apply Matrix.inv_eq_right_inv
    ext a b; fin_cases a <;> fin_cases b <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have h20 : (E 2 0)⁻¹ = !![3, 0; 0, 3] := by
    rw [E_20]; apply Matrix.inv_eq_right_inv
    ext a b; fin_cases a <;> fin_cases b <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  rw [h11, h20, E_21, E_10]
  ext a b; fin_cases a <;> fin_cases b <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- `-5 I + 5 J` is not a scalar multiple of the identity. -/
theorem loop_not_scalar : ∀ c : ℝ, (!![-5, -5; 5, -5] : Matrix (Fin 2) (Fin 2) ℝ) ≠ c • 1 := by
  intro c h
  have := congrFun (congrFun h 1) 0
  simp at this

/-- The two-head layer is not scalar attention in any query and key gauges: there are no
nonzero scalar weights `β` and invertible `C^Q`, `C^K` with `E i j = β i j • C^Q_i (C^K_j)⁻¹`
on every routed edge `j ≤ i`. -/
theorem not_scalar_attention :
    ¬ ∃ (β : Fin 3 → Fin 3 → ℝ) (CQ CK : Fin 3 → (Matrix (Fin 2) (Fin 2) ℝ)ˣ),
      ∀ i j : Fin 3, j ≤ i → β i j ≠ 0 ∧ E i j = β i j • ((CQ i).val * ((CK j)⁻¹).val) := by
  rintro ⟨β, Q, K, h⟩
  obtain ⟨h11, e11⟩ := h 1 1 le_rfl
  obtain ⟨-, e21⟩ := h 2 1 (by decide)
  obtain ⟨-, e10⟩ := h 1 0 (by decide)
  obtain ⟨h20, e20⟩ := h 2 0 (by decide)
  -- `C^Q_1 (C^K_1)⁻¹` is the scalar `s = 1 / (2 β₁₁)`, so `(C^K_1)⁻¹ = s (C^Q_1)⁻¹`.
  set s : ℝ := (β 1 1)⁻¹ * (1 / 2) with hs
  have hQK : (Q 1).val * ((K 1)⁻¹).val = s • 1 := by
    have : E 1 1 = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [E_11]; ext a b; fin_cases a <;> fin_cases b <;> norm_num
    rw [this] at e11
    rw [hs, mul_smul, e11, smul_smul, inv_mul_cancel₀ h11, one_smul]
  have hK : ((K 1)⁻¹).val = s • ((Q 1)⁻¹).val := by
    calc ((K 1)⁻¹).val = ((Q 1)⁻¹).val * ((Q 1).val * ((K 1)⁻¹).val) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = s • ((Q 1)⁻¹).val := by rw [hQK, mul_smul_comm, mul_one]
  -- Hence `E₃₂ E₂₁ = c • E₃₁` for a scalar `c`.
  have key : E 2 1 * E 1 0 = (β 2 1 * β 1 0 * s * (β 2 0)⁻¹) • E 2 0 := by
    rw [e21, e10, e20, smul_smul, smul_mul_smul_comm, hK]
    have : (Q 2).val * (s • ((Q 1)⁻¹).val) * ((Q 1).val * ((K 0)⁻¹).val)
        = s • ((Q 2).val * ((K 0)⁻¹).val) := by
      rw [mul_smul_comm, smul_mul_assoc, mul_assoc, ← mul_assoc ((Q 1)⁻¹).val,
        Units.inv_mul, one_mul]
    rw [this, smul_smul]
    congr 1
    field_simp
  -- But the `(2, 1)` entry of `E₃₂ E₂₁` is `5/6`, while `E₃₁` is diagonal.
  have := congrFun (congrFun key 1) 0
  rw [E_21, E_10, E_20] at this
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at this

end OAG.TwoHead
