/-
**Proposition (head width)** (paper label `prop:headwidth`).

If every edge map has the form `E_ij = O D_ij P` with fixed invertible `O`, `P` and diagonal
`D_ij` with positive entries (for instance a layer whose heads write into and read from
fixed bases, so the per-edge freedom is one positive weight per basis direction), then
every role-complete loop `E_ij E_jj⁻¹ E_jr E_ir⁻¹` is `O Λ O⁻¹` with `Λ` diagonal with
positive entries: the loops are simultaneously diagonalizable with positive eigenvalues.
Square real matrices over any finite index type `n` (the note's `Fin d`).
-/
import Mathlib

namespace OAG.HeadWidth

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem diagonal_mul_diagonal_mul (a b : n → ℝ) (X : Matrix n n ℝ) :
    diagonal a * (diagonal b * X) = diagonal (fun k => a k * b k) * X := by
  rw [← mul_assoc, diagonal_mul_diagonal]

/-- `(O D P)⁻¹ = P⁻¹ D⁻¹ O⁻¹` for invertible `O`, `P` and an invertible diagonal `D`. -/
theorem inv_ODP (O P : (Matrix n n ℝ)ˣ) (e : n → ℝ) (he : ∀ k, e k ≠ 0) :
    ((O : Matrix n n ℝ) * diagonal e * (P : Matrix n n ℝ))⁻¹ =
      ((P⁻¹ : (Matrix n n ℝ)ˣ) : Matrix n n ℝ) * diagonal (fun k => (e k)⁻¹) *
        ((O⁻¹ : (Matrix n n ℝ)ˣ) : Matrix n n ℝ) := by
  apply inv_eq_right_inv
  simp only [mul_assoc, Units.mul_inv_cancel_left, diagonal_mul_diagonal_mul]
  have : (fun k => e k * (e k)⁻¹) = fun _ => (1 : ℝ) := funext fun k => mul_inv_cancel₀ (he k)
  rw [this, show (diagonal fun _ : n => (1 : ℝ)) = 1 from diagonal_one, one_mul, Units.mul_inv]

/-- **Proposition (head width).** If `E_ij = O D_ij P` with `O`, `P` invertible and
`D_ij = diag(d_ij)` with positive entries, then for all `i j r` the role-complete loop is
`E_ij E_jj⁻¹ E_jr E_ir⁻¹ = O diag(d_ij d_jr / (d_jj d_ir)) O⁻¹`, and the diagonal entries
are positive. -/
theorem headWidth_loop {ι : Type*} (O P : (Matrix n n ℝ)ˣ) (d : ι → ι → n → ℝ)
    (hd : ∀ i j k, 0 < d i j k) (E : ι → ι → Matrix n n ℝ)
    (hE : ∀ i j, E i j = (O : Matrix n n ℝ) * diagonal (d i j) * (P : Matrix n n ℝ))
    (i j r : ι) :
    E i j * (E j j)⁻¹ * E j r * (E i r)⁻¹ =
        (O : Matrix n n ℝ) * diagonal (fun k => d i j k * d j r k / (d j j k * d i r k)) *
          ((O⁻¹ : (Matrix n n ℝ)ˣ) : Matrix n n ℝ) ∧
      ∀ k, 0 < d i j k * d j r k / (d j j k * d i r k) := by
  refine ⟨?_, fun k => ?_⟩
  · rw [hE i j, hE j j, hE j r, hE i r, inv_ODP O P _ (fun k => (hd j j k).ne'),
      inv_ODP O P _ (fun k => (hd i r k).ne')]
    simp only [mul_assoc, Units.mul_inv_cancel_left, Units.inv_mul_cancel_left,
      diagonal_mul_diagonal_mul]
    congr 2
    funext k
    field_simp
  · have := hd i j k; have := hd j r k; have := hd j j k; have := hd i r k
    positivity

/-- **Proposition (head width)**, the gauge: with `C^Q_i = O` and `C^K_j = P⁻¹`, every
edge map becomes its diagonal `D_ij`, so the layer is a direct sum of scalar attentions, one
per coordinate. -/
theorem headWidth_gauge (O P : (Matrix n n ℝ)ˣ) (e : n → ℝ) :
    ((O⁻¹ : (Matrix n n ℝ)ˣ) : Matrix n n ℝ) *
        ((O : Matrix n n ℝ) * diagonal e * (P : Matrix n n ℝ)) *
        ((P⁻¹ : (Matrix n n ℝ)ˣ) : Matrix n n ℝ) = diagonal e := by
  simp only [mul_assoc, Units.inv_mul_cancel_left, Units.mul_inv, mul_one]

/-- **Proposition (head width)**, the transported root loops: with the root gauge
`C^Q_i = E_ir` of the normal form, `Ĥ_ij = E_ir⁻¹ E_ij E_jj⁻¹ E_jr` satisfies
`P Ĥ_ij P⁻¹ = diag(d_ij d_jr / (d_jj d_ir))`, a diagonal matrix with positive entries; so
the transported root loops are simultaneously diagonalizable with positive eigenvalues. -/
theorem headWidth_transported {ι : Type*} (O P : (Matrix n n ℝ)ˣ) (d : ι → ι → n → ℝ)
    (hd : ∀ i j k, 0 < d i j k) (E : ι → ι → Matrix n n ℝ)
    (hE : ∀ i j, E i j = (O : Matrix n n ℝ) * diagonal (d i j) * (P : Matrix n n ℝ))
    (i j r : ι) :
    (P : Matrix n n ℝ) * ((E i r)⁻¹ * E i j * (E j j)⁻¹ * E j r) *
        ((P⁻¹ : (Matrix n n ℝ)ˣ) : Matrix n n ℝ) =
        diagonal (fun k => d i j k * d j r k / (d j j k * d i r k)) ∧
      ∀ k, 0 < d i j k * d j r k / (d j j k * d i r k) := by
  refine ⟨?_, (headWidth_loop O P d hd E hE i j r).2⟩
  rw [hE i j, hE j j, hE j r, inv_ODP O P _ (fun k => (hd j j k).ne'),
    hE i r, inv_ODP O P _ (fun k => (hd i r k).ne')]
  simp only [mul_assoc, Units.mul_inv_cancel_left, Units.inv_mul_cancel_left,
    diagonal_mul_diagonal_mul, Units.mul_inv, mul_one]
  congr 1
  funext k
  have := (hd j j k).ne'; have := (hd i r k).ne'
  field_simp

end OAG.HeadWidth
