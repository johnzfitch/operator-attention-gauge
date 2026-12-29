/-
Remark 3.14 of "When is operator-valued attention more than scalar attention?" and the sentence
on the projective leading term after Proposition 3.12.

An inner product on `W`, of dimension `d`, is fixed by an orthonormal basis, so operators are real
matrices with the Frobenius norm. `proj0 Z = Z - (tr Z / d) I` is the projection off the scalars,
`idScore H = ‖I - H‖² / 2` and `projScore H = ‖proj0 H‖² / (2 ‖H‖²)`.

`ker_proj0_comp`: the leading invisible space is `b̂⁻¹(ℝ I) = ker(Π₀ ∘ b̂)`.
`projScore_eq_zero_iff`, `projScore_smul`, `score_orthogonal`: the projective score vanishes
exactly on the scalars and is unchanged by nonzero scalars and by orthogonal conjugation.
`idScore_leading`, `projScore_leading`: both scores to order `ε⁴`, for `H = I + ε² Z + O(ε⁴)`.
`idScore_eight`, `projScore_eight`: they are `O(ε⁸)` when `Z = 0`, respectively `Π₀ Z = 0`.
`no_invariant_score`: for `d ≥ 2` no continuous function on the invertible matrices that is
invariant under conjugation vanishes exactly on the scalars; `scores_not_invariant`: neither
score is invariant under conjugation by all of `GL(W)`.
-/
import OAG.LeadingLog

namespace OAG

open Matrix Asymptotics Filter Topology
open scoped Matrix.Norms.Frobenius

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem complete_frobenius : CompleteSpace (Matrix n n ℝ) :=
  FiniteDimensional.complete ℝ (Matrix n n ℝ)

/-- The square of the Frobenius norm is `tr(Mᵀ M)`. -/
theorem frobenius_sq (M : Matrix n n ℝ) : ‖M‖ ^ 2 = (Mᵀ * M).trace := by
  have h0 : 0 ≤ ∑ i, ∑ j, ‖M i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt h0, Finset.sum_comm]
  simp only [trace, diag_apply, mul_apply, transpose_apply]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs, sq]

/-- `Π₀ Z = Z - (tr Z / d) I`. -/
noncomputable def proj0 : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ where
  toFun Z := Z - ((Fintype.card n : ℝ)⁻¹ * Z.trace) • 1
  map_add' Y Z := by rw [trace_add, mul_add, add_smul]; abel
  map_smul' c Z := by
    rw [trace_smul, smul_eq_mul, RingHom.id_apply, smul_sub, smul_smul]; ring_nf

theorem proj0_apply (Z : Matrix n n ℝ) :
    proj0 Z = Z - ((Fintype.card n : ℝ)⁻¹ * Z.trace) • 1 := rfl

theorem proj0_smul_one [Nonempty n] (c : ℝ) : proj0 (c • (1 : Matrix n n ℝ)) = 0 := by
  have h : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [proj0_apply, trace_smul, trace_one, smul_eq_mul, mul_comm c, ← mul_assoc,
    inv_mul_cancel₀ h, one_mul, sub_self]

/-- `Π₀ Z = 0` exactly when `Z` is a scalar multiple of the identity. -/
theorem proj0_eq_zero_iff [Nonempty n] (Z : Matrix n n ℝ) :
    proj0 Z = 0 ↔ ∃ c : ℝ, Z = c • 1 := by
  constructor
  · intro h
    exact ⟨_, sub_eq_zero.mp h⟩
  · rintro ⟨c, rfl⟩
    exact proj0_smul_one c

/-- After Proposition 3.12: for the linear map `b̂` induced by `b`, the space that is invisible to
the projective question at leading order is `b̂⁻¹(ℝ I) = ker(Π₀ ∘ b̂)`. -/
theorem ker_proj0_comp [Nonempty n] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : V →ₗ[ℝ] Matrix n n ℝ) :
    LinearMap.ker (proj0 ∘ₗ b) = (Submodule.span ℝ {(1 : Matrix n n ℝ)}).comap b := by
  ext v
  rw [LinearMap.mem_ker, LinearMap.comp_apply, proj0_eq_zero_iff, Submodule.mem_comap,
    Submodule.mem_span_singleton]
  exact exists_congr fun c => eq_comm

/-- The identity score `c(H) = ‖I - H‖² / 2`. -/
noncomputable def idScore (H : Matrix n n ℝ) : ℝ := ‖1 - H‖ ^ 2 / 2

/-- The projective score `q(H) = ‖Π₀ H‖² / (2 ‖H‖²)`. -/
noncomputable def projScore (H : Matrix n n ℝ) : ℝ := ‖proj0 H‖ ^ 2 / (2 * ‖H‖ ^ 2)

theorem ne_zero_of_isUnit [Nonempty n] {H : Matrix n n ℝ} (hH : IsUnit H) : H ≠ 0 :=
  hH.ne_zero

/-- **Remark 3.14**: on invertible matrices the projective score vanishes exactly on the
scalars. -/
theorem projScore_eq_zero_iff [Nonempty n] {H : Matrix n n ℝ} (hH : IsUnit H) :
    projScore H = 0 ↔ ∃ c : ℝ, H = c • 1 := by
  have h : ‖H‖ ≠ 0 := norm_ne_zero_iff.mpr (ne_zero_of_isUnit hH)
  rw [← proj0_eq_zero_iff, projScore, div_eq_zero_iff]
  constructor
  · rintro (h1 | h1)
    · exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h1)
    · exact absurd h1 (by positivity)
  · intro h1
    left; rw [h1, norm_zero, zero_pow two_ne_zero]

/-- **Remark 3.14**: the projective score is unchanged by nonzero scalar multiples. -/
theorem projScore_smul (H : Matrix n n ℝ) {c : ℝ} (hc : c ≠ 0) :
    projScore (c • H) = projScore H := by
  have h : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  rw [projScore, projScore, map_smul, norm_smul, norm_smul, mul_pow, mul_pow, mul_left_comm,
    mul_div_mul_left _ _ h]

theorem norm_orthogonal_conj {U : Matrix n n ℝ} (hU : U ∈ orthogonalGroup n ℝ)
    (M : Matrix n n ℝ) : ‖U * M * Uᵀ‖ ^ 2 = ‖M‖ ^ 2 := by
  have h1 : Uᵀ * U = 1 := (mem_orthogonalGroup_iff' n ℝ).mp hU
  rw [frobenius_sq, frobenius_sq, transpose_mul, transpose_mul, transpose_transpose]
  calc (U * (Mᵀ * Uᵀ) * (U * M * Uᵀ)).trace = (U * (Mᵀ * (Uᵀ * U) * M) * Uᵀ).trace := by
        simp only [Matrix.mul_assoc]
    _ = (Mᵀ * M).trace := by
        rw [h1, Matrix.mul_one, trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul]

/-- **Remark 3.14**: both scores are unchanged by orthogonal conjugation. -/
theorem score_orthogonal {U : Matrix n n ℝ} (hU : U ∈ orthogonalGroup n ℝ) (H : Matrix n n ℝ) :
    projScore (U * H * Uᵀ) = projScore H ∧ idScore (U * H * Uᵀ) = idScore H := by
  have h1 : Uᵀ * U = 1 := (mem_orthogonalGroup_iff' n ℝ).mp hU
  have h2 : U * Uᵀ = 1 := (mem_orthogonalGroup_iff n ℝ).mp hU
  have h3 : proj0 (U * H * Uᵀ) = U * proj0 H * Uᵀ := by
    have h4 : (U * H * Uᵀ).trace = H.trace := by
      rw [trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul]
    rw [proj0_apply, proj0_apply, h4, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul, h2]
  have h5 : 1 - U * H * Uᵀ = U * (1 - H) * Uᵀ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h2]
  exact ⟨by rw [projScore, projScore, h3, norm_orthogonal_conj hU, norm_orthogonal_conj hU],
    by rw [idScore, idScore, h5, norm_orthogonal_conj hU]⟩

/-- Both scores are also unchanged by conjugation with a nonzero multiple `c U` of an orthogonal
matrix, that is by every gauge that preserves the inner product up to a factor. -/
theorem score_similarity {U : Matrix n n ℝ} (hU : U ∈ orthogonalGroup n ℝ) {c : ℝ} (hc : c ≠ 0)
    (H : Matrix n n ℝ) :
    projScore ((c • U) * H * (c • U)⁻¹) = projScore H ∧
      idScore ((c • U) * H * (c • U)⁻¹) = idScore H := by
  have h1 : U * Uᵀ = 1 := (mem_orthogonalGroup_iff n ℝ).mp hU
  have h2 : (c • U)⁻¹ = c⁻¹ • Uᵀ := by
    refine inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, h1, smul_smul, mul_inv_cancel₀ hc, one_smul]
  have h3 : (c • U) * H * (c • U)⁻¹ = U * H * Uᵀ := by
    rw [h2, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc,
      one_smul]
  rw [h3]
  exact score_orthogonal hU H

/-! ### The scores at leading order -/

section leading

variable {H : ℝ → Matrix n n ℝ} {Z : Matrix n n ℝ}

/-- **Remark 3.14**: `c(H_ε) = ε⁴ ‖Z‖² / 2 + O(ε⁶)`. -/
theorem idScore_leading (hH : Exp2 H Z) :
    (fun ε : ℝ => idScore (H ε) - 1 / 2 * ε ^ 4 * ‖Z‖ ^ 2) =O[𝓝 0] fun ε => ε ^ 6 := by
  have := complete_frobenius (n := n)
  refine ((quartic_score hH).const_mul_left (1 / 2)).congr_left fun ε => ?_
  rw [idScore]; ring

theorem isBigO_eight {f : ℝ → Matrix n n ℝ} (h : f =O[𝓝 0] fun ε : ℝ => ε ^ 4) :
    (fun ε : ℝ => ‖f ε‖ ^ 2) =O[𝓝 0] fun ε : ℝ => ε ^ 8 :=
  (h.norm_left.pow 2).congr_right fun ε => by ring

/-- **Remark 3.14**: if the leading coefficient `Z` is zero, the identity score is `O(ε⁸)`. -/
theorem idScore_eight (hH : Exp2 H 0) :
    (fun ε : ℝ => idScore (H ε)) =O[𝓝 0] fun ε => ε ^ 8 := by
  have h1 : (fun ε : ℝ => 1 - H ε) =O[𝓝 0] fun ε : ℝ => ε ^ 4 := by
    refine (IsBigO.neg_left hH).congr_left fun ε => ?_
    rw [smul_zero, sub_zero, neg_sub]
  refine ((isBigO_eight h1).const_mul_left (1 / 2)).congr_left fun ε => ?_
  rw [idScore]; ring

theorem proj0_isBigO {f : ℝ → Matrix n n ℝ} {g : ℝ → ℝ} (h : f =O[𝓝 0] g) :
    (fun ε => proj0 (f ε)) =O[𝓝 0] g := by
  have := ((LinearMap.toContinuousLinearMap (proj0 (n := n))).isBigO_comp f (𝓝 0)).trans h
  exact this

/-- `Π₀ H_ε = ε² Π₀ Z + O(ε⁴)`. -/
theorem proj0_leading [Nonempty n] (hH : Exp2 H Z) :
    (fun ε : ℝ => proj0 (H ε) - (ε ^ 2) • proj0 Z) =O[𝓝 0] fun ε => ε ^ 4 := by
  refine (proj0_isBigO hH).congr_left fun ε => ?_
  have h1 := proj0_smul_one (n := n) 1
  rw [one_smul] at h1
  rw [map_sub, map_sub, map_smul, h1, sub_zero]

/-- `‖I‖² = d` for the Frobenius norm. -/
theorem frobenius_one_sq : ‖(1 : Matrix n n ℝ)‖ ^ 2 = Fintype.card n := by
  rw [frobenius_sq, transpose_one, Matrix.one_mul, trace_one]

/-- `1 / ‖H_ε‖²` is bounded near `ε = 0`. -/
theorem inv_norm_isBigO [Nonempty n] (hH : Exp2 H Z) :
    (fun ε : ℝ => (‖H ε‖ ^ 2)⁻¹) =O[𝓝 0] fun _ => (1 : ℝ) := by
  have := complete_frobenius (n := n)
  have hd : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h1 : Tendsto (fun ε => ‖H ε‖ ^ 2) (𝓝 0) (𝓝 (Fintype.card n : ℝ)) := by
    rw [← frobenius_one_sq (n := n)]
    exact (tendsto_of_exp2 hH).norm.pow 2
  exact (h1.inv₀ hd).isBigO_one ℝ

/-- **Remark 3.14**: `q(H_ε) = ε⁴ ‖Π₀ Z‖² / (2 d) + O(ε⁶)`. -/
theorem projScore_leading [Nonempty n] (hH : Exp2 H Z) :
    (fun ε : ℝ => projScore (H ε) - ε ^ 4 / (2 * Fintype.card n) * ‖proj0 Z‖ ^ 2)
      =O[𝓝 0] fun ε => ε ^ 6 := by
  have hc := complete_frobenius (n := n)
  have hd : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hone : (1 : Matrix n n ℝ) ≠ 0 := one_ne_zero
  -- the numerator
  have hN : (fun ε : ℝ => ‖proj0 (H ε)‖ ^ 2 - ε ^ 4 * ‖proj0 Z‖ ^ 2) =O[𝓝 0]
      fun ε => ε ^ 6 := by
    have h1 : Exp2 (fun ε => 1 + proj0 (H ε)) (proj0 Z) := by
      refine (proj0_leading hH).congr_left fun ε => ?_
      rw [add_sub_cancel_left]
    refine (quartic_score h1).congr_left fun ε => ?_
    rw [sub_add_cancel_left, norm_neg]
  -- the denominator
  have hD : (fun ε : ℝ => (Fintype.card n : ℝ) - ‖H ε‖ ^ 2) =O[𝓝 0] fun ε => ε ^ 2 := by
    have h1 : (fun ε : ℝ => ‖(1 : Matrix n n ℝ)‖ - ‖H ε‖) =O[𝓝 0] fun ε => ε ^ 2 := by
      refine IsBigO.trans (IsBigO.of_bound 1 (Eventually.of_forall fun ε => ?_)) hH.sub_one
      rw [one_mul, Real.norm_eq_abs, norm_sub_rev (H ε)]
      exact abs_norm_sub_norm_le _ _
    have h2 : (fun ε : ℝ => ‖(1 : Matrix n n ℝ)‖ + ‖H ε‖) =O[𝓝 0] fun _ => (1 : ℝ) :=
      ((tendsto_of_exp2 hH).norm.const_add _).isBigO_one ℝ
    refine ((h1.mul h2).congr_right fun ε => by rw [mul_one]).congr_left fun ε => ?_
    rw [← frobenius_one_sq (n := n)]; ring
  have hI := inv_norm_isBigO hH
  have h1 : (fun ε : ℝ => (‖proj0 (H ε)‖ ^ 2 - ε ^ 4 * ‖proj0 Z‖ ^ 2) *
      (1 / 2 * (‖H ε‖ ^ 2)⁻¹)) =O[𝓝 0] fun ε => ε ^ 6 :=
    (hN.mul (hI.const_mul_left (1 / 2))).congr_right fun ε => by rw [mul_one]
  have h2 : (fun ε : ℝ => (‖proj0 Z‖ ^ 2 / (2 * Fintype.card n)) * ε ^ 4 *
      ((Fintype.card n : ℝ) - ‖H ε‖ ^ 2) * (‖H ε‖ ^ 2)⁻¹) =O[𝓝 0] fun ε => ε ^ 6 :=
    ((((isBigO_refl (fun ε : ℝ => ε ^ 4) (𝓝 0)).const_mul_left _).mul hD).mul hI).congr_right
      fun ε => by ring
  refine (h1.add h2).congr' ?_ EventuallyEq.rfl
  filter_upwards [(tendsto_of_exp2 hH).eventually_ne hone] with ε hε
  have h3 : ‖H ε‖ ≠ 0 := norm_ne_zero_iff.mpr hε
  rw [projScore]
  field_simp
  ring

/-- **Remark 3.14**: if `Π₀ Z = 0`, the projective score is `O(ε⁸)`. -/
theorem projScore_eight [Nonempty n] (hH : Exp2 H Z) (hZ : proj0 Z = 0) :
    (fun ε : ℝ => projScore (H ε)) =O[𝓝 0] fun ε => ε ^ 8 := by
  have h1 : (fun ε : ℝ => proj0 (H ε)) =O[𝓝 0] fun ε => ε ^ 4 := by
    refine (proj0_leading hH).congr_left fun ε => ?_
    rw [hZ, smul_zero, sub_zero]
  refine (((isBigO_eight h1).mul ((inv_norm_isBigO hH).const_mul_left (1 / 2))).congr_right
    fun ε => by rw [mul_one]).congr_left fun ε => ?_
  rw [projScore]; ring

end leading

/-! ### No continuous invariant score -/

section invariant

/-- **Remark 3.14**: a continuous function on `End(W)` that is invariant under conjugation is
constant on the closure of each conjugacy class. -/
theorem invariant_closure {f : Matrix n n ℝ → ℝ} (hf : Continuous f)
    (hinv : ∀ (g : (Matrix n n ℝ)ˣ) H, f (g * H * (g⁻¹ : (Matrix n n ℝ)ˣ)) = f H)
    (H X : Matrix n n ℝ)
    (hX : X ∈ closure {Y | ∃ g : (Matrix n n ℝ)ˣ, Y = g * H * (g⁻¹ : (Matrix n n ℝ)ˣ)}) :
    f X = f H := by
  have hc : IsClosed {Y | f Y = f H} := isClosed_eq hf continuous_const
  exact closure_minimal (by rintro Y ⟨g, rfl⟩; exact hinv g H) hc hX

/-- The matrix `I + t E_ij`; for `i ≠ j` it is `(1 t; 0 1)` in the coordinates `i`, `j`. -/
def shear (i j : n) (t : ℝ) : Matrix n n ℝ := 1 + t • single i j 1

/-- `diag(s, 1)` in the coordinate `i`, as an invertible matrix. -/
noncomputable def dil (i : n) (s : ℝ) (hs : s ≠ 0) : (Matrix n n ℝ)ˣ where
  val := diagonal fun k => if k = i then s else 1
  inv := diagonal fun k => if k = i then s⁻¹ else 1
  val_inv := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext k
    by_cases h : k = i <;> simp [h, hs]
  inv_val := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext k
    by_cases h : k = i <;> simp [h, hs]

theorem isUnit_shear {i j : n} (hij : i ≠ j) (t : ℝ) : IsUnit (shear i j t) := by
  have h0 : (single i j (1 : ℝ) : Matrix n n ℝ) * single i j 1 = 0 :=
    single_mul_single_of_ne (1 : ℝ) i j i hij.symm 1
  refine ⟨⟨shear i j t, shear i j (-t), ?_, ?_⟩, rfl⟩ <;>
  · simp only [shear, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.smul_mul, Matrix.mul_smul, h0, smul_zero]
    module

/-- Conjugating `(1 t; 0 1)` by `diag(s, 1)` gives `(1 st; 0 1)`. -/
theorem dil_conj {i j : n} (hij : i ≠ j) (s : ℝ) (hs : s ≠ 0) (t : ℝ) :
    (dil i s hs : Matrix n n ℝ) * shear i j t * ((dil i s hs)⁻¹ : (Matrix n n ℝ)ˣ) =
      shear i j (s * t) := by
  have h1 : (dil i s hs : Matrix n n ℝ) * (single i j (1 : ℝ) : Matrix n n ℝ) *
      ((dil i s hs)⁻¹ : (Matrix n n ℝ)ˣ) = s • (single i j (1 : ℝ) : Matrix n n ℝ) := by
    change diagonal _ * single i j (1 : ℝ) * diagonal _ = _
    ext a b
    rw [mul_diagonal, diagonal_mul, Matrix.smul_apply, single_apply]
    by_cases h : i = a ∧ j = b
    · obtain ⟨rfl, rfl⟩ := h
      simp [hij.symm]
    · simp [h]
  rw [shear, shear, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Units.mul_inv,
    Matrix.mul_smul, Matrix.smul_mul, h1, smul_smul, mul_comm t s]

/-- A function on the invertible matrices that is continuous there and invariant under
conjugation takes the same value at `(1 t; 0 1)` and at `I`: conjugating by `diag(s, 1)` and
letting `s → 0` approaches `I`. -/
theorem invariant_shear {f : Matrix n n ℝ → ℝ} (hf : ContinuousOn f {H | IsUnit H})
    (hinv : ∀ (g : (Matrix n n ℝ)ˣ) H, IsUnit H →
      f (g * H * (g⁻¹ : (Matrix n n ℝ)ˣ)) = f H) {i j : n} (hij : i ≠ j) (t : ℝ) :
    f (shear i j t) = f 1 := by
  have h1 : shear i j 0 = (1 : Matrix n n ℝ) := by simp [shear]
  have hc : Continuous fun s : ℝ => shear (n := n) i j (s * t) :=
    continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
  have h2 : Tendsto (fun s : ℝ => f (shear i j (s * t))) (𝓝[≠] 0) (𝓝 (f 1)) := by
    have h3 : ContinuousAt (fun s : ℝ => f (shear i j (s * t))) 0 := by
      have h4 : Continuous fun s : ℝ => f (shear i j (s * t)) :=
        hf.comp_continuous hc fun s => isUnit_shear hij _
      exact h4.continuousAt
    have h5 := h3.tendsto
    rw [zero_mul, h1] at h5
    exact h5.mono_left nhdsWithin_le_nhds
  have h6 : Tendsto (fun s : ℝ => f (shear i j (s * t))) (𝓝[≠] 0) (𝓝 (f (shear i j t))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [← dil_conj hij s hs t]
    exact (hinv _ _ (isUnit_shear hij t)).symm
  exact tendsto_nhds_unique h6 h2

omit [Fintype n] in
theorem shear_not_scalar {i j : n} (hij : i ≠ j) : ¬ ∃ c : ℝ, shear i j 1 = c • 1 := by
  rintro ⟨c, h⟩
  have h1 := congrFun (congrFun h i) j
  simp [shear, Matrix.one_apply_ne hij] at h1

/-- **Remark 3.14**: for `d ≥ 2` there is no function on the invertible matrices that is
continuous, invariant under conjugation by all invertible matrices, and zero exactly on the
scalars. -/
theorem no_invariant_score (hd : 2 ≤ Fintype.card n) :
    ¬ ∃ f : Matrix n n ℝ → ℝ, ContinuousOn f {H | IsUnit H} ∧
      (∀ (g : (Matrix n n ℝ)ˣ) H, IsUnit H → f (g * H * (g⁻¹ : (Matrix n n ℝ)ˣ)) = f H) ∧
      ∀ H, IsUnit H → (f H = 0 ↔ ∃ c : ℝ, H = c • 1) := by
  rintro ⟨f, hf, hinv, hzero⟩
  obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card (show 1 < Fintype.card n by omega)
  have h1 := invariant_shear hf hinv hij 1
  rw [(hzero 1 isUnit_one).mpr ⟨1, (one_smul _ _).symm⟩] at h1
  exact shear_not_scalar hij ((hzero _ (isUnit_shear hij 1)).mp h1)

/-- **Remark 3.14**: for `d ≥ 2` neither the identity score nor the projective score is invariant
under conjugation by all of `GL(W)`. -/
theorem scores_not_invariant (hd : 2 ≤ Fintype.card n) :
    (¬ ∀ (g : (Matrix n n ℝ)ˣ) (H : Matrix n n ℝ), IsUnit H →
      idScore (n := n) (g * H * (g⁻¹ : (Matrix n n ℝ)ˣ)) = idScore H) ∧
    ¬ ∀ (g : (Matrix n n ℝ)ˣ) (H : Matrix n n ℝ), IsUnit H →
      projScore (n := n) (g * H * (g⁻¹ : (Matrix n n ℝ)ˣ)) = projScore H := by
  have hne : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card (show 1 < Fintype.card n by omega)
  constructor
  · intro h
    have hn : Continuous fun H : Matrix n n ℝ => ‖1 - H‖ :=
      (continuous_const.sub continuous_id).norm
    have hc : ContinuousOn (idScore (n := n)) {H | IsUnit H} :=
      ((hn.pow 2).div_const 2).continuousOn
    have h1 : idScore (shear i j 1) = idScore 1 := invariant_shear hc h hij 1
    have h2 : idScore (1 : Matrix n n ℝ) = 0 := by simp [idScore]
    rw [h2, idScore, div_eq_zero_iff, or_iff_left two_ne_zero, pow_eq_zero_iff two_ne_zero,
      norm_eq_zero, sub_eq_zero] at h1
    exact shear_not_scalar hij ⟨1, by rw [one_smul, ← h1]⟩
  · intro h
    refine no_invariant_score hd ⟨projScore, ?_, h, fun H hH => projScore_eq_zero_iff hH⟩
    have hc : Continuous (proj0 (n := n)) := LinearMap.continuous_of_finiteDimensional _
    exact (hc.norm.pow 2).continuousOn.div
      ((continuous_const.mul (continuous_norm.pow 2)).continuousOn) fun H hH =>
        mul_ne_zero two_ne_zero
          (pow_ne_zero 2 (norm_ne_zero_iff.mpr (ne_zero_of_isUnit hH)))

end invariant

end OAG
