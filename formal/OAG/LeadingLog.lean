/-
Proposition 3.12 of "When is operator-valued attention more than scalar attention?" with the
terms `p^Q` and `p^K` and in the logarithmic form of the text, and the wedge form of Lemma 3.15.

`OAG/Leading.lean` has the product form `T_ε = 1 + ε² b + O(ε⁴)` without `p^Q` and `p^K`. Here
`logOne` is the logarithm near the identity of a complete normed real algebra `A`: the local
inverse of `exp` at `0`. It satisfies `exp (logOne h) = h` for `h` near `1` (`exp_logOne`),
`logOne (exp m) = m` for `m` near `0` (`logOne_exp`), and it is the only such function in the sense
of `logOne_unique`. For families that tend to `1`, `log T_ε = ε² a + O(ε⁴)` and
`T_ε = 1 + ε² a + O(ε⁴)` are equivalent (`exp2_iff_logOne`), and `role_leading_log` is the
proposition as stated.

`base_twist_bilin` is the split of Lemma 3.15 for the values of any bilinear map, and
`base_twist_wedge` is its case `∧`.
-/
import OAG.Leading

namespace OAG

open Asymptotics Filter Topology NormedSpace

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-! ### The logarithm near the identity -/

theorem hasStrictFDerivAt_exp_equiv :
    HasStrictFDerivAt (exp : A → A) ((ContinuousLinearEquiv.refl ℝ A : A ≃L[ℝ] A) : A →L[ℝ] A)
      0 := by
  have h := hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := A)
  have e : ((ContinuousLinearEquiv.refl ℝ A : A ≃L[ℝ] A) : A →L[ℝ] A) = 1 := by ext x; rfl
  rw [e]; exact h

/-- The logarithm near the identity: the local inverse of `exp` at `0`. -/
noncomputable def logOne : A → A :=
  (hasStrictFDerivAt_exp_equiv (A := A)).localInverse exp _ 0

theorem exp_logOne : ∀ᶠ h in 𝓝 (1 : A), exp (logOne h) = h := by
  have h := (hasStrictFDerivAt_exp_equiv (A := A)).eventually_right_inverse
  rwa [exp_zero] at h

theorem logOne_exp : ∀ᶠ m in 𝓝 (0 : A), logOne (exp m) = m :=
  (hasStrictFDerivAt_exp_equiv (A := A)).eventually_left_inverse

theorem logOne_one : logOne (1 : A) = 0 := by
  have h := (hasStrictFDerivAt_exp_equiv (A := A)).localInverse_apply_image
  rwa [exp_zero] at h

theorem logOne_isBigO : (fun h : A => logOne h) =O[𝓝 1] fun h => h - 1 := by
  have h := (hasStrictFDerivAt_exp_equiv (A := A)).to_localInverse.hasFDerivAt.isBigO_sub
  rw [exp_zero] at h
  refine h.congr_left fun x => ?_
  change logOne x - logOne 1 = logOne x
  rw [logOne_one, sub_zero]

/-- A family that tends to `0` and has exponential `H ε` near `ε = 0` is `logOne (H ε)` there. -/
theorem logOne_unique {H M : ℝ → A} (hM : Tendsto M (𝓝 0) (𝓝 0))
    (h : ∀ᶠ ε in 𝓝 0, exp (M ε) = H ε) : ∀ᶠ ε in 𝓝 0, M ε = logOne (H ε) := by
  filter_upwards [hM.eventually logOne_exp, h] with ε h1 h2
  rw [← h2, h1]

theorem exp_sub_one_sub_isBigO :
    (fun y : A => exp y - 1 - y) =O[𝓝 0] fun y => ‖y‖ ^ 2 := by
  have h := (exp_hasFPowerSeriesAt_zero (𝕂 := ℝ) (𝔸 := A)).isBigO_sub_partialSum_pow 2
  have hps : ∀ y : A, (expSeries ℝ A).partialSum 2 y = 1 + y := by
    intro y
    simp [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, expSeries_apply_eq]
  simp only [zero_add, hps] at h
  exact h.congr_left fun y => by abel

theorem tendsto_of_exp2 {f : ℝ → A} {a : A} (hf : Exp2 f a) : Tendsto f (𝓝 0) (𝓝 1) := by
  have h1 : Tendsto (fun ε => f ε - 1) (𝓝 0) (𝓝 0) := by
    refine hf.sub_one.trans_tendsto ?_
    simpa using (continuous_pow 2).tendsto (0 : ℝ)
  simpa using h1.add_const 1

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
theorem isBigO_sq_norm {u : ℝ → A} (hu : u =O[𝓝 0] fun ε : ℝ => ε ^ 2) :
    (fun ε : ℝ => ‖u ε‖ ^ 2) =O[𝓝 0] fun ε : ℝ => ε ^ 4 :=
  (hu.norm_left.pow 2).congr_right fun ε => by ring

/-- For a family that tends to the identity, `log f_ε = ε² a + O(ε⁴)` and `f_ε = 1 + ε² a + O(ε⁴)`
are equivalent. -/
theorem exp2_iff_logOne {f : ℝ → A} (hf : Tendsto f (𝓝 0) (𝓝 1)) (a : A) :
    (fun ε : ℝ => logOne (f ε) - (ε ^ 2) • a) =O[𝓝 0] (fun ε => ε ^ 4) ↔ Exp2 f a := by
  have hexp : ∀ᶠ ε in 𝓝 0, exp (logOne (f ε)) = f ε := hf.eventually exp_logOne
  have hlog0 : Tendsto (fun ε => logOne (f ε)) (𝓝 0) (𝓝 0) := by
    have h1 := hf.sub_const (1 : A)
    rw [sub_self] at h1
    exact (logOne_isBigO.comp_tendsto hf).trans_tendsto h1
  have hquad : (fun ε : ℝ => logOne (f ε)) =O[𝓝 0] (fun ε : ℝ => ε ^ 2) →
      (fun ε => f ε - 1 - logOne (f ε)) =O[𝓝 0] fun ε : ℝ => ε ^ 4 := by
    intro hu
    refine ((exp_sub_one_sub_isBigO.comp_tendsto hlog0).trans (isBigO_sq_norm hu)).congr' ?_
      EventuallyEq.rfl
    filter_upwards [hexp] with ε h
    simp only [Function.comp_apply, h]
  constructor
  · intro h
    have hu : (fun ε : ℝ => logOne (f ε)) =O[𝓝 0] fun ε : ℝ => ε ^ 2 := by
      refine ((h.trans (isBigO_pow_mono (by norm_num))).add
        (isBigO_pow_smul_const 2 a)).congr_left fun ε => by abel
    exact ((hquad hu).add h).congr_left fun ε => by abel
  · intro h
    have hu : (fun ε : ℝ => logOne (f ε)) =O[𝓝 0] fun ε : ℝ => ε ^ 2 :=
      (logOne_isBigO.comp_tendsto hf).trans h.sub_one
    exact (IsBigO.sub h (hquad hu)).congr_left fun ε => by abel

/-! ### Proposition 3.12 -/

section leading

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- **Proposition 3.12** in the product form, with `p^Q` and `p^K`: if
`T_ε(x, y) = 1 + ε² (b(x, y) + p^Q(x) + p^K(y)) + O(ε⁴)` with `b` bilinear and `p^Q`, `p^K`
arbitrary functions, then the role-complete loop is `1 + ε² b(x_i - x_j, y_j - y_k) + O(ε⁴)`. -/
theorem role_leading_pq (b : X →ₗ[ℝ] Y →ₗ[ℝ] A) (pQ : X → A) (pK : Y → A) (T : X → Y → ℝ → A)
    (hT : ∀ x y, Exp2 (T x y) (b x y + pQ x + pK y)) (x_i x_j : X) (y_j y_k : Y) :
    Exp2 (fun ε => T x_i y_j ε * Ring.inverse (T x_j y_j ε) * T x_j y_k ε *
        Ring.inverse (T x_i y_k ε)) (b (x_i - x_j) (y_j - y_k)) := by
  have h := (((hT x_i y_j).mul (hT x_j y_j).inverse).mul (hT x_j y_k)).mul (hT x_i y_k).inverse
  have e : b x_i y_j + pQ x_i + pK y_j + -(b x_j y_j + pQ x_j + pK y_j) +
      (b x_j y_k + pQ x_j + pK y_k) + -(b x_i y_k + pQ x_i + pK y_k) =
        b (x_i - x_j) (y_j - y_k) := by
    simp only [map_sub, LinearMap.sub_apply]
    abel
  rw [e] at h
  exact h

/-- **Proposition 3.12** as stated, with the logarithm near the identity: if every `T_ε(x, y)`
tends to the identity and `log T_ε(x, y) = ε² (b(x, y) + p^Q(x) + p^K(y)) + O(ε⁴)`, with `b`
bilinear and `p^Q`, `p^K` arbitrary, then the role-complete loop tends to the identity and
`log H_ε = ε² b(x_i - x_j, y_j - y_k) + O(ε⁴)`. -/
theorem role_leading_log (b : X →ₗ[ℝ] Y →ₗ[ℝ] A) (pQ : X → A) (pK : Y → A) (T : X → Y → ℝ → A)
    (h1 : ∀ x y, Tendsto (T x y) (𝓝 0) (𝓝 1))
    (hT : ∀ x y, (fun ε : ℝ => logOne (T x y ε) - (ε ^ 2) • (b x y + pQ x + pK y))
      =O[𝓝 0] fun ε => ε ^ 4) (x_i x_j : X) (y_j y_k : Y) :
    Tendsto (fun ε => T x_i y_j ε * Ring.inverse (T x_j y_j ε) * T x_j y_k ε *
        Ring.inverse (T x_i y_k ε)) (𝓝 0) (𝓝 1) ∧
      (fun ε : ℝ => logOne (T x_i y_j ε * Ring.inverse (T x_j y_j ε) * T x_j y_k ε *
        Ring.inverse (T x_i y_k ε)) - (ε ^ 2) • b (x_i - x_j) (y_j - y_k))
        =O[𝓝 0] fun ε => ε ^ 4 := by
  have h := role_leading_pq b pQ pK T (fun x y => (exp2_iff_logOne (h1 x y) _).mp (hT x y))
    x_i x_j y_j y_k
  exact ⟨tendsto_of_exp2 h, (exp2_iff_logOne (tendsto_of_exp2 h) _).mpr h⟩

/-- **Proposition 3.12** for exponentials, without naming a logarithm: if
`T_ε(x, y) = exp (L_ε(x, y))` with `L_ε(x, y) = ε² (b(x, y) + p^Q(x) + p^K(y)) + O(ε⁴)`, then near
`ε = 0` the loop is `exp (M_ε)` with `M_ε = ε² b(x_i - x_j, y_j - y_k) + O(ε⁴)`. -/
theorem role_leading_exp (b : X →ₗ[ℝ] Y →ₗ[ℝ] A) (pQ : X → A) (pK : Y → A) (L : X → Y → ℝ → A)
    (hL : ∀ x y, (fun ε : ℝ => L x y ε - (ε ^ 2) • (b x y + pQ x + pK y))
      =O[𝓝 0] fun ε => ε ^ 4) (x_i x_j : X) (y_j y_k : Y) :
    ∃ M : ℝ → A, (∀ᶠ ε in 𝓝 0, exp (M ε) = exp (L x_i y_j ε) *
        Ring.inverse (exp (L x_j y_j ε)) * exp (L x_j y_k ε) *
        Ring.inverse (exp (L x_i y_k ε))) ∧
      (fun ε : ℝ => M ε - (ε ^ 2) • b (x_i - x_j) (y_j - y_k)) =O[𝓝 0] fun ε => ε ^ 4 := by
  have hL0 : ∀ x y, Tendsto (L x y) (𝓝 0) (𝓝 0) := by
    intro x y
    have hu : L x y =O[𝓝 0] fun ε : ℝ => ε ^ 2 := by
      refine (((hL x y).trans (isBigO_pow_mono (by norm_num))).add
        (isBigO_pow_smul_const 2 (b x y + pQ x + pK y))).congr_left fun ε => by abel
    refine hu.trans_tendsto ?_
    simpa using (continuous_pow 2).tendsto (0 : ℝ)
  have h1 : ∀ x y, Tendsto (fun ε => exp (L x y ε)) (𝓝 0) (𝓝 1) := by
    intro x y
    have h := (hasStrictFDerivAt_exp_equiv (A := A)).continuousAt.tendsto.comp (hL0 x y)
    rwa [exp_zero] at h
  have h2 : ∀ x y, (fun ε : ℝ => logOne (exp (L x y ε)) - (ε ^ 2) • (b x y + pQ x + pK y))
      =O[𝓝 0] fun ε => ε ^ 4 := by
    intro x y
    refine (hL x y).congr' ?_ EventuallyEq.rfl
    filter_upwards [(hL0 x y).eventually logOne_exp] with ε h
    rw [h]
  obtain ⟨h3, h4⟩ := role_leading_log b pQ pK (fun x y ε => exp (L x y ε)) h1 h2 x_i x_j y_j y_k
  exact ⟨fun ε => logOne (exp (L x_i y_j ε) * Ring.inverse (exp (L x_j y_j ε)) *
    exp (L x_j y_k ε) * Ring.inverse (exp (L x_i y_k ε))), h3.eventually exp_logOne, h4⟩

omit [CompleteSpace A] in
/-- **Proposition 3.12**, the equivalent form: the leading term is `b̂(Θ_ijk)` with
`Θ_ijk = (x_i - x_j) ⊗ (y_j - y_k)` and `b̂` the linear map on `X ⊗ Y` induced by `b`; a component
of `Θ_ijk` in `ker b̂` does not contribute. -/
theorem leading_tensor (b : X →ₗ[ℝ] Y →ₗ[ℝ] A) (x_i x_j : X) (y_j y_k : Y) :
    TensorProduct.lift b ((x_i - x_j) ⊗ₜ[ℝ] (y_j - y_k)) = b (x_i - x_j) (y_j - y_k) ∧
      ∀ θ θ' : TensorProduct ℝ X Y, (x_i - x_j) ⊗ₜ[ℝ] (y_j - y_k) = θ + θ' →
        θ' ∈ LinearMap.ker (TensorProduct.lift b) →
          b (x_i - x_j) (y_j - y_k) = TensorProduct.lift b θ := by
  refine ⟨TensorProduct.lift.tmul _ _, fun θ θ' h h' => ?_⟩
  rw [← TensorProduct.lift.tmul, h, map_add, LinearMap.mem_ker.mp h', add_zero]

end leading

/-! ### Lemma 3.15 in the wedge form -/

section baseTwist

variable {ι X Z : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Z] [Module ℝ Z]

/-- **Lemma 3.15** for the values of any bilinear map `f`, for any tokens: with
`m_t = (x_t + y_t)/2` and `τ_t = x_t - y_t`, `f(x_i - x_j, y_j - y_k)` is
`f(m_i - m_j, m_j - m_k)` plus the role-twist terms. -/
theorem base_twist_bilin (f : X →ₗ[ℝ] X →ₗ[ℝ] Z) (x y : ι → X) (i j k : ι) :
    let m := fun t => (1 / 2 : ℝ) • (x t + y t)
    let τ := fun t => x t - y t
    f (x i - x j) (y j - y k) = f (m i - m j) (m j - m k) +
      ((1 / 2 : ℝ) • f (τ i - τ j) (m j - m k) - (1 / 2 : ℝ) • f (m i - m j) (τ j - τ k) -
        (1 / 4 : ℝ) • f (τ i - τ j) (τ j - τ k)) := by
  intro m τ
  have hx : ∀ t, x t = m t + (1 / 2 : ℝ) • τ t := fun t => by
    simp only [m, τ, smul_add, smul_sub]; module
  have hy : ∀ t, y t = m t - (1 / 2 : ℝ) • τ t := fun t => by
    simp only [m, τ, smul_add, smul_sub]; module
  clear_value m τ
  rw [hx i, hx j, hy j, hy k]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply]
  module

/-- **Lemma 3.15**, wedge form: the same identity with every `⊗` replaced by `∧`, in the exterior
algebra of `X`, where `x ∧ y` is `ι x * ι y`. -/
theorem base_twist_wedge (x y : ι → X) (i j k : ι) :
    let m := fun t => (1 / 2 : ℝ) • (x t + y t)
    let τ := fun t => x t - y t
    let w := fun u v : X => ExteriorAlgebra.ι ℝ u * ExteriorAlgebra.ι ℝ v
    w (x i - x j) (y j - y k) = w (m i - m j) (m j - m k) +
      ((1 / 2 : ℝ) • w (τ i - τ j) (m j - m k) - (1 / 2 : ℝ) • w (m i - m j) (τ j - τ k) -
        (1 / 4 : ℝ) • w (τ i - τ j) (τ j - τ k)) :=
  base_twist_bilin ((LinearMap.mul ℝ (ExteriorAlgebra ℝ X)).compl₁₂ (ExteriorAlgebra.ι ℝ)
    (ExteriorAlgebra.ι ℝ)) x y i j k

/-- Remark 3.16: the role-twist part vanishes when `x_t = y_t` for every token, for any bilinear
map in place of the tensor product. -/
theorem role_twist_eq_zero (f : X →ₗ[ℝ] X →ₗ[ℝ] Z) (x y : ι → X) (h : ∀ t, x t = y t)
    (i j k : ι) :
    let m := fun t => (1 / 2 : ℝ) • (x t + y t)
    let τ := fun t => x t - y t
    (1 / 2 : ℝ) • f (τ i - τ j) (m j - m k) - (1 / 2 : ℝ) • f (m i - m j) (τ j - τ k) -
      (1 / 4 : ℝ) • f (τ i - τ j) (τ j - τ k) = 0 := by
  intro m τ
  have hτ : ∀ t, τ t = 0 := fun t => by simp only [τ, h t, sub_self]
  simp [hτ]

end baseTwist

end OAG
