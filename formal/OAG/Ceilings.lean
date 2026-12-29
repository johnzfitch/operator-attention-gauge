/-
The `R²` ceilings of Section 6 of "When is operator-valued attention more than scalar attention?",
as statements on a population of triples `(a, b, c)`.

`rSq ν y z` is the `R²` of the prediction `z` for the target `y` on the population `ν`, and
`tri C (a, b, c) = ⟪C, a ⊗ b ⊗ c⟫` is the trilinear functional with coefficient tensor `C`.

* `white_ceiling`: for independent slots with mean zero and identity covariance, the best `R²` on
  `tri C` over the functionals with coefficient tensor in a subspace `S`, with an intercept, is
  `‖P C‖² / ‖C‖²`. `stdGaussian_white` says that standard Gaussian slots are of this kind.
* `gaussian_ceilings`: the values `3/4`, `1`, `1/3`, `1/4`, `0` of the text for standard Gaussian
  slots.
* `zero_ceiling_alt`, `zero_ceiling_sym`: the zero ceilings for every population that is invariant
  under the exchange of the two slots, with finite second moments, for a readout with an intercept.
  `zero_ceiling_no_intercept`: without an intercept the best `R²` is `-(mean)² / variance`.
-/
import OAG.Isotypes

namespace OAG

open MeasureTheory ProbabilityTheory

local notation "⟪" x ", " y "⟫_ℝ" => inner ℝ x y

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}

/-- The `R²` of the prediction `z` for the target `y`: one minus the mean squared error over the
variance of `y`. -/
noncomputable def rSq (ν : Measure Ω) (y z : Ω → ℝ) : ℝ :=
  1 - (∫ p, (y p - z p) ^ 2 ∂ν) / ∫ p, (y p - ∫ q, y q ∂ν) ^ 2 ∂ν

theorem integral_sub_sq {f g : Ω → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν)
    (h0 : ∫ p, f p * g p ∂ν = 0) :
    ∫ p, (f p - g p) ^ 2 ∂ν = ∫ p, f p ^ 2 ∂ν + ∫ p, g p ^ 2 ∂ν := by
  have h1 : Integrable (fun p => f p * g p) ν := hf.integrable_mul hg
  have h2 : ∀ p, (f p - g p) ^ 2 = f p ^ 2 + g p ^ 2 - 2 * (f p * g p) := fun p => by ring
  have h3 : Integrable (fun p => f p ^ 2 + g p ^ 2) ν := hf.integrable_sq.add hg.integrable_sq
  simp_rw [h2]
  rw [integral_sub h3 (h1.const_mul 2), integral_add hf.integrable_sq hg.integrable_sq,
    integral_const_mul, h0, mul_zero, sub_zero]

/-- The mean squared distance to a constant is least at the mean. -/
theorem integral_sub_const_sq [IsProbabilityMeasure ν] {y : Ω → ℝ} (hy : MemLp y 2 ν) (r : ℝ) :
    ∫ p, (y p - r) ^ 2 ∂ν = ∫ p, (y p - ∫ q, y q ∂ν) ^ 2 ∂ν + (r - ∫ q, y q ∂ν) ^ 2 := by
  set m := ∫ q, y q ∂ν with hm
  have h1 : ∫ p, (y p - m) * (r - m) ∂ν = 0 := by
    rw [integral_mul_const, integral_sub (hy.integrable one_le_two) (integrable_const m)]
    simp [← hm]
  have h2 := integral_sub_sq (hy.sub (memLp_const m)) (memLp_const (μ := ν) (r - m)) h1
  simpa [sub_sub_sub_cancel_right] using h2

/-! ### White slots -/

section white

variable {n : ℕ}

/-- The trilinear functional with coefficient tensor `C`. -/
noncomputable def tri (C : Tens n)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪C, prodT p.1 p.2.1 p.2.2⟫_ℝ

theorem tri_apply (C : Tens n)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    tri C p = ∑ f, C f * (p.1 (f 0) * (p.2.1 (f 1) * p.2.2 (f 2))) := by
  simp only [tri, PiLp.inner_apply, prodT, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun f _ => by ring

theorem continuous_tri (C : Tens n) : Continuous (tri C) := by
  simp_rw [funext (tri_apply C)]
  fun_prop

variable {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
  (hL : ∀ i, MemLp (fun x : EuclideanSpace ℝ (Fin n) => x i) 2 μ) (h1 : ∀ i, ∫ x, x i ∂μ = 0)
  (h2 : ∀ i j, ∫ x, x i * x j ∂μ = if i = j then 1 else 0)

include hL in
theorem tri_memLp (C : Tens n) : MemLp (tri C) 2 (μ.prod (μ.prod μ)) := by
  have hi : ∀ i j, Integrable (fun x : EuclideanSpace ℝ (Fin n) => x i * x j) μ := fun i j =>
    (hL i).integrable_mul (hL j)
  rw [memLp_two_iff_integrable_sq (continuous_tri C).aestronglyMeasurable]
  simp_rw [tri_apply, sq, Finset.sum_mul_sum]
  refine integrable_finsetSum _ fun f _ => integrable_finsetSum _ fun g _ => ?_
  refine (((hi (f 0) (g 0)).mul_prod ((hi (f 1) (g 1)).mul_prod
    (hi (f 2) (g 2)))).const_mul (C f * C g)).congr (Filter.Eventually.of_forall fun p => ?_)
  simp only
  ring

include hL h2 in
/-- For independent slots with identity covariance the second moment of `tri C` is `‖C‖²`. -/
theorem integral_tri_sq (C : Tens n) : ∫ p, tri C p ^ 2 ∂(μ.prod (μ.prod μ)) = ‖C‖ ^ 2 := by
  have hi : ∀ i j, Integrable (fun x : EuclideanSpace ℝ (Fin n) => x i * x j) μ := fun i j =>
    (hL i).integrable_mul (hL j)
  have h3 : ∀ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      tri C p ^ 2 = ∑ f, ∑ g, C f * C g * ((p.1 (f 0) * p.1 (g 0)) *
        ((p.2.1 (f 1) * p.2.1 (g 1)) * (p.2.2 (f 2) * p.2.2 (g 2)))) := by
    intro p
    rw [tri_apply, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => by ring
  have h4 : ∀ f g : Fin 3 → Fin n, Integrable (fun p : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => C f * C g *
        ((p.1 (f 0) * p.1 (g 0)) * ((p.2.1 (f 1) * p.2.1 (g 1)) *
          (p.2.2 (f 2) * p.2.2 (g 2))))) (μ.prod (μ.prod μ)) := fun f g =>
    ((hi (f 0) (g 0)).mul_prod ((hi (f 1) (g 1)).mul_prod (hi (f 2) (g 2)))).const_mul _
  have h5 : ∀ f g : Fin 3 → Fin n, ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n), C f * C g * ((p.1 (f 0) * p.1 (g 0)) *
        ((p.2.1 (f 1) * p.2.1 (g 1)) * (p.2.2 (f 2) * p.2.2 (g 2)))) ∂(μ.prod (μ.prod μ)) =
      if f = g then C f * C g else 0 := by
    intro f g
    rw [integral_const_mul,
      integral_prod_mul (fun a : EuclideanSpace ℝ (Fin n) => a (f 0) * a (g 0))
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
          (q.1 (f 1) * q.1 (g 1)) * (q.2 (f 2) * q.2 (g 2))),
      integral_prod_mul (fun b : EuclideanSpace ℝ (Fin n) => b (f 1) * b (g 1))
        (fun c : EuclideanSpace ℝ (Fin n) => c (f 2) * c (g 2)), h2, h2, h2]
    have h6 : f = g ↔ f 0 = g 0 ∧ f 1 = g 1 ∧ f 2 = g 2 := by
      rw [funext_iff]
      exact ⟨fun h => ⟨h 0, h 1, h 2⟩, fun h i => by fin_cases i; exacts [h.1, h.2.1, h.2.2]⟩
    simp only [h6]
    split_ifs <;> simp_all
  simp_rw [h3]
  rw [integral_finsetSum _ fun f _ => integrable_finsetSum _ fun g _ => h4 f g]
  simp_rw [integral_finsetSum _ fun g _ => h4 _ g, h5]
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp [sq]

include hL h1 in
/-- For independent slots with mean zero the mean of `tri C` is zero. -/
theorem integral_tri (C : Tens n) : ∫ p, tri C p ∂(μ.prod (μ.prod μ)) = 0 := by
  have hi : ∀ i, Integrable (fun x : EuclideanSpace ℝ (Fin n) => x i) μ := fun i =>
    (hL i).integrable one_le_two
  simp_rw [tri_apply]
  rw [integral_finsetSum _ fun f _ =>
    ((hi (f 0)).mul_prod ((hi (f 1)).mul_prod (hi (f 2)))).const_mul (C f)]
  refine Finset.sum_eq_zero fun f _ => ?_
  rw [integral_const_mul, integral_prod_mul (fun a : EuclideanSpace ℝ (Fin n) => a (f 0))
    (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => q.1 (f 1) * q.2 (f 2)), h1,
    zero_mul, mul_zero]

theorem tri_sub (C D : Tens n)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    tri (C - D) p = tri C p - tri D p := inner_sub_left _ _ _

include hL h1 h2 in
/-- The `R²` of the readout with coefficient tensor `D` and intercept `r` on the target with
coefficient tensor `C`, for independent slots with mean zero and identity covariance. -/
theorem rSq_white (C D : Tens n) (r : ℝ) :
    rSq (μ.prod (μ.prod μ)) (tri C) (fun p => tri D p + r) =
      1 - (‖C - D‖ ^ 2 + r ^ 2) / ‖C‖ ^ 2 := by
  have e1 : ∀ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      tri C p - (tri D p + r) = tri (C - D) p - r := fun p => by rw [tri_sub]; ring
  simp_rw [rSq, e1]
  rw [integral_sub_const_sq (tri_memLp hL _), integral_tri hL h1, integral_tri hL h1]
  simp only [sub_zero]
  rw [integral_tri_sq hL h2, integral_tri_sq hL h2]

include hL h1 h2 in
/-- Section 6: for independent slots with mean zero and identity covariance, the best `R²` on the
target with coefficient tensor `C ≠ 0`, over the readouts with coefficient tensor in `S` and an
intercept, is `‖P C‖² / ‖C‖²`, `P` the orthogonal projection onto `S`. -/
theorem white_ceiling (S : Submodule ℝ (Tens n)) {C : Tens n} (hC : C ≠ 0) :
    IsGreatest {R | ∃ D ∈ S, ∃ r : ℝ,
        R = rSq (μ.prod (μ.prod μ)) (tri C) fun p => tri D p + r}
      (‖S.starProjection C‖ ^ 2 / ‖C‖ ^ 2) := by
  have h0 : 0 < ‖C‖ ^ 2 := by positivity
  obtain ⟨h3, h4⟩ := ceiling_eq S C
  constructor
  · refine ⟨S.starProjection C, Submodule.starProjection_apply_mem S C, 0, ?_⟩
    rw [rSq_white hL h1 h2, h4]
    field_simp
    ring
  · rintro _ ⟨D, hD, r, rfl⟩
    rw [rSq_white hL h1 h2, le_div_iff₀ h0, sub_mul, div_mul_cancel₀ _ h0.ne', one_mul]
    nlinarith [h3 D hD, sq_nonneg r]

end white

/-- A standard Gaussian vector has mean zero and identity covariance. -/
theorem stdGaussian_white (n : ℕ) :
    (∀ i, MemLp (fun x : EuclideanSpace ℝ (Fin n) => x i) 2
      (stdGaussian (EuclideanSpace ℝ (Fin n)))) ∧
      (∀ i, ∫ x, x i ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) = 0) ∧
      ∀ i j, ∫ x, x i * x j ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) = if i = j then 1 else 0 := by
  rw [← map_pi_eq_stdGaussian]
  have hm : AEMeasurable (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n))
      (Measure.pi fun _ => gaussianReal 0 1) := by fun_prop
  have hc : ∀ i, Continuous fun x : EuclideanSpace ℝ (Fin n) => x i := fun i => by fun_prop
  have hg : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have h0 : ∫ x, x ∂(gaussianReal 0 1) = 0 := integral_id_gaussianReal
  have hL : ∀ i, MemLp (fun x : Fin n → ℝ => x i) 2 (Measure.pi fun _ => gaussianReal 0 1) :=
    fun i => hg.comp_measurePreserving (measurePreserving_eval (fun _ => gaussianReal 0 1) i)
  have he : ∀ (i : Fin n) (f : ℝ → ℝ), AEStronglyMeasurable f (gaussianReal 0 1) →
      ∫ x : Fin n → ℝ, f (x i) ∂(Measure.pi fun _ => gaussianReal 0 1) =
        ∫ t, f t ∂(gaussianReal 0 1) := by
    intro i f hf
    have hp := measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i
    have hf' : AEStronglyMeasurable f ((Measure.pi fun _ : Fin n => gaussianReal 0 1).map
        (Function.eval i)) := hp.map_eq.symm ▸ hf
    have h3 := integral_map hp.aemeasurable hf'
    rw [hp.map_eq] at h3
    exact h3.symm
  refine ⟨fun i => ?_, fun i => ?_, fun i j => ?_⟩
  · rw [memLp_map_measure_iff (hc i).aestronglyMeasurable hm]
    exact hL i
  · rw [integral_map hm (hc i).aestronglyMeasurable]
    exact (he i id aestronglyMeasurable_id).trans h0
  · have hij' : Continuous fun x : EuclideanSpace ℝ (Fin n) => x i * x j := (hc i).mul (hc j)
    rw [integral_map hm hij'.aestronglyMeasurable]
    split_ifs with hij
    · subst hij
      refine (he i (fun t => t * t) (by fun_prop)).trans ?_
      have h1 := variance_eq_integral (μ := gaussianReal 0 1) (X := id) aemeasurable_id
      rw [variance_id_gaussianReal] at h1
      simp only [id, h0, sub_zero] at h1
      simp_rw [← sq]
      rw [NNReal.coe_one] at h1
      exact h1.symm
    · have hind := (iIndepFun_pi (μ := fun _ : Fin n => gaussianReal 0 1)
        (X := fun _ => id) fun _ => aemeasurable_id).indepFun hij
      have h1 := hind.integral_fun_mul_eq_mul_integral (hL i).aestronglyMeasurable
        (hL j).aestronglyMeasurable
      refine h1.trans ?_
      rw [(he i id aestronglyMeasurable_id).trans h0]
      exact zero_mul _

/-- Section 6, the ceilings for independent standard Gaussian slots. The target `C ≠ 0` is
antisymmetric in its last two slots, with two thirds of `‖C‖²` in the sign isotype. The best `R²`
of a linear readout, with or without the intercept `r`, is `3/4` for the feature `(a ∧ b) ⊗ c`,
`1` for `a ⊗ (b ∧ c)`, `1/3` for the symmetric features in both placements, `1/4` for the symmetric
feature in slots 1 and 2, and `0` in slots 2 and 3. The functionals that a feature realizes are
those with coefficient tensor in the given subspace, by `realized_alt`, `realized_sym` and
`realized_sym_both`. -/
theorem gaussian_ceilings {n : ℕ} {C : Tens n} (hC : C ≠ 0) (h23 : permT s23 C = -C)
    (hsign : ‖(altT n).starProjection C‖ ^ 2 = 2 / 3 * ‖C‖ ^ 2) :
    let γ := stdGaussian (EuclideanSpace ℝ (Fin n))
    let best (S : Submodule ℝ (Tens n)) (R : ℝ) : Prop :=
      IsGreatest {R | ∃ D ∈ S, ∃ r : ℝ,
        R = rSq (γ.prod (γ.prod γ)) (tri C) fun p => tri D p + r} R
    best (LinearMap.range (dm s12)) (3 / 4) ∧ best (LinearMap.range (dm s23)) 1 ∧
      best (LinearMap.range (dp s12) ⊔ LinearMap.range (dp s23)) (1 / 3) ∧
      best (LinearMap.range (dp s12)) (1 / 4) ∧ best (LinearMap.range (dp s23)) 0 := by
  intro γ best
  obtain ⟨hL, h1, h2⟩ := stdGaussian_white n
  have h0 : ‖C‖ ^ 2 ≠ 0 := by positivity
  have key : ∀ (S : Submodule ℝ (Tens n)) (R : ℝ), ‖S.starProjection C‖ ^ 2 = R * ‖C‖ ^ 2 →
      best S R := by
    intro S R h
    have h3 := white_ceiling hL h1 h2 S hC
    rwa [h, mul_div_cancel_right₀ _ h0] at h3
  obtain ⟨c1, c2, c3, c4, c5⟩ := ceilings h23 hsign
  exact ⟨key _ _ c1, key _ _ c2, key _ _ c3, key _ _ c4, key _ _ c5⟩

/-! ### The zero ceilings for exchangeable slots -/

section exchange

variable {τ : Ω → Ω}

/-- On a population invariant under `τ`, a function that `τ` fixes and one whose sign it changes
are uncorrelated. -/
theorem integral_even_mul_odd (hτ : MeasurePreserving τ ν ν) {f g : Ω → ℝ} (hf : MemLp f 2 ν)
    (hg : MemLp g 2 ν) (hfe : ∀ p, f (τ p) = f p) (hgo : ∀ p, g (τ p) = -g p) :
    ∫ p, f p * g p ∂ν = 0 := by
  have hm : AEStronglyMeasurable (fun p => f p * g p) (ν.map τ) := by
    rw [hτ.map_eq]; exact hf.aestronglyMeasurable.mul hg.aestronglyMeasurable
  have h1 := integral_map hτ.aemeasurable hm
  rw [hτ.map_eq] at h1
  simp only [hfe, hgo, mul_neg, integral_neg] at h1
  linarith

/-- The `R²` of a prediction `g + r` when the exchange `τ` fixes the target `y` and changes the sign
of `g`. -/
theorem rSq_odd [IsProbabilityMeasure ν] (hτ : MeasurePreserving τ ν ν) {y g : Ω → ℝ}
    (hy : MemLp y 2 ν) (hg : MemLp g 2 ν) (hye : ∀ p, y (τ p) = y p)
    (hgo : ∀ p, g (τ p) = -g p) (hv : 0 < ∫ p, (y p - ∫ q, y q ∂ν) ^ 2 ∂ν) (r : ℝ) :
    rSq ν y (fun p => g p + r) =
      -((r - ∫ q, y q ∂ν) ^ 2 + ∫ p, g p ^ 2 ∂ν) / ∫ p, (y p - ∫ q, y q ∂ν) ^ 2 ∂ν := by
  have h1 := integral_even_mul_odd hτ (hy.sub (memLp_const r)) hg
    (fun p => by simp [hye]) hgo
  have h2 := integral_sub_sq (hy.sub (memLp_const r)) hg h1
  simp only [Pi.sub_apply] at h2
  have e : ∀ p, y p - (g p + r) = y p - r - g p := fun p => by ring
  simp_rw [rSq, e]
  rw [h2, integral_sub_const_sq hy r]
  field_simp
  ring

/-- The `R²` of `g + r` when the exchange `τ` changes the sign of the target `y` and fixes `g`. -/
theorem rSq_even [IsProbabilityMeasure ν] (hτ : MeasurePreserving τ ν ν) {y g : Ω → ℝ}
    (hy : MemLp y 2 ν) (hg : MemLp g 2 ν) (hyo : ∀ p, y (τ p) = -y p)
    (hge : ∀ p, g (τ p) = g p) (hv : 0 < ∫ p, (y p - ∫ q, y q ∂ν) ^ 2 ∂ν) (r : ℝ) :
    rSq ν y (fun p => g p + r) =
      -(∫ p, (g p + r) ^ 2 ∂ν) / ∫ p, (y p - ∫ q, y q ∂ν) ^ 2 ∂ν := by
  have h0 : ∫ q, y q ∂ν = 0 := by
    have := integral_even_mul_odd hτ (memLp_const (1 : ℝ)) hy (fun _ => rfl) hyo
    simpa using this
  have h1 := integral_even_mul_odd hτ (hg.add (memLp_const r)) hy (fun p => by simp [hge]) hyo
  have h2 := integral_sub_sq hy (hg.add (memLp_const r))
    ((integral_congr_ae (Filter.Eventually.of_forall fun p => mul_comm _ _)).trans h1)
  simp only [Pi.add_apply] at h2
  rw [h0] at hv
  simp only [sub_zero] at hv
  simp_rw [rSq, h0, sub_zero]
  rw [h2]
  field_simp
  ring

variable {n : ℕ} {ν : Measure
  (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
  [IsProbabilityMeasure ν]

/-- Section 6: on every population of triples that is invariant under the exchange of the first two
slots, and on which the feature and the target have finite second moments, the best `R²` of a linear
readout of `(a ∧ b) ⊗ c` with an intercept is `0` for a target of positive variance that does not
change when `a` and `b` are exchanged, a symmetric target in particular. -/
theorem zero_ceiling_alt (hτ : MeasurePreserving (fun p : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => (p.2.1, p.1, p.2.2)) ν ν)
    (hφ : ∀ φ : Tens n, MemLp (fun p => ⟪φ, dm s12 (prodT p.1 p.2.1 p.2.2)⟫_ℝ) 2 ν)
    {y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hy : MemLp y 2 ν) (hsymm : ∀ a b c, y (b, a, c) = y (a, b, c))
    (hv : 0 < ∫ p, (y p - ∫ q, y q ∂ν) ^ 2 ∂ν) :
    IsGreatest {R | ∃ (φ : Tens n) (r : ℝ),
      R = rSq ν y fun p => ⟪φ, dm s12 (prodT p.1 p.2.1 p.2.2)⟫_ℝ + r} 0 := by
  have hodd : ∀ (φ : Tens n) (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n)), ⟪φ, dm s12 (prodT p.2.1 p.1 p.2.2)⟫_ℝ =
        -⟪φ, dm s12 (prodT p.1 p.2.1 p.2.2)⟫_ℝ := by
    intro φ p
    rw [← inner_neg_right]
    congr 1
    refine ((alt_feature p.2.1 p.1 p.2.2).1).trans ?_
    rw [show dm s12 (prodT p.1 p.2.1 p.2.2) = _ from (alt_feature p.1 p.2.1 p.2.2).1, neg_sub]
  have key := fun φ r => rSq_odd hτ hy (hφ φ) (fun p => hsymm p.1 p.2.1 p.2.2) (hodd φ) hv r
  constructor
  · refine ⟨0, ∫ q, y q ∂ν, ?_⟩
    rw [key]
    simp
  · rintro _ ⟨φ, r, rfl⟩
    rw [key]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (add_nonneg (sq_nonneg _)
      (integral_nonneg fun p => sq_nonneg _))) hv.le

/-- Section 6: without an intercept the best `R²` in `zero_ceiling_alt` is minus the square of the
mean of the target over its variance, which is negative when the mean is not zero. -/
theorem zero_ceiling_no_intercept (hτ : MeasurePreserving (fun p : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => (p.2.1, p.1, p.2.2)) ν ν)
    (hφ : ∀ φ : Tens n, MemLp (fun p => ⟪φ, dm s12 (prodT p.1 p.2.1 p.2.2)⟫_ℝ) 2 ν)
    {y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hy : MemLp y 2 ν) (hsymm : ∀ a b c, y (b, a, c) = y (a, b, c))
    (hv : 0 < ∫ p, (y p - ∫ q, y q ∂ν) ^ 2 ∂ν) :
    IsGreatest {R | ∃ φ : Tens n, R = rSq ν y fun p => ⟪φ, dm s12 (prodT p.1 p.2.1 p.2.2)⟫_ℝ}
      (-(∫ q, y q ∂ν) ^ 2 / ∫ p, (y p - ∫ q, y q ∂ν) ^ 2 ∂ν) := by
  have hodd : ∀ (φ : Tens n) (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n)), ⟪φ, dm s12 (prodT p.2.1 p.1 p.2.2)⟫_ℝ =
        -⟪φ, dm s12 (prodT p.1 p.2.1 p.2.2)⟫_ℝ := by
    intro φ p
    rw [← inner_neg_right]
    congr 1
    refine ((alt_feature p.2.1 p.1 p.2.2).1).trans ?_
    rw [show dm s12 (prodT p.1 p.2.1 p.2.2) = _ from (alt_feature p.1 p.2.1 p.2.2).1, neg_sub]
  have key : ∀ φ : Tens n, rSq ν y (fun p => ⟪φ, dm s12 (prodT p.1 p.2.1 p.2.2)⟫_ℝ) =
      -((∫ q, y q ∂ν) ^ 2 + ∫ p, ⟪φ, dm s12 (prodT p.1 p.2.1 p.2.2)⟫_ℝ ^ 2 ∂ν) /
        ∫ p, (y p - ∫ q, y q ∂ν) ^ 2 ∂ν := by
    intro φ
    have h := rSq_odd hτ hy (hφ φ) (fun p => hsymm p.1 p.2.1 p.2.2) (hodd φ) hv 0
    simpa using h
  constructor
  · exact ⟨0, by rw [key]; simp⟩
  · rintro _ ⟨φ, rfl⟩
    rw [key]
    refine div_le_div_of_nonneg_right (neg_le_neg ?_) hv.le
    exact le_add_of_nonneg_right (integral_nonneg fun p => sq_nonneg _)

/-- Section 6: the same for the symmetric feature in slots 2 and 3 and a target that changes sign
when `b` and `c` are exchanged. -/
theorem zero_ceiling_sym (hτ : MeasurePreserving (fun p : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => (p.1, p.2.2, p.2.1)) ν ν)
    (hφ : ∀ φ : Tens n, MemLp (fun p => ⟪φ, dp s23 (prodT p.1 p.2.1 p.2.2)⟫_ℝ) 2 ν)
    {y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hy : MemLp y 2 ν) (hanti : ∀ a b c, y (a, c, b) = -y (a, b, c))
    (hv : 0 < ∫ p, (y p - ∫ q, y q ∂ν) ^ 2 ∂ν) :
    IsGreatest {R | ∃ (φ : Tens n) (r : ℝ),
      R = rSq ν y fun p => ⟪φ, dp s23 (prodT p.1 p.2.1 p.2.2)⟫_ℝ + r} 0 := by
  have heven : ∀ (φ : Tens n) (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n)), ⟪φ, dp s23 (prodT p.1 p.2.2 p.2.1)⟫_ℝ =
        ⟪φ, dp s23 (prodT p.1 p.2.1 p.2.2)⟫_ℝ := by
    intro φ p
    have h : permT s23 (prodT p.1 p.2.1 p.2.2) = prodT p.1 p.2.2 p.2.1 := by
      have := (alt_feature p.1 p.2.1 p.2.2).2
      simpa using this
    have h' : permT s23 (prodT p.1 p.2.2 p.2.1) = prodT p.1 p.2.1 p.2.2 := by
      have := (alt_feature p.1 p.2.2 p.2.1).2
      simpa using this
    simp only [dp, LinearMap.add_apply, LinearMap.id_apply, h, h', add_comm]
  have key := fun φ r => rSq_even hτ hy (hφ φ) (fun p => hanti p.1 p.2.1 p.2.2) (heven φ) hv r
  constructor
  · refine ⟨0, 0, ?_⟩
    rw [key]
    simp
  · rintro _ ⟨φ, r, rfl⟩
    rw [key]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
      (integral_nonneg fun p => sq_nonneg _)) hv.le

end exchange

end OAG
