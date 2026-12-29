/-
Proposition 3.12, Remark 3.14 and Lemma 3.15 of "When is operator-valued attention more
than scalar attention?".

Mathlib defines a logarithm on Banach algebras (`NormedSpace.log`) but does not yet prove the
near-identity estimates relating it to `exp`, and has no Baker–Campbell–Hausdorff formula,
so Proposition 3.12 is stated here in the equivalent log-free form: if every
edge map satisfies `T_ε(x, y) = 1 + ε² b(x, y) + O(ε⁴)` then the role-complete loop satisfies
`H_ε = 1 + ε² b(x_i - x_j, y_j - y_k) + O(ε⁴)`. The note's hypothesis
`log T_ε = ε² b + O(ε⁴)` gives the expanded one: `exp_expansion` below proves it for
`T_ε = exp(ε² b + ε⁴ c(ε))` with `c` bounded near `0`. In the other direction,
`log H_ε = ε² Z + O(ε⁴)` and `H_ε = 1 + ε² Z + O(ε⁴)` say the same thing because
`log (1 + u) = u + O(‖u‖²)`; that step, and the proposition with a logarithm, are in
`OAG/LeadingLog.lean` (`exp2_iff_logOne`, `role_leading_log`).

`A` is any complete normed ℝ-algebra, for example square matrices with the Frobenius norm
(`Matrix.frobeniusNormedRing`).
-/
import Mathlib

namespace OAG

open Asymptotics Filter Topology

set_option linter.unusedSectionVars false

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- `f ε = 1 + ε² a + O(ε⁴)` as `ε → 0`. -/
def Exp2 (f : ℝ → A) (a : A) : Prop :=
  (fun ε : ℝ => f ε - 1 - (ε ^ 2) • a) =O[𝓝 0] fun ε => ε ^ 4

section lemmas

theorem isBigO_pow_smul_const (n : ℕ) (c : A) :
    (fun ε : ℝ => (ε ^ n) • c) =O[𝓝 0] fun ε => ε ^ n := by
  refine IsBigO.of_bound ‖c‖ (Eventually.of_forall fun ε => ?_)
  rw [norm_smul, mul_comm]

theorem isBigO_pow_mono {m n : ℕ} (h : m ≤ n) :
    (fun ε : ℝ => ε ^ n) =O[𝓝 0] fun ε => ε ^ m := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with ε hε
  simp only [Metric.mem_ball, dist_zero_right] at hε
  rw [one_mul, norm_pow, norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg ε) hε.le h

theorem Exp2.sub_one {f : ℝ → A} {a : A} (hf : Exp2 f a) :
    (fun ε => f ε - 1) =O[𝓝 0] fun ε : ℝ => ε ^ 2 := by
  have h1 : (fun ε : ℝ => f ε - 1) =
      (fun ε => (f ε - 1 - (ε ^ 2) • a) + (ε ^ 2) • a) := by
    funext ε; abel
  rw [h1]
  exact (IsBigO.trans hf (isBigO_pow_mono (by norm_num))).add (isBigO_pow_smul_const 2 a)

theorem Exp2.isBigO_one {f : ℝ → A} {a : A} (hf : Exp2 f a) :
    f =O[𝓝 0] fun _ : ℝ => (1 : ℝ) := by
  have h1 : f = fun ε => (f ε - 1) + 1 := by funext ε; abel
  rw [h1]
  refine IsBigO.add ?_ (isBigO_const_const _ one_ne_zero _)
  refine hf.sub_one.trans ?_
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with ε hε
  simp only [Metric.mem_ball, dist_zero_right] at hε
  simp only [norm_pow, norm_one, one_mul]
  exact pow_le_one₀ (norm_nonneg ε) hε.le

/-- Products: `(1 + ε² a + O(ε⁴))(1 + ε² b + O(ε⁴)) = 1 + ε² (a + b) + O(ε⁴)`. -/
theorem Exp2.mul {f g : ℝ → A} {a b : A} (hf : Exp2 f a) (hg : Exp2 g b) :
    Exp2 (fun ε => f ε * g ε) (a + b) := by
  have key : (fun ε : ℝ => f ε * g ε - 1 - (ε ^ 2) • (a + b)) =
      fun ε => (g ε - 1 - (ε ^ 2) • b) + (ε ^ 4) • (a * b)
        + (ε ^ 2) • (a * (g ε - 1 - (ε ^ 2) • b)) + (f ε - 1 - (ε ^ 2) • a) * g ε := by
    funext ε
    have hf' : f ε = 1 + (ε ^ 2) • a + (f ε - 1 - (ε ^ 2) • a) := by abel
    set R := f ε - 1 - (ε ^ 2) • a
    set S := g ε - 1 - (ε ^ 2) • b
    have hg' : g ε = 1 + (ε ^ 2) • b + S := by simp only [S]; abel
    rw [hf', hg']
    simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add,
      smul_smul, ← pow_add]
    abel
  unfold Exp2
  rw [key]
  have h2 : (fun ε : ℝ => (ε ^ 2) • (a * (g ε - 1 - (ε ^ 2) • b))) =O[𝓝 0]
      fun ε : ℝ => ε ^ 4 := by
    have h := (isBigO_refl (fun ε : ℝ => ε ^ 2) (𝓝 0)).smul (IsBigO.const_mul_left hg a)
    refine h.trans ?_
    have : (fun ε : ℝ => (ε ^ 2) • ε ^ 4) = fun ε => ε ^ 6 := by
      funext ε; rw [smul_eq_mul, ← pow_add]
    rw [this]
    exact isBigO_pow_mono (by norm_num)
  have h4 : (fun ε : ℝ => (f ε - 1 - (ε ^ 2) • a) * g ε) =O[𝓝 0] fun ε : ℝ => ε ^ 4 := by
    simpa using IsBigO.mul hf hg.isBigO_one
  exact ((hg.add (isBigO_pow_smul_const 4 (a * b))).add h2).add h4

/-- Inverses: `(1 + ε² a + O(ε⁴))⁻¹ = 1 - ε² a + O(ε⁴)`, with `Ring.inverse`. -/
theorem Exp2.inverse {f : ℝ → A} {a : A} (hf : Exp2 f a) :
    Exp2 (fun ε => Ring.inverse (f ε)) (-a) := by
  have ht : Tendsto (fun ε => f ε - 1) (𝓝 0) (𝓝 0) := by
    refine hf.sub_one.trans_tendsto ?_
    have := ((continuous_pow 2).tendsto (0 : ℝ))
    simpa using this
  have h2 := (NormedRing.inverse_add_norm_diff_second_order (1 : Aˣ)).comp_tendsto ht
  simp only [Function.comp_def, Units.val_one, inv_one, one_mul, mul_one,
    add_sub_cancel] at h2
  -- h2 : inverse (f ε) - 1 + (f ε - 1) = O(‖f ε - 1‖²)
  have h3 : (fun ε : ℝ => ‖f ε - 1‖ ^ 2) =O[𝓝 0] fun ε : ℝ => ε ^ 4 := by
    have := hf.sub_one.norm_left.pow 2
    refine this.trans ?_
    have e : (fun ε : ℝ => (ε ^ 2) ^ 2) = fun ε => ε ^ 4 := by funext ε; ring
    rw [e]
    exact isBigO_refl _ _
  have key : (fun ε : ℝ => Ring.inverse (f ε) - 1 - (ε ^ 2) • (-a)) =
      fun ε => (Ring.inverse (f ε) - 1 + (f ε - 1)) - (f ε - 1 - (ε ^ 2) • a) := by
    funext ε
    rw [smul_neg]
    abel
  unfold Exp2
  rw [key]
  exact (h2.trans h3).sub hf

/-- The note's hypothesis form: `T_ε = exp(ε² b + ε⁴ c(ε))` with `c` bounded near `0`
gives `T_ε = 1 + ε² b + O(ε⁴)`. -/
theorem exp_expansion (b : A) (c : ℝ → A) (hc : c =O[𝓝 0] fun _ : ℝ => (1 : ℝ)) :
    Exp2 (fun ε => NormedSpace.exp ((ε ^ 2) • b + (ε ^ 4) • c ε)) b := by
  set u : ℝ → A := fun ε => (ε ^ 2) • b + (ε ^ 4) • c ε
  have hc4 : (fun ε : ℝ => (ε ^ 4) • c ε) =O[𝓝 0] fun ε : ℝ => ε ^ 4 := by
    simpa using (isBigO_refl (fun ε : ℝ => ε ^ 4) (𝓝 0)).smul hc
  have hu : u =O[𝓝 0] fun ε : ℝ => ε ^ 2 :=
    (isBigO_pow_smul_const 2 b).add (hc4.trans (isBigO_pow_mono (by norm_num)))
  have hut : Tendsto u (𝓝 0) (𝓝 0) := by
    refine hu.trans_tendsto ?_
    simpa using ((continuous_pow 2).tendsto (0 : ℝ))
  have hexp := (NormedSpace.exp_hasFPowerSeriesAt_zero (𝕂 := ℝ) (𝔸 := A)).isBigO_sub_partialSum_pow 2
  have hps : ∀ y : A, (NormedSpace.expSeries ℝ A).partialSum 2 y = 1 + y := by
    intro y
    simp [FormalMultilinearSeries.partialSum, Finset.sum_range_succ,
      NormedSpace.expSeries_apply_eq]
  simp only [zero_add, hps] at hexp
  have h2 := hexp.comp_tendsto hut
  simp only [Function.comp_def] at h2
  have h3 : (fun ε : ℝ => ‖u ε‖ ^ 2) =O[𝓝 0] fun ε : ℝ => ε ^ 4 := by
    have := hu.norm_left.pow 2
    refine this.trans ?_
    have e : (fun ε : ℝ => (ε ^ 2) ^ 2) = fun ε => ε ^ 4 := by funext ε; ring
    rw [e]
    exact isBigO_refl _ _
  have key : (fun ε : ℝ => NormedSpace.exp (u ε) - 1 - (ε ^ 2) • b) =
      fun ε => (NormedSpace.exp (u ε) - (1 + u ε)) + (ε ^ 4) • c ε := by
    funext ε
    simp only [u]
    abel
  unfold Exp2
  show (fun ε : ℝ => NormedSpace.exp (u ε) - 1 - (ε ^ 2) • b) =O[𝓝 0] fun ε => ε ^ 4
  rw [key]
  exact (h2.trans h3).add hc4

end lemmas

/-- **Proposition 3.12** (log-free form). Let `b : X × Y → A` be bilinear and let the edge maps
be `T_{iQ←jK} = T_ε(x_i, y_j)`, `V_j = T_ε(x_j, y_j)`, with
`T_ε(x, y) = 1 + ε² b(x, y) + O(ε⁴)` for each pair. Then the role-complete loop
`H_ε = T_ε(x_i, y_j) V_j^{-1} T_ε(x_j, y_k) T_ε(x_i, y_k)^{-1}` satisfies
`H_ε = 1 + ε² b(x_i - x_j, y_j - y_k) + O(ε⁴)`. -/
theorem role_leading {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (b : X →ₗ[ℝ] Y →ₗ[ℝ] A) (T : X → Y → ℝ → A) (hT : ∀ x y, Exp2 (T x y) (b x y))
    (x_i x_j : X) (y_j y_k : Y) :
    Exp2 (fun ε => T x_i y_j ε * Ring.inverse (T x_j y_j ε) * T x_j y_k ε *
        Ring.inverse (T x_i y_k ε)) (b (x_i - x_j) (y_j - y_k)) := by
  have h := (((hT x_i y_j).mul (hT x_j y_j).inverse).mul (hT x_j y_k)).mul (hT x_i y_k).inverse
  have e : b x_i y_j + -b x_j y_j + b x_j y_k + -b x_i y_k = b (x_i - x_j) (y_j - y_k) := by
    simp only [map_sub, LinearMap.sub_apply]
    abel
  rw [e] at h
  exact h

/-- **Remark 3.14** (quartic score law), log-free form: if `H_ε = 1 + ε² Z + O(ε⁴)` then
`‖I - H_ε‖² = ε⁴ ‖Z‖² + O(ε⁶)`, for any norm on `A`; with the Frobenius norm this is
`c(H) = ½ ‖I - H‖_F² = ½ ε⁴ ‖Z‖_F² + O(ε⁶)`. -/
theorem quartic_score {H : ℝ → A} {Z : A} (hH : Exp2 H Z) :
    (fun ε : ℝ => ‖1 - H ε‖ ^ 2 - ε ^ 4 * ‖Z‖ ^ 2) =O[𝓝 0] fun ε => ε ^ 6 := by
  -- u = ‖1 - H‖, v = ε² ‖Z‖, |u - v| ≤ ‖(1 - H) + ε² Z‖ = O(ε⁴), u + v = O(ε²)
  have hd : (fun ε : ℝ => ‖1 - H ε‖ - ε ^ 2 * ‖Z‖) =O[𝓝 0] fun ε => ε ^ 4 := by
    refine IsBigO.trans ?_ hH
    refine IsBigO.of_bound 1 (Eventually.of_forall fun ε => ?_)
    rw [one_mul, Real.norm_eq_abs]
    have e1 : ε ^ 2 * ‖Z‖ = ‖(ε ^ 2) • Z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [e1]
    have e2 : H ε - 1 - (ε ^ 2) • Z = -((1 - H ε) + (ε ^ 2) • Z) := by abel
    rw [e2, norm_neg]
    calc |‖1 - H ε‖ - ‖(ε ^ 2) • Z‖| ≤ ‖(1 - H ε) - (-((ε ^ 2) • Z))‖ := by
          simpa [norm_neg] using abs_norm_sub_norm_le (1 - H ε) (-((ε ^ 2) • Z))
      _ = ‖(1 - H ε) + (ε ^ 2) • Z‖ := by rw [sub_neg_eq_add]
  have hs : (fun ε : ℝ => ‖1 - H ε‖ + ε ^ 2 * ‖Z‖) =O[𝓝 0] fun ε => ε ^ 2 := by
    have h1 : (fun ε : ℝ => ‖1 - H ε‖) =O[𝓝 0] fun ε => ε ^ 2 := by
      have := hH.sub_one.norm_left
      refine IsBigO.trans ?_ this
      refine IsBigO.of_bound 1 (Eventually.of_forall fun ε => ?_)
      rw [one_mul, Real.norm_eq_abs, abs_norm, ← norm_neg]
      simp
    have h2 : (fun ε : ℝ => ε ^ 2 * ‖Z‖) =O[𝓝 0] fun ε => ε ^ 2 := by
      simpa [mul_comm] using (isBigO_refl (fun ε : ℝ => ε ^ 2) (𝓝 0)).const_mul_left ‖Z‖
    exact h1.add h2
  have e : (fun ε : ℝ => ‖1 - H ε‖ ^ 2 - ε ^ 4 * ‖Z‖ ^ 2) =
      fun ε => (‖1 - H ε‖ - ε ^ 2 * ‖Z‖) * (‖1 - H ε‖ + ε ^ 2 * ‖Z‖) := by
    funext ε; ring
  rw [e]
  have := hd.mul hs
  refine this.trans ?_
  have e' : (fun ε : ℝ => ε ^ 4 * ε ^ 2) = fun ε => ε ^ 6 := by funext ε; ring
  rw [e']
  exact isBigO_refl _ _

/-- **Lemma 3.15.** Base and role-twist split of the triangle tensor: with
`m_t = (x_t + y_t)/2` and `τ_t = x_t - y_t`,
`(x_i - x_j) ⊗ (y_j - y_k) = W^base + W^role`, exactly. -/
theorem base_twist {X : Type*} [AddCommGroup X] [Module ℝ X] (x y : Fin 3 → X)
    (i j k : Fin 3) :
    let m := fun t => (1 / 2 : ℝ) • (x t + y t)
    let τ := fun t => x t - y t
    (x i - x j) ⊗ₜ[ℝ] (y j - y k) =
      (m i - m j) ⊗ₜ[ℝ] (m j - m k)
        + ((1 / 2 : ℝ) • ((τ i - τ j) ⊗ₜ[ℝ] (m j - m k))
          - (1 / 2 : ℝ) • ((m i - m j) ⊗ₜ[ℝ] (τ j - τ k))
          - (1 / 4 : ℝ) • ((τ i - τ j) ⊗ₜ[ℝ] (τ j - τ k))) := by
  intro m τ
  have hx : ∀ t, x t = m t + (1 / 2 : ℝ) • τ t := fun t => by
    simp only [m, τ, smul_add, smul_sub]; module
  have hy : ∀ t, y t = m t - (1 / 2 : ℝ) • τ t := fun t => by
    simp only [m, τ, smul_add, smul_sub]; module
  clear_value m τ
  rw [hx i, hx j, hy j, hy k]
  simp only [TensorProduct.add_tmul, TensorProduct.sub_tmul,
    TensorProduct.tmul_sub, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  module

end OAG
