/-
Two checks on the definitions behind Example 3.13 of "When is operator-valued attention more than
scalar attention?".

* The octonions of `OAG/AlbertFromOctonions.lean` are the division algebra and not the split one:
  `x x̄ = x̄ x = N(x)` with `N(x)` the sum of the squares of the coordinates (`oct_norm`),
  `N(xy) = N(x) N(y)` (`oct_norm_mul`), and a product is zero only when a factor is
  (`oct_no_zero_divisors`).
* The 26 vectors `vbasis` of `OAG/Albert.lean` are a basis of the traceless part `V`
  (`vbasis_traceless`).

All of this is checked by the kernel, without `native_decide`.
-/
import OAG.AlbertFromOctonions

namespace OAG.Albert

open Matrix Module

/-- The norm of an octonion, the sum of the squares of its eight coordinates. -/
def oNorm (x : Oct) : ℚ := ∑ i, oCoord x i ^ 2

theorem oNorm_mk (a b c d e f g h : ℚ) :
    oNorm (((a, b), (c, d)), ((e, f), (g, h))) =
      a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2 + g ^ 2 + h ^ 2 := by
  simp [oNorm, oCoord, cdCoord, Fin.sum_univ_eight]

theorem oReal_eq (r : ℚ) : oReal r = (((r, (0 : ℚ)), ((0 : ℚ), (0 : ℚ))),
    (((0 : ℚ), (0 : ℚ)), ((0 : ℚ), (0 : ℚ)))) :=
  Prod.ext (Prod.ext (Prod.ext (mul_one r) (mul_zero r)) (Prod.ext (mul_zero r) (mul_zero r)))
    (Prod.ext (Prod.ext (mul_zero r) (mul_zero r)) (Prod.ext (mul_zero r) (mul_zero r)))

theorem oct_norm_mk (a b c d e f g h : ℚ) :
    let x : Oct := (((a, b), (c, d)), ((e, f), (g, h)))
    let N := a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2 + g ^ 2 + h ^ 2
    oMul x (oConj x) = oReal N ∧ oMul (oConj x) x = oReal N := by
  intro x N
  rw [oReal_eq]
  constructor <;> refine Prod.ext
      (Prod.ext (Prod.ext (?_ : @Eq ℚ _ _) (?_ : @Eq ℚ _ _))
        (Prod.ext (?_ : @Eq ℚ _ _) (?_ : @Eq ℚ _ _)))
      (Prod.ext (Prod.ext (?_ : @Eq ℚ _ _) (?_ : @Eq ℚ _ _))
        (Prod.ext (?_ : @Eq ℚ _ _) (?_ : @Eq ℚ _ _))) <;>
    simp only [x, N, oMul, oConj, cdMul, cdAdd, cdNeg, cdConj] <;> ring

/-- `x x̄ = x̄ x = N(x)`, `N(x)` the sum of the squares of the coordinates. -/
theorem oct_norm (x : Oct) :
    oMul x (oConj x) = oReal (oNorm x) ∧ oMul (oConj x) x = oReal (oNorm x) := by
  obtain ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, ⟨⟨e, f⟩, ⟨g, h⟩⟩⟩ := x
  rw [oNorm_mk a b c d e f g h]
  exact oct_norm_mk a b c d e f g h

set_option maxRecDepth 8000 in
theorem oct_norm_mul_mk (a b c d e f g h a' b' c' d' e' f' g' h' : ℚ) :
    oNorm (oMul (((a, b), (c, d)), ((e, f), (g, h))) (((a', b'), (c', d')), ((e', f'), (g', h')))) =
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2 + g ^ 2 + h ^ 2) *
        (a' ^ 2 + b' ^ 2 + c' ^ 2 + d' ^ 2 + e' ^ 2 + f' ^ 2 + g' ^ 2 + h' ^ 2) := by
  refine (oNorm_mk _ _ _ _ _ _ _ _).trans ?_
  simp only [cdMul, cdAdd, cdNeg, cdConj]
  ring

/-- `N(xy) = N(x) N(y)`. -/
theorem oct_norm_mul (x y : Oct) : oNorm (oMul x y) = oNorm x * oNorm y := by
  obtain ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, ⟨⟨e, f⟩, ⟨g, h⟩⟩⟩ := x
  obtain ⟨⟨⟨a', b'⟩, ⟨c', d'⟩⟩, ⟨⟨e', f'⟩, ⟨g', h'⟩⟩⟩ := y
  rw [oNorm_mk a b c d e f g h, oNorm_mk a' b' c' d' e' f' g' h']
  exact oct_norm_mul_mk a b c d e f g h a' b' c' d' e' f' g' h'

theorem oNorm_eq_zero {x : Oct} (h : oNorm x = 0) : x = oZero := by
  have h1 : ∀ i, oCoord x i = 0 := fun i => by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (oCoord x i)).mp h i
      (Finset.mem_univ i)
    exact pow_eq_zero_iff two_ne_zero |>.mp this
  obtain ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, ⟨⟨e, f⟩, ⟨g, h⟩⟩⟩ := x
  exact Prod.ext (Prod.ext (Prod.ext (h1 0) (h1 1)) (Prod.ext (h1 2) (h1 3)))
    (Prod.ext (Prod.ext (h1 4) (h1 5)) (Prod.ext (h1 6) (h1 7)))

/-- The octonions of the Lean definition are the division algebra, not the split one: a product is
zero only when a factor is. -/
theorem oct_no_zero_divisors {x y : Oct} (h : oMul x y = oZero) : x = oZero ∨ y = oZero := by
  have h0 : oNorm oZero = 0 := (oNorm_mk 0 0 0 0 0 0 0 0).trans (by norm_num)
  have h1 := oct_norm_mul x y
  rw [h, h0] at h1
  exact (mul_eq_zero.mp h1.symm).imp oNorm_eq_zero oNorm_eq_zero

/-- The trace `d₀ + d₁ + d₂` of a coordinate vector. -/
def tr27 : (Fin 27 → ℚ) →ₗ[ℚ] ℚ :=
  (LinearMap.proj 0 : (Fin 27 → ℚ) →ₗ[ℚ] ℚ) + (LinearMap.proj 1 : (Fin 27 → ℚ) →ₗ[ℚ] ℚ) +
    (LinearMap.proj 2 : (Fin 27 → ℚ) →ₗ[ℚ] ℚ)

theorem tr27_apply (x : Fin 27 → ℚ) : tr27 x = x 0 + x 1 + x 2 := rfl

/-- `vbasis` is a basis of the traceless part `V`. -/
theorem vbasis_traceless :
    LinearIndependent ℚ vbasis ∧ Submodule.span ℚ (Set.range vbasis) = LinearMap.ker tr27 := by
  have hspan : Submodule.span ℚ (Set.range vbasis) = LinearMap.ker tr27 := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      unfold vbasis
      split_ifs with h0 h1
      · simp [tr27_apply]
      · simp [tr27_apply]
      · have e : ∀ k : Fin 27, k.val ≤ 2 → (⟨a.val + 1, by omega⟩ : Fin 27) ≠ k := by
          intro k hk h; have := congrArg Fin.val h; simp only at this; omega
        simp [tr27_apply, (e 0 (by decide)).symm, (e 1 (by decide)).symm,
          (e 2 (by decide)).symm]
    · intro x hx
      have hx' : x 0 + x 1 + x 2 = 0 := hx
      have h2 : x = x 0 • vbasis 0 + (x 0 + x 1) • vbasis 1 +
          ∑ a : Fin 24, x ⟨a.val + 3, by omega⟩ • vbasis ⟨a.val + 2, by omega⟩ := by
        have h3 : ∀ a : Fin 24, vbasis ⟨a.val + 2, by omega⟩ =
            Pi.single ⟨a.val + 3, by omega⟩ 1 := fun a => by simp [vbasis]
        have h4 : x = ∑ k, x k • (Pi.single k 1 : Fin 27 → ℚ) := by
          ext k; simp [Finset.sum_apply, Pi.single_apply]
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc,
          ← add_assoc] at h4
        conv_lhs => rw [h4]
        simp only [h3]
        congr 1
        have h5 : x 2 = -(x 0 + x 1) := by linarith
        change x 0 • Pi.single 0 1 + x 1 • Pi.single 1 1 + x 2 • Pi.single 2 1 =
          x 0 • (Pi.single 0 1 - Pi.single 1 1) +
            (x 0 + x 1) • ((Pi.single 1 1 : Fin 27 → ℚ) - Pi.single 2 1)
        rw [h5]
        module
      rw [h2]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) (Submodule.sum_mem _ fun a _ => ?_) <;>
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  refine ⟨?_, hspan⟩
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, hspan]
  have h1 := LinearMap.finrank_range_add_finrank_ker tr27
  have h2 : LinearMap.range tr27 = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro c
    exact ⟨Pi.single 0 c, by simp [tr27_apply]⟩
  rw [h2, finrank_top, finrank_self, finrank_fin_fun] at h1
  simp only [Fintype.card_fin]
  omega

end OAG.Albert
