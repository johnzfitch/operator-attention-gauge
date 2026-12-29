/-
The intersection of the two placements in the worked case of Section 6 of "When is
operator-valued attention more than scalar attention?".

`V = ℝⁿ` and `V ⊗ V ⊗ V` is `Tens n`, as in `OAG/LinearAccess.lean`. The images of `I - s₁₂` and
`I - s₂₃`, the functionals that a linear readout of `(a ∧ b) ⊗ c` and of `a ⊗ (b ∧ c)` realizes,
intersect exactly in the totally alternating tensors (`range_dm_inf`), and the images of
`I + s₁₂` and `I + s₂₃` in the totally symmetric ones (`range_dp_inf`). `placements_26` has the
numbers of the text at `n = 26`. `alternating_determines` is the statement that the two
alternating features determine `a ⊗ b ⊗ c` when `a, b, c` are linearly independent, and
`alternating_vanish` that both features are zero when `a = b = c`.
-/
import OAG.LinearAccessDim

namespace OAG

open Module

variable {n : ℕ}

/-- `im(I - s) = ker(I + s)` for an involution `s`. -/
theorem range_dm_eq_ker (σ : Equiv.Perm (Fin 3)) (hσ : σ * σ = 1) :
    LinearMap.range (dm (n := n) σ) = LinearMap.ker (dp σ) := by
  have h : ∀ t : Tens n, permT σ (permT σ t) = t := fun t => by rw [permT_mul, hσ, permT_one]
  ext t
  rw [LinearMap.mem_ker]
  constructor
  · rintro ⟨x, rfl⟩
    simp only [dm, dp, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply, map_sub, h]
    abel
  · intro ht
    have h1 : t + permT σ t = 0 := ht
    refine ⟨(1 / 2 : ℝ) • t, ?_⟩
    simp only [dm, LinearMap.sub_apply, LinearMap.id_apply, map_smul]
    rw [eq_neg_of_add_eq_zero_right h1]
    module

/-- `im(I + s) = ker(I - s)` for an involution `s`. -/
theorem range_dp_eq_ker (σ : Equiv.Perm (Fin 3)) (hσ : σ * σ = 1) :
    LinearMap.range (dp (n := n) σ) = LinearMap.ker (dm σ) := by
  have h : ∀ t : Tens n, permT σ (permT σ t) = t := fun t => by rw [permT_mul, hσ, permT_one]
  ext t
  rw [LinearMap.mem_ker]
  constructor
  · rintro ⟨x, rfl⟩
    simp only [dm, dp, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply, map_add, h]
    abel
  · intro ht
    have h1 : t - permT σ t = 0 := ht
    refine ⟨(1 / 2 : ℝ) • t, ?_⟩
    simp only [dp, LinearMap.add_apply, LinearMap.id_apply, map_smul]
    rw [← sub_eq_zero.mp h1]
    module

/-- Section 6, the worked case: the images of `I - s₁₂` and `I - s₂₃` intersect exactly in the
sign isotype `Λ³ V`. -/
theorem range_dm_inf :
    LinearMap.range (dm (n := n) s12) ⊓ LinearMap.range (dm (n := n) s23) = altT n := by
  rw [range_dm_eq_ker s12 s12_sq, range_dm_eq_ker s23 s23_sq]
  exact ker_inf_ker_eq_altT

/-- The dual statement: the images of `I + s₁₂` and `I + s₂₃` intersect exactly in `Sym³ V`. -/
theorem range_dp_inf :
    LinearMap.range (dp (n := n) s12) ⊓ LinearMap.range (dp (n := n) s23) = symT n := by
  rw [range_dp_eq_ker s12 s12_sq, range_dp_eq_ker s23 s23_sq]
  exact ker_inf_ker_eq_symT

/-- Section 6, the numbers at `n = 26`: the isotypes have dimensions 3276, 2600 and 11700, the
image of `I - s₁₂` has dimension 8450, the sum of the two images 14300 and their intersection
2600. -/
theorem placements_26 :
    finrank ℝ (symT 26) = 3276 ∧ finrank ℝ (altT 26) = 2600 ∧ finrank ℝ (stdT 26) = 11700 ∧
      finrank ℝ (LinearMap.range (dm (n := 26) s12)) = 8450 ∧
      finrank ℝ (LinearMap.range (dm (n := 26) s12) ⊔ LinearMap.range (dm (n := 26) s23) :
        Submodule ℝ (Tens 26)) = 14300 ∧
      finrank ℝ (LinearMap.range (dm (n := 26) s12) ⊓ LinearMap.range (dm (n := 26) s23) :
        Submodule ℝ (Tens 26)) = 2600 := by
  have h1 : finrank ℝ (symT 26) = 3276 := by rw [finrank_symT]; decide
  have h2 : finrank ℝ (altT 26) = 2600 := by rw [finrank_altT]; decide
  refine ⟨h1, h2, ?_, ?_, ?_, ?_⟩
  · have h := (linaccess_dims (n := 26)).2.2.1
    have h3 : ((finrank ℝ (stdT 26) : ℕ) : ℝ) = ((11700 : ℕ) : ℝ) := by rw [h]; norm_num
    exact_mod_cast h3
  · rw [finrank_range_dm]; decide
  · have h : LinearMap.range (dm (n := 26) s12) ⊔ LinearMap.range (dm (n := 26) s23) =
        (symT 26)ᗮ := alternating_access
    rw [h, finrank_symT_orth]; decide
  · rw [range_dm_inf, h2]

/-! ### The two alternating features determine the rank-one tensor -/

section reconstruction

variable {a b c a' b' c' : EuclideanSpace ℝ (Fin n)}

theorem dm_prodT (a b c : EuclideanSpace ℝ (Fin n)) (x y z : Fin n) :
    dm s12 (prodT a b c) ![x, y, z] = a x * b y * c z - a y * b x * c z ∧
      dm s23 (prodT a b c) ![x, y, z] = a x * b y * c z - a x * b z * c y := by
  constructor
  · exact congrArg (fun t : Tens n => t ![x, y, z]) (alt_feature a b c).1 |>.trans
      (by change a x * b y * c z - b x * a y * c z = _; ring)
  · exact congrArg (fun t : Tens n => t ![x, y, z]) (alt_feature a b c).2 |>.trans
      (by change a x * b y * c z - a x * c y * b z = _; ring)

/-- The product `u ⊗ v` of two linearly independent vectors is not symmetric. -/
theorem prod_not_symm {u v : EuclideanSpace ℝ (Fin n)} (h : LinearIndependent ℝ ![u, v]) :
    ¬ ∀ y z, u y * v z = u z * v y := by
  intro hs
  have hv : v ≠ 0 := h.ne_zero 1
  obtain ⟨z, hz⟩ : ∃ z, v z ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hv (by ext z; exact h0 z)
  have h1 := LinearIndependent.pair_iff.mp h (v z) (-(u z)) (by
    ext y
    have := hs y z
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
    linear_combination this)
  exact hz h1.1

/-- One slot of the reconstruction: if `a ⊗ B - a' ⊗ B'` is symmetric in the slots of `B`, and `B`
is not symmetric, then `a` is a multiple of `a'`. -/
theorem slot_mem_span {B B' : Fin n → Fin n → ℝ}
    (hd : ∀ x y z, a x * B y z - a' x * B' y z = a x * B z y - a' x * B' z y)
    (hB : ¬ ∀ y z, B y z = B z y) : a ∈ Submodule.span ℝ {a'} := by
  by_contra ha
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_notMem ha
  have h0 : f a' = 0 := hle (Submodule.mem_span_singleton_self a')
  have hsum : ∀ v : EuclideanSpace ℝ (Fin n), f v = ∑ x, v x * f (EuclideanSpace.single x 1) := by
    intro v
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun x _ => by simp
  apply hB
  intro y z
  have h1 : f a * B y z - f a' * B' y z = f a * B z y - f a' * B' z y := by
    rw [hsum a, hsum a']
    simp only [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    linear_combination f (EuclideanSpace.single x 1) * hd x y z
  rw [h0, zero_mul, zero_mul, sub_zero, sub_zero] at h1
  exact mul_left_cancel₀ hf h1

/-- Section 6, on the triples with `a, b, c` linearly independent: the two alternating features
`(a ∧ b) ⊗ c` and `a ⊗ (b ∧ c)` determine the rank-one tensor `a ⊗ b ⊗ c`. -/
theorem alternating_determines (h : LinearIndependent ℝ ![a, b, c])
    (h1 : dm s12 (prodT a b c) = dm s12 (prodT a' b' c'))
    (h2 : dm s23 (prodT a b c) = dm s23 (prodT a' b' c')) : prodT a b c = prodT a' b' c' := by
  have e1 : ∀ x y z, a x * b y * c z - a y * b x * c z =
      a' x * b' y * c' z - a' y * b' x * c' z := fun x y z => by
    rw [← (dm_prodT a b c x y z).1, ← (dm_prodT a' b' c' x y z).1, h1]
  have e2 : ∀ x y z, a x * b y * c z - a x * b z * c y =
      a' x * b' y * c' z - a' x * b' z * c' y := fun x y z => by
    rw [← (dm_prodT a b c x y z).2, ← (dm_prodT a' b' c' x y z).2, h2]
  have hab : LinearIndependent ℝ ![a, b] := by
    have := h.comp ![0, 1] (by decide)
    convert this using 1; funext i; fin_cases i <;> rfl
  have hbc : LinearIndependent ℝ ![b, c] := by
    have := h.comp ![1, 2] (by decide)
    convert this using 1; funext i; fin_cases i <;> rfl
  have hac : LinearIndependent ℝ ![a, c] := by
    have := h.comp ![0, 2] (by decide)
    convert this using 1; funext i; fin_cases i <;> rfl
  have ha : a ∈ Submodule.span ℝ {a'} :=
    slot_mem_span (B := fun y z => b y * c z) (B' := fun y z => b' y * c' z)
      (fun x y z => by linear_combination e2 x y z) (prod_not_symm hbc)
  have hb : b ∈ Submodule.span ℝ {b'} :=
    slot_mem_span (B := fun x z => a x * c z) (B' := fun x z => a' x * c' z)
      (fun y x z => by linear_combination e1 x y z + e2 y x z - e1 z y x)
      (prod_not_symm hac)
  have hc : c ∈ Submodule.span ℝ {c'} :=
    slot_mem_span (B := fun x y => a x * b y) (B' := fun x y => a' x * b' y)
      (fun z x y => by linear_combination e1 x y z) (prod_not_symm hab)
  obtain ⟨p, rfl⟩ := Submodule.mem_span_singleton.mp ha
  obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.mp hb
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hc
  obtain ⟨z, hz⟩ : ∃ z, (r • c') z ≠ 0 := by
    by_contra h0
    push Not at h0
    exact h.ne_zero 2 (by ext z; exact h0 z)
  have hpqr : p * q * r = 1 := by
    by_contra hne
    apply prod_not_symm hab
    intro x y
    have h3 := e1 x y z
    simp only [PiLp.smul_apply, smul_eq_mul] at h3 hz ⊢
    have h4 : (p * q * r - 1) * ((a' x * b' y - a' y * b' x) * c' z) = 0 := by
      linear_combination h3
    have h5 := (mul_eq_zero.mp h4).resolve_left (sub_ne_zero.mpr hne)
    have h6 := (mul_eq_zero.mp h5).resolve_right (right_ne_zero_of_mul hz)
    linear_combination p * q * h6
  ext f
  change (p • a') (f 0) * (q • b') (f 1) * (r • c') (f 2) = a' (f 0) * b' (f 1) * c' (f 2)
  simp only [PiLp.smul_apply, smul_eq_mul]
  linear_combination a' (f 0) * b' (f 1) * c' (f 2) * hpqr

/-- Section 6: when `a = b = c` both alternating features vanish, while the symmetric tensor
`a ⊗ a ⊗ a` varies with `a`, so the reconstruction is not global. -/
theorem alternating_vanish (a : EuclideanSpace ℝ (Fin n)) :
    dm s12 (prodT a a a) = 0 ∧ dm s23 (prodT a a a) = 0 ∧
      ∀ t : ℝ, prodT (t • a) (t • a) (t • a) = t ^ 3 • prodT a a a := by
  refine ⟨?_, ?_, fun t => ?_⟩
  · exact (alt_feature a a a).1.trans (sub_self _)
  · exact (alt_feature a a a).2.trans (sub_self _)
  · ext f; simp [prodT]; ring

end reconstruction

end OAG
