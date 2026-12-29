/-
Complements to Proposition 6.1 and the worked case after it, of "When is operator-valued attention
more than scalar attention?".

`V = ℝⁿ` and `V ⊗ V ⊗ V` is `Tens n`, as in `OAG/LinearAccess.lean`.

* The readouts, on the features themselves: `realized_alt` and `realized_sym` say which trilinear
  functionals `(a, b, c) ↦ ⟪C, a ⊗ b ⊗ c⟫` a linear readout of one placement realizes,
  `realized_alt_both` and `realized_sym_both` the same for the two placements together.
  `finrank_range_dm_s23` is the dimension of the second placement.
* The isotypes: `I - s₁₂` is `2` on the sign isotype and `0` on the trivial one (`dm_isotypes`).
  The standard isotype `stdT` consists of the tensors on which `1 + c + c²` vanishes, `c` a
  three-cycle (`mem_stdT_iff`). On every subspace of it that the slot permutations preserve,
  `I - s₁₂` has half the rank (`two_mul_finrank_map_dm`), so rank one on every copy of the
  two-dimensional representation (`finrank_map_dm_of_two`); and `im(I - s₁₂)` is the sign isotype
  plus half of the standard one (`range_dm_eq_sup`).
* The ceilings: for a target `C` that is antisymmetric in its last two slots and is two thirds sign
  and one third standard isotype, `‖P C‖² / ‖C‖²` is `3/4`, `1`, `1/3`, `1/4` and `0` for the five
  readouts of the text (`ceilings`). `ceiling_eq` is the reason for this ratio: `‖C - D‖²` over the
  realized functionals `D` has the minimum `‖C‖² - ‖P C‖²`.
* The last paragraph of the section: with `x = y` only the symmetric part of a bilinear form counts
  (`only_symmetric`), and the pairing `I` becomes antisymmetric after `y = Ω y'`
  (`frames_example`).
-/
import OAG.Placements

namespace OAG

open Module

variable {n : ℕ}

local notation "⟪" x ", " y "⟫_ℝ" => inner ℝ x y

/-! ### The realized functionals -/

/-- The product tensors separate tensors: a trilinear functional determines its coefficient
tensor. -/
theorem ext_prodT {x y : Tens n} (h : ∀ a b c, ⟪x, prodT a b c⟫_ℝ = ⟪y, prodT a b c⟫_ℝ) :
    x = y := by
  ext f
  have h1 : ∀ z : Tens n, ⟪z, prodT (EuclideanSpace.single (f 0) 1) (EuclideanSpace.single (f 1) 1)
      (EuclideanSpace.single (f 2) 1)⟫_ℝ = z f := by
    intro z
    have h2 : prodT (EuclideanSpace.single (f 0) 1) (EuclideanSpace.single (f 1) 1)
        (EuclideanSpace.single (f 2) 1) = EuclideanSpace.single f (1 : ℝ) := by
      ext g
      simp only [prodT, PiLp.single_apply]
      by_cases hg : g = f
      · subst hg; simp
      · have h3 : ¬ (g 0 = f 0 ∧ g 1 = f 1 ∧ g 2 = f 2) := fun h3 => hg (by
          funext i; fin_cases i
          · exact h3.1
          · exact h3.2.1
          · exact h3.2.2)
        rw [ite_eq_right hg]
        by_cases h4 : g 0 = f 0
        · by_cases h5 : g 1 = f 1
          · have h6 : g 2 ≠ f 2 := fun h6 => h3 ⟨h4, h5, h6⟩
            simp [h6]
          · simp [h5]
        · simp [h4]
    rw [h2, EuclideanSpace.inner_single_right]
    simp
  rw [← h1 x, ← h1 y, h]

theorem dm_symm (σ : Equiv.Perm (Fin 3)) (hσ : σ * σ = 1) (x y : Tens n) :
    ⟪dm σ x, y⟫_ℝ = ⟪x, dm σ y⟫_ℝ := isSymmetric_id_sub σ hσ x y

theorem dp_symm (σ : Equiv.Perm (Fin 3)) (hσ : σ * σ = 1) (x y : Tens n) :
    ⟪dp σ x, y⟫_ℝ = ⟪x, dp σ y⟫_ℝ := isSymmetric_id_add σ hσ x y

/-- **Proposition 6.1**, one alternating placement: a trilinear functional with coefficient tensor
`C` is a linear readout `φ` of the feature `(a ∧ b) ⊗ c = (I - s₁₂)(a ⊗ b ⊗ c)`, respectively of
`a ⊗ (b ∧ c) = (I - s₂₃)(a ⊗ b ⊗ c)`, if and only if `C ∈ im(I - s)`. -/
theorem realized_alt (σ : Equiv.Perm (Fin 3)) (hσ : σ * σ = 1) (C : Tens n) :
    (∃ φ : Tens n, ∀ a b c, ⟪φ, dm σ (prodT a b c)⟫_ℝ = ⟪C, prodT a b c⟫_ℝ) ↔
      C ∈ LinearMap.range (dm σ) :=
  ⟨fun ⟨φ, h⟩ => ⟨φ, ext_prodT fun a b c => (dm_symm σ hσ _ _).trans (h a b c)⟩,
    fun ⟨φ, h⟩ => ⟨φ, fun a b c => by rw [← h, dm_symm σ hσ]⟩⟩

/-- **Proposition 6.1**, one symmetric placement: the realized functionals are `im(I + s)`. -/
theorem realized_sym (σ : Equiv.Perm (Fin 3)) (hσ : σ * σ = 1) (C : Tens n) :
    (∃ φ : Tens n, ∀ a b c, ⟪φ, dp σ (prodT a b c)⟫_ℝ = ⟪C, prodT a b c⟫_ℝ) ↔
      C ∈ LinearMap.range (dp σ) :=
  ⟨fun ⟨φ, h⟩ => ⟨φ, ext_prodT fun a b c => (dp_symm σ hσ _ _).trans (h a b c)⟩,
    fun ⟨φ, h⟩ => ⟨φ, fun a b c => by rw [← h, dp_symm σ hσ]⟩⟩

/-- **Proposition 6.1**: sums of linear readouts of the two alternating placements realize exactly
the trilinear functionals in `(Sym³ V)ᗮ`. -/
theorem realized_alt_both (C : Tens n) :
    (∃ φ₁ φ₂ : Tens n, ∀ a b c, ⟪φ₁, dm s12 (prodT a b c)⟫_ℝ + ⟪φ₂, dm s23 (prodT a b c)⟫_ℝ =
      ⟪C, prodT a b c⟫_ℝ) ↔ C ∈ (symT n)ᗮ := by
  rw [← alternating_access, Submodule.mem_sup]
  constructor
  · rintro ⟨φ₁, φ₂, h⟩
    refine ⟨_, ⟨φ₁, rfl⟩, _, ⟨φ₂, rfl⟩, ext_prodT fun a b c => ?_⟩
    rw [← h, inner_add_left]
    exact congrArg₂ (· + ·) (dm_symm s12 s12_sq _ _) (dm_symm s23 s23_sq _ _)
  · rintro ⟨_, ⟨φ₁, rfl⟩, _, ⟨φ₂, rfl⟩, rfl⟩
    refine ⟨φ₁, φ₂, fun a b c => ?_⟩
    rw [inner_add_left]
    exact congrArg₂ (· + ·) (dm_symm s12 s12_sq _ _).symm (dm_symm s23 s23_sq _ _).symm

/-- **Proposition 6.1**, the dual statement: the two symmetric placements realize exactly the
trilinear functionals in `(Λ³ V)ᗮ`. -/
theorem realized_sym_both (C : Tens n) :
    (∃ φ₁ φ₂ : Tens n, ∀ a b c, ⟪φ₁, dp s12 (prodT a b c)⟫_ℝ + ⟪φ₂, dp s23 (prodT a b c)⟫_ℝ =
      ⟪C, prodT a b c⟫_ℝ) ↔ C ∈ (altT n)ᗮ := by
  rw [← symmetric_access, Submodule.mem_sup]
  constructor
  · rintro ⟨φ₁, φ₂, h⟩
    refine ⟨_, ⟨φ₁, rfl⟩, _, ⟨φ₂, rfl⟩, ext_prodT fun a b c => ?_⟩
    rw [← h, inner_add_left]
    exact congrArg₂ (· + ·) (dp_symm s12 s12_sq _ _) (dp_symm s23 s23_sq _ _)
  · rintro ⟨_, ⟨φ₁, rfl⟩, _, ⟨φ₂, rfl⟩, rfl⟩
    refine ⟨φ₁, φ₂, fun a b c => ?_⟩
    rw [inner_add_left]
    exact congrArg₂ (· + ·) (dp_symm s12 s12_sq _ _).symm (dp_symm s23 s23_sq _ _).symm

/-! ### Ranks on stable subspaces -/

section stable

variable {U : Submodule ℝ (Tens n)} (hU : ∀ σ, ∀ t ∈ U, permT σ t ∈ U)

/-- The slot permutation `σ` on a subspace that all slot permutations preserve. -/
def permOn (σ : Equiv.Perm (Fin 3)) : U →ₗ[ℝ] U := (permT σ).restrict (hU σ)

theorem permOn_mul (σ τ : Equiv.Perm (Fin 3)) : permOn hU σ * permOn hU τ = permOn hU (σ * τ) := by
  ext1 t
  exact Subtype.ext (permT_mul σ τ (t : Tens n))

/-- All slot transpositions have the same trace on `U`. -/
theorem trace_permOn : LinearMap.trace ℝ U (permOn hU s23) = LinearMap.trace ℝ U (permOn hU s12) ∧
    LinearMap.trace ℝ U (permOn hU s13) = LinearMap.trace ℝ U (permOn hU s12) := by
  have key : ∀ g σ τ : Equiv.Perm (Fin 3), g * σ = τ * g → g * g = 1 →
      LinearMap.trace ℝ U (permOn hU τ) = LinearMap.trace ℝ U (permOn hU σ) := by
    intro g σ τ h1 h2
    have h3 : τ = g * (σ * g) := by rw [← mul_assoc, h1, mul_assoc, h2, mul_one]
    rw [h3, ← permOn_mul, LinearMap.trace_mul_comm, permOn_mul, mul_assoc, h2, mul_one]
  exact ⟨key s13 s12 s23 (by decide) (by decide), key s23 s12 s13 (by decide) (by decide)⟩

/-- The rank of `I - s` on `U` is `(dim U - tr s) / 2`. -/
theorem finrank_map_dm (σ : Equiv.Perm (Fin 3)) (hσ : σ * σ = 1) :
    2 * (finrank ℝ (U.map (dm σ)) : ℝ) = finrank ℝ U - LinearMap.trace ℝ U (permOn hU σ) := by
  let D : U →ₗ[ℝ] U := LinearMap.id - permOn hU σ
  have hD : ∀ t : U, ((D t : U) : Tens n) = dm σ t := fun t => rfl
  have hDD : ∀ t, D (D t) = (2 : ℝ) • D t := by
    intro t
    have h : permOn hU σ (permOn hU σ t) = t :=
      Subtype.ext (by change permT σ (permT σ (t : Tens n)) = t; rw [permT_mul, hσ, permT_one])
    simp only [D, LinearMap.sub_apply, LinearMap.id_apply, map_sub, h]
    module
  have hP : LinearMap.IsProj (LinearMap.range D) ((1 / 2 : ℝ) • D) :=
    { map_mem := fun x => ⟨(1 / 2 : ℝ) • x, by simp⟩
      map_id := by
        rintro _ ⟨t, rfl⟩
        rw [LinearMap.smul_apply, hDD, smul_smul]; norm_num }
  have h1 := hP.trace
  rw [map_smul, map_sub, LinearMap.trace_id, smul_eq_mul] at h1
  have h2 : U.map (dm σ) = (LinearMap.range D).map U.subtype := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨_, ⟨⟨t, ht⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨t, t.2, rfl⟩
  rw [h2, Submodule.finrank_map_subtype_eq, ← h1]
  ring

end stable

/-- **Proposition 6.1**, the dimension of the second placement: `dim im(I - s₂₃) = n C(n, 2)`. -/
theorem finrank_range_dm_s23 :
    finrank ℝ (LinearMap.range (dm (n := n) s23)) = n * n.choose 2 := by
  have hU : ∀ σ, ∀ t ∈ (⊤ : Submodule ℝ (Tens n)), permT σ t ∈ (⊤ : Submodule ℝ (Tens n)) :=
    fun _ _ _ => Submodule.mem_top
  have h1 := finrank_map_dm hU s12 s12_sq
  have h2 := finrank_map_dm hU s23 s23_sq
  rw [(trace_permOn hU).1, ← h1, Submodule.map_top, Submodule.map_top, finrank_range_dm] at h2
  have h3 := mul_left_cancel₀ two_ne_zero h2
  exact_mod_cast h3

/-! ### The isotypes -/

/-- Section 6, the worked case: `I - s₁₂` is `2` on the sign isotype and `0` on the trivial one. -/
theorem dm_isotypes :
    (∀ t ∈ altT n, dm s12 t = (2 : ℝ) • t) ∧ ∀ t ∈ symT n, dm s12 t = 0 := by
  constructor
  · intro t ht
    have h : permT s12 t = (Equiv.Perm.sign s12 : ℝ) • t := ht s12
    have h1 : (Equiv.Perm.sign s12 : ℝ) = -1 := by simp [s12]
    rw [h1] at h
    simp only [dm, LinearMap.sub_apply, LinearMap.id_apply, h]
    module
  · intro t ht
    simp only [dm, LinearMap.sub_apply, LinearMap.id_apply]
    rw [ht s12, sub_self]

/-- The standard isotype of `V ⊗ V ⊗ V` consists of the tensors on which `1 + c + c²` vanishes,
`c` the three-cycle: these are the vectors with no component in a representation of `S₃` on which
the three-cycles act trivially, that is in the trivial or the sign representation. -/
theorem mem_stdT_iff (t : Tens n) :
    t ∈ stdT n ↔ t + permT (s12 * s23) t + permT (s23 * s12) t = 0 := by
  have hs := symProj_isProj (n := n)
  have ha := altProj_isProj (n := n)
  have hsum : ∀ x : Tens n, x + permT (s12 * s23) x + permT (s23 * s12) x =
      (3 : ℝ) • (symProj x + altProj x) := by
    intro x
    have sg1 : ((Equiv.Perm.sign s12 : ℤ) : ℝ) = -1 := by simp [s12]
    have sg2 : ((Equiv.Perm.sign s23 : ℤ) : ℝ) = -1 := by simp [s23]
    have sg3 : ((Equiv.Perm.sign s13 : ℤ) : ℝ) = -1 := by simp [s13]
    simp only [symProj, altProj, LinearMap.smul_apply, LinearMap.sum_apply, univ_perm3]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    simp only [Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul, sg1, sg2,
      sg3, Equiv.Perm.sign_one, Units.val_one, Int.cast_one, permT_one]
    module
  -- `x + c x + c² x` lies in the sum of the two isotypes, and the map is self-adjoint
  have hsymm : ∀ x y : Tens n, ⟪x + permT (s12 * s23) x + permT (s23 * s12) x, y⟫_ℝ =
      ⟪x, y + permT (s12 * s23) y + permT (s23 * s12) y⟫_ℝ := by
    intro x y
    have h12 := permT_isSymmetric (n := n) s12 s12_sq
    have h23 := permT_isSymmetric (n := n) s23 s23_sq
    have e1 : ⟪permT (s12 * s23) x, y⟫_ℝ = ⟪x, permT (s23 * s12) y⟫_ℝ := by
      rw [← permT_mul, ← permT_mul]; exact (h12 _ _).trans (h23 _ _)
    have e2 : ⟪permT (s23 * s12) x, y⟫_ℝ = ⟪x, permT (s12 * s23) y⟫_ℝ := by
      rw [← permT_mul, ← permT_mul]; exact (h23 _ _).trans (h12 _ _)
    simp only [inner_add_left, inner_add_right, e1, e2]
    ring
  constructor
  · intro ht
    rw [← inner_self_eq_zero (𝕜 := ℝ), hsymm]
    apply Submodule.inner_left_of_mem_orthogonal _ ht
    rw [hsum, hsum]
    exact Submodule.smul_mem _ _ (Submodule.add_mem_sup (hs.map_mem _) (ha.map_mem _))
  · intro ht
    rw [stdT, Submodule.mem_orthogonal]
    intro u hu
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hu
    have h1 : symProj (p + q) + altProj (p + q) = p + q := by
      have hq' : symProj q = 0 := by
        have h2 : ⟪symProj q, symProj q⟫_ℝ = 0 := by
          have h3 : symProj q ∈ symT n ⊓ altT n := by
            refine ⟨hs.map_mem _, fun σ => ?_⟩
            simp only [symProj, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
            rw [smul_comm]
            congr 1
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun τ _ => ?_
            rw [show permT τ q = (Equiv.Perm.sign τ : ℝ) • q from hq τ, map_smul, smul_comm]
            congr 1
            exact hq σ
          rw [symT_inf_altT, Submodule.mem_bot] at h3
          rw [h3, inner_zero_left]
        exact inner_self_eq_zero.mp h2
      have hp' : altProj p = 0 := by
        have h3 : altProj p ∈ symT n ⊓ altT n := by
          refine ⟨fun σ => ?_, ha.map_mem _⟩
          simp only [altProj, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
          congr 1
          refine Finset.sum_congr rfl fun τ _ => ?_
          rw [show permT τ p = p from hp τ, show permT σ p = p from hp σ]
        rwa [symT_inf_altT, Submodule.mem_bot] at h3
      rw [map_add, map_add, hq', hp', hs.map_id p hp, ha.map_id q hq]
      abel
    have h2 := hsymm (p + q) t
    rw [ht, inner_zero_right, hsum, h1, inner_smul_left] at h2
    exact (mul_eq_zero.mp h2).resolve_left (by simp)

/-- Section 6, the worked case: on every subspace of the standard isotype that the slot
permutations preserve, `I - s₁₂` has half the rank. -/
theorem two_mul_finrank_map_dm {U : Submodule ℝ (Tens n)}
    (hU : ∀ σ, ∀ t ∈ U, permT σ t ∈ U) (hle : U ≤ stdT n) :
    2 * finrank ℝ (U.map (dm s12)) = finrank ℝ U := by
  have h0 : permOn hU s12 + permOn hU s23 + permOn hU s13 = 0 := by
    ext1 t
    apply Subtype.ext
    have h1 := congrArg (permT s12) ((mem_stdT_iff (t : Tens n)).mp (hle t.2))
    rw [map_add, map_add, permT_mul, permT_mul, map_zero, ← mul_assoc, s12_sq, one_mul,
      ← mul_assoc, s13_eq] at h1
    exact h1
  have h1 := congrArg (LinearMap.trace ℝ U) h0
  rw [map_add, map_add, (trace_permOn hU).1, (trace_permOn hU).2, map_zero] at h1
  have h2 := finrank_map_dm hU s12 s12_sq
  have h3 : LinearMap.trace ℝ U (permOn hU s12) = 0 := by linarith
  rw [h3, sub_zero] at h2
  exact_mod_cast h2

/-- Section 6, the worked case: `I - s₁₂` has rank one on each copy of the two-dimensional
standard representation. -/
theorem finrank_map_dm_of_two {U : Submodule ℝ (Tens n)}
    (hU : ∀ σ, ∀ t ∈ U, permT σ t ∈ U) (hle : U ≤ stdT n) (h2 : finrank ℝ U = 2) :
    finrank ℝ (U.map (dm s12)) = 1 := by
  have := two_mul_finrank_map_dm hU hle
  omega

theorem permT_mem_stdT (σ : Equiv.Perm (Fin 3)) {t : Tens n} (ht : t ∈ stdT n) :
    permT σ t ∈ stdT n := by
  rw [mem_stdT_iff] at ht ⊢
  have h1 : ∀ σ : Equiv.Perm (Fin 3), (s12 * s23 * σ = σ * (s12 * s23) ∧
      s23 * s12 * σ = σ * (s23 * s12)) ∨ (s12 * s23 * σ = σ * (s23 * s12) ∧
      s23 * s12 * σ = σ * (s12 * s23)) := by decide
  have h2 := congrArg (permT σ) ht
  rw [map_zero, map_add, map_add, permT_mul, permT_mul] at h2
  rw [permT_mul, permT_mul]
  rcases h1 σ with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1, e2]; exact h2
  · rw [e1, e2, add_right_comm]; exact h2

/-- Section 6, the worked case: `im(I - s₁₂)` is the sign isotype plus half of the standard one.
The two parts intersect in `0`, and the second has half the dimension of the standard isotype. -/
theorem range_dm_eq_sup :
    LinearMap.range (dm (n := n) s12) = altT n ⊔ (stdT n).map (dm s12) ∧
      (stdT n).map (dm s12) ≤ stdT n ∧ Disjoint (altT n) ((stdT n).map (dm s12)) ∧
      2 * finrank ℝ ((stdT n).map (dm s12)) = finrank ℝ (stdT n) := by
  have hle : (stdT n).map (dm s12) ≤ stdT n := by
    rintro _ ⟨t, ht, rfl⟩
    exact Submodule.sub_mem _ ht (permT_mem_stdT s12 ht)
  refine ⟨le_antisymm ?_ (sup_le ?_ LinearMap.map_le_range), hle, ?_,
    two_mul_finrank_map_dm (fun σ t ht => permT_mem_stdT σ ht) le_rfl⟩
  · rintro _ ⟨t, rfl⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp
      (Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := symT n ⊔ altT n) ▸
        Submodule.mem_top : t ∈ (symT n ⊔ altT n) ⊔ (symT n ⊔ altT n)ᗮ)
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hu
    rw [map_add, map_add, dm_isotypes.2 p hp, dm_isotypes.1 q hq, zero_add]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ hq) ⟨v, hv, rfl⟩
  · intro t ht
    exact ⟨(1 / 2 : ℝ) • t, by rw [map_smul, dm_isotypes.1 t ht, smul_smul]; norm_num⟩
  · rw [Submodule.disjoint_def]
    intro x hx hx'
    have h1 : ⟪x, x⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal
      (Submodule.mem_sup_right hx) (hle hx')
    exact inner_self_eq_zero.mp h1

/-! ### The ceilings -/

section ceilings

/-- Slot permutations preserve the inner product. -/
theorem inner_permT (σ : Equiv.Perm (Fin 3)) (x y : Tens n) :
    ⟪permT σ x, permT σ y⟫_ℝ = ⟪x, y⟫_ℝ := by
  simp only [PiLp.inner_apply, permT_apply]
  exact Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl (Fin n))) _ _ fun f => rfl

/-- The error of a linear readout. Over the functionals `D` in a subspace `S`, the least value of
`‖C - D‖²` is `‖C‖² - ‖P C‖²`, `P` the orthogonal projection onto `S`. For slots with identity
covariance `‖C - D‖²` is the mean squared error and `‖C‖²` the variance of the target, so the best
`R²` is `‖P C‖² / ‖C‖²`. -/
theorem ceiling_eq (S : Submodule ℝ (Tens n)) (C : Tens n) :
    (∀ D ∈ S, ‖C‖ ^ 2 - ‖S.starProjection C‖ ^ 2 ≤ ‖C - D‖ ^ 2) ∧
      ‖C - S.starProjection C‖ ^ 2 = ‖C‖ ^ 2 - ‖S.starProjection C‖ ^ 2 := by
  have h0 : ∀ D ∈ S, ⟪C - S.starProjection C, D⟫_ℝ = 0 := fun D hD =>
    Submodule.starProjection_inner_eq_zero C D hD
  have h1 : ‖C - S.starProjection C‖ ^ 2 = ‖C‖ ^ 2 - ‖S.starProjection C‖ ^ 2 := by
    have h2 := h0 _ (S.starProjection_apply_mem C)
    rw [inner_sub_left, real_inner_self_eq_norm_sq] at h2
    rw [norm_sub_sq_real]
    linarith
  refine ⟨fun D hD => ?_, h1⟩
  have h3 := h0 _ (Submodule.sub_mem _ (S.starProjection_apply_mem C) hD)
  have h4 : C - D = (C - S.starProjection C) + (S.starProjection C - D) := by abel
  rw [h4, norm_add_sq_real, h3, ← h1]
  nlinarith [sq_nonneg ‖S.starProjection C - D‖]

theorem starProjection_dm (σ : Equiv.Perm (Fin 3)) (hσ : σ * σ = 1) (C : Tens n) :
    (LinearMap.range (dm σ)).starProjection C = (1 / 2 : ℝ) • dm σ C := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.smul_mem _ _ ⟨C, rfl⟩) ?_
  rintro _ ⟨w, rfl⟩
  have h1 : C - (1 / 2 : ℝ) • dm σ C = (1 / 2 : ℝ) • dp σ C := by
    simp only [dm, dp, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply]; module
  have h2 : dp σ (dm σ w) = 0 := by
    have : dm σ w ∈ LinearMap.ker (dp σ) := by rw [← range_dm_eq_ker σ hσ]; exact ⟨w, rfl⟩
    exact this
  rw [h1, inner_smul_left, dp_symm σ hσ, h2, inner_zero_right, mul_zero]

theorem starProjection_dp (σ : Equiv.Perm (Fin 3)) (hσ : σ * σ = 1) (C : Tens n) :
    (LinearMap.range (dp σ)).starProjection C = (1 / 2 : ℝ) • dp σ C := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.smul_mem _ _ ⟨C, rfl⟩) ?_
  rintro _ ⟨w, rfl⟩
  have h1 : C - (1 / 2 : ℝ) • dp σ C = (1 / 2 : ℝ) • dm σ C := by
    simp only [dm, dp, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply]; module
  have h2 : dm σ (dp σ w) = 0 := by
    have : dp σ w ∈ LinearMap.ker (dm σ) := by rw [← range_dp_eq_ker σ hσ]; exact ⟨w, rfl⟩
    exact this
  rw [h1, inner_smul_left, dm_symm σ hσ, h2, inner_zero_right, mul_zero]

/-- The antisymmetrizer is the orthogonal projection onto the sign isotype. -/
theorem starProjection_altT (C : Tens n) : (altT n).starProjection C = altProj C := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (altProj_isProj.map_mem C) ?_
  intro w hw
  have h1 : ∀ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ⟪permT σ C, w⟫_ℝ =
      ⟪C, w⟫_ℝ := by
    intro σ
    have h2 : permT σ w = ((Equiv.Perm.sign σ : ℤ) : ℝ) • w := hw σ
    rw [← inner_permT σ C w, h2, inner_smul_right]
  rw [inner_sub_left, altProj, LinearMap.smul_apply, LinearMap.sum_apply, inner_smul_left,
    sum_inner]
  simp only [LinearMap.smul_apply, inner_smul_left, conj_trivial]
  rw [Finset.sum_congr rfl fun σ _ => h1 σ, Finset.sum_const, Finset.card_univ, card_perm3]
  simp

/-- Section 6, the ceilings. Let the target `C` be antisymmetric in its last two slots, with two
thirds of `‖C‖²` in the sign isotype. Then the ratio `‖P C‖² / ‖C‖²` is `3/4` for the feature
`(a ∧ b) ⊗ c`, `1` for `a ⊗ (b ∧ c)`, `1/3` for the symmetric features in both placements, `1/4`
for the symmetric feature in slots 1 and 2, and `0` in slots 2 and 3. -/
theorem ceilings {C : Tens n} (h23 : permT s23 C = -C)
    (hsign : ‖(altT n).starProjection C‖ ^ 2 = 2 / 3 * ‖C‖ ^ 2) :
    ‖(LinearMap.range (dm s12)).starProjection C‖ ^ 2 = 3 / 4 * ‖C‖ ^ 2 ∧
      ‖(LinearMap.range (dm s23)).starProjection C‖ ^ 2 = 1 * ‖C‖ ^ 2 ∧
      ‖(LinearMap.range (dp s12) ⊔ LinearMap.range (dp s23)).starProjection C‖ ^ 2 =
        1 / 3 * ‖C‖ ^ 2 ∧
      ‖(LinearMap.range (dp s12)).starProjection C‖ ^ 2 = 1 / 4 * ‖C‖ ^ 2 ∧
      ‖(LinearMap.range (dp s23)).starProjection C‖ ^ 2 = 0 * ‖C‖ ^ 2 := by
  -- the pairing of `C` with its transpose in the first two slots
  have hx : ⟪C, permT s12 C⟫_ℝ = -(1 / 2) * ‖C‖ ^ 2 := by
    have h1 : ⟪C, altProj C⟫_ℝ = 2 / 3 * ‖C‖ ^ 2 := by
      have h2 := Submodule.starProjection_inner_eq_zero C _ ((altT n).starProjection_apply_mem C)
      rw [inner_sub_left, real_inner_self_eq_norm_sq, hsign, starProjection_altT] at h2
      linarith
    have sg1 : ((Equiv.Perm.sign s12 : ℤ) : ℝ) = -1 := by simp [s12]
    have sg2 : ((Equiv.Perm.sign s23 : ℤ) : ℝ) = -1 := by simp [s23]
    have sg3 : ((Equiv.Perm.sign s13 : ℤ) : ℝ) = -1 := by simp [s13]
    have e1 : permT (s12 * s23) C = -permT s12 C := by rw [← permT_mul, h23, map_neg]
    have e2 : ⟪C, permT (s23 * s12) C⟫_ℝ = -⟪C, permT s12 C⟫_ℝ := by
      rw [← permT_mul, ← inner_permT s23, permT_mul, s23_sq, permT_one, h23, inner_neg_left]
    have e3 : ⟪C, permT s13 C⟫_ℝ = ⟪C, permT s12 C⟫_ℝ := by
      rw [show s13 = s23 * (s12 * s23) by decide, ← permT_mul, ← inner_permT s23,
        permT_mul s23 s23, s23_sq, permT_one, e1, h23, inner_neg_neg]
    rw [altProj, LinearMap.smul_apply, LinearMap.sum_apply, inner_smul_right, inner_sum,
      univ_perm3, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton] at h1
    simp only [LinearMap.smul_apply, inner_smul_right, Equiv.Perm.sign_mul, Units.val_mul,
      Int.cast_mul, sg1, sg2, sg3, Equiv.Perm.sign_one, Units.val_one, Int.cast_one, permT_one,
      e2, e3] at h1
    rw [e1, h23, inner_neg_right, inner_neg_right, real_inner_self_eq_norm_sq] at h1
    linarith
  have hn : ‖permT s12 C‖ ^ 2 = ‖C‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_permT, real_inner_self_eq_norm_sq]
  have hm : dm s12 C = C - permT s12 C := rfl
  have hp : dp s12 C = C + permT s12 C := rfl
  have hm' : dm s23 C = C - permT s23 C := rfl
  have hp' : dp s23 C = C + permT s23 C := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [starProjection_dm s12 s12_sq, hm, norm_smul, mul_pow, norm_sub_sq_real, hn, hx]
    norm_num; ring
  · rw [starProjection_dm s23 s23_sq, hm', h23, sub_neg_eq_add, ← two_smul ℝ C, smul_smul]
    norm_num
  · have h1 := (ceiling_eq (altT n) C).2
    have h2 : LinearMap.range (dp (n := n) s12) ⊔ LinearMap.range (dp s23) = (altT n)ᗮ :=
      symmetric_access
    have h3 : (altT n)ᗮ.starProjection C = C - (altT n).starProjection C := by
      rw [Submodule.starProjection_orthogonal_val]
    simp only [h2]
    rw [h3, h1, hsign]; ring
  · rw [starProjection_dp s12 s12_sq, hp, norm_smul, mul_pow, norm_add_sq_real, hn, hx]
    norm_num; ring
  · rw [starProjection_dp s23 s23_sq, hp', h23, add_neg_cancel, smul_zero]
    norm_num

end ceilings

/-! ### Bilinear forms -/

/-- Section 6, last paragraph: with `x = y` only the symmetric part of `B = S + A` contributes to
`xᵀ B y`. -/
theorem only_symmetric {m : Type*} [Fintype m] (S A : Matrix m m ℝ) (hA : A.transpose = -A)
    (x : m → ℝ) : x ⬝ᵥ (S + A).mulVec x = x ⬝ᵥ S.mulVec x := by
  have h1 : x ⬝ᵥ A.mulVec x = -(x ⬝ᵥ A.mulVec x) := by
    conv_lhs => rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA, Matrix.neg_mulVec,
      neg_dotProduct, dotProduct_comm]
  rw [Matrix.add_mulVec, dotProduct_add]
  linarith

/-- Section 6, last paragraph: with `B = I`, `P = I` and `Q = Ω` the pairing `Pᵀ B Q` is
antisymmetric while `B` is symmetric. -/
theorem frames_example :
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let P : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Q : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
    B.transpose = B ∧ (P.transpose * B * Q).transpose = -(P.transpose * B * Q) ∧
      P.transpose * B * Q ≠ 0 := by
  intro B P Q
  refine ⟨Matrix.transpose_one, ?_, fun h => ?_⟩
  · simp only [B, P, Q, Matrix.transpose_one, one_mul]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · have := congrFun (congrFun h 1) 0
    simp [B, P, Q] at this

end OAG
