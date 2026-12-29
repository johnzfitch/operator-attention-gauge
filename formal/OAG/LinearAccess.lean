/-
Proposition 6.1 of "When is operator-valued attention more than scalar attention?":
linear access to the symmetric and alternating parts of `V ⊗ V ⊗ V`.

`V = ℝⁿ` with the standard inner product (every `n`-dimensional real inner-product space is
isometric to it), and `V ⊗ V ⊗ V` is `EuclideanSpace ℝ (Fin 3 → Fin n)`: a tensor is a
function of three slot indices, and a trilinear functional is identified with its
coefficient tensor through the inner product. A permutation `σ` of the three slots acts by
`(P σ t)(f) = t (f ∘ σ)`. The isotype dimension formulas of the proposition are in
`LinearAccessDim.lean`.
-/
import Mathlib

namespace OAG

open scoped InnerProductSpace

variable {n : ℕ}

/-- `V ⊗ V ⊗ V` in coordinates. -/
abbrev Tens (n : ℕ) := EuclideanSpace ℝ (Fin 3 → Fin n)

/-- The slot permutation `σ` acting on tensors, `(P σ t)(f) = t (f ∘ σ)`. -/
def permT (σ : Equiv.Perm (Fin 3)) : Tens n →ₗ[ℝ] Tens n where
  toFun t := WithLp.toLp 2 (fun f => t (f ∘ σ))
  map_add' x y := by ext f; simp
  map_smul' c x := by ext f; simp

@[simp] theorem permT_apply (σ : Equiv.Perm (Fin 3)) (t : Tens n) (f : Fin 3 → Fin n) :
    permT σ t f = t (f ∘ σ) := rfl

theorem permT_mul (σ τ : Equiv.Perm (Fin 3)) (t : Tens n) :
    permT σ (permT τ t) = permT (σ * τ) t := by
  ext f; simp [Function.comp_def]

theorem permT_one (t : Tens n) : permT 1 t = t := by
  ext f; simp

/-- An involutive slot permutation acts self-adjointly. -/
theorem permT_isSymmetric (σ : Equiv.Perm (Fin 3)) (hσ : σ * σ = 1) :
    (permT (n := n) σ).IsSymmetric := by
  intro x y
  simp only [PiLp.inner_apply, permT_apply, RCLike.inner_apply, conj_trivial]
  let e : (Fin 3 → Fin n) ≃ (Fin 3 → Fin n) :=
    { toFun := fun f => f ∘ σ, invFun := fun f => f ∘ σ,
      left_inv := fun f => by
        funext i; simp [Function.comp_def, ← Equiv.Perm.mul_apply, hσ]
      right_inv := fun f => by
        funext i; simp [Function.comp_def, ← Equiv.Perm.mul_apply, hσ] }
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun f _ => ?_
  have : (f ∘ σ) ∘ σ = f := by
    funext i; simp [Function.comp_def, ← Equiv.Perm.mul_apply, hσ]
  simp [e, this]

/-- The slot transpositions `s₁₂` and `s₂₃`. -/
def s12 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
def s23 : Equiv.Perm (Fin 3) := Equiv.swap 1 2

theorem s12_sq : s12 * s12 = 1 := by decide
theorem s23_sq : s23 * s23 = 1 := by decide

/-- Every permutation of three slots is a word in `s₁₂` and `s₂₃`. -/
theorem perm3_words (σ : Equiv.Perm (Fin 3)) :
    σ = 1 ∨ σ = s12 ∨ σ = s23 ∨ σ = s12 * s23 ∨ σ = s23 * s12 ∨ σ = s12 * s23 * s12 := by
  revert σ; decide

/-- The totally symmetric tensors `Sym³ V`. -/
def symT (n : ℕ) : Submodule ℝ (Tens n) where
  carrier := {t | ∀ σ, permT σ t = t}
  add_mem' ha hb σ := by simp [map_add, ha σ, hb σ]
  zero_mem' σ := by simp
  smul_mem' c t ht σ := by simp [map_smul, ht σ]

/-- The totally alternating tensors `Λ³ V`. -/
def altT (n : ℕ) : Submodule ℝ (Tens n) where
  carrier := {t | ∀ σ, permT σ t = (Equiv.Perm.sign σ : ℝ) • t}
  add_mem' ha hb σ := by simp [map_add, ha σ, hb σ, smul_add]
  zero_mem' σ := by simp
  smul_mem' c t ht σ := by simp [map_smul, ht σ, smul_comm c]

/-- `Sym³ V` is the joint fixed space of the two generators. -/
theorem ker_inf_ker_eq_symT :
    LinearMap.ker (LinearMap.id - permT (n := n) s12) ⊓
      LinearMap.ker (LinearMap.id - permT (n := n) s23) = symT n := by
  ext t
  simp only [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
    sub_eq_zero]
  constructor
  · rintro ⟨h1, h2⟩ σ
    rcases perm3_words σ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact permT_one t
    · exact h1.symm
    · exact h2.symm
    · rw [← permT_mul, ← h2, ← h1]
    · rw [← permT_mul, ← h1, ← h2]
    · rw [← permT_mul, ← permT_mul, ← h1, ← h2, ← h1]
  · intro h
    exact ⟨(h s12).symm, (h s23).symm⟩

/-- `Λ³ V` is the joint `(-1)`-eigenspace of the two generators. -/
theorem ker_inf_ker_eq_altT :
    LinearMap.ker (LinearMap.id + permT (n := n) s12) ⊓
      LinearMap.ker (LinearMap.id + permT (n := n) s23) = altT n := by
  ext t
  simp only [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply,
    add_eq_zero_iff_eq_neg]
  have sgn12 : (Equiv.Perm.sign s12 : ℝ) = -1 := by simp [s12]
  have sgn23 : (Equiv.Perm.sign s23 : ℝ) = -1 := by simp [s23]
  constructor
  · rintro ⟨h1, h2⟩ σ
    have h1' : permT s12 t = -t := by
      have := congrArg Neg.neg h1; simp only [neg_neg] at this; exact this.symm
    have h2' : permT s23 t = -t := by
      have := congrArg Neg.neg h2; simp only [neg_neg] at this; exact this.symm
    rcases perm3_words σ with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [permT_one]
    · rw [h1']; simp [sgn12]
    · rw [h2']; simp [sgn23]
    · rw [← permT_mul]; simp [h1', h2', Equiv.Perm.sign_mul, sgn12, sgn23]
    · rw [← permT_mul]; simp [h1', h2', Equiv.Perm.sign_mul, sgn12, sgn23]
    · rw [← permT_mul, ← permT_mul]; simp [h1', h2', Equiv.Perm.sign_mul, sgn12, sgn23]
  · intro h
    refine ⟨?_, ?_⟩
    · rw [h s12, sgn12]; simp
    · rw [h s23, sgn23]; simp

theorem isSymmetric_id_sub (σ : Equiv.Perm (Fin 3)) (hσ : σ * σ = 1) :
    (LinearMap.id - permT (n := n) σ).IsSymmetric := by
  intro x y
  simp [inner_sub_left, inner_sub_right, permT_isSymmetric σ hσ x y]

theorem isSymmetric_id_add (σ : Equiv.Perm (Fin 3)) (hσ : σ * σ = 1) :
    (LinearMap.id + permT (n := n) σ).IsSymmetric := by
  intro x y
  simp [inner_add_left, inner_add_right, permT_isSymmetric σ hσ x y]

/-- For self-adjoint `A`, `B` on a finite-dimensional space,
`range A ⊔ range B = (ker A ⊓ ker B)ᗮ`. -/
theorem range_sup_range_eq {A B : Tens n →ₗ[ℝ] Tens n} (hA : A.IsSymmetric)
    (hB : B.IsSymmetric) :
    LinearMap.range A ⊔ LinearMap.range B = (LinearMap.ker A ⊓ LinearMap.ker B)ᗮ := by
  rw [← hA.orthogonal_range, ← hB.orthogonal_range, Submodule.inf_orthogonal,
    Submodule.orthogonal_orthogonal]

/-- **Proposition 6.1**, alternating features: the two placements together reach exactly
`im(I - s₁₂) + im(I - s₂₃) = (Sym³ V)ᗮ`. -/
theorem alternating_access :
    LinearMap.range (LinearMap.id - permT (n := n) s12) ⊔
      LinearMap.range (LinearMap.id - permT (n := n) s23) = (symT n)ᗮ := by
  rw [range_sup_range_eq (isSymmetric_id_sub s12 s12_sq) (isSymmetric_id_sub s23 s23_sq),
    ker_inf_ker_eq_symT]

/-- **Proposition 6.1**, symmetric features (the dual statement):
`im(I + s₁₂) + im(I + s₂₃) = (Λ³ V)ᗮ`. -/
theorem symmetric_access :
    LinearMap.range (LinearMap.id + permT (n := n) s12) ⊔
      LinearMap.range (LinearMap.id + permT (n := n) s23) = (altT n)ᗮ := by
  rw [range_sup_range_eq (isSymmetric_id_add s12 s12_sq) (isSymmetric_id_add s23 s23_sq),
    ker_inf_ker_eq_altT]

/-- The product tensor `a ⊗ b ⊗ c`. -/
def prodT (a b c : EuclideanSpace ℝ (Fin n)) : Tens n :=
  WithLp.toLp 2 (fun f => a (f 0) * b (f 1) * c (f 2))

/-- The alternating feature `(a ∧ b) ⊗ c = a ⊗ b ⊗ c - b ⊗ a ⊗ c` is `(I - s₁₂)(a ⊗ b ⊗ c)`,
and `a ⊗ (b ∧ c)` is `(I - s₂₃)(a ⊗ b ⊗ c)`. -/
theorem alt_feature (a b c : EuclideanSpace ℝ (Fin n)) :
    (LinearMap.id - permT (n := n) s12 : Tens n →ₗ[ℝ] Tens n) (prodT a b c) =
        prodT a b c - prodT b a c ∧
      (LinearMap.id - permT (n := n) s23 : Tens n →ₗ[ℝ] Tens n) (prodT a b c) =
        prodT a b c - prodT a c b := by
  constructor
  · ext f
    simp only [prodT, LinearMap.sub_apply, LinearMap.id_apply, permT_apply, PiLp.sub_apply,
      Function.comp_apply, s12, Equiv.swap_apply_left, Equiv.swap_apply_right,
      show (Equiv.swap (0 : Fin 3) 1) 2 = 2 by decide]
    ring
  · ext f
    simp only [prodT, LinearMap.sub_apply, LinearMap.id_apply, permT_apply, PiLp.sub_apply,
      Function.comp_apply, s23, Equiv.swap_apply_left, Equiv.swap_apply_right,
      show (Equiv.swap (1 : Fin 3) 2) 0 = 0 by decide]
    ring

/-- `I - P σ` and `I + P σ`, the maps whose images the alternating and symmetric features
read. -/
def dm (σ : Equiv.Perm (Fin 3)) : Tens n →ₗ[ℝ] Tens n := LinearMap.id - permT σ
def dp (σ : Equiv.Perm (Fin 3)) : Tens n →ₗ[ℝ] Tens n := LinearMap.id + permT σ

/-- **Proposition 6.1**, the realized functionals: a linear readout `φ` of the feature
`(I - s₁₂) t` is the functional with coefficient tensor `(I - s₁₂) φ`, and every tensor in
`im(I - s₁₂)` arises this way. -/
theorem readout_coeff (σ : Equiv.Perm (Fin 3)) (hσ : σ * σ = 1) :
    (∀ φ : Tens n, ∃ c ∈ LinearMap.range (dm σ),
        ∀ t, ⟪φ, (dm σ) t⟫_ℝ = ⟪c, t⟫_ℝ) ∧
    (∀ c ∈ LinearMap.range (dm (n := n) σ), ∃ φ : Tens n,
        ∀ t, ⟪φ, (dm σ) t⟫_ℝ = ⟪c, t⟫_ℝ) := by
  have hS : (dm (n := n) σ).IsSymmetric := isSymmetric_id_sub σ hσ
  refine ⟨fun φ => ⟨_, LinearMap.mem_range_self _ φ, fun t => (hS φ t).symm⟩, ?_⟩
  rintro c ⟨φ, rfl⟩
  exact ⟨φ, fun t => (hS φ t).symm⟩

/-- **Proposition 6.1**, "in particular": no linear readout of alternating features, in
either or both placements, represents a nonzero totally symmetric trilinear form. -/
theorem no_symmetric_from_alternating (φ₁ φ₂ c : Tens n) (hc : c ∈ symT n)
    (h : ∀ t, ⟪φ₁, (dm s12) t⟫_ℝ + ⟪φ₂, (dm s23) t⟫_ℝ =
      ⟪c, t⟫_ℝ) : c = 0 := by
  have h12 : (dm (n := n) s12).IsSymmetric := isSymmetric_id_sub s12 s12_sq
  have h23 : (dm (n := n) s23).IsSymmetric := isSymmetric_id_sub s23 s23_sq
  have hcoef : c = (dm s12) φ₁ + (dm s23) φ₂ := by
    refine ext_inner_right ℝ fun t => ?_
    rw [← h t, inner_add_left, h12 φ₁ t, h23 φ₂ t]
  have hperp : c ∈ (symT n)ᗮ := by
    rw [← alternating_access, hcoef]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)
  have hmem : c ∈ symT n ⊓ (symT n)ᗮ := ⟨hc, hperp⟩
  rw [Submodule.inf_orthogonal_eq_bot] at hmem
  exact (Submodule.mem_bot ℝ).mp hmem

/-- **Proposition 6.1**, dual "in particular": no linear readout of symmetric features
represents a nonzero totally alternating trilinear form. -/
theorem no_alternating_from_symmetric (φ₁ φ₂ c : Tens n) (hc : c ∈ altT n)
    (h : ∀ t, ⟪φ₁, (dp s12) t⟫_ℝ + ⟪φ₂, (dp s23) t⟫_ℝ =
      ⟪c, t⟫_ℝ) : c = 0 := by
  have h12 : (dp (n := n) s12).IsSymmetric := isSymmetric_id_add s12 s12_sq
  have h23 : (dp (n := n) s23).IsSymmetric := isSymmetric_id_add s23 s23_sq
  have hcoef : c = (dp s12) φ₁ + (dp s23) φ₂ := by
    refine ext_inner_right ℝ fun t => ?_
    rw [← h t, inner_add_left, h12 φ₁ t, h23 φ₂ t]
  have hperp : c ∈ (altT n)ᗮ := by
    rw [← symmetric_access, hcoef]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)
  have hmem : c ∈ altT n ⊓ (altT n)ᗮ := ⟨hc, hperp⟩
  rw [Submodule.inf_orthogonal_eq_bot] at hmem
  exact (Submodule.mem_bot ℝ).mp hmem

end OAG
