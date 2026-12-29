/-
The dimension formulas of Proposition 6.1 of "When is operator-valued attention more than
scalar attention?".

The dimension of the image of a projection is its trace, and the trace of a slot permutation
`σ` on `V ⊗ V ⊗ V` counts the index maps it fixes: `n³` for the identity, `n²` for a
transposition, `n` for a three-cycle. Averaging over `S₃`, with or without the sign, gives the
dimensions of `Sym³ V` and `Λ³ V`; the projection `(I - s₁₂)/2` gives `im(I - s₁₂)`.
-/
import OAG.LinearAccess

namespace OAG

open Module

variable {n : ℕ}

/-! ### The trace of a slot permutation -/

theorem trace_permT (σ : Equiv.Perm (Fin 3)) :
    LinearMap.trace ℝ (Tens n) (permT σ) =
      ((Finset.univ.filter fun f : Fin 3 → Fin n => f ∘ σ = f).card : ℝ) := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 3 → Fin n) ℝ).toBasis,
    Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun f _ => ?_
  simp [Matrix.diag, LinearMap.toMatrix_apply, PiLp.single_apply]

/-! ### Fixed index maps -/

def s13 : Equiv.Perm (Fin 3) := Equiv.swap 0 2

theorem s13_eq : s12 * s23 * s12 = s13 := by decide

private theorem card_fix (σ : Equiv.Perm (Fin 3)) (α : Type) [Fintype α]
    (e : {f : Fin 3 → Fin n // f ∘ σ = f} ≃ α) :
    ((Finset.univ.filter fun f : Fin 3 → Fin n => f ∘ σ = f).card : ℝ) = Fintype.card α := by
  rw [← Fintype.card_subtype, Fintype.card_congr e]

theorem fix_one :
    ((Finset.univ.filter fun f : Fin 3 → Fin n => f ∘ (1 : Equiv.Perm (Fin 3)) = f).card : ℝ) =
      (n : ℝ) ^ 3 := by
  simp

theorem fix_s12 :
    ((Finset.univ.filter fun f : Fin 3 → Fin n => f ∘ s12 = f).card : ℝ) = (n : ℝ) ^ 2 := by
  rw [card_fix s12 (Fin n × Fin n)
    { toFun := fun f => (f.1 0, f.1 2)
      invFun := fun p => ⟨![p.1, p.1, p.2], by funext x; fin_cases x <;> rfl⟩
      left_inv := by
        rintro ⟨f, hf⟩
        have h : f 1 = f 0 := by simpa [s12] using congrFun hf 0
        apply Subtype.ext; funext x; fin_cases x <;> simp [h]
      right_inv := fun p => rfl }]
  simp [sq]

theorem fix_s23 :
    ((Finset.univ.filter fun f : Fin 3 → Fin n => f ∘ s23 = f).card : ℝ) = (n : ℝ) ^ 2 := by
  rw [card_fix s23 (Fin n × Fin n)
    { toFun := fun f => (f.1 0, f.1 1)
      invFun := fun p => ⟨![p.1, p.2, p.2], by funext x; fin_cases x <;> rfl⟩
      left_inv := by
        rintro ⟨f, hf⟩
        have h : f 2 = f 1 := by simpa [s23] using congrFun hf 1
        apply Subtype.ext; funext x; fin_cases x <;> simp [h]
      right_inv := fun p => rfl }]
  simp [sq]

theorem fix_s13 :
    ((Finset.univ.filter fun f : Fin 3 → Fin n => f ∘ s13 = f).card : ℝ) = (n : ℝ) ^ 2 := by
  rw [card_fix s13 (Fin n × Fin n)
    { toFun := fun f => (f.1 0, f.1 1)
      invFun := fun p => ⟨![p.1, p.2, p.1], by funext x; fin_cases x <;> rfl⟩
      left_inv := by
        rintro ⟨f, hf⟩
        have h : f 2 = f 0 := by simpa [s13] using congrFun hf 0
        apply Subtype.ext; funext x; fin_cases x <;> simp [h]
      right_inv := fun p => rfl }]
  simp [sq]

/-- A three-cycle fixes exactly the constant index maps. -/
private def fixCycle (c : Equiv.Perm (Fin 3)) (h0 : c 0 = 1 ∨ c 0 = 2)
    (h1 : c 1 = 2 ∨ c 1 = 0) (h2 : c 2 = 0 ∨ c 2 = 1) :
    {f : Fin 3 → Fin n // f ∘ c = f} ≃ Fin n where
  toFun f := f.1 0
  invFun a := ⟨fun _ => a, rfl⟩
  left_inv := by
    rintro ⟨f, hf⟩
    have e0 := congrFun hf 0
    have e1 := congrFun hf 1
    have e2 := congrFun hf 2
    simp only [Function.comp_apply] at e0 e1 e2
    apply Subtype.ext; funext x
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      simp only [h0, h1, h2] at e0 e1 e2 <;> fin_cases x <;> simp <;> omega
  right_inv a := rfl

theorem fix_c1 :
    ((Finset.univ.filter fun f : Fin 3 → Fin n => f ∘ (s12 * s23) = f).card : ℝ) = n := by
  rw [card_fix (s12 * s23) (Fin n)
    (fixCycle (s12 * s23) (by decide) (by decide) (by decide))]
  simp

theorem fix_c2 :
    ((Finset.univ.filter fun f : Fin 3 → Fin n => f ∘ (s23 * s12) = f).card : ℝ) = n := by
  rw [card_fix (s23 * s12) (Fin n)
    (fixCycle (s23 * s12) (by decide) (by decide) (by decide))]
  simp

theorem univ_perm3 :
    (Finset.univ : Finset (Equiv.Perm (Fin 3))) = {1, s12, s23, s12 * s23, s23 * s12, s13} := by
  decide

/-! ### Projections and their traces -/

/-- The symmetrizer `(1/6) Σ_σ P σ`. -/
noncomputable def symProj : Tens n →ₗ[ℝ] Tens n := (1 / 6 : ℝ) • ∑ σ, permT σ

/-- The antisymmetrizer `(1/6) Σ_σ sign σ P σ`. -/
noncomputable def altProj : Tens n →ₗ[ℝ] Tens n :=
  (1 / 6 : ℝ) • ∑ σ, ((Equiv.Perm.sign σ : ℤ) : ℝ) • permT σ

theorem card_perm3 : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
  rw [Fintype.card_perm, Fintype.card_fin]; rfl

theorem sign_sq (σ : Equiv.Perm (Fin 3)) :
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

theorem symProj_isProj : LinearMap.IsProj (symT n) (symProj (n := n)) where
  map_mem x τ := by
    simp only [symProj, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, permT_mul]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => rfl
  map_id x hx := by
    have hx' : ∀ σ, permT σ x = x := hx
    simp only [symProj, LinearMap.smul_apply, LinearMap.sum_apply]
    rw [Finset.sum_congr rfl fun σ _ => hx' σ, Finset.sum_const, Finset.card_univ, card_perm3,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    norm_num

theorem altProj_isProj : LinearMap.IsProj (altT n) (altProj (n := n)) where
  map_mem x τ := by
    simp only [altProj, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum,
      permT_mul, Finset.smul_sum, smul_smul]
    refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
    simp only [Equiv.coe_mulLeft, Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul]
    congr 1
    have := sign_sq τ
    linear_combination (-(1 / 6 : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ)) * this
  map_id x hx := by
    have hx' : ∀ σ, permT σ x = ((Equiv.Perm.sign σ : ℤ) : ℝ) • x := hx
    simp only [altProj, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [Finset.sum_congr rfl fun σ _ => by rw [hx' σ, smul_smul, sign_sq, one_smul],
      Finset.sum_const, Finset.card_univ, card_perm3, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    norm_num

theorem dm_dm (t : Tens n) : dm s12 (dm s12 t) = (2 : ℝ) • dm s12 t := by
  have h : permT s12 (permT s12 t) = t := by rw [permT_mul, s12_sq, permT_one]
  simp only [dm, LinearMap.sub_apply, LinearMap.id_apply, map_sub, h]
  module

theorem halfDm_isProj :
    LinearMap.IsProj (LinearMap.range (dm (n := n) s12)) ((1 / 2 : ℝ) • dm (n := n) s12) where
  map_mem x := ⟨(1 / 2 : ℝ) • x, by simp⟩
  map_id x := by
    rintro ⟨t, rfl⟩
    simp only [LinearMap.smul_apply, dm_dm, smul_smul]
    norm_num

/-! ### The dimensions -/

theorem six_choose_three_add_two (n : ℕ) :
    6 * (n + 2).choose 3 = n ^ 3 + 3 * n ^ 2 + 2 * n := by
  have c2 : ∀ m : ℕ, 2 * m.choose 2 + m = m ^ 2 := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Nat.choose_succ_succ', Nat.choose_one_right]; nlinarith
  have c3 : ∀ m : ℕ, 6 * m.choose 3 + 3 * m ^ 2 = m ^ 3 + 2 * m := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Nat.choose_succ_succ']; nlinarith [c2 m]
  nlinarith [c3 (n + 2)]

theorem six_choose_three (n : ℕ) : 6 * n.choose 3 + 3 * n ^ 2 = n ^ 3 + 2 * n := by
  induction n with
  | zero => simp
  | succ m ih =>
    have c2 : ∀ m : ℕ, 2 * m.choose 2 + m = m ^ 2 := by
      intro m; induction m with
      | zero => simp
      | succ m ih => rw [Nat.choose_succ_succ', Nat.choose_one_right]; nlinarith
    rw [Nat.choose_succ_succ']; nlinarith [c2 m]

theorem two_choose_two (n : ℕ) : 2 * n.choose 2 + n = n ^ 2 := by
  induction n with
  | zero => simp
  | succ m ih => rw [Nat.choose_succ_succ', Nat.choose_one_right]; nlinarith

private theorem sum_six (g : Equiv.Perm (Fin 3) → ℝ) :
    ∑ σ, g σ = g 1 + g s12 + g s23 + g (s12 * s23) + g (s23 * s12) + g s13 := by
  rw [univ_perm3, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  ring

/-- `dim Sym³ V = C(n+2, 3)`. -/
theorem finrank_symT : finrank ℝ (symT n) = (n + 2).choose 3 := by
  have h := symProj_isProj (n := n)
  have ht := h.trace
  rw [symProj, map_smul, map_sum, sum_six] at ht
  simp only [trace_permT, fix_one, fix_s12, fix_s23, fix_s13, fix_c1, fix_c2, smul_eq_mul] at ht
  have hc : ((6 * (n + 2).choose 3 : ℕ) : ℝ) = ((n ^ 3 + 3 * n ^ 2 + 2 * n : ℕ) : ℝ) := by
    rw [six_choose_three_add_two]
  push_cast at hc
  exact_mod_cast (by linarith : (finrank ℝ (symT n) : ℝ) = ((n + 2).choose 3 : ℝ))

/-- `dim Λ³ V = C(n, 3)`. -/
theorem finrank_altT : finrank ℝ (altT n) = n.choose 3 := by
  have h := altProj_isProj (n := n)
  have ht := h.trace
  rw [altProj, map_smul, map_sum, sum_six] at ht
  have sg1 : ((Equiv.Perm.sign s12 : ℤ) : ℝ) = -1 := by simp [s12]
  have sg2 : ((Equiv.Perm.sign s23 : ℤ) : ℝ) = -1 := by simp [s23]
  have sg3 : ((Equiv.Perm.sign s13 : ℤ) : ℝ) = -1 := by simp [s13]
  simp only [map_smul, trace_permT, fix_one, fix_s12, fix_s23, fix_s13, fix_c1, fix_c2,
    smul_eq_mul, Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul, sg1, sg2, sg3,
    Equiv.Perm.sign_one, Units.val_one, Int.cast_one] at ht
  have hc : ((6 * n.choose 3 + 3 * n ^ 2 : ℕ) : ℝ) = ((n ^ 3 + 2 * n : ℕ) : ℝ) := by
    rw [six_choose_three]
  push_cast at hc
  exact_mod_cast (by linarith : (finrank ℝ (altT n) : ℝ) = (n.choose 3 : ℝ))

/-- `dim im(I - s₁₂) = n · C(n, 2)`. -/
theorem finrank_range_dm : finrank ℝ (LinearMap.range (dm (n := n) s12)) = n * n.choose 2 := by
  have ht := (halfDm_isProj (n := n)).trace
  simp only [map_smul, dm, map_sub, LinearMap.trace_id, trace_permT, fix_s12, smul_eq_mul,
    finrank_euclideanSpace, Fintype.card_fun, Fintype.card_fin] at ht
  change _ = (finrank ℝ (LinearMap.range (dm (n := n) s12)) : ℝ) at ht
  have hc : ((2 * n.choose 2 + n : ℕ) : ℝ) = ((n ^ 2 : ℕ) : ℝ) := by rw [two_choose_two]
  push_cast at ht hc
  have : (finrank ℝ (LinearMap.range (dm (n := n) s12)) : ℝ) = n * (n.choose 2 : ℝ) := by
    rw [← ht]; linear_combination (-(n : ℝ) / 2) * hc
  exact_mod_cast this

/-- The two alternating placements together: `dim (Sym³ V)ᗮ = n³ - C(n+2, 3)`. -/
theorem finrank_symT_orth : finrank ℝ (symT n)ᗮ = n ^ 3 - (n + 2).choose 3 := by
  have h := Submodule.finrank_add_finrank_orthogonal (symT n)
  rw [finrank_euclideanSpace, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    finrank_symT] at h
  omega

theorem symT_inf_altT : symT n ⊓ altT n = ⊥ := by
  rw [eq_bot_iff]
  rintro t ⟨hs, ha⟩
  have h1 := hs s12
  have h2 := ha s12
  have sg : ((Equiv.Perm.sign s12 : ℤ) : ℝ) = -1 := by simp [s12]
  rw [h1, sg, neg_one_smul] at h2
  rw [Submodule.mem_bot]
  have : (2 : ℝ) • t = 0 := by rw [two_smul]; nth_rewrite 1 [h2]; simp
  exact (smul_eq_zero.mp this).resolve_left two_ne_zero

/-- The standard isotype, the orthogonal complement of the trivial and sign isotypes. -/
noncomputable def stdT (n : ℕ) : Submodule ℝ (Tens n) := (symT n ⊔ altT n)ᗮ

/-- **Proposition 6.1**, dimensions: the trivial, sign and standard isotypes have dimensions
`C(n+2,3)`, `C(n,3)` and `(2/3) n (n² - 1)`; `dim im(I - s₁₂) = C(n,3) + (1/3) n (n² - 1)
= n C(n,2)`; and `dim (Sym³ V)ᗮ = n³ - C(n+2,3)`. -/
theorem linaccess_dims :
    finrank ℝ (symT n) = (n + 2).choose 3 ∧
    finrank ℝ (altT n) = n.choose 3 ∧
    (finrank ℝ (stdT n) : ℝ) = 2 / 3 * n * (n ^ 2 - 1) ∧
    (finrank ℝ (LinearMap.range (dm (n := n) s12)) : ℝ) =
      (n.choose 3 : ℝ) + 1 / 3 * n * (n ^ 2 - 1) ∧
    finrank ℝ (LinearMap.range (dm (n := n) s12)) = n * n.choose 2 ∧
    finrank ℝ (symT n)ᗮ = n ^ 3 - (n + 2).choose 3 := by
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (symT n) (altT n)
  rw [symT_inf_altT, finrank_bot, add_zero, finrank_symT, finrank_altT] at hsup
  have hstd := Submodule.finrank_add_finrank_orthogonal (symT n ⊔ altT n)
  rw [finrank_euclideanSpace, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hsup] at hstd
  have c3a : ((6 * (n + 2).choose 3 : ℕ) : ℝ) = ((n ^ 3 + 3 * n ^ 2 + 2 * n : ℕ) : ℝ) := by
    rw [six_choose_three_add_two]
  have c3 : ((6 * n.choose 3 + 3 * n ^ 2 : ℕ) : ℝ) = ((n ^ 3 + 2 * n : ℕ) : ℝ) := by
    rw [six_choose_three]
  have c2 : ((2 * n.choose 2 + n : ℕ) : ℝ) = ((n ^ 2 : ℕ) : ℝ) := by rw [two_choose_two]
  have hstdR : ((n + 2).choose 3 + n.choose 3 + finrank ℝ (stdT n) : ℝ) = (n : ℝ) ^ 3 := by
    exact_mod_cast hstd
  push_cast at c3a c3 c2
  refine ⟨finrank_symT, finrank_altT, ?_, ?_, finrank_range_dm, finrank_symT_orth⟩
  · linear_combination hstdR - (1 / 6 : ℝ) * c3a - (1 / 6 : ℝ) * c3
  · rw [show (finrank ℝ (LinearMap.range (dm (n := n) s12)) : ℝ) = n * (n.choose 2 : ℝ) by
      exact_mod_cast finrank_range_dm]
    linear_combination ((n : ℝ) / 2) * c2 - (1 / 6 : ℝ) * c3

end OAG
