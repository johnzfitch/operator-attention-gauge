/-
The conclusion of Example 3.10 (three heads on four tokens) of "When is operator-valued
attention more than scalar attention?".

`OAG/ThreeHead.lean` has the ten edge matrices `E i j`, the matrices `Hh i j` and the
determinants of their commutators. Here the matrices `Hh i j` are identified with the
transported root loops of Proposition 3.6 (`Hh_eq_nfLoop`), and Corollary 3.7 gives that the
layer is not a direct sum of real or complex scalar attentions, nor of any two nonzero layers,
in any query and key gauge (`threeHead_not_split`). `threeHead_nearby` states the same, with
the invertibility of the ten edge maps and the commutator determinants, for all weights in a
neighborhood of the given ones, in the space of all `3 × 4 × 4` arrays of real numbers. The
neighborhood contains the arrays with positive entries and rows that sum to one that are close
enough, so the conclusion does not depend on the zero weights of the example.
-/
import OAG.MatrixLayer
import OAG.ThreeHead

namespace OAG.ThreeHead

open Matrix Module

/-- The causal routing on four tokens: `j` is routed to `i` when `j ≤ i`. -/
abbrev causal (j i : Fin 4) : Prop := j ≤ i

/-- The matrices of `OAG/ThreeHead.lean` are the transported loops of the matrix family. -/
theorem Hh_eq_matLoop (i j : Fin 4) : Hh i j = matLoop E 0 i j := rfl

/-- The matrices `Ĥ_ij` of Example 3.10 are the transported root loops of Proposition 3.6, for
every family of isomorphisms that agrees with the ten edge maps; such a family exists. -/
theorem Hh_eq_nfLoop :
    (∃ T : Fin 4 → Fin 4 → (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ), ∀ i j, causal j i →
      (T i j : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) = toLin' (E i j)) ∧
    ∀ T : Fin 4 → Fin 4 → (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ),
      (∀ i j, causal j i → (T i j : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) = toLin' (E i j)) →
        ∀ i j, causal j i →
          (nfLoop (WQ := fun _ => Fin 2 → ℝ) (WK := fun _ => Fin 2 → ℝ) T 0 i j :
            (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) = toLin' (Hh i j) :=
  ⟨exists_equiv_matrix det_E_ne_zero, fun T hT _ _ h =>
    nfLoop_matrix (fun t => le_refl t) (fun i => Fin.zero_le i) det_E_ne_zero T hT h⟩

/-- **Example 3.10**, conclusion: the three loops have no common invariant subspace over `ℂ`
other than `0` and `ℂ²`, and in no query and key gauge is the layer a direct sum of two nonzero
layers or a direct sum of scalar attentions, over `ℝ` or over `ℂ`. -/
theorem threeHead_not_split :
    (∀ S : Submodule ℂ (Fin 2 → ℂ), (∀ i j, causal j i → ∀ x ∈ S,
      (Hh i j).map ((↑) : ℝ → ℂ) *ᵥ x ∈ S) → S = ⊥ ∨ S = ⊤) ∧
      ¬ IsSumOfTwo causal (matEdge E) ∧ ¬ IsSumOfTwo causal (complexify (matEdge E)) ∧
      ¬ IsScalarSum causal (matEdge E) ∧ ¬ IsScalarSum causal (complexify (matEdge E)) :=
  not_split_matrix (fun t => le_refl t) (fun i => Fin.zero_le i) det_E_ne_zero
    (i := 2) (j := 1) (i' := 3) (j' := 1) (by decide) (by decide) (by
      have := det_comm_Hh.1
      rw [Hh_eq_matLoop, Hh_eq_matLoop] at this
      rw [this]; norm_num)

/-- The edge maps for arbitrary weights `w` of the three heads. -/
noncomputable def edgeW (w : Fin 3 → Fin 4 → Fin 4 → ℝ) (i j : Fin 4) :
    Matrix (Fin 2) (Fin 2) ℝ := w 0 i j • 1 + w 1 i j • Om + w 2 i j • Dm

/-- The weights of Example 3.10. -/
noncomputable def w₀ : Fin 3 → Fin 4 → Fin 4 → ℝ := ![fun i _ => 1 / ((i : ℝ) + 1), p, f]

theorem edgeW_w₀ : edgeW w₀ = E := rfl

theorem continuous_edgeW (i j : Fin 4) : Continuous fun w => edgeW w i j := by
  have h : ∀ h : Fin 3, Continuous fun w : Fin 3 → Fin 4 → Fin 4 → ℝ => w h i j := fun h =>
    (continuous_apply j).comp ((continuous_apply i).comp (continuous_apply h))
  exact ((h 0).smul continuous_const).add ((h 1).smul continuous_const) |>.add
    ((h 2).smul continuous_const)

/-- **Example 3.10**, nearby weights: for all weights close to the given ones the ten edge maps
are invertible, no two of the three loops have a common eigenvector over `ℂ`, and the layer is
not a direct sum of two nonzero layers or of scalar attentions, over `ℝ` or over `ℂ`, in any
query and key gauge. -/
theorem threeHead_nearby :
    ∀ᶠ w in nhds w₀, (∀ i j, causal j i → (edgeW w i j).det ≠ 0) ∧
      (∀ a b : Fin 4 × Fin 4, a ∈ [(2, 1), (3, 1), (3, 2)] → b ∈ [(2, 1), (3, 1), (3, 2)] →
        a ≠ b → ¬ ∃ (v : Fin 2 → ℂ) (s t : ℂ), v ≠ 0 ∧
          (matLoop (edgeW w) 0 a.1 a.2).map ((↑) : ℝ → ℂ) *ᵥ v = s • v ∧
          (matLoop (edgeW w) 0 b.1 b.2).map ((↑) : ℝ → ℂ) *ᵥ v = t • v) ∧
      ¬ IsSumOfTwo causal (matEdge (edgeW w)) ∧
      ¬ IsSumOfTwo causal (complexify (matEdge (edgeW w))) ∧
      ¬ IsScalarSum causal (matEdge (edgeW w)) ∧
      ¬ IsScalarSum causal (complexify (matEdge (edgeW w))) := by
  have hc : ∀ i j, ContinuousAt (fun w => edgeW w i j) w₀ := fun i j =>
    (continuous_edgeW i j).continuousAt
  have hE : ∀ i j, causal j i → (edgeW w₀ i j).det ≠ 0 := det_E_ne_zero
  have hl : ∀ i j, causal j i → ContinuousAt (fun w => matLoop (edgeW w) 0 i j) w₀ :=
    fun i j _ => continuousAt_matLoop hc 0 i j (hE i 0 (Fin.zero_le i)) (hE j j le_rfl)
  have hcomm : ∀ i j i' j', causal j i → causal j' i' →
      (Hh i j * Hh i' j' - Hh i' j' * Hh i j).det ≠ 0 →
      ∀ᶠ w in nhds w₀, (matLoop (edgeW w) 0 i j * matLoop (edgeW w) 0 i' j' -
        matLoop (edgeW w) 0 i' j' * matLoop (edgeW w) 0 i j).det ≠ 0 := by
    intro i j i' j' h h' h0
    have hd : ContinuousAt (fun w => (matLoop (edgeW w) 0 i j * matLoop (edgeW w) 0 i' j' -
        matLoop (edgeW w) 0 i' j' * matLoop (edgeW w) 0 i j).det) w₀ :=
      ContinuousAt.comp (g := Matrix.det) (continuous_id.matrix_det.continuousAt)
        (((hl i j h).mul (hl i' j' h')).sub ((hl i' j' h').mul (hl i j h)))
    exact hd.eventually_ne h0
  obtain ⟨d1, d2, d3⟩ := det_comm_Hh
  filter_upwards [eventually_det_ne_zero hc hE,
    hcomm 2 1 3 1 (by decide) (by decide) (by rw [d1]; norm_num),
    hcomm 2 1 3 2 (by decide) (by decide) (by rw [d2]; norm_num),
    hcomm 3 1 3 2 (by decide) (by decide) (by rw [d3]; norm_num)] with w h1 h2 h3 h4
  refine ⟨h1, ?_, (not_split_matrix (fun t => le_refl t) (fun i => Fin.zero_le i) h1
    (i := 2) (j := 1) (i' := 3) (j' := 1) (by decide) (by decide) h2).2⟩
  have hsymm : ∀ {A B : Matrix (Fin 2) (Fin 2) ℝ}, (A * B - B * A).det ≠ 0 →
      (B * A - A * B).det ≠ 0 := by
    intro A B h
    rwa [← neg_sub, det_neg, Fintype.card_fin, neg_one_sq, one_mul]
  intro a b ha hb hab
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact absurd rfl hab
  · exact no_common_eigenvector _ _ h2
  · exact no_common_eigenvector _ _ h3
  · exact no_common_eigenvector _ _ (hsymm h2)
  · exact absurd rfl hab
  · exact no_common_eigenvector _ _ h4
  · exact no_common_eigenvector _ _ (hsymm h3)
  · exact no_common_eigenvector _ _ (hsymm h4)
  · exact absurd rfl hab

end OAG.ThreeHead
