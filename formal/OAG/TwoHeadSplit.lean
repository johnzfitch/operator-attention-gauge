/-
The claims of Example 3.9 (multi-head mixtures) of "When is operator-valued attention more than
scalar attention?" about direct sums and nearby weights. All layers are on three causal tokens
with the first token as root (the text's tokens 1, 2, 3 are `0, 1, 2` here).

Heads of rank one (`RankOne`): the loop on the edge `2 → 3` is `diag(1, 12)`, the layer is not
one scalar attention for any weights and gauges, and it is a direct sum of two scalar
attentions, one on each coordinate line, with the weights of the two heads.

Two heads of full width (`OAG/TwoHead.lean` has the edge matrices and the loop): the loop is
the transported root loop of Proposition 3.6; the layer is not a direct sum of real scalar
attentions, nor of two nonzero real layers; on `ℂ ≅ ℝ²` it is complex scalar attention with the
weights `α¹ + α² i` and the loop `-5 + 5 i`; its complexification is a direct sum of two complex
scalar attentions. The statements that the layer is not scalar attention and not a direct sum of
real scalar attentions persist for all nearby weights (`fullWidth_nearby`), and there are
strictly positive weights with rows that sum to one for which they hold
(`fullWidth_positive_weights`).
-/
import OAG.MatrixLayer
import OAG.TwoHead

namespace OAG

open Matrix Module

/-! ### Heads of rank one -/

namespace RankOne

/-- The causal routing on three tokens. -/
abbrev causal (j i : Fin 3) : Prop := j ≤ i

/-- The weights of the head `diag(0, 1)`: `(3/4, 1/4)` at token 2 and `(1/6, 2/3, 1/6)` at
token 3; the first token sees only itself. -/
noncomputable def wSecond : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 3/4, 1/4, 0; 1/6, 2/3, 1/6]

/-- The edge maps `α¹ diag(1, 0) + α² diag(0, 1)`, with uniform weights `α¹`. -/
noncomputable def E (i j : Fin 3) : Matrix (Fin 2) (Fin 2) ℝ :=
  TwoHead.wUni i j • !![1, 0; 0, 0] + wSecond i j • !![0, 0; 0, 1]

theorem E_eq (i j : Fin 3) : E i j = diagonal ![TwoHead.wUni i j, wSecond i j] := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [E]

/-- The rows of both heads sum to one. -/
theorem rows : (∀ i, ∑ j, TwoHead.wUni i j = 1) ∧ ∀ i, ∑ j, wSecond i j = 1 := by
  constructor <;> intro i <;> fin_cases i <;>
    norm_num [Fin.sum_univ_three, TwoHead.wUni, wSecond]

theorem wUni_ne {i j : Fin 3} (h : causal j i) : TwoHead.wUni i j ≠ 0 := by
  rw [TwoHead.wUni, ite_eq_left h]
  have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
  positivity

theorem wSecond_ne {i j : Fin 3} (h : causal j i) : wSecond i j ≠ 0 := by
  revert h
  fin_cases i <;> fin_cases j <;> simp [wSecond]

theorem det_E_ne_zero (i j : Fin 3) (h : causal j i) : (E i j).det ≠ 0 := by
  rw [E_eq, det_diagonal, Fin.prod_univ_two]
  exact mul_ne_zero (wUni_ne h) (wSecond_ne h)

/-- The transported loop on the edge `2 → 3` is `diag(1, 12)`. -/
theorem loop_value : matLoop E 0 2 1 = diagonal ![1, 12] := by
  have hinv : ∀ i j, causal j i →
      (E i j)⁻¹ = diagonal ![(TwoHead.wUni i j)⁻¹, (wSecond i j)⁻¹] := by
    intro i j h
    apply inv_eq_right_inv
    rw [E_eq, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    fin_cases a
    · exact mul_inv_cancel₀ (wUni_ne h)
    · exact mul_inv_cancel₀ (wSecond_ne h)
  rw [matLoop, hinv 2 0 (by decide), hinv 1 1 (by decide), E_eq, E_eq, diagonal_mul_diagonal,
    diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext a
  fin_cases a <;> norm_num [TwoHead.wUni, wSecond]

/-- **Example 3.9**, heads of rank one: the layer is not one scalar attention, for any real
weights and any query and key gauges. -/
theorem not_scalar_attention :
    ¬ ∃ (β : Fin 3 → Fin 3 → ℝ) (CQ CK : Fin 3 → (Matrix (Fin 2) (Fin 2) ℝ)ˣ),
      ∀ i j, causal j i → E i j = β i j • ((CQ i).val * ((CK j)⁻¹).val) := by
  rintro ⟨β, Q, C, h⟩
  have hβ : ∀ i j, causal j i → β i j ≠ 0 := by
    intro i j hji h0
    apply det_E_ne_zero i j hji
    rw [h i j hji, h0, zero_smul, det_zero]
  have hinv : ∀ i j, causal j i → (E i j)⁻¹ = (β i j)⁻¹ • ((C j).val * ((Q i)⁻¹).val) := by
    intro i j hji
    apply inv_eq_right_inv
    rw [h i j hji, smul_mul_smul_comm, mul_inv_cancel₀ (hβ i j hji), one_smul,
      Matrix.mul_assoc, ← Matrix.mul_assoc ((C j)⁻¹).val, Units.inv_mul, Matrix.one_mul,
      Units.mul_inv]
  have key : ∃ c : ℝ, matLoop E 0 2 1 = c • 1 := by
    refine ⟨(β 2 0)⁻¹ * β 2 1 * (β 1 1)⁻¹ * β 1 0, ?_⟩
    rw [matLoop, hinv 2 0 (by decide), hinv 1 1 (by decide), h 2 1 (by decide),
      h 1 0 (by decide)]
    simp only [smul_mul_smul_comm]
    congr 1
    have h1 : (C 0).val * ((Q 2)⁻¹).val * ((Q 2).val * ((C 1)⁻¹).val) *
        ((C 1).val * ((Q 1)⁻¹).val) * ((Q 1).val * ((C 0)⁻¹).val) =
        ((C 0 * (Q 2)⁻¹ * (Q 2 * (C 1)⁻¹) * (C 1 * (Q 1)⁻¹) * (Q 1 * (C 0)⁻¹) :
          (Matrix (Fin 2) (Fin 2) ℝ)ˣ) : Matrix (Fin 2) (Fin 2) ℝ) := by
      simp only [Units.val_mul]
    rw [h1]
    have h2 : C 0 * (Q 2)⁻¹ * (Q 2 * (C 1)⁻¹) * (C 1 * (Q 1)⁻¹) * (Q 1 * (C 0)⁻¹) = 1 := by
      group
    rw [h2, Units.val_one]
  obtain ⟨c, hc⟩ := key
  rw [loop_value] at hc
  have h0 := congrFun (congrFun hc 0) 0
  have h1 := congrFun (congrFun hc 1) 1
  simp at h0 h1
  linarith

/-- **Example 3.9**, heads of rank one: the layer is a direct sum of two scalar attentions, one
on each coordinate line, with the weights of the two heads. -/
theorem directSum :
    IsDirectSumOn causal (matEdge E) (fun a : Fin 2 => ℝ ∙ Pi.basisFun ℝ (Fin 2) a) ∧
      IsScalarSum causal (matEdge E) ∧
      ∀ i j (x : Fin 2 → ℝ),
        E i j *ᵥ x = ![TwoHead.wUni i j * x 0, wSecond i j * x 1] := by
  have h3 : ∀ i j (x : Fin 2 → ℝ),
      E i j *ᵥ x = ![TwoHead.wUni i j * x 0, wSecond i j * x 1] := by
    intro i j x
    rw [E_eq]
    funext a
    rw [mulVec_diagonal]
    fin_cases a <;> rfl
  have h := isDirectSumOn_of_bases (routed := causal) (T := matEdge E) (WQ := fun _ => Fin 2 → ℝ)
    (WK := fun _ => Fin 2 → ℝ) (Pi.basisFun ℝ (Fin 2))
    (fun _ => Pi.basisFun ℝ (Fin 2)) (fun _ => Pi.basisFun ℝ (Fin 2))
    (fun i j a => ![TwoHead.wUni i j, wSecond i j] a) (fun i j _ a => by
      change E i j *ᵥ _ = _
      rw [h3]
      funext b
      fin_cases a <;> fin_cases b <;> simp)
  exact ⟨h, isScalarSum_of_lines
    (fun a => finrank_span_singleton ((Pi.basisFun ℝ (Fin 2)).ne_zero a)) h, h3⟩

end RankOne

/-! ### Two heads of full width -/

namespace TwoHead

/-- The causal routing on three tokens. -/
abbrev causal (j i : Fin 3) : Prop := j ≤ i

/-- The six edge maps are invertible. -/
theorem det_E_ne_zero (i j : Fin 3) (h : causal j i) : (E i j).det ≠ 0 := by
  revert h
  fin_cases i <;> fin_cases j <;> intro h <;>
    first
    | exact absurd h (by decide)
    | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, E_00, E_10, E_11, E_20, E_21, E_22,
        det_fin_two_of]
       norm_num)

/-- The loop on `2 → 3` through the first token, as the transported root loop of
Proposition 3.6: `-5 I + 5 Ω`. -/
theorem matLoop_value : matLoop E 0 2 1 = !![-5, -5; 5, -5] := by
  have h11 : (E 1 1)⁻¹ = !![2, 0; 0, 2] := by
    rw [E_11]; apply Matrix.inv_eq_right_inv
    ext a b; fin_cases a <;> fin_cases b <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have h20 : (E 2 0)⁻¹ = !![3, 0; 0, 3] := by
    rw [E_20]; apply Matrix.inv_eq_right_inv
    ext a b; fin_cases a <;> fin_cases b <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  rw [matLoop, h11, h20, E_21, E_10]
  ext a b; fin_cases a <;> fin_cases b <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- The rotation has no real eigenvector. -/
theorem Jm_no_eigenvector (v : Fin 2 → ℝ) (hv : v ≠ 0) (c : ℝ) : Jm *ᵥ v ≠ c • v :=
  no_eigenvector_of_disc (by simp [Jm, trace_fin_two, det_fin_two]) v hv c

/-- **Example 3.9**, heads of full width: the layer is not a direct sum of two nonzero real
layers, not a direct sum of real scalar attentions, and not scalar attention for any real
weights (zero included) and gauges. -/
theorem fullWidth_not_split :
    ¬ IsSumOfTwo causal (matEdge E) ∧ ¬ IsScalarSum causal (matEdge E) ∧
      ¬ ∃ (β : Fin 3 → Fin 3 → ℝ) (CQ CK : Fin 3 → (Matrix (Fin 2) (Fin 2) ℝ)ˣ),
        ∀ i j, causal j i → E i j = β i j • ((CQ i).val * ((CK j)⁻¹).val) := by
  refine not_split_of_disc (fun t => le_refl t) (fun i => Fin.zero_le i) det_E_ne_zero
    (i := 2) (j := 1) (by decide) ?_
  rw [matLoop_value, trace_fin_two, det_fin_two]
  norm_num

/-- The edge maps for arbitrary weights `w` of the two heads, `w 0 i j • I + w 1 i j • Ω`. -/
noncomputable def edgeW (w : Fin 2 → Fin 3 → Fin 3 → ℝ) (i j : Fin 3) :
    Matrix (Fin 2) (Fin 2) ℝ := w 0 i j • 1 + w 1 i j • Jm

/-- The weights of the example. -/
noncomputable def w₀ : Fin 2 → Fin 3 → Fin 3 → ℝ := ![wUni, wPrev]

theorem edgeW_w₀ : edgeW w₀ = E := rfl

/-- The identification `ℂ ≅ ℝ²`, `x + y i ↦ (x, y)`. -/
noncomputable def cEquiv : ℂ ≃ₗ[ℝ] (Fin 2 → ℝ) := Complex.basisOneI.equivFun

theorem cEquiv_apply (z : ℂ) : cEquiv z = ![z.re, z.im] := by
  funext a
  rw [cEquiv, Basis.equivFun_apply, Complex.coe_basisOneI_repr]

/-- **Example 3.9**: on `ℂ ≅ ℝ²` the edge map of the two heads is multiplication by the complex
weight `w¹ + w² i`, for any weights. -/
theorem edgeW_complex (w : Fin 2 → Fin 3 → Fin 3 → ℝ) (i j : Fin 3) (z : ℂ) :
    edgeW w i j *ᵥ cEquiv z = cEquiv (((w 0 i j : ℂ) + w 1 i j * Complex.I) * z) := by
  rw [cEquiv_apply, cEquiv_apply]
  funext a
  fin_cases a <;>
    simp [edgeW, Jm, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply] <;> ring

/-- So the layer is complex scalar attention, `Σ_j (α¹_ij + α²_ij i) z_j`. -/
theorem layer_complex (w : Fin 2 → Fin 3 → Fin 3 → ℝ) (i : Fin 3) (z : Fin 3 → ℂ) :
    ∑ j, edgeW w i j *ᵥ cEquiv (z j) =
      cEquiv (∑ j, ((w 0 i j : ℂ) + w 1 i j * Complex.I) * z j) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => edgeW_complex w i j (z j)

/-- **Example 3.9**: the loop is multiplication by `-5 + 5 i`. -/
theorem loop_complex (z : ℂ) :
    matLoop E 0 2 1 *ᵥ cEquiv z = cEquiv ((-5 + 5 * Complex.I) * z) := by
  rw [matLoop_value, cEquiv_apply, cEquiv_apply]
  funext a
  fin_cases a <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- The eigenvectors `(1, -i)` and `(1, i)` of the rotation, as a basis of `ℂ²`. -/
noncomputable def rotBasis : Basis (Fin 2) ℂ (Fin 2 → ℂ) :=
  (Pi.basisFun ℂ (Fin 2)).map (LinearMap.equivOfDetNeZero
    (toLin' !![1, 1; -Complex.I, Complex.I]) (by
      rw [LinearMap.det_toLin', det_fin_two_of]
      simp [← two_mul]))

theorem rotBasis_apply : rotBasis 0 = ![1, -Complex.I] ∧ rotBasis 1 = ![1, Complex.I] := by
  have h : ∀ a, rotBasis a = !![1, 1; -Complex.I, Complex.I] *ᵥ Pi.basisFun ℂ (Fin 2) a :=
    fun a => rfl
  constructor <;> rw [h] <;> funext b <;> fin_cases b <;> simp

/-- **Example 3.9**: after complexification the layer of the two heads is a direct sum of two
complex scalar attentions, for any weights. -/
theorem fullWidth_complex (w : Fin 2 → Fin 3 → Fin 3 → ℝ) :
    IsScalarSum causal (complexify (matEdge (edgeW w))) := by
  refine isScalarSum_complexify rotBasis
    (fun i j => ![w 0 i j + w 1 i j * Complex.I, w 0 i j - w 1 i j * Complex.I])
    fun i j _ a => ?_
  fin_cases a
  · change _ *ᵥ rotBasis 0 = _ • rotBasis 0
    rw [rotBasis_apply.1]
    funext b
    fin_cases b <;> simp [edgeW, Jm, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.one_apply] <;> ring_nf <;> simp <;> ring
  · change _ *ᵥ rotBasis 1 = _ • rotBasis 1
    rw [rotBasis_apply.2]
    funext b
    fin_cases b <;> simp [edgeW, Jm, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.one_apply] <;> ring_nf <;> simp <;> ring

theorem continuous_edgeW (i j : Fin 3) : Continuous fun w => edgeW w i j := by
  have h : ∀ h : Fin 2, Continuous fun w : Fin 2 → Fin 3 → Fin 3 → ℝ => w h i j := fun h =>
    (continuous_apply j).comp ((continuous_apply i).comp (continuous_apply h))
  exact ((h 0).smul continuous_const).add ((h 1).smul continuous_const)

/-- **Example 3.9**, nearby weights: for all weights close to the given ones the six edge maps
are invertible, and the layer is not a direct sum of two nonzero real layers, not a direct sum
of real scalar attentions, and not scalar attention for any real weights and gauges. (It is
complex scalar attention for all weights, by `layer_complex`.) -/
theorem fullWidth_nearby :
    ∀ᶠ w in nhds w₀, (∀ i j, causal j i → (edgeW w i j).det ≠ 0) ∧
      ¬ IsSumOfTwo causal (matEdge (edgeW w)) ∧ ¬ IsScalarSum causal (matEdge (edgeW w)) ∧
      ¬ ∃ (β : Fin 3 → Fin 3 → ℝ) (CQ CK : Fin 3 → (Matrix (Fin 2) (Fin 2) ℝ)ˣ),
        ∀ i j, causal j i → edgeW w i j = β i j • ((CQ i).val * ((CK j)⁻¹).val) := by
  have hc : ∀ i j, ContinuousAt (fun w => edgeW w i j) w₀ := fun i j =>
    (continuous_edgeW i j).continuousAt
  have hE : ∀ i j, causal j i → (edgeW w₀ i j).det ≠ 0 := det_E_ne_zero
  have hl : ContinuousAt (fun w => matLoop (edgeW w) 0 2 1) w₀ :=
    continuousAt_matLoop hc 0 2 1 (hE 2 0 (by decide)) (hE 1 1 (by decide))
  have hd : ContinuousAt (fun w => (matLoop (edgeW w) 0 2 1).trace ^ 2 -
      4 * (matLoop (edgeW w) 0 2 1).det) w₀ :=
    ((ContinuousAt.comp (g := Matrix.trace) (continuous_id.matrix_trace.continuousAt) hl).pow
      2).sub (continuousAt_const.mul
        (ContinuousAt.comp (g := Matrix.det) (continuous_id.matrix_det.continuousAt) hl))
  have h0 : (matLoop (edgeW w₀) 0 2 1).trace ^ 2 - 4 * (matLoop (edgeW w₀) 0 2 1).det < 0 := by
    rw [edgeW_w₀, matLoop_value, trace_fin_two, det_fin_two]
    norm_num
  filter_upwards [eventually_det_ne_zero hc hE, hd.eventually_lt continuousAt_const h0]
    with w h1 h2
  exact ⟨h1, not_split_of_disc (fun t => le_refl t) (fun i => Fin.zero_le i) h1
    (i := 2) (j := 1) (by decide) h2⟩

/-- **Example 3.9**, last clause: the conclusion does not rest on the zero weights of the
previous-token head. There are weights that are positive on every routed edge, zero elsewhere,
with rows that sum to one, for which the same holds. -/
theorem fullWidth_positive_weights :
    ∃ w : Fin 2 → Fin 3 → Fin 3 → ℝ, (∀ h i j, causal j i → 0 < w h i j) ∧
      (∀ h i j, ¬ causal j i → w h i j = 0) ∧ (∀ h i, ∑ j, w h i j = 1) ∧
      (∀ i j, causal j i → (edgeW w i j).det ≠ 0) ∧
      ¬ IsSumOfTwo causal (matEdge (edgeW w)) ∧ ¬ IsScalarSum causal (matEdge (edgeW w)) ∧
      ¬ ∃ (β : Fin 3 → Fin 3 → ℝ) (CQ CK : Fin 3 → (Matrix (Fin 2) (Fin 2) ℝ)ˣ),
        ∀ i j, causal j i → edgeW w i j = β i j • ((CQ i).val * ((CK j)⁻¹).val) := by
  let g : ℝ → Fin 2 → Fin 3 → Fin 3 → ℝ := fun t h i j => (1 - t) * w₀ h i j + t * wUni i j
  have hg0 : g 0 = w₀ := by funext h i j; simp [g]
  have hg : ContinuousAt g 0 := by
    refine Continuous.continuousAt ?_
    refine continuous_pi fun h => continuous_pi fun i => continuous_pi fun j => ?_
    exact ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  have h1 := hg.eventually (hg0 ▸ fullWidth_nearby)
  obtain ⟨t, ht, ht0, ht1⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
  have hpos : ∀ i j, causal j i → 0 < wUni i j := by
    intro i j h
    rw [wUni, ite_eq_left h]; positivity
  have hprev : ∀ i j, 0 ≤ wPrev i j := by
    intro i j; rw [wPrev]; split_ifs <;> norm_num
  have hzero : ∀ i j, ¬ causal j i → wPrev i j = 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [wPrev]
  have hu : ∀ i, ∑ j, wUni i j = 1 := RankOne.rows.1
  have hw : ∀ h i, ∑ j, w₀ h i j = 1 := by
    intro h i
    fin_cases h
    · exact hu i
    · change ∑ j, wPrev i j = 1
      rw [Fin.sum_univ_three]
      fin_cases i <;> simp [wPrev]
  refine ⟨g t, fun h i j hji => ?_, fun h i j hji => ?_, fun h i => ?_, ht⟩
  · have h2 : 0 ≤ w₀ h i j := by
      fin_cases h
      · exact (hpos i j hji).le
      · exact hprev i j
    have := mul_nonneg (sub_pos.mpr ht1).le h2
    have := mul_pos ht0 (hpos i j hji)
    change 0 < (1 - t) * w₀ h i j + t * wUni i j
    linarith
  · have h2 : w₀ h i j = 0 := by
      fin_cases h
      · exact ite_eq_right hji
      · exact hzero i j hji
    have h3 : wUni i j = 0 := ite_eq_right hji
    change (1 - t) * w₀ h i j + t * wUni i j = 0
    rw [h2, h3]; ring
  · change ∑ j, ((1 - t) * w₀ h i j + t * wUni i j) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw, hu]; ring

end TwoHead

end OAG
