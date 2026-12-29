/-
Sections 4 and 5 of "When is operator-valued attention more than scalar attention?":
single-fiber triangle curvature, the covariant cochain, the degenerate transported-key
cochain, vertex gauges and the left-only context factor.

Fibers `W i` are modules over a commutative ring `K`; an edge family is
`T i j : W j →ₗ[K] W i` (the map `T_{i←j}` of the note). Nothing here assumes
invertibility unless a statement says so.
-/
import Mathlib

namespace OAG

open LinearMap

variable {K : Type*} [CommRing K] {ι : Type*}
variable {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]

/-- Path curvature `F_{ijk} = T_{i←k} - T_{i←j} T_{j←k}` (Definition 4.1). -/
def pathCurv (T : ∀ i j, W j →ₗ[K] W i) (i j k : ι) : W k →ₗ[K] W i :=
  T i k - (T i j) ∘ₗ (T j k)

/-- A family is flat on the triple `(i, j, k)`. -/
def FlatAt (T : ∀ i j, W j →ₗ[K] W i) (i j k : ι) : Prop := pathCurv T i j k = 0

/-- Transported-difference cochain `d_{ij} = T_{i←j} u_j - u_i` (Definition 4.1). -/
def cochain (T : ∀ i j, W j →ₗ[K] W i) (u : ∀ i, W i) (i j : ι) : W i :=
  T i j (u j) - u i

/-- Triangle residual `ρ_{ijk} = d_{ik} - d_{ij} - T_{i←j} d_{jk}` (Definition 4.1). -/
def residual (T : ∀ i j, W j →ₗ[K] W i) (u : ∀ i, W i) (i j k : ι) : W i :=
  cochain T u i k - cochain T u i j - T i j (cochain T u j k)

/-- **Lemma 4.2.** The covariant triangle residual is curvature on a payload:
`ρ_{ijk} = F_{ijk} u_k`, for arbitrary linear edge maps. -/
theorem residual_eq_pathCurv (T : ∀ i j, W j →ₗ[K] W i) (u : ∀ i, W i) (i j k : ι) :
    residual T u i j k = pathCurv T i j k (u k) := by
  simp only [residual, cochain, pathCurv, LinearMap.sub_apply, LinearMap.comp_apply,
    map_sub]
  abel

/-- **Lemma 4.2**, second clause: the residual vanishes for every vertex field iff the
curvature vanishes. No invertibility is used. -/
theorem residual_zero_iff (T : ∀ i j, W j →ₗ[K] W i) (i j k : ι) :
    (∀ u : ∀ t, W t, residual T u i j k = 0) ↔ FlatAt T i j k := by
  classical
  constructor
  · intro h
    ext x
    have := h (Pi.single k x)
    rw [residual_eq_pathCurv] at this
    simpa using this
  · intro h u
    have h' : pathCurv T i j k = 0 := h
    rw [residual_eq_pathCurv, h']
    rfl

/-- **Lemma 4.2**, third clause: a factorable family `T_{i←j} = C_i C_j^{-1}` is flat. -/
theorem flat_of_factor {W₀ : Type*} [AddCommGroup W₀] [Module K W₀]
    (C : ∀ i, W₀ ≃ₗ[K] W i) (T : ∀ i j, W j →ₗ[K] W i)
    (hT : ∀ i j, T i j = (C i : W₀ →ₗ[K] W i) ∘ₗ ((C j).symm : W j →ₗ[K] W₀))
    (i j k : ι) : FlatAt T i j k := by
  ext x
  simp [pathCurv, hT]

/-- Holonomy form of the curvature: if the direct edge is invertible,
`F_{ijk} = (I - H_{ijk}) T_{i←k}` with `H_{ijk} = T_{i←j} T_{j←k} T_{i←k}^{-1}`. -/
theorem pathCurv_eq_holonomy (T : ∀ i j, W j →ₗ[K] W i) (i j k : ι)
    (e : W k ≃ₗ[K] W i) (he : T i k = e) :
    pathCurv T i j k =
      (LinearMap.id - (T i j ∘ₗ T j k ∘ₗ (e.symm : W i →ₗ[K] W k))) ∘ₗ (e : W k →ₗ[K] W i) := by
  ext x
  simp [pathCurv, he]

/-- With an invertible direct edge, flatness is trivial holonomy. -/
theorem flat_iff_holonomy (T : ∀ i j, W j →ₗ[K] W i) (i j k : ι)
    (e : W k ≃ₗ[K] W i) (he : T i k = e) :
    FlatAt T i j k ↔ T i j ∘ₗ T j k ∘ₗ (e.symm : W i →ₗ[K] W k) = LinearMap.id := by
  constructor
  · intro h
    ext y
    have := congrArg (fun f => f (e.symm y)) h
    simp [pathCurv, he] at this
    simpa using (sub_eq_zero.mp this).symm
  · intro h
    ext x
    have := congrArg (fun f => f (e x)) h
    simp at this
    simp [pathCurv, he, this]

/-- **Remark 4.10.** The transported-key cochain is degenerate:
with `σ_{ij} = T_{i←j} σ_j`, its triangle residual is `F_{ijk} σ_k - σ_{ij}`. -/
theorem keyResidual_eq (T : ∀ i j, W j →ₗ[K] W i) (σ : ∀ i, W i) (i j k : ι) :
    (T i k (σ k) - T i j (σ j) - T i j (T j k (σ k))) = pathCurv T i j k (σ k) - T i j (σ j) := by
  simp only [pathCurv, LinearMap.sub_apply, LinearMap.comp_apply]
  abel

/-- **Remark 4.10**, consequence: on a flat triangle the key residual is `-σ_{ij}`. -/
theorem keyResidual_flat (T : ∀ i j, W j →ₗ[K] W i) (σ : ∀ i, W i) (i j k : ι)
    (h : FlatAt T i j k) :
    (T i k (σ k) - T i j (σ j) - T i j (T j k (σ k))) = - T i j (σ j) := by
  have h' : pathCurv T i j k = 0 := h
  rw [keyResidual_eq, h']
  simp

/-! ### Section 5: vertex gauges and the left-only factor -/

/-- The context-gauge completion `E_{i←j} = G_i B_{i←j} G_j^{-1}` (Construction 5.1). -/
def vertexGauge (B : ∀ i j, W j →ₗ[K] W i) (G : ∀ i, W i ≃ₗ[K] W i) (i j : ι) :
    W j →ₗ[K] W i :=
  (G i : W i →ₗ[K] W i) ∘ₗ B i j ∘ₗ ((G j).symm : W j →ₗ[K] W j)

/-- **Lemma 5.2.** Vertex gauges conjugate curvature: `F^E_{ijk} = G_i F^B_{ijk} G_k^{-1}`. -/
theorem pathCurv_vertexGauge (B : ∀ i j, W j →ₗ[K] W i) (G : ∀ i, W i ≃ₗ[K] W i)
    (i j k : ι) :
    pathCurv (vertexGauge B G) i j k =
      (G i : W i →ₗ[K] W i) ∘ₗ pathCurv B i j k ∘ₗ ((G k).symm : W k →ₗ[K] W k) := by
  ext x
  simp [pathCurv, vertexGauge]

/-- **Lemma 5.2**, consequence: a vertex gauge can neither create nor destroy curvature. -/
theorem flat_vertexGauge_iff (B : ∀ i j, W j →ₗ[K] W i) (G : ∀ i, W i ≃ₗ[K] W i)
    (i j k : ι) : FlatAt (vertexGauge B G) i j k ↔ FlatAt B i j k := by
  simp only [FlatAt, pathCurv_vertexGauge]
  constructor
  · intro h
    ext x
    have := congrArg (fun f => (G i).symm (f (G k x))) h
    simpa using this
  · intro h
    simp [h]

/-- **Lemma 5.2**, holonomy form: if the direct edge `B_{i←k}` is invertible then
`H^E_{ijk} = G_i H^B_{ijk} G_i^{-1}`. Here `e` stands for `B_{i←k}`; by
`vertexGauge_direct` the gauged direct edge is `G_i e G_k^{-1}`, whose inverse appears on the
left. The identity itself holds for any invertible `e`. -/
theorem holonomy_vertexGauge (B : ∀ i j, W j →ₗ[K] W i) (G : ∀ i, W i ≃ₗ[K] W i)
    (i j k : ι) (e : W k ≃ₗ[K] W i) :
    vertexGauge B G i j ∘ₗ vertexGauge B G j k ∘ₗ
        (((G k).symm.trans (e.trans (G i))).symm : W i →ₗ[K] W k) =
      (G i : W i →ₗ[K] W i) ∘ₗ (B i j ∘ₗ B j k ∘ₗ (e.symm : W i →ₗ[K] W k)) ∘ₗ
        ((G i).symm : W i →ₗ[K] W i) := by
  ext x
  simp [vertexGauge]

/-- The gauged direct edge is `G_i e G_k^{-1}`, the equivalence used above. -/
theorem vertexGauge_direct (B : ∀ i j, W j →ₗ[K] W i) (G : ∀ i, W i ≃ₗ[K] W i)
    (i k : ι) (e : W k ≃ₗ[K] W i) (he : B i k = e) :
    vertexGauge B G i k = (((G k).symm.trans (e.trans (G i))) : W k →ₗ[K] W i) := by
  ext x
  simp [vertexGauge, he]

/-- The left-only family `Ê_{i←j} = G_i B_{i←j}`. -/
def leftOnly (B : ∀ i j, W j →ₗ[K] W i) (G : ∀ i, W i →ₗ[K] W i) (i j : ι) :
    W j →ₗ[K] W i :=
  G i ∘ₗ B i j

/-- **Proposition 5.3**, general form: `F^Ê_{ijk} = G_i (B_{i←k} - B_{i←j} G_j B_{j←k})`. -/
theorem pathCurv_leftOnly (B : ∀ i j, W j →ₗ[K] W i) (G : ∀ i, W i →ₗ[K] W i)
    (i j k : ι) :
    pathCurv (leftOnly B G) i j k = G i ∘ₗ (B i k - B i j ∘ₗ G j ∘ₗ B j k) := by
  ext x
  simp [pathCurv, leftOnly]

/-- **Proposition 5.3** on a flat family: `F^Ê_{ijk} = G_i B_{i←j} (I - G_j) B_{j←k}`. -/
theorem pathCurv_leftOnly_flat (B : ∀ i j, W j →ₗ[K] W i) (G : ∀ i, W i →ₗ[K] W i)
    (i j k : ι) (h : FlatAt B i j k) :
    pathCurv (leftOnly B G) i j k = G i ∘ₗ B i j ∘ₗ (LinearMap.id - G j) ∘ₗ B j k := by
  have h' : B i k = B i j ∘ₗ B j k := sub_eq_zero.mp h
  ext x
  simp [pathCurv, leftOnly, h']

/-- **Proposition 5.3**, last clause: on a flat family with invertible `G_i`, `B_{i←j}`,
`B_{j←k}`, the left-only family is curved whenever `G_j ≠ I`. -/
theorem leftOnly_curved (B : ∀ i j, W j →ₗ[K] W i) (G : ∀ i, W i →ₗ[K] W i)
    (i j k : ι) (h : FlatAt B i j k)
    (gi : W i ≃ₗ[K] W i) (hgi : G i = gi)
    (bij : W j ≃ₗ[K] W i) (hbij : B i j = bij)
    (bjk : W k ≃ₗ[K] W j) (hbjk : B j k = bjk)
    (hG : G j ≠ LinearMap.id) : ¬ FlatAt (leftOnly B G) i j k := by
  intro hE
  apply hG
  have hc := pathCurv_leftOnly_flat B G i j k h
  have hE' : pathCurv (leftOnly B G) i j k = 0 := hE
  rw [hE'] at hc
  ext y
  have := congrArg (fun f => bij.symm (gi.symm (f (bjk.symm y)))) hc
  simp [hgi, hbij, hbjk] at this
  exact (sub_eq_zero.mp this.symm).symm

/-! ### Corollary 4.4 and the counterexamples of Remark 4.5 -/

/-- A factorable family composes to the identity around every closed path; in particular
it is reciprocal. -/
theorem factor_reciprocal {W₀ : Type*} [AddCommGroup W₀] [Module K W₀]
    (C : ∀ i, W₀ ≃ₗ[K] W i) (T : ∀ i j, W j →ₗ[K] W i)
    (hT : ∀ i j, T i j = (C i : W₀ →ₗ[K] W i) ∘ₗ ((C j).symm : W j →ₗ[K] W₀)) (i j : ι) :
    T i j ∘ₗ T j i = LinearMap.id := by
  ext x
  simp [hT]

/-- **Remark 4.5**, reciprocity cannot be dropped: on two tokens, `T_{r←j} = 2`,
`T_{j←r} = 1` (on `ℚ`) has no distinct triple, so it is vacuously flat, and it is not
factorable. -/
theorem twoVertex_not_factor :
    ¬ ∃ C : Fin 2 → (ℚ ≃ₗ[ℚ] ℚ),
      (2 : ℚ) • (LinearMap.id : ℚ →ₗ[ℚ] ℚ) = (C 0 : ℚ →ₗ[ℚ] ℚ) ∘ₗ ((C 1).symm : ℚ →ₗ[ℚ] ℚ) ∧
      (LinearMap.id : ℚ →ₗ[ℚ] ℚ) = (C 1 : ℚ →ₗ[ℚ] ℚ) ∘ₗ ((C 0).symm : ℚ →ₗ[ℚ] ℚ) := by
  rintro ⟨C, h1, h2⟩
  have e1 := congrArg (fun f => f (C 1 1)) h1
  have e2 := congrArg (fun f => f (C 0 ((C 1).symm (C 1 1)))) h2
  simp at e1 e2
  -- e1 : 2 * C 1 1 = C 0 1, e2 : C 0 1 = C 1 1
  have hne : (C 1) 1 ≠ 0 := by
    intro h0
    have := (C 1).injective (h0.trans (map_zero (C 1)).symm)
    exact one_ne_zero this
  have : (2 : ℚ) * C 1 1 = C 1 1 := by linarith
  exact hne (by linarith)

/-- **Remark 4.5**, the supply of 2-cells cannot be dropped: a reciprocal invertible family
on an unfilled 4-cycle (scalars on `ℚ`: `T_{1←0} = 2`, the other three edges `1`, and the
reversed edges their inverses) has loop product `2 ≠ 1`, so it is not factorable. -/
theorem fourCycle_not_factor :
    let t : Fin 4 → Fin 4 → ℚ := fun i j =>
      if (i, j) = (1, 0) then 2 else if (i, j) = (0, 1) then 1 / 2 else 1
    (∀ i j, (i = j + 1 ∨ j = i + 1) → t i j * t j i = 1) ∧
    t 1 0 * t 0 3 * t 3 2 * t 2 1 ≠ 1 ∧
    ¬ ∃ c : Fin 4 → ℚ, (∀ i, c i ≠ 0) ∧ ∀ i j, (i = j + 1 ∨ j = i + 1) → t i j = c i / c j := by
  intro t
  refine ⟨?_, by norm_num [t], ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [t]
  rintro ⟨c, hc, hf⟩
  have h10 := hf 1 0 (by decide)
  have h03 := hf 0 3 (by decide)
  have h32 := hf 3 2 (by decide)
  have h21 := hf 2 1 (by decide)
  have hprod : t 1 0 * t 0 3 * t 3 2 * t 2 1 = 1 := by
    rw [h10, h03, h32, h21]
    field_simp [hc 0, hc 1, hc 2, hc 3]
  norm_num [t] at hprod

/-- **Corollary 4.4.** On a complete directed graph, an invertible reciprocal family that is
flat on every ordered triple of distinct vertices factors through vertex maps from the
fiber of any vertex `r`. -/
theorem complete_graph_factor [DecidableEq ι] (T : ∀ i j, W j ≃ₗ[K] W i) (r : ι)
    (hrec : ∀ i j, i ≠ j → T j i = (T i j).symm)
    (hflat : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ((T i k : W k →ₗ[K] W i)) = (T i j : W j →ₗ[K] W i) ∘ₗ (T j k : W k →ₗ[K] W j)) :
    ∃ C : ∀ i, W r ≃ₗ[K] W i, ∀ i j, i ≠ j →
      (T i j : W j →ₗ[K] W i) = (C i : W r →ₗ[K] W i) ∘ₗ ((C j).symm : W j →ₗ[K] W r) := by
  let C : ∀ i, W r ≃ₗ[K] W i := fun i =>
    if h : i = r then h ▸ LinearEquiv.refl K (W r) else T i r
  have hCr : C r = LinearEquiv.refl K (W r) := by simp [C]
  have hCi : ∀ i, i ≠ r → C i = T i r := fun i hi => by simp [C, hi]
  refine ⟨C, fun i j hij => ?_⟩
  by_cases hi : i = r
  · subst hi
    rw [hCr, hCi j (Ne.symm hij), hrec j i (Ne.symm hij)]
    ext x; simp
  · by_cases hj : j = r
    · subst hj
      rw [hCr, hCi i hi]
      ext x; simp
    · rw [hCi i hi, hCi j hj]
      have := hflat i j r hij hj hi
      ext x
      have hx := congrArg (fun f => f ((T j r).symm x)) this
      simp at hx
      simp [hx]

end OAG
