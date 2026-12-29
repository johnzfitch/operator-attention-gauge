/-
Proposition 3.8 of "When is operator-valued attention more than scalar attention?", from the
sum over heads, and the remark on ranks that follows it.

Head `h` has weights `α h i j`, a value-output map `O h ∘ P h` with `P h : W → H h` and
`O h : H h → W`, and the effective edge map is `E i j = Σ_h α h i j • (O h ∘ P h)`. The space
`H h` stands for `ℝ^{d_h}`; any finite-dimensional space is allowed, and `headSum_real` states
the case `H h = ℝ^{d_h}` as the text has it. `catO O = [O_1 ⋯ O_N]`, `catP P` is the stacked
`P_h`, and `blockD a` is multiplication by `a h` on the summand `H h`.

`OAG/HeadWidth.lean` has the same proposition for matrices, starting from the factorization
`O D P`. Here the factorization, the invertibility of `O` and `P` and the direct sum are proved.
-/
import OAG.Classify

namespace OAG.HeadSum

open Module

section general

variable {K : Type*} [Field K] {ι N : Type*} [Fintype N] [DecidableEq N]
variable {W : Type*} [AddCommGroup W] [Module K W]
variable {H : N → Type*} [∀ h, AddCommGroup (H h)] [∀ h, Module K (H h)]

/-- The concatenated output map `[O_1 ⋯ O_N]`. -/
def catO (O : ∀ h, H h →ₗ[K] W) : (∀ h, H h) →ₗ[K] W := ∑ h, O h ∘ₗ LinearMap.proj h

/-- The stacked value map. -/
def catP (P : ∀ h, W →ₗ[K] H h) : W →ₗ[K] ∀ h, H h := LinearMap.pi P

/-- The block-scalar map `diag(a_1 I, …, a_N I)`. -/
def blockD (a : N → K) : (∀ h, H h) →ₗ[K] ∀ h, H h :=
  LinearMap.pi fun h => a h • LinearMap.proj h

omit [DecidableEq N] in
theorem catO_apply (O : ∀ h, H h →ₗ[K] W) (x : ∀ h, H h) : catO O x = ∑ h, O h (x h) := by
  simp [catO]

omit [Fintype N] [DecidableEq N] in
theorem catP_apply (P : ∀ h, W →ₗ[K] H h) (w : W) (h : N) : catP P w h = P h w := rfl

omit [Fintype N] [DecidableEq N] in
theorem blockD_apply (a : N → K) (x : ∀ h, H h) (h : N) : blockD a x h = a h • x h := rfl

/-- The effective edge maps of a multi-head layer, `E i j = Σ_h α h i j • (O h ∘ P h)`. -/
def edge (α : N → ι → ι → K) (O : ∀ h, H h →ₗ[K] W) (P : ∀ h, W →ₗ[K] H h) (i j : ι) :
    W →ₗ[K] W := ∑ h, α h i j • (O h ∘ₗ P h)

omit [DecidableEq N] in
/-- **Proposition 3.8**, the block factorization: `Σ_h α^h O_h P_h = O D P` with
`D = diag(α^1 I, …, α^N I)`. -/
theorem edge_factor (α : N → ι → ι → K) (O : ∀ h, H h →ₗ[K] W) (P : ∀ h, W →ₗ[K] H h)
    (i j : ι) : edge α O P i j = catO O ∘ₗ blockD (fun h => α h i j) ∘ₗ catP P := by
  ext w
  simp [edge, catO_apply, catP_apply, blockD_apply]

omit [DecidableEq N] in
/-- **Proposition 3.8**: when the head widths add up to the model width, `O` and `P` are
invertible as soon as one edge map is. -/
theorem bijective_of_edge [FiniteDimensional K W] [∀ h, FiniteDimensional K (H h)]
    (hd : ∑ h, finrank K (H h) = finrank K W) (α : N → ι → ι → K) (O : ∀ h, H h →ₗ[K] W)
    (P : ∀ h, W →ₗ[K] H h) {i j : ι} (hE : Function.Bijective (edge α O P i j)) :
    Function.Bijective (catO O) ∧ Function.Bijective (catP P) := by
  have hdim : finrank K (∀ h, H h) = finrank K W := by rw [Module.finrank_pi_fintype, hd]
  rw [edge_factor] at hE
  have hO : Function.Surjective (catO O) := by
    intro w
    obtain ⟨x, hx⟩ := hE.2 w
    exact ⟨_, hx⟩
  have hP : Function.Injective (catP P) := by
    intro x y hxy
    apply hE.1
    simp only [LinearMap.comp_apply, hxy]
  exact ⟨⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hO, hO⟩,
    hP, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim.symm).mp hP⟩

/-- The summand of head `h` in `⨁ H h`. -/
def headSummand (K : Type*) [Field K] {N : Type*} [DecidableEq N] (H : N → Type*)
    [∀ h, AddCommGroup (H h)] [∀ h, Module K (H h)] (h : N) : Submodule K (∀ h, H h) :=
  LinearMap.range (LinearMap.single K H h)

theorem isInternal_headSummand : DirectSum.IsInternal (headSummand K H) := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · intro h
    rw [Submodule.disjoint_def]
    rintro _ ⟨y, rfl⟩ hy
    have hle : ⨆ k, ⨆ _ : k ≠ h, headSummand K H k ≤
        LinearMap.ker (LinearMap.proj (R := K) (φ := H) h) := by
      refine iSup₂_le fun k hk => ?_
      rintro _ ⟨z, rfl⟩
      simp [Pi.single_eq_of_ne' hk]
    have h0 := hle hy
    simp only [LinearMap.mem_ker, LinearMap.proj_apply, LinearMap.single_apply,
      Pi.single_eq_same] at h0
    rw [h0, map_zero]
  · rw [eq_top_iff]
    intro x _
    rw [← Finset.univ_sum_single x]
    exact Submodule.sum_mem _ fun h _ => Submodule.mem_iSup_of_mem h ⟨x h, rfl⟩

/-- **Proposition 3.8**, the direct sum: let the head widths add up to the model width and let
one edge map be invertible. Then the constant gauges `C^Q = O`, `C^K = P⁻¹` turn every edge map
into `D i j`, that is, on the summand `H h` it is multiplication by the weight of head `h`; so
the layer is a direct sum of the `N` scalar attentions with the weights of the heads. The other
edge maps need not be invertible. -/
theorem headSum_directSum [FiniteDimensional K W] [∀ h, FiniteDimensional K (H h)]
    (hd : ∑ h, finrank K (H h) = finrank K W) (α : N → ι → ι → K) (O : ∀ h, H h →ₗ[K] W)
    (P : ∀ h, W →ₗ[K] H h) (hE : ∃ i j, Function.Bijective (edge α O P i j))
    (routed : ι → ι → Prop) :
    (∃ (CQ CK : (∀ h, H h) ≃ₗ[K] W), (CQ : (∀ h, H h) →ₗ[K] W) = catO O ∧
        (CK.symm : W →ₗ[K] ∀ h, H h) = catP P ∧
        ∀ i j x h, CQ.symm (edge α O P i j (CK x)) h = α h i j • x h) ∧
      IsDirectSumOn routed (edge α O P) (headSummand K H) ∧ IsScalarSum routed (edge α O P) := by
  obtain ⟨i₀, j₀, hE⟩ := hE
  obtain ⟨hO, hP⟩ := bijective_of_edge hd α O P hE
  let O' := LinearEquiv.ofBijective (catO O) hO
  let P' := LinearEquiv.ofBijective (catP P) hP
  have key : ∀ i j x, O'.symm (edge α O P i j (P'.symm x)) = blockD (fun h => α h i j) x := by
    intro i j x
    rw [LinearEquiv.symm_apply_eq, edge_factor]
    have : catP P (P'.symm x) = x := P'.apply_symm_apply x
    simp only [LinearMap.comp_apply, this]
    rfl
  refine ⟨⟨O', P'.symm, rfl, rfl, fun i j x h => congrFun (key i j x) h⟩,
    ⟨isInternal_headSummand, fun _ => O'.symm, fun _ => P', fun i j _ h u hu => ?_⟩, ?_⟩
  · obtain ⟨y, rfl⟩ := hu
    rw [key]
    refine ⟨α h i j • y, ?_⟩
    ext k
    by_cases hk : k = h
    · subst hk; simp [blockD_apply]
    · simp [blockD_apply, Pi.single_eq_of_ne hk]
  · let b := Pi.basis fun h => Module.finBasis K (H h)
    refine isScalarSum_of_lines (fun a => finrank_span_singleton (b.ne_zero a))
      (isDirectSumOn_of_bases b (fun _ => b.map O') (fun _ => b.map P'.symm)
        (fun i j a => α a.1 i j) fun i j _ a => ?_)
    rw [Basis.map_apply, Basis.map_apply, ← map_smul, ← LinearEquiv.symm_apply_eq, key]
    ext k
    rw [blockD_apply, Pi.smul_apply, Pi.basis_apply]
    by_cases hk : k = a.1
    · subst hk; rfl
    · rw [Pi.single_eq_of_ne hk, smul_zero, smul_zero]

/-- The layer in the gauge of Proposition 3.8: component `h` of the output is the scalar
attention of head `h` on the component `h` of the payloads. -/
theorem headSum_layer {CQ CK : (∀ h, H h) ≃ₗ[K] W} {E : ι → ι → W →ₗ[K] W}
    {α : N → ι → ι → K} (h : ∀ i j x h, CQ.symm (E i j (CK x)) h = α h i j • x h)
    (i : ι) (s : Finset ι) (w : ι → W) (k : N) :
    CQ.symm (∑ j ∈ s, E i j (w j)) k = ∑ j ∈ s, α k i j • CK.symm (w j) k := by
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := h i j (CK.symm (w j)) k
  rwa [LinearEquiv.apply_symm_apply] at this

/-! ### The remark on ranks after Proposition 3.8 -/

/-- If one effective edge map is invertible, the ranks of the head maps add up to at least the
model width. -/
theorem finrank_le_sum_rank [FiniteDimensional K W] (α : N → ι → ι → K) (M : N → W →ₗ[K] W)
    {i j : ι} (hE : Function.Bijective (∑ h, α h i j • M h : W →ₗ[K] W)) :
    finrank K W ≤ ∑ h, finrank K (LinearMap.range (M h)) := by
  have h1 : (∑ h, α h i j • M h) = edge (H := fun h => LinearMap.range (M h)) α
      (fun h => (LinearMap.range (M h)).subtype) (fun h => (M h).rangeRestrict) i j := by
    ext w; simp [edge]
  rw [h1, edge_factor] at hE
  have hO : Function.Surjective
      (catO (H := fun h => LinearMap.range (M h)) fun h => (LinearMap.range (M h)).subtype) := by
    intro w
    obtain ⟨x, hx⟩ := hE.2 w
    exact ⟨_, hx⟩
  have := LinearMap.finrank_le_finrank_of_surjective hO
  rwa [Module.finrank_pi_fintype] at this

/-- A multi-head layer with an invertible edge map whose head maps have ranks adding up to the
model width is a direct sum of scalar attentions. -/
theorem isScalarSum_of_sum_rank [FiniteDimensional K W] (α : N → ι → ι → K) (M : N → W →ₗ[K] W)
    (hr : ∑ h, finrank K (LinearMap.range (M h)) = finrank K W)
    (hE : ∃ i j, Function.Bijective (∑ h, α h i j • M h : W →ₗ[K] W)) (routed : ι → ι → Prop) :
    IsScalarSum routed fun i j => ∑ h, α h i j • M h := by
  have h1 : (fun i j => ∑ h, α h i j • M h) = edge (H := fun h => LinearMap.range (M h)) α
      (fun h => (LinearMap.range (M h)).subtype) (fun h => (M h).rangeRestrict) := by
    funext i j; ext w; simp [edge]
  rw [h1]
  obtain ⟨i, j, hE⟩ := hE
  exact (headSum_directSum hr α _ _ ⟨i, j, congrFun (congrFun h1 i) j ▸ hE⟩ routed).2.2

/-- So a multi-head layer with an invertible edge map can be more than a direct sum of scalar
attentions only when the head maps overlap: the sum of their ranks exceeds the model width. -/
theorem lt_sum_rank_of_not_isScalarSum [FiniteDimensional K W] (α : N → ι → ι → K)
    (M : N → W →ₗ[K] W) (hE : ∃ i j, Function.Bijective (∑ h, α h i j • M h : W →ₗ[K] W))
    (routed : ι → ι → Prop) (hn : ¬ IsScalarSum routed fun i j => ∑ h, α h i j • M h) :
    finrank K W < ∑ h, finrank K (LinearMap.range (M h)) := by
  obtain ⟨i, j, hE'⟩ := hE
  refine lt_of_le_of_ne (finrank_le_sum_rank α M hE') fun h => hn ?_
  exact isScalarSum_of_sum_rank α M h.symm ⟨i, j, hE'⟩ routed

end general

/-! ### The transported root loops -/

section loops

variable {ι N : Type*} [Fintype N] [DecidableEq N]
variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
variable {H : N → Type*} [∀ h, AddCommGroup (H h)] [∀ h, Module ℝ (H h)]
  [∀ h, FiniteDimensional ℝ (H h)]

/-- **Proposition 3.8**, last sentence: let the head widths add up to the model width, let the
edge maps on routed edges be invertible and the weights there positive. Then `P Ĥ_ij P⁻¹` is
multiplication by `α^h_ij α^h_jr / (α^h_jj α^h_ir) > 0` on the summand `H h`, and one basis of
`W` consists of eigenvectors of every transported root loop with positive eigenvalues. `T` is
the family of isomorphisms given by the edge maps. -/
theorem headSum_loops (hd : ∑ h, finrank ℝ (H h) = finrank ℝ W) (α : N → ι → ι → ℝ)
    (O : ∀ h, H h →ₗ[ℝ] W) (P : ∀ h, W →ₗ[ℝ] H h) (routed : ι → ι → Prop)
    (hself : ∀ t, routed t t) (r : ι) (hroot : ∀ i, routed r i)
    (hα : ∀ h i j, routed j i → 0 < α h i j) (T : ι → ι → W ≃ₗ[ℝ] W)
    (hT : ∀ i j, routed j i → (T i j : W →ₗ[ℝ] W) = edge α O P i j) :
    ∃ CK : (∀ h, H h) ≃ₗ[ℝ] W, (CK.symm : W →ₗ[ℝ] ∀ h, H h) = catP P ∧
      (∀ i j, routed j i → ∀ x h,
        CK.symm (nfLoop (WQ := fun _ => W) (WK := fun _ => W) T r i j (CK x)) h =
          (α h i j * α h j r / (α h j j * α h i r)) • x h) ∧
      (∀ i j, routed j i → ∀ h, 0 < α h i j * α h j r / (α h j j * α h i r)) ∧
      ∃ (m : ℕ) (b : Basis (Fin m) ℝ W), ∀ i j, routed j i → ∀ a, ∃ c : ℝ, 0 < c ∧
        nfLoop (WQ := fun _ => W) (WK := fun _ => W) T r i j (b a) = c • b a := by
  have hE : Function.Bijective (edge α O P r r) := by
    rw [← hT r r (hself r)]; exact (T r r).bijective
  obtain ⟨⟨CQ, CK, -, hCK, hg⟩, -⟩ := headSum_directSum hd α O P ⟨r, r, hE⟩ routed
  have t1 : ∀ i j, routed j i → ∀ x, T i j (CK x) = CQ (blockD (fun h => α h i j) x) := by
    intro i j hji x
    rw [← LinearEquiv.symm_apply_eq]
    funext h
    have h1 : T i j (CK x) = edge α O P i j (CK x) := congrArg (fun f => f (CK x)) (hT i j hji)
    rw [h1, hg, blockD_apply]
  have t2 : ∀ i j, routed j i → ∀ x,
      (T i j).symm (CQ x) = CK (blockD (fun h => (α h i j)⁻¹) x) := by
    intro i j hji x
    rw [LinearEquiv.symm_apply_eq, t1 i j hji]
    congr 1
    funext h
    rw [blockD_apply, blockD_apply, smul_smul, mul_inv_cancel₀ (hα h i j hji).ne', one_smul]
  have hpos : ∀ i j, routed j i → ∀ h, 0 < α h i j * α h j r / (α h j j * α h i r) := by
    intro i j hji h
    have := hα h i j hji; have := hα h j r (hroot j); have := hα h j j (hself j)
    have := hα h i r (hroot i)
    positivity
  have hloop : ∀ i j, routed j i → ∀ x,
      nfLoop (WQ := fun _ => W) (WK := fun _ => W) T r i j (CK x) =
        CK fun h => (α h i j * α h j r / (α h j j * α h i r)) • x h := by
    intro i j hji x
    rw [nfLoop_apply, t1 j r (hroot j), t2 j j (hself j), t1 i j hji, t2 i r (hroot i)]
    congr 1
    funext h
    simp only [blockD_apply, smul_smul]
    congr 1
    have := (hα h j j (hself j)).ne'; have := (hα h i r (hroot i)).ne'
    field_simp
  refine ⟨CK, hCK, fun i j hji x h => ?_, hpos, ?_⟩
  · rw [hloop i j hji, LinearEquiv.symm_apply_apply]
  · let b := Pi.basis fun h => Module.finBasis ℝ (H h)
    let e := Fintype.equivFin (Σ h, Fin (finrank ℝ (H h)))
    refine ⟨_, (b.map CK).reindex e, fun i j hji a =>
      ⟨_, hpos i j hji (e.symm a).1, ?_⟩⟩
    rw [Basis.reindex_apply, Basis.map_apply, hloop i j hji, ← map_smul]
    congr 1
    funext k
    rw [Pi.smul_apply, Pi.basis_apply]
    by_cases hk : k = (e.symm a).1
    · subst hk; rfl
    · rw [Pi.single_eq_of_ne hk, smul_zero, smul_zero]

/-- **Proposition 3.8** with the spaces of the text: `N` heads of widths `d_h` with
`d_1 + ⋯ + d_N = dim W`, `P_h : W → ℝ^{d_h}` and `O_h : ℝ^{d_h} → W`. If one edge map is
invertible, the layer is a direct sum of layers on `ℝ^{d_1} ⊕ ⋯ ⊕ ℝ^{d_N}`, on the summand `h`
every edge map is multiplication by the weight of head `h`, and the layer is a direct sum of
scalar attentions. -/
theorem headSum_real {N : ℕ} (d : Fin N → ℕ) (hd : ∑ h, d h = finrank ℝ W)
    (α : Fin N → ι → ι → ℝ) (O : ∀ h, (Fin (d h) → ℝ) →ₗ[ℝ] W)
    (P : ∀ h, W →ₗ[ℝ] (Fin (d h) → ℝ)) (hE : ∃ i j, Function.Bijective (edge α O P i j))
    (routed : ι → ι → Prop) :
    (∃ (CQ CK : (∀ h, Fin (d h) → ℝ) ≃ₗ[ℝ] W),
        (CQ : (∀ h, Fin (d h) → ℝ) →ₗ[ℝ] W) = catO O ∧
        (CK.symm : W →ₗ[ℝ] ∀ h, Fin (d h) → ℝ) = catP P ∧
        ∀ i j x h, CQ.symm (edge α O P i j (CK x)) h = α h i j • x h) ∧
      IsDirectSumOn routed (edge α O P) (headSummand ℝ fun h => Fin (d h) → ℝ) ∧
      IsScalarSum routed (edge α O P) :=
  headSum_directSum (by simpa using hd) α O P hE routed

end loops

end OAG.HeadSum
