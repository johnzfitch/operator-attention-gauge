/-
Two heads, three tokens: the statements after Proposition 3.8 of "When is operator-valued
attention more than scalar attention?", and the bound in Section 8.

A layer of two heads has edge maps `T i j = a i j • M₁ + b i j • M₂`. If one of them, `E`, has
`b ≠ 0` and `A = E⁻¹ M₁`, the constant query gauge `E` moves every edge map into `span(1, A)`
(`twoHead_span`), so the transported root loops are polynomials in `A` (`twoHead_adjoin`); they
commute (`twoHead_commute`) and share an eigenvector over `ℂ` (`twoHead_eigenvector`), hence
have a common invariant subspace other than `0` and the whole space when the fiber has dimension
at least two (`twoHead_invariant`). On at most three causal tokens the same holds for any number
of heads (`threeToken_eigenvector`). In both cases the layer is a direct sum of complex scalar
attentions when `A`, respectively the single loop, is diagonalizable over `ℂ`
(`twoHead_scalarSum_complex`, `threeToken_scalarSum_complex`).

`needs_four_tokens_three_heads` is the bound of Section 8. The last section has the two heads
`I` and `N` with loop `I + 5 N`, and the layer with the single loop `(1 1; 0 1)`: both have an
invariant line and do not split, over `ℝ` or over `ℂ`.

That `A` is diagonalizable over `ℂ` for generic head maps is proved in `OAG/Generic.lean`.
-/
import OAG.MatrixLayer
import OAG.TwoHead

namespace OAG.TwoHeadGeneral

open Module
open scoped TensorProduct

section algebra

variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]

/-- In finite dimension a subalgebra of `End W` contains the inverses of its elements. -/
theorem inv_mem [FiniteDimensional K W] (S : Subalgebra K (Module.End K W))
    {a b : Module.End K W} (ha : a ∈ S) (hab : a * b = 1) : b ∈ S := by
  have hba : b * a = 1 := mul_eq_one_comm.mp hab
  let f : S →ₗ[K] S := LinearMap.mulLeft K (⟨a, ha⟩ : S)
  have hinj : Function.Injective f := by
    intro x y h
    have h1 : a * (x : Module.End K W) = a * y := congrArg Subtype.val h
    have h2 := congrArg (b * ·) h1
    simp only [← mul_assoc, hba, one_mul] at h2
    exact Subtype.ext h2
  have hfin : FiniteDimensional K S :=
    inferInstanceAs (FiniteDimensional K (Subalgebra.toSubmodule S))
  obtain ⟨y, hy⟩ := (LinearMap.injective_iff_surjective.mp hinj) 1
  have h3 : a * (y : Module.End K W) = 1 := congrArg Subtype.val hy
  have h4 : b = y := by
    calc b = b * (a * y) := by rw [h3, mul_one]
      _ = y := by rw [← mul_assoc, hba, one_mul]
  exact h4 ▸ y.2

/-- An eigenvector of `A` is an eigenvector of every polynomial in `A`. -/
theorem eigen_of_adjoin {A L : Module.End K W} (hL : L ∈ Algebra.adjoin K {A}) {v : W} {μ : K}
    (hv : A v = μ • v) : ∃ c : K, L v = c • v := by
  induction hL using Algebra.adjoin_induction with
  | mem x hx => exact ⟨μ, by rw [Set.mem_singleton_iff.mp hx, hv]⟩
  | algebraMap c => exact ⟨c, by simp [Module.algebraMap_end_apply]⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hy
    exact ⟨c + d, by rw [LinearMap.add_apply, hc, hd, add_smul]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hy
    exact ⟨d * c, by rw [Module.End.mul_apply, hd, map_smul, hc, smul_smul]⟩

variable {ι : Type*} (routed : ι → ι → Prop) (hself : ∀ t, routed t t) (r : ι)
  (hroot : ∀ i, routed r i) (T : ι → ι → W ≃ₗ[K] W) (a b : ι → ι → K) (M₁ M₂ : W →ₗ[K] W)
  (hT : ∀ i j, routed j i → (T i j : W →ₗ[K] W) = a i j • M₁ + b i j • M₂)

include hT in
/-- The paragraph after Proposition 3.8, two heads: if `E = T i₀ j₀` is an edge map with
`b ≠ 0` and `A = E⁻¹ M₁`, then `E⁻¹ M₂ = b⁻¹ (1 - a A)` and the constant query gauge `E` moves
every edge map into `span(1, A)`. -/
theorem twoHead_span {i₀ j₀ : ι} (h₀ : routed j₀ i₀) (hb : b i₀ j₀ ≠ 0) :
    ((T i₀ j₀).symm : W →ₗ[K] W) ∘ₗ M₂ =
        (b i₀ j₀)⁻¹ • ((1 : Module.End K W) - a i₀ j₀ • ((T i₀ j₀).symm : W →ₗ[K] W) ∘ₗ M₁) ∧
      ∀ i j, routed j i → ((T i₀ j₀).symm : W →ₗ[K] W) ∘ₗ (T i j : W →ₗ[K] W) ∈
        Submodule.span K {(1 : Module.End K W), ((T i₀ j₀).symm : W →ₗ[K] W) ∘ₗ M₁} := by
  have h1 : ((T i₀ j₀).symm : W →ₗ[K] W) ∘ₗ M₂ =
      (b i₀ j₀)⁻¹ • ((1 : Module.End K W) - a i₀ j₀ • ((T i₀ j₀).symm : W →ₗ[K] W) ∘ₗ M₁) := by
    refine LinearMap.ext fun w => ?_
    have h2 : (T i₀ j₀).symm (T i₀ j₀ w) = w := (T i₀ j₀).symm_apply_apply w
    have h3 : T i₀ j₀ w = a i₀ j₀ • M₁ w + b i₀ j₀ • M₂ w :=
      congrArg (fun f => f w) (hT i₀ j₀ h₀)
    rw [h3, map_add, map_smul, map_smul] at h2
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      Module.End.one_apply, LinearEquiv.coe_coe]
    rw [eq_inv_smul_iff₀ hb, eq_sub_iff_add_eq, add_comm]
    exact h2
  refine ⟨h1, fun i j hji => ?_⟩
  rw [hT i j hji, LinearMap.comp_add, LinearMap.comp_smul, LinearMap.comp_smul, h1]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.sub_mem _
      (Submodule.subset_span (by simp)) (Submodule.smul_mem _ _
        (Submodule.subset_span (by simp))))))

include hself hroot in
/-- If one constant query gauge moves every edge map into a subalgebra of `End W`, all
transported root loops lie in it. -/
theorem nfLoop_mem_of_gauge [FiniteDimensional K W] (S : Subalgebra K (Module.End K W))
    (E : W ≃ₗ[K] W)
    (h : ∀ i j, routed j i → ((E.symm : W →ₗ[K] W) ∘ₗ (T i j : W →ₗ[K] W)) ∈ S) (i j : ι)
    (hji : routed j i) :
    (nfLoop (WQ := fun _ => W) (WK := fun _ => W) T r i j : W →ₗ[K] W) ∈ S := by
  have hinv : ∀ i j, routed j i →
      (((T i j).symm : W →ₗ[K] W) ∘ₗ (E : W →ₗ[K] W)) ∈ S := by
    intro i j hij
    refine inv_mem S (h i j hij) (LinearMap.ext fun w => ?_)
    simp
  have h1 : (nfLoop (WQ := fun _ => W) (WK := fun _ => W) T r i j : W →ₗ[K] W) =
      (((T i r).symm : W →ₗ[K] W) ∘ₗ (E : W →ₗ[K] W) : Module.End K W) *
        ((E.symm : W →ₗ[K] W) ∘ₗ (T i j : W →ₗ[K] W) : Module.End K W) *
        (((T j j).symm : W →ₗ[K] W) ∘ₗ (E : W →ₗ[K] W) : Module.End K W) *
        ((E.symm : W →ₗ[K] W) ∘ₗ (T j r : W →ₗ[K] W) : Module.End K W) := by
    refine LinearMap.ext fun w => ?_
    rw [LinearEquiv.coe_coe, nfLoop_apply]
    simp
  rw [h1]
  exact S.mul_mem (S.mul_mem (S.mul_mem (hinv i r (hroot i)) (h i j hji)) (hinv j j (hself j)))
    (h j r (hroot j))

include hself hroot hT in
/-- Two heads: the transported root loops are polynomials in one operator, which may be taken to
be `E⁻¹ M₁` or `E⁻¹ M₂` for an edge map `E`. -/
theorem twoHead_adjoin [FiniteDimensional K W] :
    ∃ A : Module.End K W, (A = ((T r r).symm : W →ₗ[K] W) ∘ₗ M₁ ∨
        A = ((T r r).symm : W →ₗ[K] W) ∘ₗ M₂) ∧
      ∀ i j, routed j i →
        (nfLoop (WQ := fun _ => W) (WK := fun _ => W) T r i j : W →ₗ[K] W) ∈
          Algebra.adjoin K {A} := by
  have hle : ∀ A : Module.End K W, Submodule.span K {1, A} ≤
      Subalgebra.toSubmodule (Algebra.adjoin K {A}) := by
    intro A
    rw [Submodule.span_le]
    rintro x (rfl | rfl)
    · exact Subalgebra.one_mem _
    · exact Algebra.subset_adjoin rfl
  by_cases hb : b r r ≠ 0
  · refine ⟨_, Or.inl rfl, nfLoop_mem_of_gauge routed hself r hroot T _ (T r r) fun i j hji =>
      hle _ ?_⟩
    exact (twoHead_span routed T a b M₁ M₂ hT (hself r) hb).2 i j hji
  · by_cases ha : a r r ≠ 0
    · refine ⟨_, Or.inr rfl, nfLoop_mem_of_gauge routed hself r hroot T _ (T r r) fun i j hji =>
        hle _ ?_⟩
      exact (twoHead_span routed T b a M₂ M₁ (fun i j h => by rw [hT i j h, add_comm])
        (hself r) ha).2 i j hji
    · rw [not_not] at ha hb
      have h0 : ∀ w : W, w = 0 := by
        intro w
        have h1 : T r r w = 0 := by
          have := congrArg (fun f => f w) (hT r r (hself r))
          simpa [ha, hb] using this
        exact (LinearEquiv.map_eq_zero_iff _).mp h1
      refine ⟨_, Or.inl rfl, fun i j _ => ?_⟩
      have h2 : (nfLoop (WQ := fun _ => W) (WK := fun _ => W) T r i j : W →ₗ[K] W) = 0 :=
        LinearMap.ext fun w => h0 _
      rw [h2]
      exact Subalgebra.zero_mem _

include hself hroot hT in
/-- Two heads: any two transported root loops commute. -/
theorem twoHead_commute [FiniteDimensional K W] {i j i' j' : ι} (h : routed j i)
    (h' : routed j' i') (w : W) :
    nfLoop (WQ := fun _ => W) (WK := fun _ => W) T r i j
        (nfLoop (WQ := fun _ => W) (WK := fun _ => W) T r i' j' w) =
      nfLoop (WQ := fun _ => W) (WK := fun _ => W) T r i' j'
        (nfLoop (WQ := fun _ => W) (WK := fun _ => W) T r i j w) := by
  obtain ⟨A, -, hA⟩ := twoHead_adjoin routed hself r hroot T a b M₁ M₂ hT
  have h1 := hA i j h
  have h2 := hA i' j' h'
  rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range] at h1 h2
  obtain ⟨p, hp⟩ := h1
  obtain ⟨q, hq⟩ := h2
  have h3 := (Commute.all p q).map (Polynomial.aeval A)
  rw [hp, hq] at h3
  exact congrArg (fun f => f w) h3.eq

include hself hroot hT in
/-- Two heads over an algebraically closed field: all transported root loops share an
eigenvector. -/
theorem twoHead_eigenvector_closed [IsAlgClosed K] [FiniteDimensional K W] [Nontrivial W] :
    ∃ v : W, v ≠ 0 ∧ ∀ i j, routed j i → ∃ c : K,
      nfLoop (WQ := fun _ => W) (WK := fun _ => W) T r i j v = c • v := by
  obtain ⟨A, -, hA⟩ := twoHead_adjoin routed hself r hroot T a b M₁ M₂ hT
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue A
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  exact ⟨v, hv.2, fun i j hji => eigen_of_adjoin (hA i j hji) hv.apply_eq_smul⟩

include hself hroot hT in
/-- Two heads over any field: if `b ≠ 0` on the edge `E = T i₀ j₀` and `A = E⁻¹ M₁` has a basis
of eigenvectors, the layer is a direct sum of scalar attentions. -/
theorem twoHead_scalarSum [FiniteDimensional K W] {i₀ j₀ : ι} (h₀ : routed j₀ i₀)
    (hb : b i₀ j₀ ≠ 0) (hA : ∃ (m : ℕ) (e : Basis (Fin m) K W), ∀ k, ∃ c : K,
      (T i₀ j₀).symm (M₁ (e k)) = c • e k) :
    IsScalarSum (WQ := fun _ => W) (WK := fun _ => W) routed
      (fun i j => (T i j : W →ₗ[K] W)) := by
  obtain ⟨m, e, he⟩ := hA
  refine (classify_scalar routed hself r hroot (WQ := fun _ => W) (WK := fun _ => W) T).mpr
    ⟨m, e, fun i j hji k => ?_⟩
  obtain ⟨c, hc⟩ := he k
  refine eigen_of_adjoin (A := ((T i₀ j₀).symm : W →ₗ[K] W) ∘ₗ M₁) ?_ hc
  refine nfLoop_mem_of_gauge routed hself r hroot T _ (T i₀ j₀) (fun i j hji => ?_) i j hji
  have h1 := (twoHead_span routed T a b M₁ M₂ hT h₀ hb).2 i j hji
  refine (Submodule.span_le (p := Subalgebra.toSubmodule (Algebra.adjoin K _))).mpr ?_ h1
  rintro x (rfl | rfl)
  · exact Subalgebra.one_mem _
  · exact Algebra.subset_adjoin rfl

end algebra

/-! ### At most three causal tokens -/

section threeTokens

variable {n : ℕ} [NeZero n]

/-- On at most three causal tokens, with the first token as root, the only routed edge that is
neither a root edge nor a self-edge is `2 → 3` (here `1 → 2`), so every transported root loop is
the identity or the loop of that edge. -/
theorem threeToken_loops {K : Type*} [Field K] {WQ WK : Fin n → Type*}
    [∀ i, AddCommGroup (WQ i)] [∀ i, Module K (WQ i)] [∀ i, AddCommGroup (WK i)]
    [∀ i, Module K (WK i)] (hn : n ≤ 3) (T : ∀ i j, WK j ≃ₗ[K] WQ i) (i j : Fin n)
    (hji : j ≤ i) :
    nfLoop T 0 i j = LinearEquiv.refl K (WK 0) ∨ ((i : ℕ) = 2 ∧ (j : ℕ) = 1) := by
  by_cases h0 : j = 0
  · subst h0; exact Or.inl (nfLoop_root T 0 i)
  · by_cases h1 : i = j
    · subst h1; exact Or.inl (nfLoop_self T 0 i)
    · refine Or.inr ?_
      have h2 : (j : ℕ) ≠ 0 := fun h => h0 (Fin.ext (by simpa using h))
      have h3 : (i : ℕ) ≠ j := fun h => h1 (Fin.ext h)
      have h4 : (j : ℕ) ≤ i := hji
      have := i.isLt
      omega

/-- At most three causal tokens, over an algebraically closed field: the transported root loops
share an eigenvector, whatever the edge maps are. -/
theorem threeToken_eigenvector_closed {K : Type*} [Field K] [IsAlgClosed K]
    {WQ WK : Fin n → Type*} [∀ i, AddCommGroup (WQ i)] [∀ i, Module K (WQ i)]
    [∀ i, AddCommGroup (WK i)] [∀ i, Module K (WK i)] [FiniteDimensional K (WK 0)]
    [Nontrivial (WK 0)] (hn : n ≤ 3) (T : ∀ i j, WK j ≃ₗ[K] WQ i) :
    ∃ v : WK 0, v ≠ 0 ∧ ∀ i j, j ≤ i → ∃ c : K, nfLoop T 0 i j v = c • v := by
  by_cases h3 : 2 < n
  · obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue
      (nfLoop T 0 ⟨2, h3⟩ ⟨1, by omega⟩ : WK 0 →ₗ[K] WK 0)
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    refine ⟨v, hv.2, fun i j hji => ?_⟩
    rcases threeToken_loops hn T i j hji with h | ⟨h, h'⟩
    · exact ⟨1, by rw [h, one_smul]; rfl⟩
    · have hi : i = ⟨2, h3⟩ := Fin.ext h
      have hj : j = ⟨1, by omega⟩ := Fin.ext h'
      rw [hi, hj]
      exact ⟨μ, hv.apply_eq_smul⟩
  · obtain ⟨v, hv⟩ := exists_ne (0 : WK 0)
    refine ⟨v, hv, fun i j hji => ⟨1, ?_⟩⟩
    rcases threeToken_loops hn T i j hji with h | ⟨h, -⟩
    · rw [h, one_smul]; rfl
    · exact absurd i.isLt (by omega)

/-- Three causal tokens over any field: the layer is a direct sum of scalar attentions if and
only if the single loop on `2 → 3` has a basis of eigenvectors. -/
theorem threeToken_scalarSum {K : Type*} [Field K] {WQ WK : Fin 3 → Type*}
    [∀ i, AddCommGroup (WQ i)] [∀ i, Module K (WQ i)] [∀ i, AddCommGroup (WK i)]
    [∀ i, Module K (WK i)] (T : ∀ i j, WK j ≃ₗ[K] WQ i) :
    IsScalarSum (fun j i => j ≤ i) (fun i j => (T i j : WK j →ₗ[K] WQ i)) ↔
      ∃ (m : ℕ) (e : Basis (Fin m) K (WK 0)), ∀ k, ∃ c : K, nfLoop T 0 2 1 (e k) = c • e k := by
  rw [classify_scalar (fun j i => j ≤ i) (fun t => le_refl t) 0 (fun i => Fin.zero_le i) T]
  refine exists_congr fun m => exists_congr fun e =>
    ⟨fun h => h 2 1 (by decide), fun h i j hji k => ?_⟩
  rcases threeToken_loops (le_refl 3) T i j hji with h1 | ⟨h1, h2⟩
  · exact ⟨1, by rw [h1, one_smul]; rfl⟩
  · have hi : i = 2 := Fin.ext h1
    have hj : j = 1 := Fin.ext h2
    subst hi hj
    exact h k

end threeTokens

/-! ### Real layers -/

section real

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

theorem complexify_twoHead {ι : Type*} {routed : ι → ι → Prop} {T : ι → ι → W ≃ₗ[ℝ] W}
    {a b : ι → ι → ℝ} {M₁ M₂ : W →ₗ[ℝ] W}
    (hT : ∀ i j, routed j i → (T i j : W →ₗ[ℝ] W) = a i j • M₁ + b i j • M₂) (i j : ι)
    (hji : routed j i) :
    (complexifyEquiv (WQ := fun _ => W) (WK := fun _ => W) T i j :
      ℂ ⊗[ℝ] W →ₗ[ℂ] ℂ ⊗[ℝ] W) =
      (a i j : ℂ) • M₁.baseChange ℂ + (b i j : ℂ) • M₂.baseChange ℂ := by
  change (T i j : W →ₗ[ℝ] W).baseChange ℂ = _
  rw [hT i j hji, LinearMap.baseChange_add, LinearMap.baseChange_smul, LinearMap.baseChange_smul]
  rfl

/-- An eigenvector common to all loops spans a common invariant subspace other than `0` and the
whole space when the fiber has dimension at least two. -/
theorem invariant_of_eigenvector {ι : Type*} {routed : ι → ι → Prop}
    (h2 : 2 ≤ finrank ℝ W) {L : ι → ι → W →ₗ[ℝ] W}
    (h : ∃ v : ℂ ⊗[ℝ] W, v ≠ 0 ∧ ∀ i j, routed j i → ∃ c : ℂ, (L i j).baseChange ℂ v = c • v) :
    ∃ S : Submodule ℂ (ℂ ⊗[ℝ] W), S ≠ ⊥ ∧ S ≠ ⊤ ∧
      ∀ i j, routed j i → ∀ x ∈ S, (L i j).baseChange ℂ x ∈ S := by
  obtain ⟨v, hv, h⟩ := h
  refine ⟨ℂ ∙ v, fun h0 => hv (Submodule.span_singleton_eq_bot.mp h0), fun h1 => ?_,
    fun i j hji x hx => ?_⟩
  · have h3 : finrank ℂ (ℂ ∙ v) = finrank ℂ (ℂ ⊗[ℝ] W) := by rw [h1, finrank_top]
    rw [finrank_span_singleton hv, Module.finrank_baseChange] at h3
    omega
  · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨c, hc⟩ := h i j hji
    rw [map_smul, hc]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))

section twoHeads

variable [FiniteDimensional ℝ W] {ι : Type*} (routed : ι → ι → Prop)
  (hself : ∀ t, routed t t) (r : ι) (hroot : ∀ i, routed r i) (T : ι → ι → W ≃ₗ[ℝ] W)
  (a b : ι → ι → ℝ) (M₁ M₂ : W →ₗ[ℝ] W)
  (hT : ∀ i j, routed j i → (T i j : W →ₗ[ℝ] W) = a i j • M₁ + b i j • M₂)

include hself hroot hT in
/-- The paragraph after Proposition 3.8: the transported root loops of a real layer of two heads
share an eigenvector over `ℂ`. -/
theorem twoHead_eigenvector [Nontrivial W] :
    ∃ v : ℂ ⊗[ℝ] W, v ≠ 0 ∧ ∀ i j, routed j i → ∃ c : ℂ,
      (nfLoop (WQ := fun _ => W) (WK := fun _ => W) T r i j : W →ₗ[ℝ] W).baseChange ℂ v =
        c • v := by
  have hpos : 0 < finrank ℂ (ℂ ⊗[ℝ] W) := by
    rw [Module.finrank_baseChange]; exact Module.finrank_pos
  have := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨v, hv, h⟩ := twoHead_eigenvector_closed routed hself r hroot
    (complexifyEquiv (WQ := fun _ => W) (WK := fun _ => W) T) _ _ _ _ (complexify_twoHead hT)
  refine ⟨v, hv, fun i j hji => ?_⟩
  obtain ⟨c, hc⟩ := h i j hji
  exact ⟨c, by rw [← hc]; exact (nfLoop_complexify (WQ := fun _ => W) (WK := fun _ => W)
    T r i j v).symm⟩

include hself hroot hT in
/-- The paragraph after Proposition 3.8: on a fiber of dimension at least two, the loops of two
heads have a common invariant subspace over `ℂ` other than `0` and the whole space. -/
theorem twoHead_invariant (h2 : 2 ≤ finrank ℝ W) :
    ∃ S : Submodule ℂ (ℂ ⊗[ℝ] W), S ≠ ⊥ ∧ S ≠ ⊤ ∧ ∀ i j, routed j i → ∀ x ∈ S,
      (nfLoop (WQ := fun _ => W) (WK := fun _ => W) T r i j : W →ₗ[ℝ] W).baseChange ℂ x ∈
        S := by
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  exact invariant_of_eigenvector h2
    (twoHead_eigenvector routed hself r hroot T a b M₁ M₂ hT)

include hself hroot hT in
/-- The paragraph after Proposition 3.8: if `b ≠ 0` on an edge `E = T i₀ j₀` and `A = E⁻¹ M₁` is
diagonalizable over `ℂ`, the layer of two heads is a direct sum of complex scalar attentions.
(If `a ≠ 0` instead, exchange the heads.) -/
theorem twoHead_scalarSum_complex {i₀ j₀ : ι} (h₀ : routed j₀ i₀) (hb : b i₀ j₀ ≠ 0)
    (hA : ∃ (m : ℕ) (e : Basis (Fin m) ℂ (ℂ ⊗[ℝ] W)), ∀ k, ∃ c : ℂ,
      (((T i₀ j₀).symm : W →ₗ[ℝ] W) ∘ₗ M₁).baseChange ℂ (e k) = c • e k) :
    IsScalarSum (WQ := fun _ => ℂ ⊗[ℝ] W) (WK := fun _ => ℂ ⊗[ℝ] W) routed
      (complexify (WQ := fun _ => W) (WK := fun _ => W) fun i j => (T i j : W →ₗ[ℝ] W)) := by
  refine twoHead_scalarSum routed hself r hroot
    (complexifyEquiv (WQ := fun _ => W) (WK := fun _ => W) T) _ _ _ _ (complexify_twoHead hT)
    h₀ (Complex.ofReal_ne_zero.mpr hb) ?_
  obtain ⟨m, e, he⟩ := hA
  refine ⟨m, e, fun k => ?_⟩
  obtain ⟨c, hc⟩ := he k
  refine ⟨c, ?_⟩
  rw [← hc, LinearMap.baseChange_comp]
  rfl

end twoHeads

section threeTokens

/-- The paragraph after Proposition 3.8, three causal tokens (or fewer), any number of heads: the
transported root loops share an eigenvector over `ℂ`. -/
theorem threeToken_eigenvector {n : ℕ} [NeZero n] (hn : n ≤ 3) {WQ WK : Fin n → Type*}
    [∀ i, AddCommGroup (WQ i)] [∀ i, Module ℝ (WQ i)] [∀ i, AddCommGroup (WK i)]
    [∀ i, Module ℝ (WK i)] [FiniteDimensional ℝ (WK 0)] [Nontrivial (WK 0)]
    (T : ∀ i j, WK j ≃ₗ[ℝ] WQ i) :
    ∃ v : ℂ ⊗[ℝ] WK 0, v ≠ 0 ∧ ∀ i j, j ≤ i → ∃ c : ℂ,
      (nfLoop T 0 i j : WK 0 →ₗ[ℝ] WK 0).baseChange ℂ v = c • v := by
  have hpos : 0 < finrank ℂ (ℂ ⊗[ℝ] WK 0) := by
    rw [Module.finrank_baseChange]; exact Module.finrank_pos
  have := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨v, hv, h⟩ := threeToken_eigenvector_closed hn (complexifyEquiv T)
  refine ⟨v, hv, fun i j hji => ?_⟩
  obtain ⟨c, hc⟩ := h i j hji
  exact ⟨c, by rw [← hc]; exact (nfLoop_complexify T 0 i j v).symm⟩

/-- The paragraph after Proposition 3.8: a layer on three causal tokens is a direct sum of complex
scalar attentions, after complexification, if and only if its single loop on `2 → 3` is
diagonalizable over `ℂ`. -/
theorem threeToken_scalarSum_complex {WQ WK : Fin 3 → Type*} [∀ i, AddCommGroup (WQ i)]
    [∀ i, Module ℝ (WQ i)] [∀ i, AddCommGroup (WK i)] [∀ i, Module ℝ (WK i)]
    (T : ∀ i j, WK j ≃ₗ[ℝ] WQ i) :
    IsScalarSum (fun j i => j ≤ i) (complexify fun i j => (T i j : WK j →ₗ[ℝ] WQ i)) ↔
      ∃ (m : ℕ) (e : Basis (Fin m) ℂ (ℂ ⊗[ℝ] WK 0)), ∀ k, ∃ c : ℂ,
        (nfLoop T 0 2 1 : WK 0 →ₗ[ℝ] WK 0).baseChange ℂ (e k) = c • e k := by
  have h := threeToken_scalarSum (complexifyEquiv T)
  simp only [nfLoop_complexify] at h
  exact h

/-- **Section 8**: let a multi-head layer on `n` causal tokens with `N` heads have invertible edge
maps `Σ_h α^h_ij M_h` on the routed edges and a fiber of dimension at least two. If its
transported root loops have no common invariant subspace over `ℂ` other than `0` and the whole
space, then `n ≥ 4` and `N ≥ 3`. `OAG.ThreeHead.threeHead_not_split` meets both bounds. -/
theorem needs_four_tokens_three_heads [FiniteDimensional ℝ W] (h2 : 2 ≤ finrank ℝ W)
    {n N : ℕ} [NeZero n] (α : Fin N → Fin n → Fin n → ℝ) (M : Fin N → W →ₗ[ℝ] W)
    (T : Fin n → Fin n → W ≃ₗ[ℝ] W)
    (hT : ∀ i j, j ≤ i → (T i j : W →ₗ[ℝ] W) = ∑ h, α h i j • M h)
    (hirr : ∀ S : Submodule ℂ (ℂ ⊗[ℝ] W), (∀ i j, j ≤ i → ∀ x ∈ S,
      (nfLoop (WQ := fun _ => W) (WK := fun _ => W) T 0 i j : W →ₗ[ℝ] W).baseChange ℂ x ∈ S) →
        S = ⊥ ∨ S = ⊤) : 4 ≤ n ∧ 3 ≤ N := by
  have hne : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have key : ¬ ∃ S : Submodule ℂ (ℂ ⊗[ℝ] W), S ≠ ⊥ ∧ S ≠ ⊤ ∧ ∀ i j, j ≤ i → ∀ x ∈ S,
      (nfLoop (WQ := fun _ => W) (WK := fun _ => W) T 0 i j : W →ₗ[ℝ] W).baseChange ℂ x ∈
        S := by
    rintro ⟨S, h0, h1, hS⟩
    exact (hirr S hS).elim h0 h1
  have two : ∀ (a b : Fin n → Fin n → ℝ) (M₁ M₂ : W →ₗ[ℝ] W),
      ¬ ∀ i j, j ≤ i → (T i j : W →ₗ[ℝ] W) = a i j • M₁ + b i j • M₂ := fun a b M₁ M₂ h =>
    key (twoHead_invariant (fun j i => j ≤ i) (fun t => le_refl t) 0 (fun i => Fin.zero_le i) T
      a b M₁ M₂ h h2)
  constructor
  · by_contra hn
    exact key (invariant_of_eigenvector (routed := fun j i => j ≤ i) h2
      (threeToken_eigenvector (WQ := fun _ => W) (WK := fun _ => W) (by omega) T))
  · by_contra hN
    have hN' : N = 0 ∨ N = 1 ∨ N = 2 := by omega
    rcases hN' with rfl | rfl | rfl
    · refine two 0 0 0 0 fun i j h => ?_
      rw [hT i j h]; simp
    · refine two (α 0) 0 (M 0) 0 fun i j h => ?_
      rw [hT i j h]; simp
    · refine two (α 0) (α 1) (M 0) (M 1) fun i j h => ?_
      rw [hT i j h, Fin.sum_univ_two]

end threeTokens

end real

/-! ### Two layers with an invariant line that do not split -/

section examples

open Matrix

/-- A real `2 × 2` family, invertible on the routed edges, with one transported loop
`c + N`, `N ≠ 0`, `N² = 0`, is not a direct sum of two nonzero layers or of scalar attentions,
over `ℝ` or, after complexification, over `ℂ`. -/
theorem not_split_matrix_unipotent {ι : Type*} {routed : ι → ι → Prop}
    (hself : ∀ t, routed t t) {r : ι} (hroot : ∀ i, routed r i)
    {E : ι → ι → Matrix (Fin 2) (Fin 2) ℝ} (hE : ∀ i j, routed j i → (E i j).det ≠ 0) {i j : ι}
    (hji : routed j i) (c : ℝ) (N : Matrix (Fin 2) (Fin 2) ℝ) (hN : N ≠ 0) (hN2 : N * N = 0)
    (hl : matLoop E r i j = c • 1 + N) :
    ¬ IsSumOfTwo routed (matEdge E) ∧ ¬ IsSumOfTwo routed (complexify (matEdge E)) ∧
      ¬ IsScalarSum routed (matEdge E) ∧ ¬ IsScalarSum routed (complexify (matEdge E)) := by
  obtain ⟨T, hT⟩ := exists_equiv_matrix hE
  have hT' : ∀ i j, routed j i →
      complexify (fun i j => (T i j : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))) i j =
        complexify (matEdge E) i j := complexify_congr hT
  have hN' : toLin' N ≠ 0 := fun h => hN (toLin'.injective (by rw [h, map_zero]))
  have hN2' : toLin' N ∘ₗ toLin' N = 0 := by rw [← toLin'_mul, hN2, map_zero]
  have hloop : ∀ x, nfLoop (WQ := fun _ => Fin 2 → ℝ) (WK := fun _ => Fin 2 → ℝ) T r i j x =
      c • x + toLin' N x := by
    intro x
    have h1 := congrArg (fun f => f x) (nfLoop_matrix hself hroot hE T hT hji)
    rw [hl, map_add, map_smul, toLin'_one] at h1
    exact h1
  have h1 := not_isSumOfTwo_of_unipotent routed hself r hroot (WQ := fun _ => Fin 2 → ℝ)
    (WK := fun _ => Fin 2 → ℝ) T (by simp) hji c _ hN' hN2' hloop
  have h2 := not_isSumOfTwo_complexify_of_unipotent routed hself r hroot
    (WQ := fun _ => Fin 2 → ℝ) (WK := fun _ => Fin 2 → ℝ) T (by simp) hji c _ hN' hN2' hloop
  refine ⟨fun h => h1 (h.congr fun i j hh => (hT i j hh).symm),
    fun h => h2 (h.congr fun i j hh => (hT' i j hh).symm), fun h => h1 ?_, fun h => h2 ?_⟩
  · exact (h.congr fun i j hh => (hT i j hh).symm).isSumOfTwo routed hself r hroot
      (WQ := fun _ => Fin 2 → ℝ) (WK := fun _ => Fin 2 → ℝ) T (by simp)
  · exact (h.congr fun i j hh => (hT' i j hh).symm).isSumOfTwo routed hself r hroot
      (complexifyEquiv (WQ := fun _ => Fin 2 → ℝ) (WK := fun _ => Fin 2 → ℝ) T)
      (by rw [Module.finrank_baseChange]; simp)

/-- The nilpotent matrix `N = (0 1; 0 0)`. -/
def Nm : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

theorem Nm_sq (c : ℝ) : (c • Nm) * (c • Nm) = 0 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [Nm, Matrix.mul_apply, Fin.sum_univ_two]

theorem smul_Nm_ne {c : ℝ} (hc : c ≠ 0) : c • Nm ≠ 0 := fun h =>
  hc (by simpa [Nm] using congrFun (congrFun h 0) 1)

/-- The first coordinate line is invariant under `1 + c N`. -/
theorem line_invariant (c : ℝ) (x : Fin 2 → ℝ) (hx : x ∈ ℝ ∙ (![1, 0] : Fin 2 → ℝ)) :
    (1 + c • Nm) *ᵥ x ∈ ℝ ∙ (![1, 0] : Fin 2 → ℝ) := by
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hx
  refine Submodule.mem_span_singleton.mpr ⟨t, ?_⟩
  funext a
  fin_cases a <;> simp [Nm, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply]

/-- The uniform head with `M₁ = I` and the previous-token head with `M₂ = N`. -/
noncomputable def EN (i j : Fin 3) : Matrix (Fin 2) (Fin 2) ℝ :=
  TwoHead.wUni i j • 1 + TwoHead.wPrev i j • Nm

/-- The two heads `I` and `N` after Proposition 3.8: the six edge maps on three causal tokens are
invertible, the loop on `2 → 3` is `I + 5 N`, all loops preserve the line of the first
coordinate, and the layer does not split, over `ℝ` or over `ℂ`. -/
theorem uniform_nilpotent :
    (∀ i j : Fin 3, j ≤ i → (EN i j).det ≠ 0) ∧ matLoop EN 0 2 1 = 1 + (5 : ℝ) • Nm ∧
      (∀ i j : Fin 3, j ≤ i → ∀ x ∈ ℝ ∙ (![1, 0] : Fin 2 → ℝ),
        matLoop EN 0 i j *ᵥ x ∈ ℝ ∙ (![1, 0] : Fin 2 → ℝ)) ∧
      ¬ IsSumOfTwo (fun j i => j ≤ i) (matEdge EN) ∧
      ¬ IsSumOfTwo (fun j i => j ≤ i) (complexify (matEdge EN)) ∧
      ¬ IsScalarSum (fun j i => j ≤ i) (matEdge EN) ∧
      ¬ IsScalarSum (fun j i => j ≤ i) (complexify (matEdge EN)) := by
  have hEN : ∀ i j, EN i j = !![TwoHead.wUni i j, TwoHead.wPrev i j; 0, TwoHead.wUni i j] := by
    intro i j
    ext a b; fin_cases a <;> fin_cases b <;> simp [EN, Nm]
  have hu : ∀ i j : Fin 3, j ≤ i → TwoHead.wUni i j ≠ 0 := by
    intro i j h
    rw [TwoHead.wUni, ite_eq_left h]; positivity
  have hdet : ∀ i j : Fin 3, j ≤ i → (EN i j).det ≠ 0 := by
    intro i j h
    rw [hEN, det_fin_two_of, mul_zero, sub_zero]
    exact mul_ne_zero (hu i j h) (hu i j h)
  have hinv : ∀ (u v : ℝ), u ≠ 0 → (!![u, v; 0, u] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
      !![u⁻¹, -v * u⁻¹ ^ 2; 0, u⁻¹] := by
    intro u v hu
    apply inv_eq_right_inv
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hu] <;> field_simp <;> ring
  have hform : ∀ i j : Fin 3, j ≤ i → ∃ c : ℝ, matLoop EN 0 i j = 1 + c • Nm := by
    intro i j h
    have h1 := hu i 0 (Fin.zero_le i); have h2 := hu j j le_rfl
    have h3 := hu j 0 (Fin.zero_le j); have h4 := hu i j h
    have h5 : TwoHead.wUni i j = TwoHead.wUni i 0 := by
      rw [TwoHead.wUni, TwoHead.wUni, ite_eq_left h, ite_eq_left (Fin.zero_le i)]
    have h6 : TwoHead.wUni j j = TwoHead.wUni j 0 := by
      rw [TwoHead.wUni, TwoHead.wUni, ite_eq_left le_rfl, ite_eq_left (Fin.zero_le j)]
    refine ⟨matLoop EN 0 i j 0 1, ?_⟩
    rw [matLoop, hEN, hEN, hEN, hEN, hinv _ _ h1, hinv _ _ h2, h5, h6]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [Nm, Matrix.mul_apply, Fin.sum_univ_two, h1, h3]
  have hloop : matLoop EN 0 2 1 = 1 + (5 : ℝ) • Nm := by
    rw [matLoop, hEN, hEN, hEN, hEN, hinv _ _ (hu 2 0 (by decide)),
      hinv _ _ (hu 1 1 (by decide))]
    ext a b; fin_cases a <;> fin_cases b <;>
      norm_num [Nm, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, TwoHead.wUni,
        TwoHead.wPrev]
  refine ⟨hdet, hloop, fun i j h x hx => ?_, ?_⟩
  · obtain ⟨c, hc⟩ := hform i j h
    rw [hc]
    exact line_invariant c x hx
  · exact not_split_matrix_unipotent (routed := fun j i : Fin 3 => j ≤ i) (fun t => le_refl t)
      (fun i => Fin.zero_le i) hdet (i := 2) (j := 1) (by decide) 1 _
      (smul_Nm_ne (by norm_num : (5 : ℝ) ≠ 0)) (Nm_sq 5) (by rw [hloop, one_smul])

/-- The edge maps of the example after Corollary 3.7: the identity on every edge except `2 → 3`,
which carries the matrix `(1 1; 0 1)`. -/
noncomputable def EJ (i j : Fin 3) : Matrix (Fin 2) (Fin 2) ℝ :=
  if i = 2 ∧ j = 1 then 1 + (1 : ℝ) • Nm else 1

/-- The paragraph after Corollary 3.7: the condition in part (3) is sufficient and not necessary.
The layer `EJ` on three causal tokens has the single nontrivial loop `(1 1; 0 1)`, all its loops
preserve the line of the first coordinate, and it does not split, over `ℝ` or over `ℂ`. -/
theorem jordan_block :
    (1 + (1 : ℝ) • Nm = !![1, 1; 0, 1]) ∧
      (∀ i j : Fin 3, j ≤ i →
        matLoop EJ 0 i j = if i = 2 ∧ j = 1 then !![1, 1; 0, 1] else 1) ∧
      (∀ i j : Fin 3, j ≤ i → ∀ x ∈ ℝ ∙ (![1, 0] : Fin 2 → ℝ),
        matLoop EJ 0 i j *ᵥ x ∈ ℝ ∙ (![1, 0] : Fin 2 → ℝ)) ∧
      ¬ IsSumOfTwo (fun j i => j ≤ i) (matEdge EJ) ∧
      ¬ IsSumOfTwo (fun j i => j ≤ i) (complexify (matEdge EJ)) ∧
      ¬ IsScalarSum (fun j i => j ≤ i) (matEdge EJ) ∧
      ¬ IsScalarSum (fun j i => j ≤ i) (complexify (matEdge EJ)) := by
  have h1 : 1 + (1 : ℝ) • Nm = !![1, 1; 0, 1] := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [Nm, Matrix.one_apply]
  have hr : ∀ i, EJ i 0 = 1 := fun i => ite_eq_right fun h => absurd h.2 (by decide)
  have hd : ∀ i, EJ i i = 1 := fun i => ite_eq_right fun h =>
    absurd (h.1.symm.trans h.2) (by decide)
  have hloop : ∀ i j, matLoop EJ 0 i j = EJ i j := by
    intro i j
    rw [matLoop, hr, hr, hd]
    simp
  have hdet : ∀ i j : Fin 3, j ≤ i → (EJ i j).det ≠ 0 := by
    intro i j _
    rw [EJ]
    split_ifs
    · rw [h1, det_fin_two_of]; norm_num
    · rw [det_one]; exact one_ne_zero
  refine ⟨h1, fun i j _ => by rw [hloop, EJ, h1], fun i j _ x hx => ?_, ?_⟩
  · rw [hloop, EJ]
    split_ifs
    · exact line_invariant 1 x hx
    · rwa [one_mulVec]
  · exact not_split_matrix_unipotent (routed := fun j i : Fin 3 => j ≤ i) (fun t => le_refl t)
      (fun i => Fin.zero_le i) hdet (i := 2) (j := 1) (by decide) 1 _
      (smul_Nm_ne (one_ne_zero : (1 : ℝ) ≠ 0)) (Nm_sq 1) (by
        rw [hloop, one_smul]; exact ite_eq_left ⟨rfl, rfl⟩)

end examples

end OAG.TwoHeadGeneral
