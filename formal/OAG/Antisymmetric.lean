/-
The canonical form of a real antisymmetric matrix, in the last paragraph of Section 6 of "When is
operator-valued attention more than scalar attention?" (the paper cites it from the book of Horn
and Johnson).

`skew_canonical`: an antisymmetric operator `A` of a finite-dimensional real inner-product space is
`Σ_k σ_k (u_k v_kᵀ - v_k u_kᵀ)` with `σ_1 ≥ … ≥ σ_m > 0` and `u_1, v_1, …, u_m, v_m` orthonormal.
`antisymmetric_canonical`: the same for matrices, with the rank `2m`, the bilinear form
`xᵀ A y`, and the values `A v_k = σ_k u_k`, `A u_k = -σ_k v_k`.
`antisymmetric_spectrum`: the eigenvalues `± i σ_k`, the singular values `σ_k`, and the planes
`span(u_k, v_k)`, which `A` determines when the `σ_k` are distinct.

The proof splits off one plane at a time: a unit eigenvector `v` of `-A²` with eigenvalue `σ² > 0`
and `u = σ⁻¹ A v` span a plane that `A` preserves, and `A` preserves its orthogonal complement.
-/
import Mathlib

namespace OAG

open Module Matrix

section operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "⟪" x ", " y "⟫_ℝ" => inner ℝ x y

/-- A unit vector orthogonal to an orthonormal family can be put in front of it. -/
theorem orthonormal_fin_cons {m : ℕ} {a : E} {f : Fin m → E} (ha : ‖a‖ = 1)
    (hf : Orthonormal ℝ f) (h : ∀ k, ⟪a, f k⟫_ℝ = 0) :
    Orthonormal ℝ (Fin.cons a f : Fin (m + 1) → E) := by
  constructor
  · intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · simpa using ha
    · simpa using hf.1 k
  · intro i j
    refine Fin.cases ?_ (fun k => ?_) i <;> refine Fin.cases ?_ (fun l => ?_) j
    · intro h0; exact absurd rfl h0
    · intro _; simpa using h l
    · intro _; simpa [real_inner_comm] using h k
    · intro h0
      simpa using hf.2 fun h1 => h0 (congrArg Fin.succ h1)

/-- A nonzero antisymmetric operator has a pair of orthonormal vectors with `A v = σ u`,
`A u = -σ v`, `σ > 0`. -/
theorem skew_plane [FiniteDimensional ℝ E] {A : E →ₗ[ℝ] E} (hA : ∀ x y, ⟪A x, y⟫_ℝ = -⟪x, A y⟫_ℝ)
    (h0 : A ≠ 0) : ∃ (σ : ℝ) (u v : E), 0 < σ ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫_ℝ = 0 ∧
      A v = σ • u ∧ A u = -(σ • v) := by
  have hT : (-(A ∘ₗ A)).IsSymmetric := by
    intro x y
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, inner_neg_left, inner_neg_right, hA,
      neg_neg]
  let b := hT.eigenvectorBasis rfl
  obtain ⟨i, hi⟩ : ∃ i, A (b i) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact h0 (b.toBasis.ext fun i => by simpa using hall i)
  have hv : ‖b i‖ = 1 := b.orthonormal.1 i
  have h1 : -(A (A (b i))) = hT.eigenvalues rfl i • b i := by
    simpa using hT.apply_eigenvectorBasis rfl i
  have h2 : hT.eigenvalues rfl i = ‖A (b i)‖ ^ 2 := by
    have h3 := congrArg (fun x => ⟪x, b i⟫_ℝ) h1
    simp only [inner_neg_left, inner_smul_left, real_inner_self_eq_norm_sq, hv, hA] at h3
    rw [← real_inner_self_eq_norm_sq, hA]
    simpa using h3.symm
  have hσ : 0 < ‖A (b i)‖ := norm_pos_iff.mpr hi
  have h4 : ⟪A (b i), b i⟫_ℝ = 0 := by
    have h5 : ⟪A (b i), b i⟫_ℝ = ⟪b i, A (b i)⟫_ℝ := real_inner_comm _ _
    linarith [hA (b i) (b i)]
  refine ⟨‖A (b i)‖, ‖A (b i)‖⁻¹ • A (b i), b i, hσ, ?_, hv, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hσ.ne']
  · rw [inner_smul_left, h4, mul_zero]
  · rw [smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]
  · rw [map_smul, ← neg_neg (A (A (b i))), h1, h2, smul_neg, smul_smul]
    congr 2
    field_simp

/-- The canonical form without the order of the `σ_k`, by induction on the dimension. -/
theorem skew_canonical_aux (N : ℕ) : ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (A : E →ₗ[ℝ] E), finrank ℝ E ≤ N →
    (∀ x y : E, inner ℝ (A x) y = -inner ℝ x (A y)) →
    ∃ (m : ℕ) (σ : Fin m → ℝ) (u v : Fin m → E), (∀ k, 0 < σ k) ∧ Orthonormal ℝ u ∧
      Orthonormal ℝ v ∧ (∀ k l, ⟪u k, v l⟫_ℝ = 0) ∧
      ∀ x y, ⟪x, A y⟫_ℝ = ∑ k, σ k * (⟪u k, x⟫_ℝ * ⟪v k, y⟫_ℝ - ⟪v k, x⟫_ℝ * ⟪u k, y⟫_ℝ) := by
  induction N with
  | zero =>
    intro E _ _ _ A hN hA
    have : Subsingleton E := finrank_zero_iff.mp (Nat.le_zero.mp hN)
    exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun k => k.elim0,
      ⟨fun k => k.elim0, fun k => k.elim0⟩, ⟨fun k => k.elim0, fun k => k.elim0⟩,
      fun k => k.elim0, fun x y => by simp [Subsingleton.elim x 0]⟩
  | succ N ih =>
    intro E _ _ _ A hN hA
    by_cases h0 : A = 0
    · subst h0
      exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun k => k.elim0,
        ⟨fun k => k.elim0, fun k => k.elim0⟩, ⟨fun k => k.elim0, fun k => k.elim0⟩,
        fun k => k.elim0, fun x y => by simp⟩
    obtain ⟨σ, u, v, hσ, hu, hv, huv, hAv, hAu⟩ := skew_plane hA h0
    have hvu : ⟪v, u⟫_ℝ = 0 := by rw [real_inner_comm, huv]
    have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
    have hvv : ⟪v, v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
    let F : Submodule ℝ E := (Submodule.span ℝ {u})ᗮ ⊓ (Submodule.span ℝ {v})ᗮ
    have hF : ∀ x, x ∈ F ↔ ⟪u, x⟫_ℝ = 0 ∧ ⟪v, x⟫_ℝ = 0 := fun x => by
      simp only [F, Submodule.mem_inf, Submodule.mem_orthogonal_singleton_iff_inner_right]
    have hAF : ∀ x ∈ F, A x ∈ F := by
      intro x hx
      obtain ⟨h1, h2⟩ := (hF x).mp hx
      refine (hF _).mpr ⟨?_, ?_⟩
      · have h3 := hA u x
        rw [hAu, inner_neg_left, inner_smul_left, h2, mul_zero] at h3
        linarith
      · have h3 := hA v x
        rw [hAv, inner_smul_left, h1, mul_zero] at h3
        linarith
    have hlt : finrank ℝ F < finrank ℝ E := by
      apply Submodule.finrank_lt
      intro htop
      have h1 : v ∈ F := htop ▸ Submodule.mem_top
      rw [((hF v).mp h1).2] at hvv
      exact zero_ne_one hvv
    obtain ⟨m, τ, p, q, hτ, hp, hq, hpq, hB⟩ := ih F (A.restrict hAF) (by omega)
      fun x y => hA x y
    have hcoe : ∀ f : Fin m → F, Orthonormal ℝ f → Orthonormal ℝ fun k => (f k : E) :=
      fun f hf => hf.comp_linearIsometry F.subtypeₗᵢ
    have hpF := fun k => (hF _).mp (p k).2
    have hqF := fun k => (hF _).mp (q k).2
    refine ⟨m + 1, Fin.cons σ τ, Fin.cons u fun k => (p k : E), Fin.cons v fun k => (q k : E),
      ?_, orthonormal_fin_cons hu (hcoe p hp) fun k => (hpF k).1,
      orthonormal_fin_cons hv (hcoe q hq) fun k => (hqF k).2, ?_, fun x y => ?_⟩
    · intro k
      refine Fin.cases ?_ (fun k => ?_) k
      · simpa using hσ
      · simpa using hτ k
    · intro k l
      refine Fin.cases ?_ (fun k => ?_) k <;> refine Fin.cases ?_ (fun l => ?_) l
      · simpa using huv
      · simpa using (hqF l).1
      · have := (hpF k).2
        rw [real_inner_comm] at this
        simpa using this
      · simpa using hpq k l
    · -- split off the components in the plane
      have hsplit : ∀ z : E, z - ⟪u, z⟫_ℝ • u - ⟪v, z⟫_ℝ • v ∈ F := by
        intro z
        refine (hF _).mpr ⟨?_, ?_⟩
        · simp only [inner_sub_right, inner_smul_right, huu, huv]; ring
        · simp only [inner_sub_right, inner_smul_right, hvv, hvu]; ring
      have hB' := hB ⟨_, hsplit x⟩ ⟨_, hsplit y⟩
      have e1 : ∀ (w : F) (z : E), ⟪w, (⟨_, hsplit z⟩ : F)⟫_ℝ = ⟪(w : E), z⟫_ℝ := by
        intro w z
        obtain ⟨h1, h2⟩ := (hF _).mp w.2
        rw [real_inner_comm] at h1 h2
        change ⟪(w : E), z - ⟪u, z⟫_ℝ • u - ⟪v, z⟫_ℝ • v⟫_ℝ = _
        simp only [inner_sub_right, inner_smul_right, h1, h2]; ring
      simp only [e1] at hB'
      have e2 : ⟪(⟨_, hsplit x⟩ : F), (A.restrict hAF) ⟨_, hsplit y⟩⟫_ℝ =
          ⟪x, A (y - ⟪u, y⟫_ℝ • u - ⟪v, y⟫_ℝ • v)⟫_ℝ := by
        rw [real_inner_comm, e1, real_inner_comm]
        rfl
      rw [e2, map_sub, map_sub, map_smul, map_smul, hAu, hAv] at hB'
      simp only [inner_sub_right, inner_smul_right, inner_neg_right, smul_neg] at hB'
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← hB', real_inner_comm x u, real_inner_comm x v]
      ring

/-- Section 6, last paragraph: the canonical form of an antisymmetric operator, with
`σ_1 ≥ … ≥ σ_m > 0` and `u_1, …, u_m, v_1, …, v_m` orthonormal. -/
theorem skew_canonical [FiniteDimensional ℝ E] (A : E →ₗ[ℝ] E)
    (hA : ∀ x y, ⟪A x, y⟫_ℝ = -⟪x, A y⟫_ℝ) :
    ∃ (m : ℕ) (σ : Fin m → ℝ) (u v : Fin m → E), (∀ k, 0 < σ k) ∧ Antitone σ ∧
      Orthonormal ℝ (Sum.elim u v) ∧
      ∀ x y, ⟪x, A y⟫_ℝ = ∑ k, σ k * (⟪u k, x⟫_ℝ * ⟪v k, y⟫_ℝ - ⟪v k, x⟫_ℝ * ⟪u k, y⟫_ℝ) := by
  obtain ⟨m, σ, u, v, hσ, hu, hv, huv, hB⟩ := skew_canonical_aux (finrank ℝ E) E A le_rfl hA
  let s := Tuple.sort fun k => -σ k
  have hs : Monotone ((fun k => -σ k) ∘ s) := Tuple.monotone_sort _
  refine ⟨m, σ ∘ s, u ∘ s, v ∘ s, fun k => hσ _, fun i j hij => neg_le_neg_iff.mp (hs hij),
    ⟨?_, ?_⟩, fun x y => ?_⟩
  · rintro (k | k)
    · exact hu.1 _
    · exact hv.1 _
  · rintro (k | k) (l | l) hkl
    · exact hu.2 fun h => hkl (congrArg Sum.inl (s.injective h))
    · exact huv _ _
    · exact (real_inner_comm _ _).trans (huv _ _)
    · exact hv.2 fun h => hkl (congrArg Sum.inr (s.injective h))
  · rw [hB]
    exact (Equiv.sum_comp s fun k =>
      σ k * (⟪u k, x⟫_ℝ * ⟪v k, y⟫_ℝ - ⟪v k, x⟫_ℝ * ⟪u k, y⟫_ℝ)).symm

end operator

/-- Section 6, last paragraph: a real antisymmetric matrix is
`A = Σ_k σ_k (u_k v_kᵀ - v_k u_kᵀ)` with `σ_1 ≥ … ≥ σ_m > 0`, `u_1, v_1, …, u_m, v_m` orthonormal
and `2m = rank A`. So `xᵀ A y = Σ_k σ_k (⟨u_k, x⟩⟨v_k, y⟩ - ⟨v_k, x⟩⟨u_k, y⟩)`, and
`A v_k = σ_k u_k`, `A u_k = -σ_k v_k`. -/
theorem antisymmetric_canonical {n : Type*} [Fintype n] (A : Matrix n n ℝ)
    (hA : Aᵀ = -A) :
    ∃ (m : ℕ) (σ : Fin m → ℝ) (u v : Fin m → EuclideanSpace ℝ n), (∀ k, 0 < σ k) ∧ Antitone σ ∧
      Orthonormal ℝ (Sum.elim u v) ∧
      A = ∑ k, σ k • (vecMulVec (u k) (v k) - vecMulVec (v k) (u k)) ∧
      A.rank = 2 * m ∧
      (∀ x y : n → ℝ, x ⬝ᵥ A *ᵥ y =
        ∑ k, σ k * ((u k ⬝ᵥ x) * (v k ⬝ᵥ y) - (v k ⬝ᵥ x) * (u k ⬝ᵥ y))) ∧
      ∀ k, A *ᵥ v k = σ k • (u k).ofLp ∧ A *ᵥ u k = -(σ k • (v k).ofLp) := by
  classical
  have hin : ∀ a b : EuclideanSpace ℝ n, inner ℝ a b = a.ofLp ⬝ᵥ b.ofLp := fun a b => by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
  let L : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n := toEuclideanLin A
  have hL : ∀ y, (L y).ofLp = A *ᵥ y.ofLp := fun y => rfl
  have hskew : ∀ x y, inner ℝ (L x) y = -inner ℝ x (L y) := by
    intro x y
    rw [hin, hin, hL, hL, dotProduct_mulVec, ← mulVec_transpose, hA, neg_mulVec, neg_dotProduct,
      neg_neg]
  obtain ⟨m, σ, u, v, hσ, hanti, hon, hB⟩ := skew_canonical L hskew
  have hform : ∀ x y : n → ℝ, x ⬝ᵥ A *ᵥ y =
      ∑ k, σ k * ((u k ⬝ᵥ x) * (v k ⬝ᵥ y) - (v k ⬝ᵥ x) * (u k ⬝ᵥ y)) := by
    intro x y
    have h := hB (WithLp.toLp 2 x) (WithLp.toLp 2 y)
    simp only [hin, hL] at h
    exact h
  have hentry : A = ∑ k, σ k • (vecMulVec (u k) (v k) - vecMulVec (v k) (u k)) := by
    ext i j
    have h := hform (Pi.single i 1) (Pi.single j 1)
    simp only [mulVec_single_one, single_one_dotProduct, dotProduct_single_one, col_apply] at h
    rw [h, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [vecMulVec_apply]
  have huu : ∀ k l, u k ⬝ᵥ u l = if k = l then 1 else 0 := fun k l => by
    rw [← hin]; simpa using orthonormal_iff_ite.mp hon (Sum.inl k) (Sum.inl l)
  have hvv : ∀ k l, v k ⬝ᵥ v l = if k = l then 1 else 0 := fun k l => by
    rw [← hin]; simpa using orthonormal_iff_ite.mp hon (Sum.inr k) (Sum.inr l)
  have huv : ∀ k l, u k ⬝ᵥ v l = 0 := fun k l => by
    rw [← hin]; simpa using orthonormal_iff_ite.mp hon (Sum.inl k) (Sum.inr l)
  have hvu : ∀ k l, v k ⬝ᵥ u l = 0 := fun k l => by rw [dotProduct_comm, huv]
  have hmul : ∀ y : n → ℝ, A *ᵥ y =
      ∑ k, σ k • ((v k ⬝ᵥ y) • (u k).ofLp - (u k ⬝ᵥ y) • (v k).ofLp) := by
    intro y
    ext i
    have h := hform (Pi.single i 1) y
    rw [single_one_dotProduct] at h
    rw [h, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [dotProduct_single_one, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have hAv : ∀ k, A *ᵥ v k = σ k • (u k).ofLp := by
    intro k
    rw [hmul, Finset.sum_eq_single k (fun l _ hl => by simp [hvv, huv, hl]) (by simp)]
    simp [hvv, huv]
  have hAu : ∀ k, A *ᵥ u k = -(σ k • (v k).ofLp) := by
    intro k
    rw [hmul, Finset.sum_eq_single k (fun l _ hl => by simp [huu, hvu, hl]) (by simp)]
    simp [huu, hvu]
  refine ⟨m, σ, u, v, hσ, hanti, hon, hentry, ?_, hform, fun k => ⟨hAv k, hAu k⟩⟩
  have hrange : LinearMap.range L = Submodule.span ℝ (Set.range (Sum.elim u v)) := by
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      have h1 : L y = ∑ k, σ k • ((v k ⬝ᵥ y.ofLp) • u k - (u k ⬝ᵥ y.ofLp) • v k) := by
        apply (WithLp.equiv 2 (n → ℝ)).injective
        change (L y).ofLp = _
        rw [hL, hmul]
        simp
      rw [h1]
      refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl k, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr k, rfl⟩)))
    · rw [Submodule.span_le]
      rintro _ ⟨k | k, rfl⟩
      · refine ⟨(σ k)⁻¹ • v k, ?_⟩
        apply (WithLp.equiv 2 (n → ℝ)).injective
        change (L _).ofLp = (u k).ofLp
        rw [hL, WithLp.ofLp_smul, mulVec_smul, hAv, smul_smul, inv_mul_cancel₀ (hσ k).ne', one_smul]
      · refine ⟨-((σ k)⁻¹ • u k), ?_⟩
        apply (WithLp.equiv 2 (n → ℝ)).injective
        change (L _).ofLp = (v k).ofLp
        rw [hL, WithLp.ofLp_neg, WithLp.ofLp_smul, mulVec_neg, mulVec_smul, hAu, smul_neg, neg_neg,
          smul_smul, inv_mul_cancel₀ (hσ k).ne', one_smul]
  have h1 : A.rank = finrank ℝ (LinearMap.range L) := Matrix.rank_eq_finrank_range_toLin A
    (EuclideanSpace.basisFun n ℝ).toBasis (EuclideanSpace.basisFun n ℝ).toBasis
  rw [h1, hrange, finrank_span_eq_card hon.linearIndependent]
  simp [two_mul]

section spectrum

variable {n : Type*} [Fintype n] {A : Matrix n n ℝ} {m : ℕ} {σ : Fin m → ℝ}
  {u v : Fin m → EuclideanSpace ℝ n}

theorem canonical_mulVec (hA : A = ∑ k, σ k • (vecMulVec (u k) (v k) - vecMulVec (v k) (u k)))
    (y : n → ℝ) :
    A *ᵥ y = ∑ k, σ k • ((v k ⬝ᵥ y) • (u k).ofLp - (u k ⬝ᵥ y) • (v k).ofLp) := by
  ext i
  rw [hA, mulVec, dotProduct, Finset.sum_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, vecMulVec_apply, smul_eq_mul,
    Pi.smul_apply, Pi.sub_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [dotProduct, Finset.sum_mul]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- `Aᵀ A x = Σ_k σ_k² (⟨u_k, x⟩ u_k + ⟨v_k, x⟩ v_k)`. -/
theorem canonical_gram (hon : Orthonormal ℝ (Sum.elim u v))
    (hA : A = ∑ k, σ k • (vecMulVec (u k) (v k) - vecMulVec (v k) (u k))) (x : n → ℝ) :
    (Aᵀ * A) *ᵥ x = ∑ k, σ k ^ 2 • ((u k ⬝ᵥ x) • (u k).ofLp + (v k ⬝ᵥ x) • (v k).ofLp) ∧
      ∀ k, u k ⬝ᵥ ((Aᵀ * A) *ᵥ x) = σ k ^ 2 * (u k ⬝ᵥ x) ∧
        v k ⬝ᵥ ((Aᵀ * A) *ᵥ x) = σ k ^ 2 * (v k ⬝ᵥ x) := by
  classical
  have hin : ∀ a b : EuclideanSpace ℝ n, inner ℝ a b = a.ofLp ⬝ᵥ b.ofLp := fun a b => by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
  have huu : ∀ k l, u k ⬝ᵥ u l = if k = l then 1 else 0 := fun k l => by
    rw [← hin]; simpa using orthonormal_iff_ite.mp hon (Sum.inl k) (Sum.inl l)
  have hvv : ∀ k l, v k ⬝ᵥ v l = if k = l then 1 else 0 := fun k l => by
    rw [← hin]; simpa using orthonormal_iff_ite.mp hon (Sum.inr k) (Sum.inr l)
  have huv : ∀ k l, u k ⬝ᵥ v l = 0 := fun k l => by
    rw [← hin]; simpa using orthonormal_iff_ite.mp hon (Sum.inl k) (Sum.inr l)
  have hvu : ∀ k l, v k ⬝ᵥ u l = 0 := fun k l => by rw [dotProduct_comm, huv]
  have hT : Aᵀ = -A := by
    rw [hA, transpose_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [transpose_smul, transpose_sub, transpose_vecMulVec, transpose_vecMulVec, ← smul_neg,
      neg_sub]
  have hu : ∀ k y, u k ⬝ᵥ (A *ᵥ y) = σ k * (v k ⬝ᵥ y) := by
    intro k y
    rw [canonical_mulVec hA, dotProduct_sum,
      Finset.sum_eq_single k (fun l _ hl => by simp [huu, huv, hl.symm]) (by simp)]
    simp [huu, huv]
  have hv : ∀ k y, v k ⬝ᵥ (A *ᵥ y) = -(σ k * (u k ⬝ᵥ y)) := by
    intro k y
    rw [canonical_mulVec hA, dotProduct_sum,
      Finset.sum_eq_single k (fun l _ hl => by simp [hvv, hvu, hl.symm]) (by simp)]
    simp [hvv, hvu]
  have h1 : (Aᵀ * A) *ᵥ x = -(A *ᵥ (A *ᵥ x)) := by
    rw [hT, neg_mul, neg_mulVec, mulVec_mulVec]
  refine ⟨?_, fun k => ⟨?_, ?_⟩⟩
  · rw [h1, canonical_mulVec hA (A *ᵥ x), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hu, hv]
    module
  · rw [h1, dotProduct_neg, hu, hv]; ring
  · rw [h1, dotProduct_neg, hv, hu]; ring

/-- Section 6, last paragraph. Let `A = Σ_k σ_k (u_k v_kᵀ - v_k u_kᵀ)` be the canonical form. The
complex vectors `u_k ± i v_k` are eigenvectors with eigenvalues `± i σ_k`. The vectors `u_k`, `v_k`
are eigenvectors of `Aᵀ A` with eigenvalue `σ_k²`, and `A` vanishes on their orthogonal complement:
so the nonzero singular values are the `σ_k`, each twice. When the `σ_k` are distinct, the plane
`span(u_k, v_k)` is the eigenspace of `Aᵀ A` for `σ_k²`, so `A` determines it. -/
theorem antisymmetric_spectrum (hσ : ∀ k, 0 < σ k) (hon : Orthonormal ℝ (Sum.elim u v))
    (hA : A = ∑ k, σ k • (vecMulVec (u k) (v k) - vecMulVec (v k) (u k)))
    (hAuv : ∀ k, A *ᵥ v k = σ k • (u k).ofLp ∧ A *ᵥ u k = -(σ k • (v k).ofLp)) :
    (∀ k, A.map ((↑) : ℝ → ℂ) *ᵥ (fun i => (u k i : ℂ) + Complex.I * v k i) =
        (Complex.I * σ k) • fun i => (u k i : ℂ) + Complex.I * v k i) ∧
      (∀ k, A.map ((↑) : ℝ → ℂ) *ᵥ (fun i => (u k i : ℂ) - Complex.I * v k i) =
        (-(Complex.I * σ k)) • fun i => (u k i : ℂ) - Complex.I * v k i) ∧
      (∀ k, (Aᵀ * A) *ᵥ u k = σ k ^ 2 • (u k).ofLp ∧ (Aᵀ * A) *ᵥ v k = σ k ^ 2 • (v k).ofLp) ∧
      (∀ x : n → ℝ, (∀ k, u k ⬝ᵥ x = 0 ∧ v k ⬝ᵥ x = 0) → A *ᵥ x = 0) ∧
      (Function.Injective σ → ∀ k (x : n → ℝ),
        (Aᵀ * A) *ᵥ x = σ k ^ 2 • x ↔ x ∈ Submodule.span ℝ {(u k).ofLp, (v k).ofLp}) := by
  have hc : ∀ (k : Fin m) (c : ℂ), A.map ((↑) : ℝ → ℂ) *ᵥ (fun i => (u k i : ℂ) + c * v k i) =
      fun i => -((σ k : ℂ) * v k i) + c * (σ k * u k i) := by
    intro k c
    ext i
    have h1 := congrArg ((↑) : ℝ → ℂ) (congrFun (hAuv k).1 i)
    have h2 := congrArg ((↑) : ℝ → ℂ) (congrFun (hAuv k).2 i)
    simp only [mulVec, dotProduct, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Complex.ofReal_sum,
      Complex.ofReal_mul, Complex.ofReal_neg] at h1 h2
    simp only [mulVec, dotProduct, map_apply, mul_add, Finset.sum_add_distrib]
    rw [h2, ← h1, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have hG : ∀ k, (Aᵀ * A) *ᵥ u k = σ k ^ 2 • (u k).ofLp ∧
      (Aᵀ * A) *ᵥ v k = σ k ^ 2 • (v k).ofLp := by
    intro k
    have hT : Aᵀ = -A := by
      rw [hA, transpose_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [transpose_smul, transpose_sub, transpose_vecMulVec, transpose_vecMulVec, ← smul_neg,
        neg_sub]
    constructor
    · rw [hT, neg_mul, neg_mulVec, ← mulVec_mulVec, (hAuv k).2, mulVec_neg, mulVec_smul,
        (hAuv k).1]
      module
    · rw [hT, neg_mul, neg_mulVec, ← mulVec_mulVec, (hAuv k).1, mulVec_smul, (hAuv k).2]
      module
  refine ⟨fun k => ?_, fun k => ?_, hG, fun x hx => ?_, fun hinj k x => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [hc]
    ext i
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination (-(σ k : ℂ) * v k i) * Complex.I_sq
  · have h := hc k (-Complex.I)
    simp only [neg_mul, ← sub_eq_add_neg] at h
    rw [h]
    ext i
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination (-(σ k : ℂ) * v k i) * Complex.I_sq
  · rw [canonical_mulVec hA]
    exact Finset.sum_eq_zero fun k _ => by rw [(hx k).1, (hx k).2]; simp
  · obtain ⟨h1, h2⟩ := canonical_gram hon hA x
    have hne : ∀ l, l ≠ k → σ l ^ 2 ≠ σ k ^ 2 := fun l hl h3 =>
      hl (hinj ((sq_eq_sq₀ (hσ l).le (hσ k).le).mp h3))
    have h3 : ∀ l, l ≠ k → u l ⬝ᵥ x = 0 ∧ v l ⬝ᵥ x = 0 := by
      intro l hl
      obtain ⟨e1, e2⟩ := h2 l
      rw [h, dotProduct_smul, smul_eq_mul] at e1 e2
      have h4 := sub_ne_zero.mpr (hne l hl)
      exact ⟨(mul_eq_zero.mp (by linear_combination -e1 :
          (σ l ^ 2 - σ k ^ 2) * (u l ⬝ᵥ x) = 0)).resolve_left h4,
        (mul_eq_zero.mp (by linear_combination -e2 :
          (σ l ^ 2 - σ k ^ 2) * (v l ⬝ᵥ x) = 0)).resolve_left h4⟩
    rw [h, Finset.sum_eq_single k (fun l _ hl => by rw [(h3 l hl).1, (h3 l hl).2]; simp)
      (by simp)] at h1
    have h5 := smul_right_injective _ (pow_ne_zero 2 (hσ k).ne') h1
    rw [h5]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  · obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp h
    rw [mulVec_add, mulVec_smul, mulVec_smul, (hG k).1, (hG k).2]
    module

end spectrum

end OAG
