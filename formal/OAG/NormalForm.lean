/-
The normal form of a cross-role family at a root, and the positive-scalar form of the
projective test (Corollary 3.4). Paper labels: `prop:normalform` ("Proposition (normal
form)") and `cor:positive` ("Corollary (positive scalars)").

Conventions are those of `OAG/RoleComplete.lean`: an edge map is `T i j : WK j ≃ₗ[K] WQ i`,
`a.trans b` is `b ∘ a`, and `e.symm` is `e⁻¹`. Fix a root `r`. The root gauges are
`C^Q_i = T_{iQ←rK}` and `C^K_j = V_j⁻¹ T_{jQ←rK}` (`V_j = T_{jQ←jK}`), both from `WK r`, and
the transported loop is `Ĥ_ij = (C^Q_i)⁻¹ T_{iQ←jK} C^K_j : WK r → WK r`. Edge maps are given
on all pairs, so (a)-(e) below hold for all pairs `i j` with no routing hypotheses.
-/
import OAG.RoleComplete

namespace OAG

section normalForm

variable {K : Type*} [CommRing K] {ι : Type*}
variable {WQ WK : ι → Type*} [∀ i, AddCommGroup (WQ i)] [∀ i, Module K (WQ i)]
  [∀ i, AddCommGroup (WK i)] [∀ i, Module K (WK i)]

/-- The root query gauge `C^Q_i = T_{iQ←rK}`. -/
def nfQ (T : ∀ i j, WK j ≃ₗ[K] WQ i) (r i : ι) : WK r ≃ₗ[K] WQ i := T i r

/-- The root key gauge `C^K_j = V_j⁻¹ T_{jQ←rK}`. -/
def nfK (T : ∀ i j, WK j ≃ₗ[K] WQ i) (r j : ι) : WK r ≃ₗ[K] WK j :=
  (T j r).trans (T j j).symm

/-- The transported loop `Ĥ_ij = (C^Q_i)⁻¹ T_{iQ←jK} C^K_j`, an automorphism of `WK r`. -/
def nfLoop (T : ∀ i j, WK j ≃ₗ[K] WQ i) (r i j : ι) : WK r ≃ₗ[K] WK r :=
  (nfK T r j).trans ((T i j).trans (nfQ T r i).symm)

/-- **Proposition (normal form)** (a): `Ĥ_ij = T_{iQ←rK}⁻¹ H^{QK}_{ijr} T_{iQ←rK}`. -/
theorem nfLoop_eq_roleHol (T : ∀ i j, WK j ≃ₗ[K] WQ i) (r i j : ι) :
    nfLoop T r i j = (T i r).trans ((roleHol T i j r).trans (T i r).symm) := by
  ext x
  simp [nfLoop, nfQ, nfK, roleHol]

/-- **Proposition (normal form)** (b): `Ĥ_ir = 1`. -/
theorem nfLoop_root (T : ∀ i j, WK j ≃ₗ[K] WQ i) (r i : ι) :
    nfLoop T r i r = LinearEquiv.refl K (WK r) := by
  ext x
  simp [nfLoop, nfQ, nfK]

/-- **Proposition (normal form)** (b): `Ĥ_ii = 1`. -/
theorem nfLoop_self (T : ∀ i j, WK j ≃ₗ[K] WQ i) (r i : ι) :
    nfLoop T r i i = LinearEquiv.refl K (WK r) := by
  ext x
  simp [nfLoop, nfQ, nfK]

/-- **Proposition (normal form)** (c): `T_{iQ←jK} = C^Q_i Ĥ_ij (C^K_j)⁻¹`. -/
theorem nf_factor (T : ∀ i j, WK j ≃ₗ[K] WQ i) (r i j : ι) :
    T i j = (nfK T r j).symm.trans ((nfLoop T r i j).trans (nfQ T r i)) := by
  ext x
  simp [nfLoop]

/-- Under a bi-gauge the root gauges transform as `C^Q_i ↦ g^Q_i C^Q_i (g^K_r)⁻¹` and
`C^K_j ↦ g^K_j C^K_j (g^K_r)⁻¹`. -/
theorem nfQ_biGauge (T : ∀ i j, WK j ≃ₗ[K] WQ i) (gQ : ∀ i, WQ i ≃ₗ[K] WQ i)
    (gK : ∀ i, WK i ≃ₗ[K] WK i) (r i : ι) :
    nfQ (biGauge T gQ gK) r i = (gK r).symm.trans ((nfQ T r i).trans (gQ i)) := rfl

theorem nfK_biGauge (T : ∀ i j, WK j ≃ₗ[K] WQ i) (gQ : ∀ i, WQ i ≃ₗ[K] WQ i)
    (gK : ∀ i, WK i ≃ₗ[K] WK i) (r j : ι) :
    nfK (biGauge T gQ gK) r j = (gK r).symm.trans ((nfK T r j).trans (gK j)) := by
  ext x
  simp [nfK, biGauge]

/-- **Proposition (normal form)** (d): under the bi-gauge `(g^Q, g^K)` every transported
loop is conjugated by the one root key gauge: `Ĥ'_ij = g^K_r Ĥ_ij (g^K_r)⁻¹`. -/
theorem nfLoop_biGauge (T : ∀ i j, WK j ≃ₗ[K] WQ i) (gQ : ∀ i, WQ i ≃ₗ[K] WQ i)
    (gK : ∀ i, WK i ≃ₗ[K] WK i) (r i j : ι) :
    nfLoop (biGauge T gQ gK) r i j = (gK r).symm.trans ((nfLoop T r i j).trans (gK r)) := by
  ext x
  simp [nfLoop, nfQ, nfK, biGauge]

/-- **Proposition (normal form)** (e), completeness, with the explicit gauges: if the
transported loops of `T'` are those of `T` conjugated by one `g : WK r ≃ WK r`, then `T'` is
the bi-gauge transform of `T` with `g^Q_i = C'^Q_i g (C^Q_i)⁻¹` and
`g^K_j = C'^K_j g (C^K_j)⁻¹`. -/
theorem nf_complete_explicit (T T' : ∀ i j, WK j ≃ₗ[K] WQ i) (r : ι)
    (g : WK r ≃ₗ[K] WK r)
    (hg : ∀ i j, nfLoop T' r i j = g.symm.trans ((nfLoop T r i j).trans g)) (i j : ι) :
    T' i j = biGauge T (fun i => (nfQ T r i).symm.trans (g.trans (nfQ T' r i)))
      (fun j => (nfK T r j).symm.trans (g.trans (nfK T' r j))) i j := by
  rw [nf_factor T' r i j, hg i j]
  ext x
  simp [biGauge, nfLoop]

/-- **Proposition (normal form)** (d) and (e) together: two families are related by a
bi-gauge exactly when their transported loops at `r` are simultaneously conjugate. -/
theorem nf_complete (T T' : ∀ i j, WK j ≃ₗ[K] WQ i) (r : ι) :
    (∃ (gQ : ∀ i, WQ i ≃ₗ[K] WQ i) (gK : ∀ i, WK i ≃ₗ[K] WK i), T' = biGauge T gQ gK) ↔
      ∃ g : WK r ≃ₗ[K] WK r,
        ∀ i j, nfLoop T' r i j = g.symm.trans ((nfLoop T r i j).trans g) := by
  constructor
  · rintro ⟨gQ, gK, rfl⟩
    exact ⟨gK r, fun i j => nfLoop_biGauge T gQ gK r i j⟩
  · rintro ⟨g, hg⟩
    refine ⟨fun i => (nfQ T r i).symm.trans (g.trans (nfQ T' r i)),
      fun j => (nfK T r j).symm.trans (g.trans (nfK T' r j)), ?_⟩
    funext i j
    exact nf_complete_explicit T T' r g hg i j

/-- **Proposition (normal form)** (3) as the note states it, on routed edges only. Assume
every token is routed to itself and `r` is routed as a source to every token. Two families
agree with a bi-gauge transform of each other on every routed edge exactly when their
transported loops at `r` are simultaneously conjugate on every routed edge. -/
theorem nf_complete_routed (routed : ι → ι → Prop) (hself : ∀ t, routed t t) (r : ι)
    (hroot : ∀ i, routed r i) (T T' : ∀ i j, WK j ≃ₗ[K] WQ i) :
    (∃ (gQ : ∀ i, WQ i ≃ₗ[K] WQ i) (gK : ∀ i, WK i ≃ₗ[K] WK i),
        ∀ i j, routed j i → T' i j = biGauge T gQ gK i j) ↔
      ∃ g : WK r ≃ₗ[K] WK r,
        ∀ i j, routed j i → nfLoop T' r i j = g.symm.trans ((nfLoop T r i j).trans g) := by
  constructor
  · rintro ⟨gQ, gK, h⟩
    refine ⟨gK r, fun i j hji => ?_⟩
    rw [← nfLoop_biGauge T gQ gK r i j]
    simp only [nfLoop, nfQ, nfK]
    rw [h i j hji, h i r (hroot i), h j r (hroot j), h j j (hself j)]
  · rintro ⟨g, hg⟩
    refine ⟨fun i => (nfQ T r i).symm.trans (g.trans (nfQ T' r i)),
      fun j => (nfK T r j).symm.trans (g.trans (nfK T' r j)), fun i j hji => ?_⟩
    rw [nf_factor T' r i j, hg i j hji]
    ext x
    simp [biGauge, nfLoop]

end normalForm

/-! ### Positive scalars -/

section positive

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {ι : Type*}
variable {WQ WK : ι → Type*} [∀ i, AddCommGroup (WQ i)] [∀ i, Module K (WQ i)]
  [∀ i, AddCommGroup (WK i)] [∀ i, Module K (WK i)]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- If `T x = μ • C x` for all `x` with `μ ≠ 0`, then `T⁻¹ y = μ⁻¹ • C⁻¹ y`. -/
theorem symm_apply_of_smul₀ {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N]
    [Module K N] (T C : M ≃ₗ[K] N) (μ : K) (hμ : μ ≠ 0) (h : ∀ x, T x = μ • C x) (y : N) :
    T.symm y = μ⁻¹ • C.symm y := by
  apply T.injective
  rw [LinearEquiv.apply_symm_apply, map_smul, h, LinearEquiv.apply_symm_apply, smul_smul,
    inv_mul_cancel₀ hμ, one_smul]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The loop of a scalar factorization: if `T_{iQ←jK} = μ_ij C^Q_i (C^K_j)⁻¹` on the four
edges of the triangle `(i, j, k)`, with `μ_jj`, `μ_ik` nonzero, then
`H^{QK}_{ijk} = (μ_ij μ_jk / (μ_jj μ_ik)) • id`. -/
theorem roleHol_of_smulFactor (T : ∀ i j, WK j ≃ₗ[K] WQ i) (r : ι) (μ : ι → ι → K)
    (CQ : ∀ i, WK r ≃ₗ[K] WQ i) (CK : ∀ j, WK r ≃ₗ[K] WK j) (i j k : ι)
    (hjj0 : μ j j ≠ 0) (hik0 : μ i k ≠ 0)
    (hij : ∀ x, T i j x = μ i j • CQ i ((CK j).symm x))
    (hjj : ∀ x, T j j x = μ j j • CQ j ((CK j).symm x))
    (hjk : ∀ x, T j k x = μ j k • CQ j ((CK k).symm x))
    (hik : ∀ x, T i k x = μ i k • CQ i ((CK k).symm x)) (y : WQ i) :
    roleHol T i j k y = (μ i j * μ j k / (μ j j * μ i k)) • y := by
  have hik' := symm_apply_of_smul₀ (T i k) ((CK k).symm.trans (CQ i)) (μ i k) hik0
    (fun x => by simpa using hik x) y
  have hjj' := symm_apply_of_smul₀ (T j j) ((CK j).symm.trans (CQ j)) (μ j j) hjj0
    (fun x => by simpa using hjj x)
  simp only [roleHol, LinearEquiv.trans_apply, hik', hjj', hij, hjk, map_smul,
    LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm, LinearEquiv.symm_apply_apply,
    LinearEquiv.apply_symm_apply, smul_smul]
  congr 1
  field_simp

/-- **Corollary (positive scalars).** Assume every token is routed to itself and `r` is
routed as a source to every token. Every role-complete loop through the root on a routed
edge is `c • id` with `c > 0` if and only if there are invertible `C^Q_i`, `C^K_j` and
scalars `μ_ij > 0` on routed edges with `T_{iQ←jK} = μ_ij C^Q_i (C^K_j)⁻¹` there. -/
theorem starpos_iff (routed : ι → ι → Prop) (hself : ∀ t, routed t t) (r : ι)
    (hroot : ∀ i, routed r i) (T : ∀ i j, WK j ≃ₗ[K] WQ i) :
    (∀ i j, routed j i → ∃ c : K, 0 < c ∧ ∀ y, roleHol T i j r y = c • y) ↔
      ∃ (μ : ι → ι → K) (CQ : ∀ i, WK r ≃ₗ[K] WQ i) (CK : ∀ j, WK r ≃ₗ[K] WK j),
        (∀ i j, routed j i → 0 < μ i j) ∧
          ∀ i j, routed j i → ∀ x, T i j x = μ i j • CQ i ((CK j).symm x) := by
  classical
  constructor
  · intro h1
    refine ⟨fun i j => if h : routed j i then (h1 i j h).choose else 1,
      fun i => T i r, fun j => (T j r).trans (T j j).symm, fun i j hji => ?_,
      fun i j hji x => ?_⟩
    · simpa [hji] using (h1 i j hji).choose_spec.1
    · have hμ := (h1 i j hji).choose_spec.2 (T i r ((T j r).symm (T j j x)))
      simp only [roleHol, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
        LinearEquiv.apply_symm_apply] at hμ
      simp only [hji, ↓reduceDIte, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm]
      exact hμ
  · rintro ⟨μ, CQ, CK, hpos, hC⟩ i j hji
    refine ⟨μ i j * μ j r / (μ j j * μ i r), ?_, fun y => ?_⟩
    · have := hpos i j hji; have := hpos j r (hroot j); have := hpos j j (hself j)
      have := hpos i r (hroot i)
      positivity
    · exact roleHol_of_smulFactor T r μ CQ CK i j r (hpos j j (hself j)).ne'
        (hpos i r (hroot i)).ne' (hC i j hji) (hC j j (hself j)) (hC j r (hroot j))
        (hC i r (hroot i)) y

/-- **Corollary (positive scalars)**, the counterexample family on three tokens (the note's
tokens 1, 2, 3 are `0, 1, 2`): every edge map is the identity of `M` except
`T_{3Q←2K} = -1`. -/
def negEdge (M : Type*) [AddCommGroup M] [Module K M] (i j : Fin 3) : M ≃ₗ[K] M :=
  if i = 2 ∧ j = 1 then LinearEquiv.neg K else LinearEquiv.refl K M

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The loop `H^{QK}_{321}` of the counterexample is `-1`. -/
theorem negEdge_loop (M : Type*) [AddCommGroup M] [Module K M] (y : M) :
    roleHol (WQ := fun _ => M) (WK := fun _ => M) (negEdge (K := K) M) 2 1 0 y = -y := by
  simp [roleHol, negEdge]

/-- **Corollary (positive scalars)**, the counterexample: on a nonzero module, under the
causal routing `j ≤ i`, the family `negEdge` has no factorization
`T_{iQ←jK} = μ_ij C^Q_i (C^K_j)⁻¹` with every `μ_ij > 0`, because the loop of any such
factorization is `(μ_32 μ_21 / (μ_22 μ_31)) • id`, a positive scalar, while the loop is `-1`.
(It does factor with signed scalars, by `starproj_tfae`, since `-1` is a scalar.) -/
theorem negEdge_not_pos (M : Type*) [AddCommGroup M] [Module K M] [Nontrivial M] :
    ¬ ∃ (μ : Fin 3 → Fin 3 → K) (CQ : Fin 3 → (M ≃ₗ[K] M)) (CK : Fin 3 → (M ≃ₗ[K] M)),
      (∀ i j, j ≤ i → 0 < μ i j) ∧
        ∀ i j, j ≤ i → ∀ x, negEdge (K := K) M i j x = μ i j • CQ i ((CK j).symm x) := by
  rintro ⟨μ, CQ, CK, hpos, hC⟩
  obtain ⟨y, hy⟩ := exists_ne (0 : M)
  have hloop := roleHol_of_smulFactor (WQ := fun _ => M) (WK := fun _ => M)
    (negEdge (K := K) M) 0 μ CQ CK 2 1 0 (hpos 1 1 le_rfl).ne' (hpos 2 0 (by decide)).ne'
    (hC 2 1 (by decide)) (hC 1 1 le_rfl) (hC 1 0 (by decide)) (hC 2 0 (by decide)) y
  rw [negEdge_loop] at hloop
  have hc : 0 < μ 2 1 * μ 1 0 / (μ 1 1 * μ 2 0) := by
    have := hpos 2 1 (by decide); have := hpos 1 0 (by decide)
    have := hpos 1 1 le_rfl; have := hpos 2 0 (by decide)
    positivity
  have h0 : (μ 2 1 * μ 1 0 / (μ 1 1 * μ 2 0) + 1) • y = 0 := by
    rw [add_smul, one_smul, ← hloop, neg_add_cancel]
  rcases smul_eq_zero.mp h0 with h | h
  · linarith
  · exact hy h

end positive

end OAG
