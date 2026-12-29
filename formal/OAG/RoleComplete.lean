/-
Section 3 of "When is operator-valued attention more than scalar attention?":
the role-complete loop, its bi-gauge covariance, and Theorem 3.3 (Theorem A of the
introduction) with its projective form Corollary 3.4, together with Example 2.1, Remark 4.7 and Remark 5.4.

Each token `t` carries a query fiber `WQ t` and a key fiber `WK t`; an edge map is an
invertible `T i j : WK j ≃ₗ[K] WQ i` (the map `T_{iQ←jK}` of the note). Edge maps are
given for every pair of tokens, but every hypothesis and conclusion below is restricted
to routed edges or routed triangles; the values on unrouted pairs play no role.
`routed j i` means that `j` is routed as a source to the receiver `i`.
-/
import OAG.Curvature

namespace OAG

variable {K : Type*} [CommRing K] {ι : Type*}
variable {WQ WK : ι → Type*} [∀ i, AddCommGroup (WQ i)] [∀ i, Module K (WQ i)]
  [∀ i, AddCommGroup (WK i)] [∀ i, Module K (WK i)]

/-- The role-complete triangle holonomy of Definition 3.1,
`H^{QK}_{ijk} = T_{iQ←jK} V_j^{-1} T_{jQ←kK} T_{iQ←kK}^{-1}`, with role bridge
`V_j = T_{jQ←jK}`. (`a.trans b` is `b ∘ a`.) -/
def roleHol (T : ∀ i j, WK j ≃ₗ[K] WQ i) (i j k : ι) : WQ i ≃ₗ[K] WQ i :=
  (T i k).symm.trans ((T j k).trans ((T j j).symm.trans (T i j)))

/-- Independent query and key gauges act on edge maps by
`T_{iQ←jK} ↦ g^Q_i T_{iQ←jK} (g^K_j)^{-1}`. -/
def biGauge (T : ∀ i j, WK j ≃ₗ[K] WQ i) (gQ : ∀ i, WQ i ≃ₗ[K] WQ i)
    (gK : ∀ i, WK i ≃ₗ[K] WK i) (i j : ι) : WK j ≃ₗ[K] WQ i :=
  (gK j).symm.trans ((T i j).trans (gQ i))

/-- **Lemma 3.2.** The role-complete loop is bi-gauge covariant:
`H^{QK}_{ijk} ↦ g^Q_i H^{QK}_{ijk} (g^Q_i)^{-1}`. -/
theorem roleHol_biGauge (T : ∀ i j, WK j ≃ₗ[K] WQ i) (gQ : ∀ i, WQ i ≃ₗ[K] WQ i)
    (gK : ∀ i, WK i ≃ₗ[K] WK i) (i j k : ι) :
    roleHol (biGauge T gQ gK) i j k = (gQ i).symm.trans ((roleHol T i j k).trans (gQ i)) := by
  ext x
  simp [roleHol, biGauge]

/-- **Theorem 3.3** (Theorem A). Role-complete star flatness is removability.
Assume every token is routed to itself and `r` is routed as a source to every token.
For invertible cross-role edge maps the following are equivalent:
(1) `H^{QK}_{ijr} = I` for every routed edge `j → i`;
(2) there are invertible `C^Q_i : WK r → WQ i`, `C^K_j : WK r → WK j` with
    `T_{iQ←jK} = C^Q_i (C^K_j)^{-1}` on every routed edge;
(3) `H^{QK}_{ijk} = I` for every routed triangle. -/
theorem starflat_tfae (routed : ι → ι → Prop) (hself : ∀ t, routed t t) (r : ι)
    (hroot : ∀ i, routed r i) (T : ∀ i j, WK j ≃ₗ[K] WQ i) :
    List.TFAE
      [ ∀ i j, routed j i → roleHol T i j r = LinearEquiv.refl K (WQ i),
        ∃ (CQ : ∀ i, WK r ≃ₗ[K] WQ i) (CK : ∀ j, WK r ≃ₗ[K] WK j),
          ∀ i j, routed j i → T i j = (CK j).symm.trans (CQ i),
        ∀ i j k, routed j i → routed k j → routed k i →
          roleHol T i j k = LinearEquiv.refl K (WQ i) ] := by
  tfae_have 1 → 2 := by
    intro h1
    refine ⟨fun i => T i r, fun j => (T j r).trans (T j j).symm, fun i j hji => ?_⟩
    have h := h1 i j hji
    ext x
    have hx := congrArg (fun f : WQ i ≃ₗ[K] WQ i => f (T i r ((T j r).symm (T j j x)))) h
    simp [roleHol] at hx
    simpa using hx
  tfae_have 2 → 3 := by
    rintro ⟨CQ, CK, hC⟩ i j k hji hkj hki
    have hV := hC j j (hself j)
    rw [roleHol, hC i j hji, hC j k hkj, hC i k hki, hV]
    ext x
    simp
  tfae_have 3 → 1 := fun h3 i j hji => h3 i j r hji (hroot j) (hroot i)
  tfae_finish

/-- **Theorem 3.3**, the explicit gauges: under (1), the factorization holds with
`C^Q_i = T_{iQ←rK}` and `C^K_j = V_j^{-1} T_{jQ←rK}`. -/
theorem starflat_explicit (routed : ι → ι → Prop) (r : ι) (T : ∀ i j, WK j ≃ₗ[K] WQ i)
    (h1 : ∀ i j, routed j i → roleHol T i j r = LinearEquiv.refl K (WQ i))
    (i j : ι) (hji : routed j i) :
    T i j = ((T j r).trans (T j j).symm).symm.trans (T i r) := by
  have h := h1 i j hji
  ext x
  have hx := congrArg (fun f : WQ i ≃ₗ[K] WQ i => f (T i r ((T j r).symm (T j j x)))) h
  simp [roleHol] at hx
  simpa using hx

/-- **Theorem 3.3**, last statement: after the gauge change `w̃_j = (C^K_j)^{-1} w_j`,
`ỹ_i = (C^Q_i)^{-1} y_i`, the layer is ordinary scalar attention in the single fiber
`WK r`, for any weights. -/
theorem starflat_scalar_attention (routed : ι → ι → Prop) (r : ι)
    (T : ∀ i j, WK j ≃ₗ[K] WQ i) (CQ : ∀ i, WK r ≃ₗ[K] WQ i) (CK : ∀ j, WK r ≃ₗ[K] WK j)
    (hC : ∀ i j, routed j i → T i j = (CK j).symm.trans (CQ i))
    (i : ι) (s : Finset ι) (hs : ∀ j ∈ s, routed j i) (α : ι → K) (w : ∀ j, WK j) :
    (CQ i).symm (∑ j ∈ s, α j • T i j (w j)) = ∑ j ∈ s, α j • (CK j).symm (w j) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [hC i j (hs j hj)]
  simp

/-! ### The projective form: scalar loops are scalar attention

The split of an effective edge map into a scalar weight and a transport is not unique, so
the question "is the layer scalar attention" asks for a factorization up to a nonzero
scalar on each edge. The loop condition becomes "a scalar multiple of the identity". -/

/-- `f` is the scalar `μ` times the identity. -/
def IsScalar (μ : Kˣ) {M : Type*} [AddCommGroup M] [Module K M] (f : M ≃ₗ[K] M) : Prop :=
  ∀ x, f x = (μ : K) • x

/-- If `T x = μ • C x` for all `x`, then `T⁻¹ y = μ⁻¹ • C⁻¹ y`. -/
theorem symm_apply_of_smul {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N]
    [Module K N] (T C : M ≃ₗ[K] N) (μ : Kˣ) (h : ∀ x, T x = (μ : K) • C x) (y : N) :
    T.symm y = ((μ⁻¹ : Kˣ) : K) • C.symm y := by
  apply T.injective
  rw [LinearEquiv.apply_symm_apply, map_smul, h, LinearEquiv.apply_symm_apply, smul_smul,
    Units.inv_mul, one_smul]

/-- **Corollary 3.4** (projective form of Theorem 3.3). Assume every token is routed to
itself and `r` is routed as a source to every token. For invertible cross-role edge maps
the following are equivalent:
(1) `H^{QK}_{ijr}` is a nonzero scalar multiple of the identity for every routed edge;
(2) there are invertible `C^Q_i`, `C^K_j` and nonzero scalars `μ_ij` with
    `T_{iQ←jK} = μ_ij C^Q_i (C^K_j)^{-1}` on every routed edge;
(3) `H^{QK}_{ijk}` is a nonzero scalar multiple of the identity for every routed triangle. -/
theorem starproj_tfae (routed : ι → ι → Prop) (hself : ∀ t, routed t t) (r : ι)
    (hroot : ∀ i, routed r i) (T : ∀ i j, WK j ≃ₗ[K] WQ i) :
    List.TFAE
      [ ∀ i j, routed j i → ∃ μ : Kˣ, IsScalar μ (roleHol T i j r),
        ∃ (μ : ι → ι → Kˣ) (CQ : ∀ i, WK r ≃ₗ[K] WQ i) (CK : ∀ j, WK r ≃ₗ[K] WK j),
          ∀ i j, routed j i → ∀ x, T i j x = (μ i j : K) • CQ i ((CK j).symm x),
        ∀ i j k, routed j i → routed k j → routed k i →
          ∃ μ : Kˣ, IsScalar μ (roleHol T i j k) ] := by
  classical
  tfae_have 1 → 2 := by
    intro h1
    refine ⟨fun i j => if h : routed j i then (h1 i j h).choose else 1,
      fun i => T i r, fun j => (T j r).trans (T j j).symm, fun i j hji x => ?_⟩
    have hμ := (h1 i j hji).choose_spec (T i r ((T j r).symm (T j j x)))
    simp only [roleHol, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.apply_symm_apply] at hμ
    simp only [hji, ↓reduceDIte, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm]
    exact hμ
  tfae_have 2 → 3 := by
    rintro ⟨μ, CQ, CK, hC⟩ i j k hji hkj hki
    refine ⟨μ i j * (μ j j)⁻¹ * μ j k * (μ i k)⁻¹, fun y => ?_⟩
    have hik := symm_apply_of_smul (T i k) ((CK k).symm.trans (CQ i)) (μ i k)
      (fun x => by simpa using hC i k hki x) y
    have hjj := symm_apply_of_smul (T j j) ((CK j).symm.trans (CQ j)) (μ j j)
      (fun x => by simpa using hC j j (hself j) x)
    simp only [roleHol, LinearEquiv.trans_apply, hik, hjj, hC i j hji, hC j k hkj, map_smul,
      LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm, LinearEquiv.symm_apply_apply,
      LinearEquiv.apply_symm_apply, smul_smul]
    congr 1
    push_cast
    ring
  tfae_have 3 → 1 := fun h3 i j hji => h3 i j r hji (hroot j) (hroot i)
  tfae_finish

/-- **Corollary 3.4**, last statement: under (2), after the gauge change
`w̃_j = (C^K_j)^{-1} w_j`, `ỹ_i = (C^Q_i)^{-1} y_i`, the layer is scalar mixing in the
single fiber `WK r` with coefficients `α_ij μ_ij`. -/
theorem starproj_scalar_attention (routed : ι → ι → Prop) (r : ι)
    (T : ∀ i j, WK j ≃ₗ[K] WQ i) (μ : ι → ι → Kˣ) (CQ : ∀ i, WK r ≃ₗ[K] WQ i)
    (CK : ∀ j, WK r ≃ₗ[K] WK j)
    (hC : ∀ i j, routed j i → ∀ x, T i j x = (μ i j : K) • CQ i ((CK j).symm x))
    (i : ι) (s : Finset ι) (hs : ∀ j ∈ s, routed j i) (α : ι → K) (w : ∀ j, WK j) :
    (CQ i).symm (∑ j ∈ s, α j • T i j (w j)) = ∑ j ∈ s, (α j * μ i j) • (CK j).symm (w j) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [hC i j (hs j hj), map_smul, map_smul, LinearEquiv.symm_apply_apply, smul_smul]

/-! ### The collapsed single-fiber loop is not bi-gauge covariant -/

section collapsed

variable {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]

/-- The collapsed loop `T_{i←j} T_{j←k} T_{i←k}^{-1}` (one fiber per token). -/
def collapsedHol (T : ∀ i j, W j ≃ₗ[K] W i) (i j k : ι) : W i ≃ₗ[K] W i :=
  (T i k).symm.trans ((T j k).trans (T i j))

/-- **Lemma 3.2**, second clause: under independent gauges `g^Q`, `g^K` acting on the same
fibers, the collapsed loop picks up the factor `(g^K_j)^{-1} g^Q_j` at the intermediate
token, which is the identity only when the two gauges agree there. -/
theorem collapsedHol_biGauge (T : ∀ i j, W j ≃ₗ[K] W i) (gQ gK : ∀ i, W i ≃ₗ[K] W i)
    (i j k : ι) :
    collapsedHol (biGauge T gQ gK) i j k =
      (gQ i).symm.trans
        ((T i k).symm.trans ((T j k).trans (((gQ j).trans (gK j).symm).trans
          ((T i j).trans (gQ i))))) := by
  ext x
  simp [collapsedHol, biGauge]

/-- A concrete instance of non-covariance: on `ℚ` with every edge map the identity, the
query gauge `g^Q_1 = 2` (all other gauges trivial) moves the collapsed loop at `(0, 1, 2)`
from `1` to `2`. Conjugation cannot do that, since scalars are central. -/
theorem collapsedHol_not_covariant :
    let T : Fin 3 → Fin 3 → (ℚ ≃ₗ[ℚ] ℚ) := fun _ _ => LinearEquiv.refl ℚ ℚ
    let gQ : Fin 3 → (ℚ ≃ₗ[ℚ] ℚ) := fun t =>
      if t = 1 then LinearEquiv.smulOfUnit (Units.mk0 (2 : ℚ) (by norm_num)) else LinearEquiv.refl ℚ ℚ
    let gK : Fin 3 → (ℚ ≃ₗ[ℚ] ℚ) := fun _ => LinearEquiv.refl ℚ ℚ
    collapsedHol T 0 1 2 1 = 1 ∧ collapsedHol (biGauge T gQ gK) 0 1 2 1 = 2 := by
  intro T gQ gK
  refine ⟨by simp [collapsedHol, T], ?_⟩
  simp [collapsedHol, biGauge, T, gQ, gK, LinearEquiv.smulOfUnit]

/-- **Remark 4.7.** In the single-fiber reading, a role bridge `V_i = T_{i←i} ≠ I` forces
curvature `F_{iik} = (I - V_i) T_{i←k} ≠ 0` for every invertible `T_{i←k}`, however
removable the family is. -/
theorem selfEdge_curvature (T : ∀ i j, W j →ₗ[K] W i) (i k : ι)
    (e : W k ≃ₗ[K] W i) (he : T i k = e) (hV : T i i ≠ LinearMap.id) :
    pathCurv T i i k = (LinearMap.id - T i i) ∘ₗ T i k ∧ pathCurv T i i k ≠ 0 := by
  refine ⟨by ext x; simp [pathCurv], fun h0 => hV ?_⟩
  ext y
  have := congrArg (fun f => f (e.symm y)) h0
  simp [pathCurv, he] at this
  exact (sub_eq_zero.mp this).symm

end collapsed

/-! ### Example 2.1: one head of ordinary attention -/

section ordinary

variable {W : Type*} [AddCommGroup W] [Module K W]

/-- **Example 2.1**, role reading: the constant family `T_{iQ←jK} = M` factors as
`C^Q_i (C^K_j)^{-1}` with `C^Q_i = M`, `C^K_j = I`, so every role-complete loop is the
identity. -/
theorem ordinary_role_flat (M : W ≃ₗ[K] W) (i j k : ι) :
    roleHol (fun (_ : ι) (_ : ι) => M) i j k = LinearEquiv.refl K W := by
  ext x
  simp [roleHol]

/-- **Example 2.1**, single-fiber reading: the curvature of the constant family is
`M - M²`, which vanishes exactly when `M` is idempotent. -/
theorem ordinary_single_fiber_curvature (M : W →ₗ[K] W) (i j k : ι) :
    pathCurv (W := fun _ : ι => W) (fun _ _ => M) i j k = M - M ∘ₗ M ∧
      (pathCurv (W := fun _ : ι => W) (fun _ _ => M) i j k = 0 ↔ M ∘ₗ M = M) := by
  refine ⟨rfl, ?_⟩
  show M - M ∘ₗ M = 0 ↔ M ∘ₗ M = M
  rw [sub_eq_zero, eq_comm]

/-- **Example 2.1**: with every token routed to itself, the constant family is of the
single-fiber form `C_i C_j^{-1}` only if `M = I`. -/
theorem ordinary_factor_only_identity {W₀ : Type*} [AddCommGroup W₀] [Module K W₀]
    (M : W ≃ₗ[K] W) (C : ι → (W₀ ≃ₗ[K] W)) (i : ι)
    (hC : (M : W →ₗ[K] W) = (C i : W₀ →ₗ[K] W) ∘ₗ ((C i).symm : W →ₗ[K] W₀)) :
    (M : W →ₗ[K] W) = LinearMap.id := by
  rw [hC]
  ext x
  simp

end ordinary

/-! ### Remark 5.4: the left-only family read with roles -/

section leftonly

variable {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]

/-- **Remark 5.4.** Read with query and key roles, the left-only family
`Ê_{iQ←jK} = G_i B_{i←j}` is the bi-gauge transform of `B` with `g^Q = G`, `g^K = I`, so
its role-complete loops are `G_i H^{QK}(B) G_i^{-1}`. -/
theorem roleHol_leftOnly (B : ∀ i j, W j ≃ₗ[K] W i) (G : ∀ i, W i ≃ₗ[K] W i)
    (i j k : ι) :
    roleHol (fun i j => (B i j).trans (G i)) i j k =
      (G i).symm.trans ((roleHol B i j k).trans (G i)) := by
  have hfun : biGauge (WQ := W) (WK := W) B G (fun t => LinearEquiv.refl K (W t)) =
      fun i j => (B i j).trans (G i) := by
    funext i j; ext x; simp [biGauge]
  rw [← hfun]
  exact roleHol_biGauge B G (fun t => LinearEquiv.refl K (W t)) i j k

/-- **Remark 5.4**, consequence: on a role-flat family the left-only insertion leaves every
role-complete loop the identity. -/
theorem roleHol_leftOnly_flat (B : ∀ i j, W j ≃ₗ[K] W i) (G : ∀ i, W i ≃ₗ[K] W i)
    (i j k : ι) (h : roleHol B i j k = LinearEquiv.refl K (W i)) :
    roleHol (fun i j => (B i j).trans (G i)) i j k = LinearEquiv.refl K (W i) := by
  rw [roleHol_leftOnly, h]
  ext x
  simp

/-- A vertex gauge is the special bi-gauge `g^Q = g^K = G`, so `E` and `B` get the same
verdict from Theorem 3.3 (the paragraph after Lemma 5.2). -/
theorem roleHol_vertexGauge (B : ∀ i j, W j ≃ₗ[K] W i) (G : ∀ i, W i ≃ₗ[K] W i)
    (i j k : ι) :
    roleHol (biGauge B G G) i j k = (G i).symm.trans ((roleHol B i j k).trans (G i)) :=
  roleHol_biGauge B G G i j k

end leftonly

end OAG
