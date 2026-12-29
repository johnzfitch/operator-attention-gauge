/-
Statements of Sections 4 and 5 of "When is operator-valued attention more than scalar
attention?" on the single-fiber reading, where every token carries one fiber `W t`.

`rooted_iff`: with self-edges and a root, flat on all routed triangles is the same as
`T_{i←j} = C_i C_j⁻¹` on the routed edges, with `C_i = T_{i←r}` (start of Section 4).
`roleHol_of_flat`: a flat family with self-edges has identity role bridges, so its role-complete
loops are its single-fiber loops, and they are the identity (start of Section 5).

Remark 4.5: `cycleEdge A` on the cycle of length `n ≥ 4` is reciprocal and connected and has no
routed triangle, its loop product is `A`, and it is removable only when `A = 1`;
`cycProd_of_factor` is the general reason. `twoEdge A` on two tokens is not reciprocal, satisfies
the hypothesis on edge paths, has no routed triangle, and is removable only when `A = 1`.
`threeCycle_triangle` is the exclusion of length 3.

Remark 4.8: `ker_pathCurv`, `determined_iff_span`. Remark 4.10: `keyTest_iff`, `keyTest_iff_self`.
-/
import OAG.GaugeReduction
import OAG.RoleComplete

namespace OAG

section rooted

variable {K : Type*} [CommRing K] {ι : Type*}
variable {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
variable (routed : ι → ι → Prop) (hself : ∀ t, routed t t) (T : ∀ i j, W j ≃ₗ[K] W i)

include hself in
/-- Flatness on the triangle `(i, i, i)` makes the self-edge the identity. -/
theorem self_eq_refl_of_flat
    (h : ∀ i j k, routed j i → routed k j → routed k i →
      FlatAt (fun i j => (T i j : W j →ₗ[K] W i)) i j k) (i : ι) :
    T i i = LinearEquiv.refl K (W i) := by
  ext x
  have h1 := congrArg (fun f => f x) (h i i i (hself i) (hself i) (hself i))
  have h2 : T i i x = T i i (T i i x) := sub_eq_zero.mp h1
  exact ((T i i).injective h2).symm

include hself in
/-- The criterion with a root at the start of Section 4: if every token is routed to itself and
the root `r` to every token, an invertible family is flat on all routed triangles if and only if
`T_{i←j} = C_i C_j⁻¹` on every routed edge for invertible `C_i : W_r → W_i`; one may take
`C_i = T_{i←r}`. No reciprocity is needed. -/
theorem rooted_iff (r : ι) (hroot : ∀ i, routed r i) :
    List.TFAE
      [ ∀ i j k, routed j i → routed k j → routed k i →
          FlatAt (fun i j => (T i j : W j →ₗ[K] W i)) i j k,
        ∀ i j, routed j i → T i j = (T j r).symm.trans (T i r),
        ∃ C : ∀ i, W r ≃ₗ[K] W i, ∀ i j, routed j i → T i j = (C j).symm.trans (C i) ] := by
  tfae_have 1 → 2 := by
    intro h i j hji
    ext x
    have h1 := congrArg (fun f => f ((T j r).symm x)) (h i j r hji (hroot j) (hroot i))
    have h2 : T i r ((T j r).symm x) = T i j (T j r ((T j r).symm x)) := sub_eq_zero.mp h1
    rw [LinearEquiv.apply_symm_apply] at h2
    exact h2.symm
  tfae_have 2 → 3 := fun h => ⟨fun i => T i r, h⟩
  tfae_have 3 → 1 := by
    rintro ⟨C, hC⟩ i j k hji hkj hki
    ext x
    have h1 := congrArg (fun f => f x) (flat_of_factor_routed C T hC i j k hji hkj hki)
    exact sub_eq_zero.mpr h1.symm
  tfae_finish

include hself in
/-- The start of Section 5: if every token is routed to itself, a flat family has identity
self-edges, so its role-complete loop on every routed triangle is its single-fiber loop
`T_{i←j} T_{j←k} T_{i←k}⁻¹`, and both are the identity. If one token is also
routed to every token, the family is flat in the sense of Section 2 (`rooted_iff`). -/
theorem roleHol_of_flat
    (h : ∀ i j k, routed j i → routed k j → routed k i →
      FlatAt (fun i j => (T i j : W j →ₗ[K] W i)) i j k) (i j k : ι) (hji : routed j i)
    (hkj : routed k j) (hki : routed k i) :
    roleHol (WQ := W) (WK := W) T i j k = (T i k).symm.trans ((T j k).trans (T i j)) ∧
      roleHol (WQ := W) (WK := W) T i j k = LinearEquiv.refl K (W i) := by
  have h1 := self_eq_refl_of_flat routed hself T h j
  have h2 : roleHol (WQ := W) (WK := W) T i j k = (T i k).symm.trans ((T j k).trans (T i j)) := by
    ext x
    simp [roleHol, h1]
  refine ⟨h2, ?_⟩
  rw [h2]
  ext x
  have h3 := congrArg (fun f => f ((T i k).symm x)) (h i j k hji hkj hki)
  have h4 : T i k ((T i k).symm x) = T i j (T j k ((T i k).symm x)) := sub_eq_zero.mp h3
  rw [LinearEquiv.apply_symm_apply] at h4
  exact h4.symm

end rooted

/-! ### Remark 4.5 -/

section cycles

variable {K : Type*} [CommRing K] {M : Type*} [AddCommGroup M] [Module K M]

/-- Remark 4.5, length 3: when the routing is symmetric, as it is for a reciprocal family, a routed
3-cycle `a → b → c → a` is a routed triangle `(c, b, a)`. -/
theorem threeCycle_triangle {ι : Type*} {routed : ι → ι → Prop}
    (hsymm : ∀ i j, routed j i → routed i j) {a b c : ι} (h₁ : routed a b) (h₂ : routed b c)
    (h₃ : routed c a) : routed b c ∧ routed a b ∧ routed a c := ⟨h₂, h₁, hsymm _ _ h₃⟩

/-- The routing of the cycle of length `n`: neighbors are routed to each other. -/
def cycRouted (n : ℕ) (j i : ZMod n) : Prop := i = j + 1 ∨ j = i + 1

/-- The ordered product of the edge maps along `0 → 1 → ⋯ → k` on the cycle. -/
def cycProd {n : ℕ} (T : ZMod n → ZMod n → M ≃ₗ[K] M) : ℕ → (M ≃ₗ[K] M)
  | 0 => LinearEquiv.refl K M
  | k + 1 => (cycProd T k).trans (T ((k : ZMod n) + 1) k)

/-- The product around the cycle of a removable family is the identity, so a family with a
nontrivial loop product is not removable. -/
theorem cycProd_of_factor {n : ℕ} (T : ZMod n → ZMod n → M ≃ₗ[K] M) (C : ZMod n → M ≃ₗ[K] M)
    (hC : ∀ i j, cycRouted n j i → T i j = (C j).symm.trans (C i)) :
    cycProd T n = LinearEquiv.refl K M := by
  have h : ∀ k : ℕ, cycProd T k = (C 0).symm.trans (C k) := by
    intro k
    induction k with
    | zero => ext x; simp [cycProd]
    | succ k ih =>
      ext x
      rw [cycProd, ih, hC _ _ (Or.inl rfl), Nat.cast_succ]
      simp
  rw [h n, ZMod.natCast_self]
  ext x
  simp

/-- The family on the cycle of length `n` with the operator `A` on the edge `n - 1 → 0`, its
inverse on the reverse edge, and the identity elsewhere. -/
def cycleEdge {n : ℕ} (A : M ≃ₗ[K] M) (i j : ZMod n) : M ≃ₗ[K] M :=
  if i = 0 ∧ j = -1 then A else if i = -1 ∧ j = 0 then A.symm else LinearEquiv.refl K M

theorem zmod_ne (n : ℕ) (hn : 4 ≤ n) :
    (1 : ZMod n) ≠ 0 ∧ (2 : ZMod n) ≠ 0 ∧ (3 : ZMod n) ≠ 0 := by
  have h : ∀ k : ℕ, 0 < k → k < 4 → ((k : ℕ) : ZMod n) ≠ 0 := by
    intro k h0 h4 h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd h0 h) (by omega)
  exact ⟨by simpa using h 1 (by omega) (by omega), by simpa using h 2 (by omega) (by omega),
    by simpa using h 3 (by omega) (by omega)⟩

/-- **Remark 4.5**, cycles of length `n ≥ 4`: the family `cycleEdge A` is reciprocal, every token
can be reached from token `0`, there is no routed triangle (so it is flat for lack of triangles),
the product of its edge maps around the cycle is `A`, and it is removable if and only if
`A = 1`. -/
theorem cycle_removable_iff (n : ℕ) (hn : 4 ≤ n) (A : M ≃ₗ[K] M) :
    (∀ i j, cycRouted n j i → cycleEdge A j i = (cycleEdge A i j).symm) ∧
      (∀ i, Nonempty (RPath (cycRouted n) 0 i)) ∧
      (∀ i j k, ¬ (cycRouted n j i ∧ cycRouted n k j ∧ cycRouted n k i)) ∧
      cycProd (n := n) (cycleEdge A) n = A ∧
      ((∃ C : ZMod n → M ≃ₗ[K] M, ∀ i j, cycRouted n j i →
        cycleEdge A i j = (C j).symm.trans (C i)) ↔ A = LinearEquiv.refl K M) := by
  obtain ⟨h1, h2, h3⟩ := zmod_ne n hn
  have hne : NeZero n := ⟨by omega⟩
  have h01 : (0 : ZMod n) ≠ -1 := fun h => h1 (by linear_combination h)
  have hloop : cycProd (n := n) (cycleEdge A) n = A := by
    have h : ∀ k : ℕ, k < n → cycProd (n := n) (cycleEdge A) k = LinearEquiv.refl K M := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have hk1 : ((k : ZMod n) + 1) ≠ 0 := by
          rw [← Nat.cast_succ, Ne, ZMod.natCast_eq_zero_iff]
          exact fun h => absurd (Nat.le_of_dvd (Nat.succ_pos k) h) (by omega)
        have hk2 : ¬ ((k : ZMod n) + 1 = -1 ∧ (k : ZMod n) = 0) := by
          rintro ⟨h, h'⟩
          rw [h', zero_add] at h
          exact h2 (by linear_combination h)
        rw [cycProd, ih (by omega), cycleEdge, ite_eq_right fun h => hk1 h.1, ite_eq_right hk2]
        rfl
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm : (m : ZMod (m + 1)) = -1 := by
      have := ZMod.natCast_self (m + 1)
      push_cast at this
      linear_combination this
    rw [cycProd, h m (by omega), hm, cycleEdge, ite_eq_left ⟨by ring, rfl⟩]
    rfl
  refine ⟨fun i j _ => ?_, fun i => ?_, ?_, hloop, ?_, ?_⟩
  · simp only [cycleEdge]
    by_cases ha : i = 0 ∧ j = -1
    · have hb : ¬ (j = 0 ∧ i = -1) := fun hb => h01 (hb.1.symm.trans ha.2)
      rw [ite_eq_left ha, ite_eq_right hb, ite_eq_left ⟨ha.2, ha.1⟩]
    · by_cases hb : i = -1 ∧ j = 0
      · rw [ite_eq_right ha, ite_eq_left hb, ite_eq_left ⟨hb.2, hb.1⟩]
        rfl
      · rw [ite_eq_right ha, ite_eq_right hb, ite_eq_right fun h => hb ⟨h.2, h.1⟩,
          ite_eq_right fun h => ha ⟨h.2, h.1⟩]
        rfl
  · have h : ∀ k : ℕ, Nonempty (RPath (cycRouted n) 0 (k : ZMod n)) := by
      intro k
      induction k with
      | zero => rw [Nat.cast_zero]; exact ⟨RPath.nil 0⟩
      | succ k ih =>
        obtain ⟨p⟩ := ih
        rw [Nat.cast_succ]
        exact ⟨p.cons (Or.inl rfl)⟩
    have := h i.val
    rwa [ZMod.natCast_zmod_val] at this
  · rintro i j k ⟨ha, hb, hc⟩
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc
    · exact h1 (by linear_combination hc - ha - hb)
    · exact h3 (by linear_combination -hc - ha - hb)
    · exact h1 (by linear_combination ha - hb - hc)
    · exact h1 (by linear_combination hb - ha - hc)
    · exact h1 (by linear_combination hb - ha - hc)
    · exact h1 (by linear_combination ha - hb - hc)
    · exact h3 (by linear_combination -hc - ha - hb)
    · exact h1 (by linear_combination hc - ha - hb)
  · rintro ⟨C, hC⟩
    rw [← hloop]
    exact cycProd_of_factor _ C hC
  · intro hA
    refine ⟨fun _ => LinearEquiv.refl K M, fun i j _ => ?_⟩
    have : cycleEdge A i j = LinearEquiv.refl K M := by
      rw [cycleEdge]; split_ifs <;> simp [hA]
    rw [this]; ext x; simp

/-- The family on two tokens with `T_{r←j} = A` and `T_{j←r} = 1` (`r = 0`, `j = 1`). -/
def twoEdge (A : M ≃ₗ[K] M) (i j : Fin 2) : M ≃ₗ[K] M :=
  if i = 0 ∧ j = 1 then A else LinearEquiv.refl K M

/-- The routing on two tokens without self-edges. -/
abbrev twoRouted (j i : Fin 2) : Prop := j ≠ i

/-- An elementary move on an edge path is one on the path extended by an edge. -/
theorem Move.cons {ι : Type*} {routed : ι → ι → Prop} {a b c : ι} {p q : RPath routed a b}
    (h : Move p q) (e : routed b c) : Move (p.cons e) (q.cons e) := by
  cases h with
  | back p f f' q => exact Move.back p f f' (q.cons e)
  | tri p f₁ f₂ f₃ q => exact Move.tri p f₁ f₂ f₃ (q.cons e)

theorem eqvGen_cons {ι : Type*} {routed : ι → ι → Prop} {a b c : ι} {p q : RPath routed a b}
    (h : Relation.EqvGen Move p q) (e : routed b c) :
    Relation.EqvGen Move (p.cons e) (q.cons e) := by
  induction h with
  | rel _ _ h => exact .rel _ _ (h.cons e)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ h₁ h₂ => exact .trans _ _ _ h₁ h₂

/-- On two tokens every edge path reduces, by deleting backtracks, to the empty path or to one
edge. -/
theorem two_reduce {a b : Fin 2} (p : RPath twoRouted a b) :
    (∀ h : a = b, Relation.EqvGen Move p (h ▸ RPath.nil a)) ∧
      ∀ h : a ≠ b, Relation.EqvGen Move p (RPath.single h) := by
  induction p with
  | nil => exact ⟨fun _ => .refl _, fun h => absurd rfl h⟩
  | @cons b c p e ih =>
    by_cases hab : a = b
    · subst hab
      exact ⟨fun h => absurd h e, fun h => eqvGen_cons (ih.1 rfl) e⟩
    · have hc : a = c := by omega
      subst hc
      refine ⟨fun _ => .trans _ _ _ (eqvGen_cons (ih.2 hab) e) (.rel _ _ ?_),
        fun h => absurd rfl h⟩
      exact Move.back (RPath.nil a) hab e (RPath.nil a)

/-- **Remark 4.5**, two tokens: the family `T_{r←j} = A`, `T_{j←r} = 1` has no routed triangle,
both tokens can be reached from either, any two edge paths with the same endpoints are related by
elementary moves, and the family is removable if and only if `A = 1`. Only reciprocity fails. -/
theorem twoToken_removable_iff (A : M ≃ₗ[K] M) :
    (∀ i j k : Fin 2, ¬ (twoRouted j i ∧ twoRouted k j ∧ twoRouted k i)) ∧
      (∀ a b, Nonempty (RPath twoRouted a b)) ∧
      (∀ (a b : Fin 2) (p q : RPath twoRouted a b), Relation.EqvGen Move p q) ∧
      ((∃ C : Fin 2 → M ≃ₗ[K] M, ∀ i j, twoRouted j i →
        twoEdge A i j = (C j).symm.trans (C i)) ↔ A = LinearEquiv.refl K M) := by
  refine ⟨by decide, fun a b => ?_, fun a b p q => ?_, ?_, ?_⟩
  · by_cases h : a = b
    · subst h; exact ⟨RPath.nil a⟩
    · exact ⟨RPath.single h⟩
  · by_cases h : a = b
    · exact .trans _ _ _ ((two_reduce p).1 h) (.symm _ _ ((two_reduce q).1 h))
    · exact .trans _ _ _ ((two_reduce p).2 h) (.symm _ _ ((two_reduce q).2 h))
  · rintro ⟨C, hC⟩
    have h1 := hC 0 1 (by decide)
    have h2 := hC 1 0 (by decide)
    have e1 : twoEdge A 0 1 = A := ite_eq_left ⟨rfl, rfl⟩
    have e2 : twoEdge A 1 0 = LinearEquiv.refl K M := ite_eq_right (by decide)
    rw [e1] at h1
    rw [e2] at h2
    ext x
    have h3 := congrArg (fun f => f (C 0 ((C 1).symm x))) h2
    simp only [LinearEquiv.refl_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.apply_symm_apply] at h3
    rw [h1]
    exact h3
  · intro hA
    refine ⟨fun _ => LinearEquiv.refl K M, fun i j _ => ?_⟩
    have : twoEdge A i j = LinearEquiv.refl K M := by
      rw [twoEdge]; split_ifs <;> simp [hA]
    rw [this]; ext x; simp

end cycles

/-! ### Remark 4.8 -/

section kernel

variable {K : Type*} [CommRing K] {ι : Type*}
variable {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]

/-- **Remark 4.8**: when `T_{i←k} = e` is invertible, `ker F_ijk = T_{i←k}⁻¹ Fix(H_ijk)`, where
`H_ijk = T_{i←j} T_{j←k} T_{i←k}⁻¹` and `Fix H` is the space of vectors with `H y = y`. -/
theorem ker_pathCurv (T : ∀ i j, W j →ₗ[K] W i) (i j k : ι) (e : W k ≃ₗ[K] W i)
    (he : T i k = e) :
    LinearMap.ker (pathCurv T i j k) =
      (LinearMap.eqLocus (T i j ∘ₗ T j k ∘ₗ (e.symm : W i →ₗ[K] W k)) LinearMap.id).map
        (e.symm : W i →ₗ[K] W k) := by
  ext x
  rw [LinearMap.mem_ker, pathCurv, LinearMap.sub_apply, sub_eq_zero, he, Submodule.mem_map]
  constructor
  · intro h
    refine ⟨e x, ?_, by simp⟩
    rw [LinearMap.mem_eqLocus]
    simpa using h.symm
  · rintro ⟨y, hy, rfl⟩
    rw [LinearMap.mem_eqLocus] at hy
    simpa using hy.symm

/-- **Remark 4.8**: a payload in the kernel of `F_ijk` has residual zero, so the residual vanishes
on `T_{i←k}⁻¹ y` for every `y` fixed by the holonomy. -/
theorem residual_of_fixed (T : ∀ i j, W j →ₗ[K] W i) (i j k : ι) (e : W k ≃ₗ[K] W i)
    (he : T i k = e) (u : ∀ t, W t) (y : W i) (hu : u k = e.symm y)
    (hy : T i j (T j k (e.symm y)) = y) : residual T u i j k = 0 := by
  rw [residual_eq_pathCurv, ← LinearMap.mem_ker, ker_pathCurv T i j k e he, hu]
  exact ⟨y, hy, rfl⟩

/-- **Remark 4.8**: residuals on a set `S` of payloads determine `F_ijk` on the span of `S`: two
families have the same residuals on `S` if and only if their curvatures agree on the span. -/
theorem residual_eq_iff_span (T T' : ∀ i j, W j →ₗ[K] W i) (i j k : ι) (S : Set (W k)) :
    (∀ u : ∀ t, W t, u k ∈ S → residual T u i j k = residual T' u i j k) ↔
      ∀ x ∈ Submodule.span K S, pathCurv T i j k x = pathCurv T' i j k x := by
  classical
  constructor
  · intro h
    refine LinearMap.eqOn_span fun x hx => ?_
    have h1 := h (Function.update 0 k x) (by rwa [Function.update_self])
    rwa [residual_eq_pathCurv, residual_eq_pathCurv, Function.update_self] at h1
  · intro h u hu
    rw [residual_eq_pathCurv, residual_eq_pathCurv]
    exact h _ (Submodule.subset_span hu)

/-- **Remark 4.8**: payloads that span the fiber determine `F_ijk`, and only those do: over a
field, with a nonzero target fiber, evaluation on `S` determines every linear map `W_k → W_i` if
and only if `S` spans `W_k`. -/
theorem determined_iff_span {K V V' : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup V'] [Module K V'] [Nontrivial V'] (S : Set V) :
    (∀ F F' : V →ₗ[K] V', (∀ x ∈ S, F x = F' x) → F = F') ↔ Submodule.span K S = ⊤ := by
  constructor
  · intro h
    by_contra hS
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hS)
    obtain ⟨y, hy⟩ := exists_ne (0 : V')
    have h1 := h (f.smulRight y) 0 fun x hx => by
      have h2 : f x = 0 := hf (Submodule.subset_span hx)
      simp [h2]
    apply hf0
    ext x
    have h3 := congrArg (fun g => g x) h1
    simp only [LinearMap.smulRight_apply, LinearMap.zero_apply] at h3
    exact (smul_eq_zero.mp h3).resolve_right hy
  · intro hS F F' h
    exact LinearMap.ext_on hS h

end kernel

/-! ### Remark 4.10 -/

section keyTest

variable {K : Type*} [CommRing K] {ι : Type*}
variable {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
variable (routed : ι → ι → Prop) (T : ∀ i j, W j →ₗ[K] W i)
  (hflat : ∀ i j k, routed j i → routed k j → routed k i → FlatAt T i j k) (σ : ∀ i, W i)

include hflat in
/-- **Remark 4.10**: on a family that is flat on all routed triangles, the shortcut test
`ρ^σ_ijk = σ_ik - σ_ij - T_{i←j} σ_jk = 0`, `σ_ij = T_{i←j} σ_j`, passes on every routed triangle if
and only if `σ_ij = 0` for every routed edge `j → i` that occurs in a routed triangle
`(i, j, k)`. -/
theorem keyTest_iff :
    (∀ i j k, routed j i → routed k j → routed k i →
      T i k (σ k) - T i j (σ j) - T i j (T j k (σ k)) = 0) ↔
      ∀ i j, routed j i → (∃ k, routed k j ∧ routed k i) → T i j (σ j) = 0 := by
  constructor
  · rintro h i j hji ⟨k, hkj, hki⟩
    have h1 := h i j k hji hkj hki
    rwa [keyResidual_flat T σ i j k (hflat i j k hji hkj hki), neg_eq_zero] at h1
  · intro h i j k hji hkj hki
    rw [keyResidual_flat T σ i j k (hflat i j k hji hkj hki), h i j hji ⟨k, hkj, hki⟩, neg_zero]

include hflat in
/-- **Remark 4.10**, last clause: when every token is routed to itself, the test passes on a flat
family if and only if `σ_ij = 0` on every routed edge. -/
theorem keyTest_iff_self (hself : ∀ t, routed t t) :
    (∀ i j k, routed j i → routed k j → routed k i →
      T i k (σ k) - T i j (σ j) - T i j (T j k (σ k)) = 0) ↔
      ∀ i j, routed j i → T i j (σ j) = 0 := by
  rw [keyTest_iff routed T hflat σ]
  exact ⟨fun h i j hji => h i j hji ⟨j, hself j, hji⟩, fun h i j hji _ => h i j hji⟩

end keyTest

end OAG
