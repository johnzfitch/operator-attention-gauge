/-
Proposition 4.3 and Corollary 4.4 of "When is operator-valued attention more than scalar
attention?" for edge maps that are given, and invertible, on the routed edges only.

`gauge_reduction` and `complete_graph_factor` ask for an isomorphism `T i j` on every ordered pair
of tokens. Here `E i j` are linear maps, all hypotheses concern routed edges, and both directions
are one equivalence (`gauge_reduction_iff`, `complete_graph_iff`). The family extends to all
pairs because the fibers are isomorphic along edge paths (`exists_extension`). Invertibility on the
routed edges is part of the reciprocity hypothesis `T_{j←i} T_{i←j} = 1`.
-/
import OAG.GaugeReduction

namespace OAG

variable {K : Type*} [CommRing K] {ι : Type*}
variable {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
variable {routed : ι → ι → Prop}

/-- A family that is bijective on the routed edges extends to a family of isomorphisms on all
pairs when all fibers are isomorphic. -/
theorem exists_extension (hiso : ∀ i j, Nonempty (W j ≃ₗ[K] W i)) (E : ∀ i j, W j →ₗ[K] W i)
    (hE : ∀ i j, routed j i → Function.Bijective (E i j)) :
    ∃ T : ∀ i j, W j ≃ₗ[K] W i, ∀ i j, routed j i → (T i j : W j →ₗ[K] W i) = E i j := by
  classical
  refine ⟨fun i j => if h : routed j i then LinearEquiv.ofBijective (E i j) (hE i j h)
    else (hiso i j).some, fun i j h => ?_⟩
  simp only [h, dite_true]
  rfl

/-- Tokens joined by an edge path of bijective edge maps have isomorphic fibers. -/
theorem nonempty_equiv_of_path (E : ∀ i j, W j →ₗ[K] W i)
    (hE : ∀ i j, routed j i → Function.Bijective (E i j)) {a b : ι} (p : RPath routed a b) :
    Nonempty (W a ≃ₗ[K] W b) := by
  induction p with
  | nil => exact ⟨LinearEquiv.refl K _⟩
  | cons p h ih => exact ih.map fun e => e.trans (LinearEquiv.ofBijective (E _ _) (hE _ _ h))

theorem bijective_of_reciprocal {E : ∀ i j, W j →ₗ[K] W i} {i j : ι}
    (h1 : E j i ∘ₗ E i j = LinearMap.id) (h2 : E i j ∘ₗ E j i = LinearMap.id) :
    Function.Bijective (E i j) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨E j i, fun x => congrArg (fun f => f x) h1, fun x => congrArg (fun f => f x) h2⟩

/-- **Proposition 4.3** as stated, for edge maps on the routed edges: let the routing be symmetric
and `T_{j←i} T_{i←j} = 1` on every routed edge, let every token be reached from `r` along routed
edges, and let any two edge paths with the same endpoints be related by the elementary moves.
Then the path curvature vanishes on every routed triangle if and only if `T_{i←j} = C_i C_j⁻¹` on
every routed edge for invertible `C_i : W_r → W_i`. -/
theorem gauge_reduction_iff (E : ∀ i j, W j →ₗ[K] W i) (r : ι)
    (hsymm : ∀ i j, routed j i → routed i j)
    (hrec : ∀ i j, routed j i → E j i ∘ₗ E i j = LinearMap.id)
    (hconn : ∀ i, Nonempty (RPath routed r i))
    (hsc : ∀ (a b : ι) (p q : RPath routed a b), Relation.EqvGen Move p q) :
    (∀ i j k, routed j i → routed k j → routed k i → FlatAt E i j k) ↔
      ∃ C : ∀ i, W r ≃ₗ[K] W i, ∀ i j, routed j i →
        E i j = (C i : W r →ₗ[K] W i) ∘ₗ ((C j).symm : W j →ₗ[K] W r) := by
  have hb : ∀ i j, routed j i → Function.Bijective (E i j) := fun i j h =>
    bijective_of_reciprocal (hrec i j h) (hrec j i (hsymm i j h))
  constructor
  · intro hflat
    have e : ∀ i, Nonempty (W r ≃ₗ[K] W i) := fun i =>
      nonempty_equiv_of_path E hb (hconn i).some
    obtain ⟨T, hT⟩ := exists_extension
      (fun i j => ⟨(e j).some.symm.trans (e i).some⟩) E hb
    have hT' : ∀ i j, routed j i → ∀ x, T i j x = E i j x := fun i j h x =>
      congrArg (fun f => f x) (hT i j h)
    have h1 : ∀ i j, routed j i → T j i = (T i j).symm := by
      intro i j h
      refine LinearEquiv.ext fun x => (T i j).injective ?_
      rw [LinearEquiv.apply_symm_apply, hT' i j h, hT' j i (hsymm i j h)]
      exact congrArg (fun f => f x) (hrec j i (hsymm i j h))
    have h2 : ∀ i j k, routed j i → routed k j → routed k i → (T j k).trans (T i j) = T i k := by
      intro i j k hji hkj hki
      refine LinearEquiv.ext fun x => ?_
      rw [LinearEquiv.trans_apply, hT' j k hkj, hT' i j hji, hT' i k hki]
      exact (sub_eq_zero.mp (congrArg (fun f => f x) (hflat i j k hji hkj hki))).symm
    obtain ⟨C, hC⟩ := gauge_reduction T r h1 h2 hconn hsc
    refine ⟨C, fun i j h => LinearMap.ext fun x => ?_⟩
    exact (hT' i j h x).symm.trans (congrArg (fun f => f x) (hC i j h))
  · rintro ⟨C, hC⟩ i j k hji hkj hki
    refine LinearMap.ext fun x => ?_
    simp [pathCurv, hC i j hji, hC j k hkj, hC i k hki]

/-- **Corollary 4.4** as stated: on the complete graph without self-edges, a reciprocal family has
`F_ijk = 0` for all triples of distinct tokens if and only if `T_{i←j} = C_i C_j⁻¹` for all
`i ≠ j`. -/
theorem complete_graph_iff (E : ∀ i j, W j →ₗ[K] W i) (r : ι)
    (hrec : ∀ i j, i ≠ j → E j i ∘ₗ E i j = LinearMap.id) :
    (∀ i j k, i ≠ j → j ≠ k → i ≠ k → FlatAt E i j k) ↔
      ∃ C : ∀ i, W r ≃ₗ[K] W i, ∀ i j, i ≠ j →
        E i j = (C i : W r →ₗ[K] W i) ∘ₗ ((C j).symm : W j →ₗ[K] W r) := by
  have hb : ∀ i j, i ≠ j → Function.Bijective (E i j) := fun i j h =>
    bijective_of_reciprocal (hrec i j h) (hrec j i h.symm)
  classical
  constructor
  · intro hflat
    have hiso : ∀ i j, Nonempty (W j ≃ₗ[K] W i) := by
      intro i j
      by_cases h : i = j
      · subst h; exact ⟨LinearEquiv.refl K _⟩
      · exact ⟨LinearEquiv.ofBijective (E i j) (hb i j h)⟩
    obtain ⟨T, hT⟩ := exists_extension (routed := fun j i => i ≠ j) hiso E hb
    have h1 : ∀ i j, i ≠ j → T j i = (T i j).symm := by
      intro i j h
      refine LinearEquiv.ext fun x => (T i j).injective ?_
      rw [LinearEquiv.apply_symm_apply]
      change (T i j : W j →ₗ[K] W i) ((T j i : W i →ₗ[K] W j) x) = x
      rw [hT i j h, hT j i h.symm]
      exact congrArg (fun f => f x) (hrec j i h.symm)
    have h2 : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → (T i k : W k →ₗ[K] W i) =
        (T i j : W j →ₗ[K] W i) ∘ₗ (T j k : W k →ₗ[K] W j) := by
      intro i j k hij hjk hik
      rw [hT i j hij, hT j k hjk, hT i k hik]
      exact sub_eq_zero.mp (hflat i j k hij hjk hik)
    obtain ⟨C, hC⟩ := complete_graph_factor T r h1 h2
    exact ⟨C, fun i j h => (hT i j h).symm.trans (hC i j h)⟩
  · rintro ⟨C, hC⟩ i j k hij hjk hik
    refine LinearMap.ext fun x => ?_
    simp [pathCurv, hC i j hij, hC j k hjk, hC i k hik]

end OAG
