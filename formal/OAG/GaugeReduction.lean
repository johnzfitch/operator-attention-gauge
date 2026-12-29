/-
Proposition 4.3 of "When is operator-valued attention more than scalar attention?":
on a connected, simply connected routed 2-complex, a reciprocal invertible edge family
that is flat on every routed triangle factors through vertex maps.

Simple connectivity is stated combinatorially, as the edge-path form: any two edge paths
with the same endpoints are related by a finite chain of elementary moves, each either
inserting or deleting a backtrack `x → y → x`, or replacing the direct edge `k → i` of a
routed triangle by the two-step path `k → j → i` (or the reverse). For a 2-complex whose
2-cells are the routed triangles this is the edge-path description of a trivial
fundamental group; the bridge to the topological statement is not formalized here.
-/
import OAG.Curvature

namespace OAG

variable {K : Type*} [CommRing K] {ι : Type*}
variable {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]

/-- Edge paths in the routing graph: `RPath routed a b` runs from `a` to `b` along routed
edges, each step `b → c` being a proof that `b` is routed to `c`. -/
inductive RPath (routed : ι → ι → Prop) : ι → ι → Type _
  | nil (a : ι) : RPath routed a a
  | cons {a b c : ι} (p : RPath routed a b) (h : routed b c) : RPath routed a c

variable {routed : ι → ι → Prop}

namespace RPath

/-- Concatenation of edge paths. -/
def comp {a b c : ι} (p : RPath routed a b) : RPath routed b c → RPath routed a c
  | nil _ => p
  | cons q h => cons (p.comp q) h

/-- The one-edge path. -/
def single {a b : ι} (h : routed a b) : RPath routed a b := cons (nil a) h

end RPath

/-- The ordered product of edge maps along an edge path, `W a → W b`. -/
def pathProd (T : ∀ i j, W j ≃ₗ[K] W i) : {a b : ι} → RPath routed a b → (W a ≃ₗ[K] W b)
  | _, _, RPath.nil _ => LinearEquiv.refl K _
  | _, _, RPath.cons (b := b) (c := c) p _ => (pathProd T p).trans (T c b)

theorem pathProd_comp (T : ∀ i j, W j ≃ₗ[K] W i) {a b c : ι}
    (p : RPath routed a b) (q : RPath routed b c) :
    pathProd T (p.comp q) = (pathProd T p).trans (pathProd T q) := by
  induction q with
  | nil => ext x; simp [pathProd, RPath.comp]
  | cons q e ih => ext x; simp [pathProd, RPath.comp, ih]

/-- The elementary moves of an edge-path homotopy: delete a backtrack `x → y → x`, or
replace the two-step side `k → j → i` of a routed triangle by its direct edge `k → i`
(the equivalence closure adds the reverse moves). -/
inductive Move : {a b : ι} → RPath routed a b → RPath routed a b → Prop
  | back {a x y b : ι} (p : RPath routed a x) (e : routed x y) (e' : routed y x)
      (q : RPath routed x b) :
      Move (p.comp (((RPath.single e).cons e').comp q)) (p.comp q)
  | tri {a i j k b : ι} (p : RPath routed a k) (e₁ : routed k j) (e₂ : routed j i)
      (e₃ : routed k i) (q : RPath routed i b) :
      Move (p.comp (((RPath.single e₁).cons e₂).comp q)) (p.comp ((RPath.single e₃).comp q))

/-- Path products are invariant under the elementary moves of a reciprocal family that is
flat on every routed triangle. -/
theorem pathProd_move (T : ∀ i j, W j ≃ₗ[K] W i)
    (hrec : ∀ i j, routed j i → T j i = (T i j).symm)
    (hflat : ∀ i j k, routed j i → routed k j → routed k i → (T j k).trans (T i j) = T i k)
    {a b : ι} {p q : RPath routed a b} (h : Move p q) :
    pathProd T p = pathProd T q := by
  cases h with
  | back p e e' q =>
    rw [pathProd_comp, pathProd_comp, pathProd_comp]
    have he := hrec _ _ e
    ext x
    simp [pathProd, RPath.single, he]
  | tri p e₁ e₂ e₃ q =>
    rw [pathProd_comp, pathProd_comp, pathProd_comp, pathProd_comp]
    have hf := hflat _ _ _ e₂ e₁ e₃
    ext x
    have := congrArg (fun f => f (pathProd T p x)) hf
    simp at this
    simp [pathProd, RPath.single, this]

theorem pathProd_eqvGen (T : ∀ i j, W j ≃ₗ[K] W i)
    (hrec : ∀ i j, routed j i → T j i = (T i j).symm)
    (hflat : ∀ i j k, routed j i → routed k j → routed k i → (T j k).trans (T i j) = T i k)
    {a b : ι} {p q : RPath routed a b} (h : Relation.EqvGen Move p q) :
    pathProd T p = pathProd T q := by
  induction h with
  | rel _ _ h => exact pathProd_move T hrec hflat h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Proposition 4.3** (⇒). Let the routed 2-complex be connected (every vertex is reached
from `r` by an edge path) and simply connected in the edge-path sense, and let the
invertible family be reciprocal on routed edges and flat on every routed triangle. Then
`T_{i←j} = C_i C_j^{-1}` on every routed edge, for invertible `C_i : W_r → W_i`. -/
theorem gauge_reduction (T : ∀ i j, W j ≃ₗ[K] W i) (r : ι)
    (hrec : ∀ i j, routed j i → T j i = (T i j).symm)
    (hflat : ∀ i j k, routed j i → routed k j → routed k i → (T j k).trans (T i j) = T i k)
    (hconn : ∀ i, Nonempty (RPath routed r i))
    (hsc : ∀ (a b : ι) (p q : RPath routed a b), Relation.EqvGen Move p q) :
    ∃ C : ∀ i, W r ≃ₗ[K] W i, ∀ i j, routed j i → T i j = (C j).symm.trans (C i) := by
  classical
  let γ : ∀ i, RPath routed r i := fun i => (hconn i).some
  refine ⟨fun i => pathProd T (γ i), fun i j hji => ?_⟩
  have h := pathProd_eqvGen T hrec hflat (hsc _ _ ((γ j).cons hji) (γ i))
  simp only [pathProd] at h
  show T i j = (pathProd T (γ j)).symm.trans (pathProd T (γ i))
  rw [← h]
  ext x
  simp

/-- **Proposition 4.3** (⇐) and the scalar-attention conclusion are `flat_of_factor` and
`starflat_scalar_attention`; for completeness, in this file's notation: a factorable family
is reciprocal and flat on every triple. -/
theorem factor_reciprocal_flat {W₀ : Type*} [AddCommGroup W₀] [Module K W₀]
    (C : ∀ i, W₀ ≃ₗ[K] W i) (i j k : ι) :
    ((C i).symm.trans (C j)).symm = (C j).symm.trans (C i) ∧
      ((C k).symm.trans (C j)).trans ((C j).symm.trans (C i)) = (C k).symm.trans (C i) := by
  constructor <;> ext x <;> simp

/-- **Proposition 4.3** (⇐), with the factorization assumed on routed edges only: a family
with `T_{i←j} = C_i C_j⁻¹` on every routed edge is flat on every routed triangle. With
`routed j i ↔ j ≠ i` this is also the converse of Corollary 4.4. -/
theorem flat_of_factor_routed {W₀ : Type*} [AddCommGroup W₀] [Module K W₀]
    (C : ∀ i, W₀ ≃ₗ[K] W i) (T : ∀ i j, W j ≃ₗ[K] W i)
    (hT : ∀ i j, routed j i → T i j = (C j).symm.trans (C i))
    (i j k : ι) (hji : routed j i) (hkj : routed k j) (hki : routed k i) :
    (T j k).trans (T i j) = T i k := by
  rw [hT i j hji, hT j k hkj, hT i k hki]
  ext x
  simp

end OAG
