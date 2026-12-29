/-
Corollary 3.7 of "When is operator-valued attention more than scalar attention?": a layer is
classified by its transported root loops.

A layer is a family of linear edge maps `T i j : WK j → WQ i`; only the routed edges count.
`IsDirectSumOn routed T V` says that the layer is a direct sum of layers on the decomposition
`U = ⨁ V a`: after a change of frames every fiber is `U` and every routed edge map preserves
every `V a`. This is the definition in the text before Corollary 3.7. `IsFiberSplitting` is the
same notion without the common space `U`: every fiber is a direct sum of subspaces, and every
routed edge map carries the summand `a` of its source into the summand `a` of its receiver.
`isDirectSumOn_iff_fiberSplitting` proves that the two agree.

The three parts of the corollary are `classify` (with `classify_finrank` for the dimensions),
`classify_scalar` with its real and complex forms `classify_real` and `classify_complex`, and
`not_isSumOfTwo_of_irreducible`. The loops are the transported root loops `nfLoop T r i j` of
`OAG/NormalForm.lean`. The last section has the two tests on a two-dimensional fiber that
follow the corollary in the text: a commutator with nonzero determinant, and a loop
`a + N` with `N ≠ 0`, `N² = 0`.

The edge maps `T i j` are given as isomorphisms on all pairs of tokens. A family that is
invertible on the routed edges only has such an extension (`exists_equiv_extension`), and all
notions of this file depend on the routed edges only.
-/
import OAG.NormalForm

namespace OAG

open Module TensorProduct

/-! ### Direct sums of layers -/

section defs

variable {K : Type*} [CommRing K] {ι : Type*}
variable {WQ WK : ι → Type*} [∀ i, AddCommGroup (WQ i)] [∀ i, Module K (WQ i)]
  [∀ i, AddCommGroup (WK i)] [∀ i, Module K (WK i)]

/-- The layer with edge maps `T i j` is a direct sum of layers on the decomposition
`U = ⨁ V a`: after a change of frames `gQ`, `gK` every fiber is `U` and every routed edge map
preserves every `V a`. -/
def IsDirectSumOn (routed : ι → ι → Prop) (T : ∀ i j, WK j →ₗ[K] WQ i)
    {U : Type*} [AddCommGroup U] [Module K U] {m : Type*} [DecidableEq m]
    (V : m → Submodule K U) : Prop :=
  DirectSum.IsInternal V ∧
    ∃ (gQ : ∀ i, WQ i ≃ₗ[K] U) (gK : ∀ j, WK j ≃ₗ[K] U),
      ∀ i j, routed j i → ∀ a, ∀ u ∈ V a, gQ i (T i j ((gK j).symm u)) ∈ V a

/-- A splitting of the layer in its own fibers: every query fiber and every key fiber is the
direct sum of its subspaces with index `a`, and every routed edge map carries the subspace `a`
of the source into the subspace `a` of the receiver. -/
structure IsFiberSplitting (routed : ι → ι → Prop) (T : ∀ i j, WK j →ₗ[K] WQ i)
    {m : Type*} [DecidableEq m] (UQ : ∀ i, m → Submodule K (WQ i))
    (UK : ∀ j, m → Submodule K (WK j)) : Prop where
  internalQ : ∀ i, DirectSum.IsInternal (UQ i)
  internalK : ∀ j, DirectSum.IsInternal (UK j)
  mapsTo : ∀ i j, routed j i → ∀ a, ∀ x ∈ UK j a, T i j x ∈ UQ i a

/-- The layer is a direct sum of two nonzero layers. A summand is nonzero when one of its
fibers is nonzero. -/
def IsSumOfTwo (routed : ι → ι → Prop) (T : ∀ i j, WK j →ₗ[K] WQ i) : Prop :=
  ∃ (UQ : ∀ i, Fin 2 → Submodule K (WQ i)) (UK : ∀ j, Fin 2 → Submodule K (WK j)),
    IsFiberSplitting routed T UQ UK ∧ ∀ a, (∃ i, UQ i a ≠ ⊥) ∨ ∃ j, UK j a ≠ ⊥

/-- The layer is a direct sum of scalar attentions: it is a direct sum of layers on a
decomposition of `K^m` into `m` lines. (`isScalarSum_of_lines` below allows any space in place
of `K^m`.) -/
def IsScalarSum (routed : ι → ι → Prop) (T : ∀ i j, WK j →ₗ[K] WQ i) : Prop :=
  ∃ (m : ℕ) (V : Fin m → Submodule K (Fin m → K)),
    (∀ a, finrank K (V a) = 1) ∧ IsDirectSumOn routed T V

/-- The transported root loops are simultaneously diagonalizable over `K`: one basis of the
root fiber consists of eigenvectors of every loop on a routed edge. -/
def LoopsDiagonalizable (routed : ι → ι → Prop) (T : ∀ i j, WK j ≃ₗ[K] WQ i) (r : ι) : Prop :=
  ∃ (m : ℕ) (b : Basis (Fin m) K (WK r)),
    ∀ i j, routed j i → ∀ a, ∃ c : K, nfLoop T r i j (b a) = c • b a

/-- The notion depends on the routed edges only. -/
theorem IsDirectSumOn.congr {routed : ι → ι → Prop} {T T' : ∀ i j, WK j →ₗ[K] WQ i}
    (h : ∀ i j, routed j i → T i j = T' i j) {U : Type*} [AddCommGroup U] [Module K U]
    {m : Type*} [DecidableEq m] {V : m → Submodule K U} (hT : IsDirectSumOn routed T V) :
    IsDirectSumOn routed T' V := by
  obtain ⟨hV, gQ, gK, hg⟩ := hT
  exact ⟨hV, gQ, gK, fun i j hji a u hu => h i j hji ▸ hg i j hji a u hu⟩

theorem IsSumOfTwo.congr {routed : ι → ι → Prop} {T T' : ∀ i j, WK j →ₗ[K] WQ i}
    (h : ∀ i j, routed j i → T i j = T' i j) (hT : IsSumOfTwo routed T) :
    IsSumOfTwo routed T' := by
  obtain ⟨UQ, UK, hs, hn⟩ := hT
  exact ⟨UQ, UK, ⟨hs.internalQ, hs.internalK,
    fun i j hji a x hx => h i j hji ▸ hs.mapsTo i j hji a x hx⟩, hn⟩

theorem IsScalarSum.congr {routed : ι → ι → Prop} {T T' : ∀ i j, WK j →ₗ[K] WQ i}
    (h : ∀ i j, routed j i → T i j = T' i j) (hT : IsScalarSum routed T) :
    IsScalarSum routed T' := by
  obtain ⟨m, V, hV, hs⟩ := hT
  exact ⟨m, V, hV, hs.congr h⟩

/-- A family of linear edge maps that is invertible on the routed edges extends to a family of
isomorphisms on all pairs of tokens, when every token is routed to itself and `r` is routed as
a source to every token. So the statements about families of isomorphisms on all pairs apply
to every family that is invertible on the routed edges. -/
theorem exists_equiv_extension (routed : ι → ι → Prop) (hself : ∀ t, routed t t) (r : ι)
    (hroot : ∀ i, routed r i) (E : ∀ i j, WK j →ₗ[K] WQ i)
    (hE : ∀ i j, routed j i → Function.Bijective (E i j)) :
    ∃ T : ∀ i j, WK j ≃ₗ[K] WQ i, ∀ i j, routed j i → (T i j : WK j →ₗ[K] WQ i) = E i j := by
  classical
  let F : ∀ i j, routed j i → (WK j ≃ₗ[K] WQ i) := fun i j h =>
    LinearEquiv.ofBijective (E i j) (hE i j h)
  refine ⟨fun i j => if h : routed j i then F i j h else
    ((F j j (hself j)).trans (F j r (hroot j)).symm).trans (F i r (hroot i)), fun i j h => ?_⟩
  ext x
  simp [h, F]

end defs

/-! ### Direct sum decompositions and isomorphisms -/

section internal

variable {K : Type*} [CommRing K] {M N : Type*} [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] {m : Type*} [DecidableEq m]

/-- An injective map that carries each summand of `M` into the summand of `N` with the same
index carries no other vector into a summand. -/
theorem mem_of_map_mem {e : M →ₗ[K] N} (he : Function.Injective e) {A : m → Submodule K M}
    {B : m → Submodule K N} (hA : DirectSum.IsInternal A) (hB : DirectSum.IsInternal B)
    (h : ∀ a, ∀ x ∈ A a, e x ∈ B a) {a : m} {x : M} (hx : e x ∈ B a) : x ∈ A a := by
  have hA2 : Function.Surjective (DirectSum.coeLinearMap A) := hA.2
  have hB1 : Function.Injective (DirectSum.coeLinearMap B) := hB.1
  obtain ⟨d, rfl⟩ := hA2 x
  let f : ∀ b, A b →ₗ[K] B b := fun b =>
    (e ∘ₗ (A b).subtype).codRestrict (B b) (fun y => h b y y.2)
  have h1 : ∀ d : DirectSum m fun b => A b,
      DirectSum.coeLinearMap B (DirectSum.lmap f d) = e (DirectSum.coeLinearMap A d) := by
    intro d
    induction d using DirectSum.induction_on with
    | zero => simp
    | of b y =>
      rw [← DirectSum.lof_eq_of K, DirectSum.lmap_lof, DirectSum.coeLinearMap_lof,
        DirectSum.coeLinearMap_lof]
      rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  have h2 : DirectSum.lmap f d = DirectSum.lof K m (fun b => B b) a ⟨_, hx⟩ := by
    apply hB1
    rw [h1, DirectSum.coeLinearMap_lof]
  have h3 : ∀ b, b ≠ a → d b = 0 := by
    intro b hb
    have h4 := congrArg (fun z => ((z b : B b) : N)) h2
    simp only [DirectSum.lmap_apply] at h4
    rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hb] at h4
    apply Subtype.ext
    apply he
    have h5 : e (d b : M) = 0 := h4
    rw [h5, ZeroMemClass.coe_zero, map_zero]
  have h4 : d = DirectSum.lof K m (fun b => A b) a (d a) := by
    refine DFinsupp.ext fun b => ?_
    rw [DirectSum.lof_eq_of]
    by_cases hb : b = a
    · subst hb
      exact (DirectSum.of_eq_same (β := fun b => A b) b (d b)).symm
    · rw [h3 b hb]
      exact (DirectSum.of_eq_of_ne (β := fun b => A b) a b (d a) hb).symm
  rw [h4, DirectSum.coeLinearMap_lof]
  exact (d a).2

/-- The preimage of a direct sum decomposition under an isomorphism. -/
theorem isInternal_comap (e : M ≃ₗ[K] N) {B : m → Submodule K N} (hB : DirectSum.IsInternal B) :
    DirectSum.IsInternal fun a => (B a).comap (e : M →ₗ[K] N) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hB ⊢
  have he : (fun a => (B a).comap (e : M →ₗ[K] N)) =
      (Submodule.orderIsoMapComap e).symm ∘ B := by
    funext a; simp
  rw [he]
  refine ⟨hB.1.map_orderIso _, ?_⟩
  have := (Submodule.orderIsoMapComap e).symm.map_iSup B
  rw [hB.2, map_top] at this
  exact this.symm

/-- The image of a direct sum decomposition under an isomorphism. -/
theorem isInternal_map (e : M ≃ₗ[K] N) {A : m → Submodule K M} (hA : DirectSum.IsInternal A) :
    DirectSum.IsInternal fun a => (A a).map (e : M →ₗ[K] N) := by
  have h := isInternal_comap e.symm hA
  have he : (fun a => (A a).map (e : M →ₗ[K] N)) =
      fun a => (A a).comap (e.symm : N →ₗ[K] M) := by
    funext a; exact Submodule.map_equiv_eq_comap_symm e (A a)
  rw [he]
  exact h

/-- Two direct sum decompositions with isomorphic summands are carried to each other by an
isomorphism of the whole spaces. -/
theorem exists_equiv_of_internal {A : m → Submodule K M} {B : m → Submodule K N}
    (hA : DirectSum.IsInternal A) (hB : DirectSum.IsInternal B) (e : ∀ a, A a ≃ₗ[K] B a) :
    ∃ g : M ≃ₗ[K] N, ∀ a x, g x ∈ B a ↔ x ∈ A a := by
  let eA := LinearEquiv.ofBijective (DirectSum.coeLinearMap A) hA
  let eB := LinearEquiv.ofBijective (DirectSum.coeLinearMap B) hB
  let g : M ≃ₗ[K] N := (eA.symm.trans (DFinsupp.mapRange.linearEquiv e)).trans eB
  have hg : ∀ a, ∀ x ∈ A a, g x ∈ B a := by
    intro a x hx
    have h1 : eA.symm x = DirectSum.lof K m (fun b => A b) a ⟨x, hx⟩ := by
      rw [LinearEquiv.symm_apply_eq]
      exact (DirectSum.coeLinearMap_lof A a ⟨x, hx⟩).symm
    have h2 : g x = (e a ⟨x, hx⟩ : N) := by
      simp only [g, LinearEquiv.trans_apply, h1]
      have h3 : DFinsupp.mapRange.linearEquiv e (DirectSum.lof K m (fun b => A b) a ⟨x, hx⟩) =
          DirectSum.lof K m (fun b => B b) a (e a ⟨x, hx⟩) :=
        DFinsupp.mapRange_single (hf := fun i => (e i).map_zero)
      rw [h3]
      exact DirectSum.coeLinearMap_lof B a _
    rw [h2]
    exact (e a ⟨x, hx⟩).2
  exact ⟨g, fun a x => ⟨fun h => mem_of_map_mem g.injective hA hB hg h, fun h => hg a x h⟩⟩

end internal

/-! ### The classification -/

section classify

variable {K : Type*} [CommRing K] {ι : Type*}
variable {WQ WK : ι → Type*} [∀ i, AddCommGroup (WQ i)] [∀ i, Module K (WQ i)]
  [∀ i, AddCommGroup (WK i)] [∀ i, Module K (WK i)]

/-- The two readings of "direct sum of layers" agree: the layer is a direct sum on
`U = ⨁ V a` exactly when its own fibers split into subspaces isomorphic to the `V a` that every
routed edge map respects. No hypothesis on the routing or on the edge maps is needed. -/
theorem isDirectSumOn_iff_fiberSplitting (routed : ι → ι → Prop)
    (T : ∀ i j, WK j →ₗ[K] WQ i) {U : Type*} [AddCommGroup U] [Module K U] {m : Type*}
    [DecidableEq m] (V : m → Submodule K U) (hV : DirectSum.IsInternal V) :
    IsDirectSumOn routed T V ↔
      ∃ (UQ : ∀ i, m → Submodule K (WQ i)) (UK : ∀ j, m → Submodule K (WK j)),
        IsFiberSplitting routed T UQ UK ∧ (∀ i a, Nonempty (UQ i a ≃ₗ[K] V a)) ∧
          ∀ j a, Nonempty (UK j a ≃ₗ[K] V a) := by
  constructor
  · rintro ⟨-, gQ, gK, hg⟩
    refine ⟨fun i a => (V a).comap (gQ i : WQ i →ₗ[K] U),
      fun j a => (V a).comap (gK j : WK j →ₗ[K] U),
      ⟨fun i => isInternal_comap (gQ i) hV, fun j => isInternal_comap (gK j) hV,
        fun i j hji a x hx => ?_⟩,
      fun i a => ⟨(gQ i).ofSubmodule' (V a)⟩, fun j a => ⟨(gK j).ofSubmodule' (V a)⟩⟩
    have := hg i j hji a (gK j x) hx
    simpa using this
  · rintro ⟨UQ, UK, hs, hQ, hK⟩
    choose gQ hgQ using fun i => exists_equiv_of_internal (hs.internalQ i) hV
      (fun a => (hQ i a).some)
    choose gK hgK using fun j => exists_equiv_of_internal (hs.internalK j) hV
      (fun a => (hK j a).some)
    refine ⟨hV, gQ, gK, fun i j hji a u hu => ?_⟩
    rw [hgQ]
    apply hs.mapsTo i j hji a
    rw [← hgK, LinearEquiv.apply_symm_apply]
    exact hu

variable (routed : ι → ι → Prop) (hself : ∀ t, routed t t) (r : ι) (hroot : ∀ i, routed r i)
  (T : ∀ i j, WK j ≃ₗ[K] WQ i)

include hself hroot in
/-- The transported root loops preserve every summand of a splitting. -/
theorem IsFiberSplitting.nfLoop_mem {m : Type*} [DecidableEq m]
    {UQ : ∀ i, m → Submodule K (WQ i)} {UK : ∀ j, m → Submodule K (WK j)}
    (hs : IsFiberSplitting routed (fun i j => (T i j : WK j →ₗ[K] WQ i)) UQ UK)
    (i j : ι) (hji : routed j i) (a : m) (x : WK r) (hx : x ∈ UK r a) :
    nfLoop T r i j x ∈ UK r a := by
  have back : ∀ i j, routed j i → ∀ y, y ∈ UQ i a → (T i j).symm y ∈ UK j a := by
    intro i j hji y hy
    apply mem_of_map_mem (e := (T i j : WK j →ₗ[K] WQ i)) (T i j).injective
      (hs.internalK j) (hs.internalQ i) (hs.mapsTo i j hji)
    simpa using hy
  have h1 := hs.mapsTo j r (hroot j) a x hx
  have h2 := back j j (hself j) _ h1
  exact back i r (hroot i) _ (hs.mapsTo i j hji a _ h2)

/-- A decomposition of the root fiber that every transported root loop preserves gives a
splitting of the layer, carried to the other fibers by the root gauges. -/
theorem isFiberSplitting_of_nfLoop {m : Type*} [DecidableEq m] {V : m → Submodule K (WK r)}
    (hV : DirectSum.IsInternal V)
    (h : ∀ i j, routed j i → ∀ a, ∀ x ∈ V a, nfLoop T r i j x ∈ V a) :
    IsFiberSplitting routed (fun i j => (T i j : WK j →ₗ[K] WQ i))
      (fun i a => (V a).map (nfQ T r i : WK r →ₗ[K] WQ i))
      (fun j a => (V a).map (nfK T r j : WK r →ₗ[K] WK j)) := by
  refine ⟨fun i => isInternal_map _ hV, fun j => isInternal_map _ hV, ?_⟩
  rintro i j hji a _ ⟨y, hy, rfl⟩
  refine ⟨nfLoop T r i j y, h i j hji a y hy, ?_⟩
  have := congrArg (fun f => f (nfK T r j y)) (nf_factor T r i j)
  simpa using this.symm

include hself hroot in
/-- **Corollary 3.7** (1). Assume every token is routed to itself and `r` is routed as a source
to every token, and let `U = ⨁ V a`. The layer is a direct sum of layers on this decomposition
if and only if the root fiber has a decomposition `⨁ V' a` with `V' a` isomorphic to `V a` in
which every `V' a` is invariant under every transported root loop. The index type of the
summands is arbitrary. -/
theorem classify {U : Type*} [AddCommGroup U] [Module K U] {m : Type*} [DecidableEq m]
    (V : m → Submodule K U) (hV : DirectSum.IsInternal V) :
    IsDirectSumOn routed (fun i j => (T i j : WK j →ₗ[K] WQ i)) V ↔
      ∃ V' : m → Submodule K (WK r), DirectSum.IsInternal V' ∧
        (∀ a, Nonempty (V' a ≃ₗ[K] V a)) ∧
          ∀ i j, routed j i → ∀ a, ∀ x ∈ V' a, nfLoop T r i j x ∈ V' a := by
  rw [isDirectSumOn_iff_fiberSplitting routed _ V hV]
  constructor
  · rintro ⟨UQ, UK, hs, -, hK⟩
    exact ⟨UK r, hs.internalK r, hK r, fun i j hji a x hx =>
      hs.nfLoop_mem routed hself r hroot T i j hji a x hx⟩
  · rintro ⟨V', hV', he, hinv⟩
    refine ⟨_, _, isFiberSplitting_of_nfLoop routed r T hV' hinv, fun i a => ?_, fun j a => ?_⟩
    · exact ⟨((nfQ T r i).submoduleMap (V' a)).symm.trans (he a).some⟩
    · exact ⟨((nfK T r j).submoduleMap (V' a)).symm.trans (he a).some⟩

/-- For a layer that is a direct sum on `⨁ V a`, the root loops of one root have an invariant
decomposition of this type exactly when those of another root have one (Remark 3.11). -/
theorem classify_root_indep (r' : ι) (hself : ∀ t, routed t t) (hroot : ∀ i, routed r i)
    (hroot' : ∀ i, routed r' i) {U : Type*} [AddCommGroup U] [Module K U] {m : Type*}
    [DecidableEq m] (V : m → Submodule K U) (hV : DirectSum.IsInternal V) :
    (∃ V' : m → Submodule K (WK r), DirectSum.IsInternal V' ∧
        (∀ a, Nonempty (V' a ≃ₗ[K] V a)) ∧
          ∀ i j, routed j i → ∀ a, ∀ x ∈ V' a, nfLoop T r i j x ∈ V' a) ↔
      ∃ V' : m → Submodule K (WK r'), DirectSum.IsInternal V' ∧
        (∀ a, Nonempty (V' a ≃ₗ[K] V a)) ∧
          ∀ i j, routed j i → ∀ a, ∀ x ∈ V' a, nfLoop T r' i j x ∈ V' a := by
  rw [← classify routed hself r hroot T V hV, ← classify routed hself r' hroot' T V hV]

include hself hroot in
/-- The layer is a direct sum of two nonzero layers if and only if the root fiber is the direct
sum of two nonzero subspaces that every transported root loop preserves. -/
theorem isSumOfTwo_iff :
    IsSumOfTwo routed (fun i j => (T i j : WK j →ₗ[K] WQ i)) ↔
      ∃ S S' : Submodule K (WK r), IsCompl S S' ∧ S ≠ ⊥ ∧ S' ≠ ⊥ ∧
        ∀ i j, routed j i →
          (∀ x ∈ S, nfLoop T r i j x ∈ S) ∧ ∀ x ∈ S', nfLoop T r i j x ∈ S' := by
  have huniv : (Set.univ : Set (Fin 2)) = {0, 1} := by ext a; fin_cases a <;> simp
  constructor
  · rintro ⟨UQ, UK, hs, hn⟩
    have hr : ∀ a, UK r a ≠ ⊥ := by
      intro a h0
      have hQ : ∀ i, UQ i a = ⊥ := by
        intro i
        rw [eq_bot_iff]
        intro y hy
        have hmem : (T i r).symm y ∈ UK r a :=
          mem_of_map_mem (e := (T i r : WK r →ₗ[K] WQ i)) (T i r).injective (hs.internalK r)
            (hs.internalQ i) (hs.mapsTo i r (hroot i)) (by simpa using hy)
        rw [h0, Submodule.mem_bot] at hmem
        simpa using hmem
      have hK : ∀ j, UK j a = ⊥ := by
        intro j
        rw [eq_bot_iff]
        intro x hx
        have hmem := hs.mapsTo j j (hself j) a x hx
        rw [hQ j, Submodule.mem_bot] at hmem
        simpa using hmem
      rcases hn a with ⟨i, hi⟩ | ⟨j, hj⟩
      · exact hi (hQ i)
      · exact hj (hK j)
    exact ⟨UK r 0, UK r 1, (hs.internalK r).isCompl (by decide) huniv, hr 0, hr 1,
      fun i j hji => ⟨hs.nfLoop_mem routed hself r hroot T i j hji 0,
        hs.nfLoop_mem routed hself r hroot T i j hji 1⟩⟩
  · rintro ⟨S, S', hc, h0, h1, hinv⟩
    have hV : DirectSum.IsInternal ![S, S'] :=
      (DirectSum.isInternal_submodule_iff_isCompl ![S, S'] (i := 0) (j := 1) (by decide)
        huniv).mpr hc
    have hs := isFiberSplitting_of_nfLoop routed r T hV (by
      intro i j hji a
      fin_cases a
      · exact (hinv i j hji).1
      · exact (hinv i j hji).2)
    refine ⟨_, _, hs, fun a => Or.inl ⟨r, ?_⟩⟩
    rw [Ne, Submodule.map_eq_bot_iff]
    fin_cases a
    · simpa using h0
    · simpa using h1

include hself hroot in
/-- The meaning of `IsSumOfTwo` in the words of the note: the layer is a direct sum of layers on a
decomposition `U = U_1 ⊕ U_2` with `U_1` and `U_2` nonzero. The space `U` can be taken to be the
root fiber; `IsDirectSumOn.isSumOfTwo` below is the converse for every space `U`. -/
theorem isSumOfTwo_iff_directSum :
    IsSumOfTwo routed (fun i j => (T i j : WK j →ₗ[K] WQ i)) ↔
      ∃ V : Fin 2 → Submodule K (WK r), (∀ a, V a ≠ ⊥) ∧
        IsDirectSumOn routed (fun i j => (T i j : WK j →ₗ[K] WQ i)) V := by
  have huniv : (Set.univ : Set (Fin 2)) = {0, 1} := by ext a; fin_cases a <;> simp
  rw [isSumOfTwo_iff routed hself r hroot T]
  constructor
  · rintro ⟨S, S', hc, h0, h1, hinv⟩
    have hV : DirectSum.IsInternal ![S, S'] :=
      (DirectSum.isInternal_submodule_iff_isCompl ![S, S'] (i := 0) (j := 1) (by decide)
        huniv).mpr hc
    refine ⟨![S, S'], fun a => ?_, (classify routed hself r hroot T _ hV).mpr
      ⟨![S, S'], hV, fun a => ⟨LinearEquiv.refl K _⟩, fun i j hji a => ?_⟩⟩
    · fin_cases a
      · exact h0
      · exact h1
    · fin_cases a
      · exact (hinv i j hji).1
      · exact (hinv i j hji).2
  · rintro ⟨V, hne, hV⟩
    obtain ⟨V', hV', he, hinv⟩ := (classify routed hself r hroot T V hV.1).mp hV
    have hne' : ∀ a, V' a ≠ ⊥ := by
      intro a h0
      apply hne a
      rw [eq_bot_iff]
      intro v hv
      have h1 : ((he a).some.symm ⟨v, hv⟩ : WK r) = 0 :=
        (Submodule.mem_bot K).mp (h0.le ((he a).some.symm ⟨v, hv⟩).2)
      have h2 : (⟨v, hv⟩ : V a) = 0 :=
        (LinearEquiv.map_eq_zero_iff _).mp (Subtype.ext h1 : (he a).some.symm ⟨v, hv⟩ = 0)
      exact congrArg Subtype.val h2
    exact ⟨V' 0, V' 1, hV'.isCompl (by decide) huniv, hne' 0, hne' 1,
      fun i j hji => ⟨hinv i j hji 0, hinv i j hji 1⟩⟩

include hself hroot in
/-- **Corollary 3.7** (3). If the transported root loops have no common invariant subspace other
than `0` and the root fiber, the layer is not a direct sum of two nonzero layers. -/
theorem not_isSumOfTwo_of_irreducible
    (hirr : ∀ S : Submodule K (WK r),
      (∀ i j, routed j i → ∀ x ∈ S, nfLoop T r i j x ∈ S) → S = ⊥ ∨ S = ⊤) :
    ¬ IsSumOfTwo routed (fun i j => (T i j : WK j →ₗ[K] WQ i)) := by
  rw [isSumOfTwo_iff routed hself r hroot T]
  rintro ⟨S, S', hc, h0, h1, hinv⟩
  rcases hirr S (fun i j hji => (hinv i j hji).1) with h | h
  · exact h0 h
  · exact h1 (by have := hc.inf_eq_bot; rwa [h, top_inf_eq] at this)

/-- A direct sum on `U = V 0 ⊕ V 1` with both `V a` nonzero is a direct sum of two nonzero
layers in the sense of `IsSumOfTwo`, for every space `U`. -/
theorem IsDirectSumOn.isSumOfTwo [Nonempty ι] {routed : ι → ι → Prop}
    {T : ∀ i j, WK j →ₗ[K] WQ i} {U : Type*} [AddCommGroup U] [Module K U]
    {V : Fin 2 → Submodule K U} (h : IsDirectSumOn routed T V)
    (h0 : ∀ a, V a ≠ ⊥) : IsSumOfTwo routed T := by
  obtain ⟨UQ, UK, hs, hQ, -⟩ := (isDirectSumOn_iff_fiberSplitting routed T V h.1).mp h
  refine ⟨UQ, UK, hs, fun a => Or.inl ⟨Classical.arbitrary ι, fun hb => h0 a ?_⟩⟩
  rw [eq_bot_iff]
  intro v hv
  let e := (hQ (Classical.arbitrary ι) a).some
  have h1 : ((e.symm ⟨v, hv⟩ : UQ (Classical.arbitrary ι) a) : WQ (Classical.arbitrary ι)) = 0 :=
    (Submodule.mem_bot K).mp (hb.le (e.symm ⟨v, hv⟩).2)
  have h2 : e.symm ⟨v, hv⟩ = 0 := Subtype.ext h1
  have h3 : (⟨v, hv⟩ : V a) = 0 := by simpa using h2
  exact congrArg Subtype.val h3

end classify

/-! ### Direct sums of scalar attentions -/

section scalar

variable {K : Type*} [Field K]

/-- A decomposition into lines comes from a basis. -/
theorem exists_basis_of_lines {U : Type*} [AddCommGroup U] [Module K U] {m : Type*}
    [DecidableEq m] {V : m → Submodule K U} (hV : DirectSum.IsInternal V)
    (h1 : ∀ a, finrank K (V a) = 1) : ∃ b : Basis m K U, ∀ a, V a = K ∙ b a := by
  have hv : ∀ a, ∃ v, v ∈ V a ∧ v ≠ 0 ∧ V a = K ∙ v := by
    intro a
    obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.mp (h1 a)
    refine ⟨v, v.2, fun h => hv0 (Subtype.ext h), le_antisymm (fun w hw => ?_) ?_⟩
    · obtain ⟨c, hc⟩ := hv ⟨w, hw⟩
      exact Submodule.mem_span_singleton.mpr ⟨c, congrArg Subtype.val hc⟩
    · rw [Submodule.span_singleton_le_iff_mem]; exact v.2
  choose v hmem h0 hspan using hv
  have hli : LinearIndependent K v := hV.submodule_iSupIndep.linearIndependent V hmem h0
  have htop : ⊤ ≤ Submodule.span K (Set.range v) := by
    rw [← hV.submodule_iSup_eq_top]
    refine iSup_le fun a => ?_
    rw [hspan a, Submodule.span_singleton_le_iff_mem]
    exact Submodule.subset_span ⟨a, rfl⟩
  exact ⟨Basis.mk hli htop, fun a => by rw [Basis.mk_apply]; exact hspan a⟩

/-- The lines spanned by the vectors of a basis form a direct sum decomposition. -/
theorem isInternal_lines {U : Type*} [AddCommGroup U] [Module K U] {m : Type*} [DecidableEq m]
    (b : Basis m K U) : DirectSum.IsInternal fun a => K ∙ b a :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    b.linearIndependent.iSupIndep_span_singleton
    (by rw [← Submodule.span_range_eq_iSup]; exact b.span_eq)

variable {ι : Type*} {WQ WK : ι → Type*} [∀ i, AddCommGroup (WQ i)] [∀ i, Module K (WQ i)]
  [∀ i, AddCommGroup (WK i)] [∀ i, Module K (WK i)]

/-- A direct sum of layers on a decomposition into lines, in bases: every routed edge map is
diagonal, with its own coefficient for each coordinate. -/
theorem IsDirectSumOn.exists_bases {routed : ι → ι → Prop} {T : ∀ i j, WK j →ₗ[K] WQ i}
    {U : Type*} [AddCommGroup U] [Module K U] {m : Type*} [DecidableEq m]
    {V : m → Submodule K U} (h1 : ∀ a, finrank K (V a) = 1) (hT : IsDirectSumOn routed T V) :
    ∃ (bQ : ∀ i, Basis m K (WQ i)) (bK : ∀ j, Basis m K (WK j)) (c : ι → ι → m → K),
      ∀ i j, routed j i → ∀ a, T i j (bK j a) = c i j a • bQ i a := by
  classical
  obtain ⟨hV, gQ, gK, hg⟩ := hT
  obtain ⟨b, hb⟩ := exists_basis_of_lines hV h1
  have h : ∀ i j, routed j i → ∀ a, ∃ c : K,
      T i j ((gK j).symm (b a)) = c • (gQ i).symm (b a) := by
    intro i j hji a
    have h2 := hg i j hji a (b a) (by rw [hb a]; exact Submodule.mem_span_singleton_self _)
    rw [hb a, Submodule.mem_span_singleton] at h2
    obtain ⟨c, hc⟩ := h2
    refine ⟨c, ?_⟩
    apply (gQ i).injective
    rw [← hc, map_smul, LinearEquiv.apply_symm_apply]
  choose! c hc using h
  exact ⟨fun i => b.map (gQ i).symm, fun j => b.map (gK j).symm, c, fun i j hji a => by
    simpa using hc i j hji a⟩

/-- Conversely, edge maps that are diagonal in bases of the fibers give a direct sum of layers
on the lines spanned by any basis with the same index set. -/
theorem isDirectSumOn_of_bases {routed : ι → ι → Prop} {T : ∀ i j, WK j →ₗ[K] WQ i}
    {U : Type*} [AddCommGroup U] [Module K U] {m : Type*} [DecidableEq m] (b : Basis m K U)
    (bQ : ∀ i, Basis m K (WQ i)) (bK : ∀ j, Basis m K (WK j)) (c : ι → ι → m → K)
    (h : ∀ i j, routed j i → ∀ a, T i j (bK j a) = c i j a • bQ i a) :
    IsDirectSumOn routed T fun a => K ∙ b a := by
  refine ⟨isInternal_lines b, fun i => (bQ i).equiv b (Equiv.refl m),
    fun j => (bK j).equiv b (Equiv.refl m), fun i j hji a u hu => ?_⟩
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hu
  have h1 : ((bK j).equiv b (Equiv.refl m)).symm (b a) = bK j a := by
    rw [LinearEquiv.symm_apply_eq]; simp
  rw [map_smul, map_smul, map_smul, h1, h i j hji a, map_smul]
  refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
  simpa using Submodule.mem_span_singleton_self (b a)

/-- `IsScalarSum` in bases, the last clause of the definition in the text: the layer is a
direct sum of scalar attentions if and only if every fiber has a basis with one common index
set in which every routed edge map is diagonal. -/
theorem isScalarSum_iff_bases (routed : ι → ι → Prop) (T : ∀ i j, WK j →ₗ[K] WQ i) :
    IsScalarSum routed T ↔
      ∃ (m : ℕ) (bQ : ∀ i, Basis (Fin m) K (WQ i)) (bK : ∀ j, Basis (Fin m) K (WK j))
        (c : ι → ι → Fin m → K),
        ∀ i j, routed j i → ∀ a, T i j (bK j a) = c i j a • bQ i a := by
  constructor
  · rintro ⟨m, V, h1, hT⟩
    exact ⟨m, hT.exists_bases h1⟩
  · rintro ⟨m, bQ, bK, c, h⟩
    exact ⟨m, _, fun a => finrank_span_singleton ((Pi.basisFun K (Fin m)).ne_zero a),
      isDirectSumOn_of_bases (Pi.basisFun K (Fin m)) bQ bK c h⟩

/-- Any space `U` and any finite index set may be used in the definition of `IsScalarSum`. -/
theorem isScalarSum_of_lines {routed : ι → ι → Prop} {T : ∀ i j, WK j →ₗ[K] WQ i}
    {U : Type*} [AddCommGroup U] [Module K U] {m : Type*} [Fintype m] [DecidableEq m]
    {V : m → Submodule K U} (h1 : ∀ a, finrank K (V a) = 1) (hT : IsDirectSumOn routed T V) :
    IsScalarSum routed T := by
  obtain ⟨bQ, bK, c, h⟩ := hT.exists_bases h1
  let e := Fintype.equivFin m
  refine (isScalarSum_iff_bases routed T).mpr ⟨Fintype.card m, fun i => (bQ i).reindex e,
    fun j => (bK j).reindex e, fun i j a => c i j (e.symm a), fun i j hji a => ?_⟩
  simpa using h i j hji (e.symm a)

/-- In such bases each coordinate of the output is a scalar attention with its own
coefficients: coordinate `a` of `y_i = Σ_j α_ij T_ij w_j` is `Σ_j α_ij c_ij(a) (w_j)_a`. -/
theorem scalarSum_layer {routed : ι → ι → Prop} {T : ∀ i j, WK j →ₗ[K] WQ i} {m : Type*}
    [Finite m] (bQ : ∀ i, Basis m K (WQ i)) (bK : ∀ j, Basis m K (WK j)) (c : ι → ι → m → K)
    (h : ∀ i j, routed j i → ∀ a, T i j (bK j a) = c i j a • bQ i a)
    (i : ι) (s : Finset ι) (hs : ∀ j ∈ s, routed j i) (α : ι → K) (w : ∀ j, WK j) (a : m) :
    (bQ i).repr (∑ j ∈ s, α j • T i j (w j)) a =
      ∑ j ∈ s, (α j * c i j a) * (bK j).repr (w j) a := by
  classical
  have := Fintype.ofFinite m
  rw [map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h1 : T i j (w j) = ∑ b, ((bK j).repr (w j) b * c i j b) • bQ i b := by
    conv_lhs => rw [← (bK j).sum_repr (w j)]
    rw [map_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [map_smul, h i j (hs j hj), smul_smul]
  have h2 := congrFun ((bQ i).repr_sum_self fun b => (bK j).repr (w j) b * c i j b) a
  rw [map_smul, h1, Finsupp.smul_apply, h2, smul_eq_mul]
  ring

variable (routed : ι → ι → Prop) (hself : ∀ t, routed t t) (r : ι) (hroot : ∀ i, routed r i)
  (T : ∀ i j, WK j ≃ₗ[K] WQ i)

include hself hroot in
/-- **Corollary 3.7** (1) with dimensions, over a field and for finite-dimensional spaces: the
layer is a direct sum of layers on `U = ⨁ V a` if and only if the root fiber has a
decomposition `⨁ V' a` with `dim V' a = dim V a` in which every `V' a` is invariant under every
transported root loop. -/
theorem classify_finrank {U : Type*} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [FiniteDimensional K (WK r)] {m : Type*} [DecidableEq m] (V : m → Submodule K U)
    (hV : DirectSum.IsInternal V) :
    IsDirectSumOn routed (fun i j => (T i j : WK j →ₗ[K] WQ i)) V ↔
      ∃ V' : m → Submodule K (WK r), DirectSum.IsInternal V' ∧
        (∀ a, finrank K (V' a) = finrank K (V a)) ∧
          ∀ i j, routed j i → ∀ a, ∀ x ∈ V' a, nfLoop T r i j x ∈ V' a := by
  rw [classify routed hself r hroot T V hV]
  refine exists_congr fun V' => and_congr_right fun _ => and_congr_left fun _ =>
    forall_congr' fun a => ?_
  exact ⟨fun ⟨e⟩ => e.finrank_eq, fun h => ⟨LinearEquiv.ofFinrankEq _ _ h⟩⟩

theorem nfLoop_apply (i j : ι) (x : WK r) :
    nfLoop T r i j x = (T i r).symm (T i j ((T j j).symm (T j r x))) := rfl

include hself hroot in
/-- **Corollary 3.7** (2) over a field `K`: the layer is a direct sum of scalar attentions over
`K` if and only if its transported root loops are simultaneously diagonalizable over `K`. -/
theorem classify_scalar :
    IsScalarSum routed (fun i j => (T i j : WK j →ₗ[K] WQ i)) ↔
      LoopsDiagonalizable routed T r := by
  rw [isScalarSum_iff_bases]
  constructor
  · rintro ⟨m, bQ, bK, c, h⟩
    have h' : ∀ i j, routed j i → ∀ a, T i j (bK j a) = c i j a • bQ i a := h
    have hc : ∀ i j, routed j i → ∀ a, c i j a ≠ 0 := by
      intro i j hji a h0
      have h1 := h' i j hji a
      rw [h0, zero_smul, LinearEquiv.map_eq_zero_iff] at h1
      exact (bK j).ne_zero a h1
    have hinv : ∀ i j, routed j i → ∀ a, (T i j).symm (bQ i a) = (c i j a)⁻¹ • bK j a := by
      intro i j hji a
      rw [LinearEquiv.symm_apply_eq, map_smul, h' i j hji, smul_smul,
        inv_mul_cancel₀ (hc i j hji a), one_smul]
    refine ⟨m, bK r, fun i j hji a =>
      ⟨c j r a * ((c j j a)⁻¹ * (c i j a * (c i r a)⁻¹)), ?_⟩⟩
    simp only [nfLoop_apply, h' j r (hroot j), map_smul, hinv j j (hself j), h' i j hji,
      hinv i r (hroot i), smul_smul, mul_assoc]
  · rintro ⟨m, b, h⟩
    choose! c hc using h
    refine ⟨m, fun i => b.map (nfQ T r i), fun j => b.map (nfK T r j), c, fun i j hji a => ?_⟩
    have h1 := congrArg (fun f => f (nfK T r j (b a))) (nf_factor T r i j)
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, hc i j hji a,
      map_smul] at h1
    simpa using h1

include hself hroot in
/-- **Remark 3.11** for part (2) of Corollary 3.7: when two tokens can serve as the root, the
transported loops of the one are simultaneously diagonalizable if and only if those of the other
are. -/
theorem loopsDiagonalizable_root_indep (r' : ι) (hroot' : ∀ i, routed r' i) :
    LoopsDiagonalizable routed T r ↔ LoopsDiagonalizable routed T r' := by
  rw [← classify_scalar routed hself r hroot T, ← classify_scalar routed hself r' hroot' T]

include hself hroot in
/-- A direct sum of scalar attentions on fibers of dimension at least two is a direct sum of
two nonzero layers. -/
theorem IsScalarSum.isSumOfTwo (h2 : 2 ≤ finrank K (WK r))
    (h : IsScalarSum routed (fun i j => (T i j : WK j →ₗ[K] WQ i))) :
    IsSumOfTwo routed (fun i j => (T i j : WK j →ₗ[K] WQ i)) := by
  obtain ⟨m, b, hb⟩ := (classify_scalar routed hself r hroot T).mp h
  have hm : finrank K (WK r) = m := by simpa using finrank_eq_card_basis b
  rw [isSumOfTwo_iff routed hself r hroot T]
  have hinv : ∀ (s : Set (Fin m)) i j, routed j i → ∀ x ∈ Submodule.span K (b '' s),
      nfLoop T r i j x ∈ Submodule.span K (b '' s) := by
    intro s i j hji
    have hle : Submodule.span K (b '' s) ≤
        (Submodule.span K (b '' s)).comap (nfLoop T r i j : WK r →ₗ[K] WK r) := by
      rw [Submodule.span_le]
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨c, hc⟩ := hb i j hji a
      have : nfLoop T r i j (b a) ∈ Submodule.span K (b '' s) := by
        rw [hc]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, rfl⟩)
      simpa using this
    exact fun x hx => by simpa using hle hx
  have hne : ∀ (s : Set (Fin m)) a, a ∈ s → Submodule.span K (b '' s) ≠ ⊥ := by
    intro s a ha h0
    have : b a ∈ Submodule.span K (b '' s) := Submodule.subset_span ⟨a, ha, rfl⟩
    rw [h0, Submodule.mem_bot] at this
    exact b.ne_zero a this
  let a₀ : Fin m := ⟨0, by omega⟩
  let a₁ : Fin m := ⟨1, by omega⟩
  refine ⟨Submodule.span K (b '' {a₀}), Submodule.span K (b '' {a₀}ᶜ),
    b.linearIndependent.isCompl_span_image b.span_eq isCompl_compl,
    hne _ a₀ rfl, hne _ a₁ (by simp [a₀, a₁]), fun i j hji => ⟨hinv _ i j hji, hinv _ i j hji⟩⟩

end scalar

/-! ### Real layers and their complexifications -/

section complexify

variable {ι : Type*} {WQ WK : ι → Type*} [∀ i, AddCommGroup (WQ i)] [∀ i, Module ℝ (WQ i)]
  [∀ i, AddCommGroup (WK i)] [∀ i, Module ℝ (WK i)]

/-- The complexified layer: every fiber `W` is replaced by `ℂ ⊗ W` and every edge map by its
extension of scalars. -/
noncomputable def complexify (T : ∀ i j, WK j →ₗ[ℝ] WQ i) (i j : ι) :
    ℂ ⊗[ℝ] WK j →ₗ[ℂ] ℂ ⊗[ℝ] WQ i :=
  (T i j).baseChange ℂ

/-- The complexified layer of a family of isomorphisms, as a family of isomorphisms. -/
noncomputable def complexifyEquiv (T : ∀ i j, WK j ≃ₗ[ℝ] WQ i) (i j : ι) :
    ℂ ⊗[ℝ] WK j ≃ₗ[ℂ] ℂ ⊗[ℝ] WQ i :=
  (T i j).baseChange ℝ ℂ (WK j) (WQ i)

theorem coe_complexifyEquiv (T : ∀ i j, WK j ≃ₗ[ℝ] WQ i) (i j : ι) :
    (complexifyEquiv T i j : ℂ ⊗[ℝ] WK j →ₗ[ℂ] ℂ ⊗[ℝ] WQ i) =
      complexify (fun i j => (T i j : WK j →ₗ[ℝ] WQ i)) i j := rfl

theorem complexify_congr {routed : ι → ι → Prop} {T T' : ∀ i j, WK j →ₗ[ℝ] WQ i}
    (h : ∀ i j, routed j i → T i j = T' i j) (i j : ι) (hji : routed j i) :
    complexify T i j = complexify T' i j := by
  rw [complexify, complexify, h i j hji]

/-- The transported root loops of the complexified layer are the complexified loops. -/
theorem nfLoop_complexify (T : ∀ i j, WK j ≃ₗ[ℝ] WQ i) (r i j : ι) (x : ℂ ⊗[ℝ] WK r) :
    nfLoop (complexifyEquiv T) r i j x =
      (nfLoop T r i j : WK r →ₗ[ℝ] WK r).baseChange ℂ x := by
  induction x using TensorProduct.inductionOn with
  | tmul z w => rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

variable (routed : ι → ι → Prop) (hself : ∀ t, routed t t) (r : ι) (hroot : ∀ i, routed r i)
  (T : ∀ i j, WK j ≃ₗ[ℝ] WQ i)

include hself hroot in
/-- **Corollary 3.7** (2), real form: the layer is a direct sum of real scalar attentions if and
only if one basis of the root fiber consists of real eigenvectors of every transported root
loop. -/
theorem classify_real :
    IsScalarSum routed (fun i j => (T i j : WK j →ₗ[ℝ] WQ i)) ↔
      ∃ (m : ℕ) (b : Basis (Fin m) ℝ (WK r)),
        ∀ i j, routed j i → ∀ a, ∃ c : ℝ, nfLoop T r i j (b a) = c • b a :=
  classify_scalar routed hself r hroot T

include hself hroot in
/-- **Corollary 3.7** (2), complex form: after complexifying the fibers, the layer is a direct
sum of complex scalar attentions if and only if its transported root loops are simultaneously
diagonalizable over `ℂ`. -/
theorem classify_complex :
    IsScalarSum routed (complexify fun i j => (T i j : WK j →ₗ[ℝ] WQ i)) ↔
      ∃ (m : ℕ) (b : Basis (Fin m) ℂ (ℂ ⊗[ℝ] WK r)),
        ∀ i j, routed j i → ∀ a, ∃ c : ℂ,
          (nfLoop T r i j : WK r →ₗ[ℝ] WK r).baseChange ℂ (b a) = c • b a := by
  have h := classify_scalar routed hself r hroot (complexifyEquiv T)
  simp only [LoopsDiagonalizable, nfLoop_complexify] at h
  exact h

include hself hroot in
/-- **Corollary 3.7** (3) for the complexified layer: if the complexified transported root loops
have no common invariant subspace other than `0` and the whole space, the complexified layer is
not a direct sum of two nonzero layers. -/
theorem not_isSumOfTwo_complexify_of_irreducible
    (hirr : ∀ S : Submodule ℂ (ℂ ⊗[ℝ] WK r),
      (∀ i j, routed j i → ∀ x ∈ S, (nfLoop T r i j : WK r →ₗ[ℝ] WK r).baseChange ℂ x ∈ S) →
        S = ⊥ ∨ S = ⊤) :
    ¬ IsSumOfTwo routed (complexify fun i j => (T i j : WK j →ₗ[ℝ] WQ i)) := by
  refine not_isSumOfTwo_of_irreducible routed hself r hroot (complexifyEquiv T) fun S hS => ?_
  refine hirr S fun i j hji x hx => ?_
  rw [← nfLoop_complexify]
  exact hS i j hji x hx

end complexify

/-! ### Two tests on a two-dimensional fiber -/

section planar

/-- Two operators of a plane whose commutator has nonzero determinant have no common invariant
subspace other than `0` and the plane. -/
theorem irreducible_of_det {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]
    (h2 : finrank K W = 2) (A B : W →ₗ[K] W)
    (hdet : LinearMap.det (A ∘ₗ B - B ∘ₗ A) ≠ 0) (S : Submodule K W)
    (hA : ∀ x ∈ S, A x ∈ S) (hB : ∀ x ∈ S, B x ∈ S) : S = ⊥ ∨ S = ⊤ := by
  by_contra h
  rw [not_or] at h
  obtain ⟨h0, h1⟩ := h
  have : FiniteDimensional K W := Module.finite_of_finrank_pos (by omega)
  have hlt : finrank K S < 2 := h2 ▸ Submodule.finrank_lt h1
  have hpos : 1 ≤ finrank K S := Submodule.one_le_finrank_iff.mpr h0
  obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.mp (show finrank K S = 1 by omega)
  obtain ⟨a, ha⟩ := hv ⟨A v, hA v v.2⟩
  obtain ⟨b, hb⟩ := hv ⟨B v, hB v v.2⟩
  have ha' : A (v : W) = a • (v : W) := (congrArg Subtype.val ha).symm
  have hb' : B (v : W) = b • (v : W) := (congrArg Subtype.val hb).symm
  have hker : (A ∘ₗ B - B ∘ₗ A) (v : W) = 0 := by
    rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, ha', hb', map_smul,
      map_smul, ha', hb', smul_comm, sub_self]
  have hinj := (LinearMap.equivOfDetNeZero _ hdet).injective
  exact hv0 (Subtype.ext (hinj (by simpa using hker)))

variable {ι : Type*} (routed : ι → ι → Prop) (hself : ∀ t, routed t t) (r : ι)
  (hroot : ∀ i, routed r i)

include hself hroot in
/-- The paragraph after Corollary 3.7: a real layer on a two-dimensional fiber with two
transported root loops whose commutator has nonzero determinant does not split, over `ℝ` or
over `ℂ`. The loops have no common invariant subspace over `ℂ` other than `0` and the whole
space, and the layer is neither a direct sum of two nonzero layers nor a direct sum of scalar
attentions, before and after complexification. -/
theorem not_split_of_det {WQ WK : ι → Type*} [∀ i, AddCommGroup (WQ i)]
    [∀ i, Module ℝ (WQ i)] [∀ i, AddCommGroup (WK i)] [∀ i, Module ℝ (WK i)]
    (T : ∀ i j, WK j ≃ₗ[ℝ] WQ i) (h2 : finrank ℝ (WK r) = 2) {i j i' j' : ι}
    (hji : routed j i) (hji' : routed j' i')
    (hdet : LinearMap.det ((nfLoop T r i j : WK r →ₗ[ℝ] WK r) ∘ₗ nfLoop T r i' j' -
      (nfLoop T r i' j' : WK r →ₗ[ℝ] WK r) ∘ₗ nfLoop T r i j) ≠ 0) :
    (∀ S : Submodule ℂ (ℂ ⊗[ℝ] WK r),
      (∀ i j, routed j i → ∀ x ∈ S, (nfLoop T r i j : WK r →ₗ[ℝ] WK r).baseChange ℂ x ∈ S) →
        S = ⊥ ∨ S = ⊤) ∧
      ¬ IsSumOfTwo routed (fun i j => (T i j : WK j →ₗ[ℝ] WQ i)) ∧
      ¬ IsSumOfTwo routed (complexify fun i j => (T i j : WK j →ₗ[ℝ] WQ i)) ∧
      ¬ IsScalarSum routed (fun i j => (T i j : WK j →ₗ[ℝ] WQ i)) ∧
      ¬ IsScalarSum routed (complexify fun i j => (T i j : WK j →ₗ[ℝ] WQ i)) := by
  have hfin : FiniteDimensional ℝ (WK r) := Module.finite_of_finrank_pos (by omega)
  have h2' : finrank ℂ (ℂ ⊗[ℝ] WK r) = 2 := by rw [Module.finrank_baseChange, h2]
  have hC : ∀ S : Submodule ℂ (ℂ ⊗[ℝ] WK r),
      (∀ i j, routed j i → ∀ x ∈ S, (nfLoop T r i j : WK r →ₗ[ℝ] WK r).baseChange ℂ x ∈ S) →
        S = ⊥ ∨ S = ⊤ := by
    intro S hS
    refine irreducible_of_det h2' _ _ ?_ S (hS i j hji) (hS i' j' hji')
    rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, ← LinearMap.baseChange_sub,
      LinearMap.det_baseChange]
    simpa using hdet
  have h3 : ¬ IsSumOfTwo routed (fun i j => (T i j : WK j →ₗ[ℝ] WQ i)) :=
    not_isSumOfTwo_of_irreducible routed hself r hroot T fun S hS =>
      irreducible_of_det h2 _ _ hdet S (hS i j hji) (hS i' j' hji')
  have h4 := not_isSumOfTwo_complexify_of_irreducible routed hself r hroot T hC
  exact ⟨hC, h3, h4, fun h => h3 (h.isSumOfTwo routed hself r hroot T h2.ge),
    fun h => h4 (h.isSumOfTwo routed hself r hroot (complexifyEquiv T) h2'.ge)⟩

include hself hroot in
/-- The paragraph after Corollary 3.7, the other direction of (3): if one transported root loop
on a two-dimensional fiber is `a + N` with `N ≠ 0` and `N² = 0`, the layer is not a direct sum
of two nonzero layers, although the loop preserves the line `ker N`. -/
theorem not_isSumOfTwo_of_unipotent {K : Type*} [Field K] {WQ WK : ι → Type*}
    [∀ i, AddCommGroup (WQ i)] [∀ i, Module K (WQ i)] [∀ i, AddCommGroup (WK i)]
    [∀ i, Module K (WK i)] (T : ∀ i j, WK j ≃ₗ[K] WQ i) (h2 : finrank K (WK r) = 2)
    {i j : ι} (hji : routed j i) (a : K) (N : WK r →ₗ[K] WK r) (hN : N ≠ 0)
    (hN2 : N ∘ₗ N = 0) (hloop : ∀ x, nfLoop T r i j x = a • x + N x) :
    ¬ IsSumOfTwo routed (fun i j => (T i j : WK j →ₗ[K] WQ i)) := by
  rw [isSumOfTwo_iff routed hself r hroot T]
  rintro ⟨S, S', hc, h0, h1, hinv⟩
  have hfin : FiniteDimensional K (WK r) := Module.finite_of_finrank_pos (by omega)
  have hsum := Submodule.finrank_add_eq_of_isCompl hc
  have p0 := Submodule.one_le_finrank_iff.mpr h0
  have p1 := Submodule.one_le_finrank_iff.mpr h1
  have key : ∀ R : Submodule K (WK r), finrank K R = 1 →
      (∀ x ∈ R, nfLoop T r i j x ∈ R) → R ≤ LinearMap.ker N := by
    intro R hR hRinv x hx
    obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.mp hR
    obtain ⟨c, hc⟩ := hv ⟨_, hRinv v v.2⟩
    have hNv : N (v : WK r) = (c - a) • (v : WK r) := by
      have h3 : c • (v : WK r) = a • (v : WK r) + N v := by
        rw [← hloop]; exact congrArg Subtype.val hc
      rw [sub_smul, h3]; abel
    have hNN : ((c - a) * (c - a)) • (v : WK r) = 0 := by
      have h3 := congrArg (fun f => f (v : WK r)) hN2
      simpa [hNv, smul_smul] using h3
    have hv1 : (v : WK r) ≠ 0 := fun h => hv0 (Subtype.ext h)
    have hca : c - a = 0 := by
      rcases smul_eq_zero.mp hNN with h | h
      · exact mul_self_eq_zero.mp h
      · exact absurd h hv1
    obtain ⟨t, ht⟩ := hv ⟨x, hx⟩
    have hx' : x = t • (v : WK r) := (congrArg Subtype.val ht).symm
    rw [LinearMap.mem_ker, hx', map_smul, hNv, hca, zero_smul, smul_zero]
  have hker : LinearMap.ker N = ⊤ := by
    rw [eq_top_iff, ← hc.sup_eq_top]
    exact sup_le (key S (by omega) (hinv i j hji).1) (key S' (by omega) (hinv i j hji).2)
  exact hN (LinearMap.ker_eq_top.mp hker)

include hself hroot in
/-- The same for the complexified layer: a real loop `a + N` with `N ≠ 0`, `N² = 0` on a
two-dimensional fiber excludes a splitting over `ℂ` as well. -/
theorem not_isSumOfTwo_complexify_of_unipotent {WQ WK : ι → Type*}
    [∀ i, AddCommGroup (WQ i)] [∀ i, Module ℝ (WQ i)] [∀ i, AddCommGroup (WK i)]
    [∀ i, Module ℝ (WK i)] (T : ∀ i j, WK j ≃ₗ[ℝ] WQ i) (h2 : finrank ℝ (WK r) = 2)
    {i j : ι} (hji : routed j i) (a : ℝ) (N : WK r →ₗ[ℝ] WK r) (hN : N ≠ 0)
    (hN2 : N ∘ₗ N = 0) (hloop : ∀ x, nfLoop T r i j x = a • x + N x) :
    ¬ IsSumOfTwo routed (complexify fun i j => (T i j : WK j →ₗ[ℝ] WQ i)) := by
  have h2' : finrank ℂ (ℂ ⊗[ℝ] WK r) = 2 := by rw [Module.finrank_baseChange, h2]
  refine not_isSumOfTwo_of_unipotent routed hself r hroot (complexifyEquiv T) h2' hji (a : ℂ)
    (N.baseChange ℂ) (fun h => hN ?_) ?_ fun x => ?_
  · ext w
    have h3 := congrArg (fun f => f ((1 : ℂ) ⊗ₜ[ℝ] w)) h
    simp only [LinearMap.baseChange_tmul, LinearMap.zero_apply] at h3
    exact (Module.FaithfullyFlat.one_tmul_eq_zero_iff ℝ (WK r) (N w)).mp h3
  · rw [← LinearMap.baseChange_comp, hN2, LinearMap.baseChange_zero]
  · rw [nfLoop_complexify]
    induction x using TensorProduct.inductionOn with
    | tmul z w =>
      have h4 : (a : ℂ) • z = a • z := rfl
      rw [LinearMap.baseChange_tmul, LinearEquiv.coe_coe, hloop, TensorProduct.tmul_add,
        LinearMap.baseChange_tmul, TensorProduct.smul_tmul', h4, TensorProduct.smul_tmul]
    | add x y hx hy => rw [map_add, map_add, smul_add, hx, hy]; abel

end planar

end OAG
