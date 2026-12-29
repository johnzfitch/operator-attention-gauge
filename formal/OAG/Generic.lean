/-
Generic full-width head maps: the clause "which holds for generic full-width head maps" in the
paragraph after Proposition 3.8, and its use in Section 8, of "When is operator-valued attention
more than scalar attention?".

`Generic P`: the property `P` holds on an open dense set. The space is the space of all families
of real `d × d` head maps `M_h`, and the weights are fixed. The only condition on the weights is
that every routed edge has at least one nonzero weight; without it the edge map is zero.

`generic_twoHead`: for two heads, on any routing with self-edges and a root, generic head maps
are invertible, have invertible edge maps, have `A = E⁻¹ M₁` diagonalizable over `ℂ` for every
edge map `E`, and the layer is a direct sum of complex scalar attentions.
`generic_threeToken`: the same for any number of heads on three causal tokens, with the single
loop in place of `A`. When the weights do not force that loop to be a scalar, the loop has `d`
different eigenvalues for generic head maps (`loop_dichotomy`).

The open dense sets are the complements of the zero sets of nonzero polynomials: the
determinants of the edge maps and the resultant of a characteristic polynomial with its
derivative.
-/
import OAG.TwoHeadGeneral
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Module.Cardinality

namespace OAG

open Matrix Module Polynomial

section generic

variable {X : Type*} [TopologicalSpace X]

/-- `P` holds for generic points: on an open dense set. -/
def Generic (P : X → Prop) : Prop := ∃ U : Set X, IsOpen U ∧ Dense U ∧ ∀ x ∈ U, P x

theorem Generic.mono {P Q : X → Prop} (hP : Generic P) (h : ∀ x, P x → Q x) : Generic Q := by
  obtain ⟨U, h1, h2, h3⟩ := hP
  exact ⟨U, h1, h2, fun x hx => h x (h3 x hx)⟩

theorem Generic.of_forall {P : X → Prop} (h : ∀ x, P x) : Generic P :=
  ⟨Set.univ, isOpen_univ, dense_univ, fun x _ => h x⟩

theorem Generic.and {P Q : X → Prop} (hP : Generic P) (hQ : Generic Q) :
    Generic fun x => P x ∧ Q x := by
  obtain ⟨U, h1, h2, h3⟩ := hP
  obtain ⟨V, k1, k2, k3⟩ := hQ
  exact ⟨U ∩ V, h1.inter k1, h2.inter_of_isOpen_left k2 h1, fun x hx => ⟨h3 x hx.1, k3 x hx.2⟩⟩

theorem Generic.all {κ : Type*} [Finite κ] {P : κ → X → Prop} (h : ∀ k, Generic (P k)) :
    Generic fun x => ∀ k, P k x := by
  classical
  have := Fintype.ofFinite κ
  have key : ∀ s : Finset κ, Generic fun x => ∀ k ∈ s, P k x := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact Generic.of_forall fun x k hk => absurd hk (Finset.notMem_empty k)
    | insert a s _ ih =>
      refine ((h a).and ih).mono fun x hx k hk => ?_
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact hx.1
      · exact hx.2 k hk
  exact (key Finset.univ).mono fun x hx k => hx k (Finset.mem_univ k)

end generic

/-! ### Polynomial functions of the head maps -/

section polynomials

variable {H n : Type*} [Finite H] [Fintype n] [DecidableEq n]

/-- Evaluation of a polynomial in the entries of the head maps. -/
noncomputable def ev (M : H → Matrix n n ℝ) : MvPolynomial (H × n × n) ℝ →+* ℝ :=
  MvPolynomial.eval fun x => M x.1 x.2.1 x.2.2

theorem eval_line {σ : Type*} (g : σ → ℝ[X]) (t : ℝ) (p : MvPolynomial σ ℝ) :
    (MvPolynomial.aeval g p).eval t = MvPolynomial.eval (fun x => (g x).eval t) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

omit [DecidableEq n] in
/-- A polynomial that is nonzero at one family of head maps is nonzero at generic ones. -/
theorem generic_of_poly (p : MvPolynomial (H × n × n) ℝ) {M₀ : H → Matrix n n ℝ}
    (h : ev M₀ p ≠ 0) : Generic fun M => ev M p ≠ 0 := by
  have hc : Continuous fun M : H → Matrix n n ℝ => ev M p :=
    (MvPolynomial.continuous_eval p).comp (continuous_pi fun x =>
      (continuous_apply x.2.2).comp ((continuous_apply x.2.1).comp (continuous_apply x.1)))
  refine ⟨{M | ev M p ≠ 0}, isOpen_ne_fun hc continuous_const, fun M => ?_, fun _ h => h⟩
  let q : ℝ[X] := MvPolynomial.aeval (fun x : H × n × n =>
    C (M x.1 x.2.1 x.2.2) + X * C (M₀ x.1 x.2.1 x.2.2 - M x.1 x.2.1 x.2.2)) p
  have hq : ∀ t : ℝ, q.eval t = ev (M + t • (M₀ - M)) p := by
    intro t
    rw [eval_line, ev]
    congr 1
    congr 1
    funext x
    simp
  have hq0 : q ≠ 0 := by
    intro h0
    have h1 := hq 1
    rw [h0, eval_zero, one_smul, add_sub_cancel] at h1
    exact h h1.symm
  have hd : Dense {t : ℝ | q.IsRoot t}ᶜ :=
    (finite_setOfPred_isRoot hq0).countable.dense_compl ℝ
  have hl : Continuous fun t : ℝ => M + t • (M₀ - M) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h2 := image_closure_subset_closure_image hl (Set.mem_image_of_mem _ (hd 0))
  rw [zero_smul, add_zero] at h2
  refine closure_mono ?_ h2
  rintro _ ⟨t, ht, rfl⟩
  exact fun h3 => ht ((hq t).trans h3)

/-- A matrix-valued function of the head maps whose entries are polynomials in their entries. -/
def PolyMat (F : (H → Matrix n n ℝ) → Matrix n n ℝ) : Prop :=
  ∃ P : Matrix n n (MvPolynomial (H × n × n) ℝ), ∀ M, (ev M).mapMatrix P = F M

omit [Finite H] in
theorem PolyMat.mul {F G : (H → Matrix n n ℝ) → Matrix n n ℝ} (hF : PolyMat F) (hG : PolyMat G) :
    PolyMat fun M => F M * G M := by
  obtain ⟨P, hP⟩ := hF
  obtain ⟨Q, hQ⟩ := hG
  exact ⟨P * Q, fun M => by rw [map_mul, hP, hQ]⟩

omit [Finite H] in
theorem PolyMat.adj {F : (H → Matrix n n ℝ) → Matrix n n ℝ} (hF : PolyMat F) :
    PolyMat fun M => (F M).adjugate := by
  obtain ⟨P, hP⟩ := hF
  exact ⟨P.adjugate, fun M => by rw [RingHom.map_adjugate, hP]⟩

omit [Finite H] in
theorem polyMat_head (h : H) : PolyMat fun M : H → Matrix n n ℝ => M h :=
  ⟨Matrix.of fun i j => MvPolynomial.X (h, i, j), fun M => by ext i j; simp [ev]⟩

/-- The edge matrices `Σ_h α^h_ij M_h` of a multi-head layer. -/
def headEdge {H n ι : Type*} [Fintype H] (α : H → ι → ι → ℝ) (M : H → Matrix n n ℝ)
    (i j : ι) : Matrix n n ℝ := ∑ h, α h i j • M h

theorem polyMat_headEdge {H : Type*} [Fintype H] {ι : Type*} (α : H → ι → ι → ℝ) (i j : ι) :
    PolyMat fun M : H → Matrix n n ℝ => headEdge α M i j := by
  refine ⟨∑ h, (MvPolynomial.C (α h i j) : MvPolynomial (H × n × n) ℝ) •
    (Matrix.of fun a b => MvPolynomial.X (h, a, b) : Matrix n n (MvPolynomial (H × n × n) ℝ)),
    fun M => ?_⟩
  ext a b
  simp [ev, headEdge, Matrix.sum_apply]

theorem generic_det {F : (H → Matrix n n ℝ) → Matrix n n ℝ} (hF : PolyMat F)
    (h : ∃ M₀, (F M₀).det ≠ 0) : Generic fun M => (F M).det ≠ 0 := by
  obtain ⟨P, hP⟩ := hF
  obtain ⟨M₀, h⟩ := h
  have h1 : ∀ M, ev M P.det = (F M).det := fun M => by rw [RingHom.map_det, hP]
  refine (generic_of_poly P.det (M₀ := M₀) (by rwa [h1])).mono fun M hM => ?_
  rwa [h1] at hM

/-- The resultant of the characteristic polynomial and its derivative. -/
noncomputable def sepRes {R : Type*} [CommRing R] (A : Matrix n n R) : R :=
  resultant A.charpoly (derivative A.charpoly) (Fintype.card n) (Fintype.card n - 1)

theorem sepRes_ne_zero_iff (A : Matrix n n ℝ) : sepRes A ≠ 0 ↔ A.charpoly.Separable := by
  have h1 : A.charpoly.natDegree = Fintype.card n := charpoly_natDegree_eq_dim A
  have h2 : (derivative A.charpoly).natDegree = Fintype.card n - 1 := by
    rw [natDegree_derivative, h1]
  have h3 : sepRes A = resultant A.charpoly (derivative A.charpoly) := by
    rw [sepRes]; congr 1 <;> omega
  rw [h3, Ne, resultant_eq_zero_iff, not_and_not_right, separable_def]
  exact ⟨fun h => h (Or.inl (charpoly_monic A).ne_zero), fun h _ => h⟩

theorem ev_sepRes (M : H → Matrix n n ℝ) (P : Matrix n n (MvPolynomial (H × n × n) ℝ)) :
    ev M (sepRes P) = sepRes ((ev M).mapMatrix P) := by
  rw [sepRes, sepRes, ← resultant_map_map, ← derivative_map, RingHom.mapMatrix_apply,
    charpoly_map]

/-- If the characteristic polynomial of `F M₀` has no multiple root, the same holds for `F M` at
generic `M`. -/
theorem generic_separable {F : (H → Matrix n n ℝ) → Matrix n n ℝ} (hF : PolyMat F)
    (h : ∃ M₀, (F M₀).charpoly.Separable) : Generic fun M => (F M).charpoly.Separable := by
  obtain ⟨P, hP⟩ := hF
  obtain ⟨M₀, h⟩ := h
  have h1 : ∀ M, ev M (sepRes P) ≠ 0 ↔ (F M).charpoly.Separable := fun M => by
    rw [ev_sepRes, hP, sepRes_ne_zero_iff]
  exact (generic_of_poly (sepRes P) (M₀ := M₀) ((h1 M₀).mpr h)).mono fun M hM => (h1 M).mp hM

end polynomials

/-! ### Diagonalizable over `ℂ` -/

section diagonalizable

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A real matrix read over `ℂ`. -/
def cMat (A : Matrix n n ℝ) : Matrix n n ℂ := A.map ((↑) : ℝ → ℂ)

omit [DecidableEq n] in
theorem cMat_mul (A B : Matrix n n ℝ) : cMat (A * B) = cMat A * cMat B := by
  ext i j; simp [cMat, Matrix.mul_apply]

omit [Fintype n] [DecidableEq n] in
theorem cMat_smul (c : ℝ) (A : Matrix n n ℝ) : cMat (c • A) = (c : ℂ) • cMat A := by
  ext i j; simp [cMat]

omit [Fintype n] in
theorem cMat_one : cMat (1 : Matrix n n ℝ) = 1 :=
  Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one

theorem cMat_det (A : Matrix n n ℝ) : (cMat A).det = (A.det : ℂ) :=
  (RingHom.map_det Complex.ofRealHom A).symm

/-- A real matrix is diagonalizable over `ℂ`: `ℂⁿ` has a basis of eigenvectors. -/
def CDiag (A : Matrix n n ℝ) : Prop :=
  ∃ (m : ℕ) (e : Basis (Fin m) ℂ (n → ℂ)) (μ : Fin m → ℂ), ∀ k, cMat A *ᵥ e k = μ k • e k

theorem CDiag.smul {A : Matrix n n ℝ} (h : CDiag A) (c : ℝ) : CDiag (c • A) := by
  obtain ⟨m, e, μ, he⟩ := h
  exact ⟨m, e, fun k => c * μ k, fun k => by rw [cMat_smul, smul_mulVec, he, smul_smul]⟩

theorem cDiag_scalar (c : ℝ) : CDiag (c • (1 : Matrix n n ℝ)) := by
  let e := (Pi.basisFun ℂ n).reindex (Fintype.equivFin n)
  exact ⟨_, e, fun _ => c, fun k => by rw [cMat_smul, cMat_one, smul_mulVec, one_mulVec]⟩

/-- A real matrix whose characteristic polynomial has no multiple root is diagonalizable over
`ℂ`. -/
theorem CDiag.of_separable {A : Matrix n n ℝ} (h : A.charpoly.Separable) : CDiag A := by
  have h1 : (cMat A).charpoly = A.charpoly.map Complex.ofRealHom :=
    charpoly_map A Complex.ofRealHom
  have h2 : (cMat A).charpoly.roots.Nodup := by rw [h1]; exact nodup_roots h.map
  have h3 : (cMat A).charpoly.roots.toFinset.card = Fintype.card n := by
    rw [Multiset.toFinset_card_of_nodup h2, IsAlgClosed.card_roots_eq_natDegree,
      charpoly_natDegree_eq_dim]
  let q := (cMat A).charpoly.roots.toFinset.equivFin.symm
  have hv : ∀ k, ∃ v, End.HasEigenvector (toLin' (cMat A)) (q k : ℂ) v := by
    intro k
    refine End.HasEigenvalue.exists_hasEigenvector
      ((End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr ?_)
    rw [charpoly_toLin']
    exact isRoot_of_mem_roots (Multiset.mem_toFinset.mp (q k).2)
  choose v hv using hv
  have hli : LinearIndependent ℂ v :=
    End.eigenvectors_linearIndependent' _ (fun k => (q k : ℂ))
      (Subtype.coe_injective.comp q.injective) v hv
  refine ⟨_, basisOfLinearIndependentOfCardEqFinrank' v hli (by simp [h3]),
    fun k => (q k : ℂ), fun k => ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank']
  exact (hv k).apply_eq_smul

/-- The characteristic polynomial of a diagonal matrix with different entries has no multiple
root. -/
theorem separable_diagonal {d : n → ℝ} (h : Function.Injective d) :
    (diagonal d).charpoly.Separable := by
  rw [charpoly_diagonal]
  exact separable_prod_X_sub_C_iff.mpr h

end diagonalizable

/-! ### Two heads -/

section twoHeads

variable {ι n : Type*} [Fintype n] [DecidableEq n]

/-- Edge matrices `M₂ (a_ij A + b_ij)` with `M₂` invertible and `A` diagonalizable over `ℂ` give a
direct sum of complex scalar attentions, and `E_ij⁻¹ M₂ A` is diagonalizable over `ℂ`. -/
theorem scalarSum_of_pencil {routed : ι → ι → Prop} {E : ι → ι → Matrix n n ℝ}
    {M₂ A : Matrix n n ℝ} (hM : M₂.det ≠ 0) (a b : ι → ι → ℝ)
    (hE : ∀ i j, routed j i → E i j = M₂ * (a i j • A + b i j • 1)) (hA : CDiag A) :
    IsScalarSum routed (complexify (matEdge E)) ∧
      ∀ i j, routed j i → (E i j).det ≠ 0 → CDiag ((E i j)⁻¹ * (M₂ * A)) := by
  obtain ⟨m, e, μ, he⟩ := hA
  have hMc : LinearMap.det (toLin' (cMat M₂)) ≠ 0 := by
    rw [LinearMap.det_toLin', cMat_det]; exact Complex.ofReal_ne_zero.mpr hM
  let g : (n → ℂ) ≃ₗ[ℂ] (n → ℂ) := LinearMap.equivOfDetNeZero _ hMc
  have hg : ∀ x, g x = cMat M₂ *ᵥ x := fun x => rfl
  have key : ∀ i j, routed j i → ∀ k,
      cMat (E i j) *ᵥ e k = (a i j * μ k + b i j) • (cMat M₂ *ᵥ e k) := by
    intro i j hji k
    have h1 : cMat (a i j • A + b i j • 1) *ᵥ e k = (a i j * μ k + b i j) • e k := by
      have h2 : cMat (a i j • A + b i j • 1) = (a i j : ℂ) • cMat A + (b i j : ℂ) • 1 := by
        rw [← cMat_smul, ← cMat_one, ← cMat_smul]; ext x y; simp [cMat]
      rw [h2, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, he, smul_smul, ← add_smul]
    rw [hE i j hji, cMat_mul, ← mulVec_mulVec, h1, mulVec_smul]
  constructor
  · refine (isScalarSum_iff_bases _ _).mpr ⟨m, fun _ => (e.map g).map (cPi n).symm,
      fun _ => e.map (cPi n).symm, fun i j k => a i j * μ k + b i j,
      fun i j hji k => (cPi n).injective ?_⟩
    rw [cPi_complexify, Basis.map_apply, LinearEquiv.apply_symm_apply, map_smul,
      Basis.map_apply, Basis.map_apply, LinearEquiv.apply_symm_apply, hg]
    exact key i j hji k
  · intro i j hji hdet
    have hu : IsUnit (E i j).det := isUnit_iff_ne_zero.mpr hdet
    have h1 : cMat (E i j)⁻¹ * cMat (E i j) = 1 := by
      rw [← cMat_mul, nonsing_inv_mul _ hu, cMat_one]
    refine ⟨m, e, fun k => μ k * (a i j * μ k + b i j)⁻¹, fun k => ?_⟩
    have h2 : e k = (a i j * μ k + b i j) • (cMat (E i j)⁻¹ *ᵥ (cMat M₂ *ᵥ e k)) := by
      rw [← mulVec_smul, ← key i j hji k, mulVec_mulVec, h1, one_mulVec]
    have h3 : (a i j * μ k + b i j : ℂ) ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at h2
      exact e.ne_zero k h2
    have h4 : cMat (E i j)⁻¹ *ᵥ (cMat M₂ *ᵥ e k) = (a i j * μ k + b i j : ℂ)⁻¹ • e k := by
      conv_rhs => rw [h2]
      rw [smul_smul, inv_mul_cancel₀ h3, one_smul]
    rw [cMat_mul, cMat_mul, ← mulVec_mulVec, ← mulVec_mulVec, he, mulVec_smul, mulVec_smul, h4,
      smul_smul]

/-- Generic head maps are invertible, and so are the edge maps on the routed edges. -/
theorem generic_invertible {H : Type*} [Fintype H] [Finite ι] {routed : ι → ι → Prop}
    (α : H → ι → ι → ℝ) (hα : ∀ i j, routed j i → ∃ h, α h i j ≠ 0) :
    Generic fun M : H → Matrix n n ℝ => (∀ h, (M h).det ≠ 0) ∧
      ∀ i j, routed j i → (headEdge α M i j).det ≠ 0 := by
  classical
  refine (Generic.all fun h => generic_det (polyMat_head h) ⟨fun _ => 1, by simp⟩).and
    (Generic.all fun i => Generic.all fun j => ?_)
  by_cases hji : routed j i
  · obtain ⟨h, hh⟩ := hα i j hji
    refine (generic_det (polyMat_headEdge α i j) ⟨Pi.single h 1, ?_⟩).mono fun M hM _ => hM
    rw [headEdge, Finset.sum_eq_single h (fun k _ hk => by rw [Pi.single_eq_of_ne hk, smul_zero])
      (fun h0 => absurd (Finset.mem_univ h) h0), Pi.single_eq_same, det_smul, det_one, mul_one]
    exact pow_ne_zero _ hh
  · exact Generic.of_forall fun M h => absurd h hji

/-- **The paragraph after Proposition 3.8, and Section 8**, two heads: fix the weights, not both
zero on any routed edge. For head maps `M₁, M₂` in an open dense set, both head maps and all
routed edge maps `E` are invertible, `A = E⁻¹ M₁` is diagonalizable over `ℂ`, and the layer is a
direct sum of complex scalar attentions. -/
theorem generic_twoHead [Finite ι] {routed : ι → ι → Prop} (α : Fin 2 → ι → ι → ℝ)
    (hα : ∀ i j, routed j i → ∃ h, α h i j ≠ 0) :
    Generic fun M : Fin 2 → Matrix n n ℝ => (∀ h, (M h).det ≠ 0) ∧
      (∀ i j, routed j i → (headEdge α M i j).det ≠ 0) ∧
      (∀ i j, routed j i → CDiag ((headEdge α M i j)⁻¹ * M 0)) ∧
      IsScalarSum routed (complexify (matEdge (headEdge α M))) := by
  have h1 : Generic fun M : Fin 2 → Matrix n n ℝ =>
      ((M 1).adjugate * M 0).charpoly.Separable := by
    obtain ⟨d, hd⟩ : ∃ d : n → ℝ, Function.Injective d :=
      ⟨fun k => (Fintype.equivFin n k : ℕ), fun a b h =>
        (Fintype.equivFin n).injective (Fin.ext (Nat.cast_injective h))⟩
    refine generic_separable ((polyMat_head 1).adj.mul (polyMat_head 0))
      ⟨![diagonal d, 1], ?_⟩
    change ((1 : Matrix n n ℝ).adjugate * diagonal d).charpoly.Separable
    rw [adjugate_one, Matrix.one_mul]
    exact separable_diagonal hd
  refine ((generic_invertible α hα).and h1).mono fun M ⟨⟨hM, hE⟩, hs⟩ => ?_
  have h2 : M 0 = M 1 * ((M 1).det⁻¹ • ((M 1).adjugate * M 0)) := by
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, mul_adjugate, Matrix.smul_mul, Matrix.one_mul,
      smul_smul, inv_mul_cancel₀ (hM 1), one_smul]
  obtain ⟨h3, h4⟩ := scalarSum_of_pencil (routed := routed) (E := headEdge α M) (hM 1) (α 0) (α 1)
    (fun i j _ => by
      rw [headEdge, Fin.sum_univ_two, Matrix.mul_add, Matrix.mul_smul, ← h2, Matrix.mul_smul,
        Matrix.mul_one])
    ((CDiag.of_separable hs).smul (M 1).det⁻¹)
  rw [← h2] at h4
  exact ⟨hM, hE, fun i j hji => h4 i j hji (hE i j hji), h3⟩

end twoHeads

/-! ### Three tokens -/

section threeTokens

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Three causal tokens: if the matrix loop on `2 → 3` is diagonalizable over `ℂ`, the layer is a
direct sum of complex scalar attentions. -/
theorem scalarSum_of_loop {E : Fin 3 → Fin 3 → Matrix n n ℝ}
    (hE : ∀ i j, j ≤ i → (E i j).det ≠ 0) (h : CDiag (matLoop E 0 2 1)) :
    IsScalarSum (fun j i => j ≤ i) (complexify (matEdge E)) := by
  obtain ⟨T, hT⟩ := exists_equiv_matrix (routed := fun j i : Fin 3 => j ≤ i) hE
  obtain ⟨m, e, μ, he⟩ := h
  have h1 := (TwoHeadGeneral.threeToken_scalarSum_complex (WQ := fun _ => n → ℝ)
    (WK := fun _ => n → ℝ) T).mpr
      ⟨m, e.map (cPi n).symm, fun k => ⟨μ k, (cPi n).injective ?_⟩⟩
  · exact h1.congr (complexify_congr hT)
  · rw [nfLoop_matrix (fun t => le_refl t) (fun i => Fin.zero_le i) hE T hT (by decide)]
    have h2 := cPi_complexify (fun _ _ : Fin 3 => matLoop E 0 2 1) 0 0 (e.map (cPi n).symm k)
    refine h2.trans ?_
    rw [Basis.map_apply, LinearEquiv.apply_symm_apply, map_smul, LinearEquiv.apply_symm_apply]
    exact he k

omit [DecidableEq n] in
/-- A rational function `P / Q` with `P(0) ≠ 0 = Q(0)` takes different values at suitable points
`s_k`, outside the roots of any nonzero polynomial `B`. -/
theorem exists_distinct_values {P Q B : ℝ[X]} (hP : P.eval 0 ≠ 0) (hQ : Q.eval 0 = 0)
    (hQ0 : Q ≠ 0) (hB : B ≠ 0) :
    ∃ s : n → ℝ, (∀ k, Q.eval (s k) ≠ 0 ∧ B.eval (s k) ≠ 0) ∧
      Function.Injective fun k => P.eval (s k) / Q.eval (s k) := by
  let G : Set ℝ := {t | Q.eval t ≠ 0 ∧ B.eval t ≠ 0}
  have hG : G.Infinite := by
    refine Set.infinite_of_finite_compl
      ((finite_setOfPred_isRoot (mul_ne_zero hQ0 hB)).subset fun t ht => ?_)
    by_contra h
    refine ht ⟨fun h1 => h ?_, fun h1 => h ?_⟩ <;> simp [IsRoot, h1]
  have hf : ((fun t => P.eval t / Q.eval t) '' G).Infinite := by
    intro hfin
    refine hG ((hfin.biUnion (t := fun y => {t | (P - C y * Q).IsRoot t}) fun y _ =>
      finite_setOfPred_isRoot fun h0 => hP ?_).subset fun t ht => ?_)
    · have h1 := congrArg (Polynomial.eval 0) h0
      simpa [hQ] using h1
    · refine Set.mem_biUnion (Set.mem_image_of_mem _ ht) ?_
      have h1 : Q.eval t ≠ 0 := ht.1
      simp [IsRoot, h1]
  obtain ⟨u, hu, hc⟩ := hf.exists_subset_card_eq (Fintype.card n)
  let q : n ≃ u := Fintype.equivOfCardEq (by simp [hc])
  have h1 : ∀ k, ∃ t ∈ G, P.eval t / Q.eval t = q k := fun k => hu (q k).2
  choose s hs hs' using h1
  refine ⟨s, hs, fun k l hkl => q.injective (Subtype.ext ?_)⟩
  rw [← hs' k, ← hs' l]
  exact hkl

variable {H : Type*} [Fintype H]

/-- The linear form `t ↦ Σ_h x_h t_h` of the weights of an edge. -/
def pair (x t : H → ℝ) : ℝ := ∑ h, x h * t h

theorem pair_line (x t v : H → ℝ) (s : ℝ) : pair x (t + s • v) = pair x t + s * pair x v := by
  simp only [pair, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun h _ => by ring

theorem pair_self {x : H → ℝ} (hx : x ≠ 0) : 0 < pair x x := by
  obtain ⟨h, hh⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun k _ => mul_self_nonneg (x k))
    ⟨h, Finset.mem_univ h, mul_self_pos.mpr hh⟩

/-- Two nonzero forms are both nonzero at some point. -/
theorem exists_both_ne {z w : H → ℝ} (hz : z ≠ 0) (hw : w ≠ 0) :
    ∃ v, pair z v ≠ 0 ∧ pair w v ≠ 0 := by
  by_cases h : pair w z = 0
  · have h1 : pair z w = 0 := by
      rw [← h]; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    refine ⟨z + (1 : ℝ) • w, ?_, ?_⟩
    · rw [pair_line, h1, mul_zero, add_zero]; exact (pair_self hz).ne'
    · rw [pair_line, h, zero_add, one_mul]; exact (pair_self hw).ne'
  · exact ⟨z, (pair_self hz).ne', h⟩

/-- A form that is not a multiple of `z` is nonzero somewhere on the kernel of `z`. -/
theorem exists_ker_ne {x z : H → ℝ} (hz : z ≠ 0) (h : ¬ ∃ c : ℝ, x = c • z) :
    ∃ t, pair z t = 0 ∧ pair x t ≠ 0 ∧ ∀ u, pair z u = 0 → pair x u = pair t u := by
  have hzz := (pair_self hz).ne'
  let c := pair z x / pair z z
  have ht : x + (-c) • z ≠ 0 := by
    intro h0
    refine h ⟨c, ?_⟩
    rw [neg_smul, ← sub_eq_add_neg] at h0
    exact sub_eq_zero.mp h0
  have h1 : pair z (x + (-c) • z) = 0 := by
    rw [pair_line]
    change pair z x + -(pair z x / pair z z) * pair z z = 0
    field_simp
    ring
  have h2 : ∀ u, pair z u = 0 → pair x u = pair (x + (-c) • z) u := by
    intro u hu
    have : pair (x + (-c) • z) u = pair x u + (-c) * pair z u := by
      simp only [pair, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
        Finset.mul_sum, mul_assoc]
    rw [this, hu, mul_zero, add_zero]
  refine ⟨_, h1, ?_, h2⟩
  rw [h2 _ h1]
  exact (pair_self ht).ne'

/-- Two forms that are not multiples of `z` are both nonzero somewhere on the kernel of `z`. -/
theorem exists_ker_both_ne {x y z : H → ℝ} (hz : z ≠ 0) (hx : ¬ ∃ c : ℝ, x = c • z)
    (hy : ¬ ∃ c : ℝ, y = c • z) : ∃ t, pair z t = 0 ∧ pair x t ≠ 0 ∧ pair y t ≠ 0 := by
  obtain ⟨p, hp, hxp, -⟩ := exists_ker_ne hz hx
  obtain ⟨q, hq, hyq, -⟩ := exists_ker_ne hz hy
  by_cases h1 : pair y p = 0
  · by_cases h2 : pair x q = 0
    · refine ⟨p + (1 : ℝ) • q, ?_, ?_, ?_⟩
      · rw [pair_line, hp, hq]; ring
      · rwa [pair_line, h2, mul_zero, add_zero]
      · rwa [pair_line, h1, zero_add, one_mul]
    · exact ⟨q, hq, h2, hyq⟩
  · exact ⟨p, hp, hxp, h1⟩

/-- The first way to different eigenvalues: some `t` with `z(t) = 0`, `x(t) ≠ 0`, `y(t) ≠ 0`. -/
theorem distinct_of_ker {x y z w : H → ℝ} (hz : z ≠ 0) (hw : w ≠ 0)
    (hx : ¬ ∃ c : ℝ, x = c • z) (hy : ¬ ∃ c : ℝ, y = c • z) :
    ∃ t : n → H → ℝ, (∀ k, pair z (t k) ≠ 0 ∧ pair w (t k) ≠ 0) ∧
      Function.Injective fun k => pair x (t k) * pair y (t k) / (pair z (t k) * pair w (t k)) := by
  obtain ⟨t, h1, h2, h3⟩ := exists_ker_both_ne hz hx hy
  obtain ⟨v, hv1, hv2⟩ := exists_both_ne hz hw
  let L : (H → ℝ) → ℝ[X] := fun u => C (pair u t) + X * C (pair u v)
  have hL : ∀ u s, (L u).eval s = pair u (t + s • v) := fun u s => by
    rw [pair_line]; simp only [L, eval_add, eval_mul, eval_C, eval_X]
  have hL0 : ∀ u, pair u v ≠ 0 → L u ≠ 0 := fun u hu h0 => hu (by
    have := congrArg (fun p => p.coeff 1) h0
    simpa [L, coeff_C] using this)
  obtain ⟨s, hs, hinj⟩ := exists_distinct_values (n := n) (P := L x * L y) (Q := L z * L w)
    (B := 1) (by simp [L, h2, h3]) (by simp [L, h1])
    (mul_ne_zero (hL0 z hv1) (hL0 w hv2)) one_ne_zero
  refine ⟨fun k => t + s k • v, fun k => ?_, ?_⟩
  · have := (hs k).1
    rw [eval_mul, hL, hL] at this
    exact ⟨left_ne_zero_of_mul this, right_ne_zero_of_mul this⟩
  · simpa only [eval_mul, hL] using hinj

/-- The second way: `y` is a multiple of `w`, and `x` is not a multiple of `z`. -/
theorem distinct_of_prop {x y z w : H → ℝ} (hz : z ≠ 0) (hw : w ≠ 0) (hy0 : y ≠ 0)
    (hx : ¬ ∃ c : ℝ, x = c • z) (hy : ∃ c : ℝ, y = c • w) :
    ∃ t : n → H → ℝ, (∀ k, pair z (t k) ≠ 0 ∧ pair w (t k) ≠ 0) ∧
      Function.Injective fun k => pair x (t k) * pair y (t k) / (pair z (t k) * pair w (t k)) := by
  obtain ⟨t, h1, h2, -⟩ := exists_ker_ne hz hx
  obtain ⟨v, hv1, hv2⟩ := exists_both_ne hz hw
  obtain ⟨c, rfl⟩ := hy
  have hc : c ≠ 0 := by rintro rfl; exact hy0 (zero_smul _ _)
  let L : (H → ℝ) → ℝ[X] := fun u => C (pair u t) + X * C (pair u v)
  have hL : ∀ u s, (L u).eval s = pair u (t + s • v) := fun u s => by
    rw [pair_line]; simp only [L, eval_add, eval_mul, eval_C, eval_X]
  have hL0 : ∀ u, pair u v ≠ 0 → L u ≠ 0 := fun u hu h0 => hu (by
    have := congrArg (fun p => p.coeff 1) h0
    simpa [L, coeff_C] using this)
  obtain ⟨s, hs, hinj⟩ := exists_distinct_values (n := n) (P := C c * L x) (Q := L z)
    (B := L w) (by simp [L, h2, hc]) (by simp [L, h1]) (hL0 z hv1) (hL0 w hv2)
  have hs' : ∀ k, pair z (t + s k • v) ≠ 0 ∧ pair w (t + s k • v) ≠ 0 := fun k => by
    have := hs k
    rwa [hL, hL] at this
  refine ⟨fun k => t + s k • v, hs', ?_⟩
  convert hinj using 1
  funext k
  have h3 : pair (c • w) (t + s k • v) = c * pair w (t + s k • v) := by
    simp only [pair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  obtain ⟨h4, h5⟩ := hs' k
  simp only [eval_mul, eval_C, hL, h3]
  field_simp

/-- For four nonzero forms, either the numerators `x, y` are multiples of the denominators `z, w`
in one of the two orders, or `x y / (z w)` takes `d` different values. -/
theorem pair_dichotomy {x y z w : H → ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0) :
    ((∃ c : ℝ, x = c • z) ∧ ∃ c : ℝ, y = c • w) ∨ ((∃ c : ℝ, x = c • w) ∧ ∃ c : ℝ, y = c • z) ∨
    ∃ t : n → H → ℝ, (∀ k, pair z (t k) ≠ 0 ∧ pair w (t k) ≠ 0) ∧
      Function.Injective fun k => pair x (t k) * pair y (t k) / (pair z (t k) * pair w (t k)) := by
  by_cases h1 : ∃ c : ℝ, y = c • w
  · by_cases h2 : ∃ c : ℝ, x = c • z
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr (Or.inr (distinct_of_prop hz hw hy h2 h1))
  by_cases h3 : ∃ c : ℝ, y = c • z
  · by_cases h2 : ∃ c : ℝ, x = c • w
    · exact Or.inr (Or.inl ⟨h2, h3⟩)
    · obtain ⟨t, ht, hinj⟩ := distinct_of_prop (n := n) hw hz hy h2 h3
      refine Or.inr (Or.inr ⟨t, fun k => (ht k).symm, ?_⟩)
      simpa only [mul_comm (pair w _)] using hinj
  by_cases h2 : ∃ c : ℝ, x = c • z
  · obtain ⟨t, ht, hinj⟩ := distinct_of_prop (n := n) hw hz hx h1 h2
    refine Or.inr (Or.inr ⟨t, fun k => (ht k).symm, ?_⟩)
    simpa only [mul_comm (pair w _), mul_comm (pair y _)] using hinj
  · exact Or.inr (Or.inr (distinct_of_ker hz hw h2 h3))

theorem adjugate_mul_diagonal {z x : n → ℝ} (hz : ∀ k, z k ≠ 0) :
    (diagonal z).adjugate * diagonal x = diagonal fun k => (∏ l, z l) * (x k / z k) := by
  rw [adjugate_diagonal, diagonal_mul_diagonal]
  congr 1
  funext k
  rw [← Finset.mul_prod_erase Finset.univ z (Finset.mem_univ k)]
  have := hz k
  field_simp

/-- A single loop with weights: for all head maps with invertible edge maps the matrix loop on
`2 → 3` is a scalar, or for some head maps the matrix `adj(E₃₁) E₃₂ adj(E₂₂) E₂₁`, a multiple of
the loop, has `d` different eigenvalues. (The text's numbering; the tokens are `0, 1, 2` here.) -/
theorem loop_dichotomy (α : H → Fin 3 → Fin 3 → ℝ) (hα : ∀ i j, j ≤ i → ∃ h, α h i j ≠ 0) :
    (∀ M : H → Matrix n n ℝ, (∀ i j, j ≤ i → (headEdge α M i j).det ≠ 0) →
      ∃ c : ℝ, matLoop (headEdge α M) 0 2 1 = c • 1) ∨
    ∃ M : H → Matrix n n ℝ, ((headEdge α M 2 0).adjugate * headEdge α M 2 1 *
      ((headEdge α M 1 1).adjugate * headEdge α M 1 0)).charpoly.Separable := by
  let a : Fin 3 → Fin 3 → H → ℝ := fun i j h => α h i j
  have ha : ∀ i j, j ≤ i → a i j ≠ 0 := fun i j hji h0 => by
    obtain ⟨h, hh⟩ := hα i j hji
    exact hh (congrFun h0 h)
  have hmul : ∀ (M : H → Matrix n n ℝ) (i j i' j' : Fin 3) (c : ℝ), a i j = c • a i' j' →
      headEdge α M i j = c • headEdge α M i' j' := by
    intro M i j i' j' c h
    rw [headEdge, headEdge, Finset.smul_sum]
    refine Finset.sum_congr rfl fun h' _ => ?_
    rw [smul_smul]
    exact congrArg (· • M h') (congrFun h h')
  rcases pair_dichotomy (n := n) (ha 2 1 (by decide)) (ha 1 0 (by decide)) (ha 2 0 (by decide))
    (ha 1 1 (by decide)) with ⟨⟨c, hc⟩, d, hd⟩ | ⟨⟨c, hc⟩, d, hd⟩ | ⟨t, ht, hinj⟩
  · refine Or.inl fun M hM => ⟨c * d, ?_⟩
    have h1 := isUnit_iff_ne_zero.mpr (hM 2 0 (by decide))
    have h2 := isUnit_iff_ne_zero.mpr (hM 1 1 (by decide))
    rw [matLoop, hmul M 2 1 2 0 c hc, hmul M 1 0 1 1 d hd]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [nonsing_inv_mul _ h1, Matrix.one_mul, nonsing_inv_mul _ h2]
    exact congrArg (· • (1 : Matrix n n ℝ)) (by ring)
  · refine Or.inl fun M hM => ⟨c * d, ?_⟩
    have h1 := isUnit_iff_ne_zero.mpr (hM 2 0 (by decide))
    have h2 := isUnit_iff_ne_zero.mpr (hM 1 1 (by decide))
    rw [matLoop, hmul M 2 1 1 1 c hc, hmul M 1 0 2 0 d hd]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [Matrix.mul_assoc _ (headEdge α M 1 1), mul_nonsing_inv _ h2, Matrix.mul_one,
      nonsing_inv_mul _ h1]
    exact congrArg (· • (1 : Matrix n n ℝ)) (by ring)
  · refine Or.inr ⟨fun h => diagonal fun k => t k h, ?_⟩
    have hE : ∀ i j, headEdge α (fun h => diagonal fun k => t k h) i j =
        diagonal fun k => pair (a i j) (t k) := by
      intro i j
      ext x y
      rw [headEdge, Matrix.sum_apply]
      by_cases hxy : x = y
      · subst hxy; simp [pair, a]
      · simp [hxy]
    rw [hE, hE, hE, hE, adjugate_mul_diagonal fun k => (ht k).1,
      adjugate_mul_diagonal fun k => (ht k).2, diagonal_mul_diagonal]
    refine separable_diagonal fun k l hkl => hinj ?_
    have hz : ∏ l, pair (a 2 0) (t l) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => (ht l).1
    have hw : ∏ l, pair (a 1 1) (t l) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => (ht l).2
    have h1 : ∀ k, (∏ l, pair (a 2 0) (t l)) * (pair (a 2 1) (t k) / pair (a 2 0) (t k)) *
        ((∏ l, pair (a 1 1) (t l)) * (pair (a 1 0) (t k) / pair (a 1 1) (t k))) =
        ((∏ l, pair (a 2 0) (t l)) * ∏ l, pair (a 1 1) (t l)) *
          (pair (a 2 1) (t k) * pair (a 1 0) (t k) /
            (pair (a 2 0) (t k) * pair (a 1 1) (t k))) := fun k => by
      rw [mul_div_mul_comm]; ring
    simp only [h1] at hkl
    exact mul_left_cancel₀ (mul_ne_zero hz hw) hkl

/-- **The paragraph after Proposition 3.8**, three causal tokens and any number of heads: fix the
weights, not all zero on any routed edge. For head maps in an open dense set, the head maps and
all routed edge maps are invertible, the single loop on `2 → 3` is diagonalizable over `ℂ`, and
the layer is a direct sum of complex scalar attentions. -/
theorem generic_threeToken (α : H → Fin 3 → Fin 3 → ℝ) (hα : ∀ i j, j ≤ i → ∃ h, α h i j ≠ 0) :
    Generic fun M : H → Matrix n n ℝ => (∀ h, (M h).det ≠ 0) ∧
      (∀ i j, j ≤ i → (headEdge α M i j).det ≠ 0) ∧ CDiag (matLoop (headEdge α M) 0 2 1) ∧
      IsScalarSum (fun j i => j ≤ i) (complexify (matEdge (headEdge α M))) := by
  have h1 : Generic fun M : H → Matrix n n ℝ =>
      (∀ i j, j ≤ i → (headEdge α M i j).det ≠ 0) → CDiag (matLoop (headEdge α M) 0 2 1) := by
    rcases loop_dichotomy (n := n) α hα with h | h
    · refine Generic.of_forall fun M hM => ?_
      obtain ⟨c, hc⟩ := h M hM
      rw [hc]
      exact cDiag_scalar c
    · refine (generic_separable (((polyMat_headEdge α 2 0).adj.mul (polyMat_headEdge α 2 1)).mul
        ((polyMat_headEdge α 1 1).adj.mul (polyMat_headEdge α 1 0))) h).mono fun M hs hM => ?_
      have h2 : ∀ i j, j ≤ i → (headEdge α M i j)⁻¹ =
          (headEdge α M i j).det⁻¹ • (headEdge α M i j).adjugate := fun i j _ => by
        rw [inv_def, Ring.inverse_eq_inv']
      have h3 : matLoop (headEdge α M) 0 2 1 =
          ((headEdge α M 2 0).det⁻¹ * (headEdge α M 1 1).det⁻¹) •
            ((headEdge α M 2 0).adjugate * headEdge α M 2 1 *
              ((headEdge α M 1 1).adjugate * headEdge α M 1 0)) := by
        rw [matLoop, h2 2 0 (by decide), h2 1 1 (by decide)]
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
        congr 1
        ring
      rw [h3]
      exact (CDiag.of_separable hs).smul _
  refine ((generic_invertible α hα).and h1).mono fun M ⟨⟨hM, hE⟩, hl⟩ => ?_
  exact ⟨hM, hE, hl hE, scalarSum_of_loop hE (hl hE)⟩

end threeTokens

end OAG
