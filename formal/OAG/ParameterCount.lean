/-
Two generic statements of "When is operator-valued attention more than scalar attention?": the
parameter count in the paragraph after Proposition 3.6, and the sentence of Section 8 that the
edge maps of a whole layer are generically invertible once on every edge the ranks of the head
maps with nonzero weight add up to at least the model width (`generic_invertible_of_ranks`;
`det_eq_zero_of_ranks` is the converse).

The count. There are `n` tokens, fibers of dimension `d`, and `E ≥ 2n + 1` routed edges.
`card_freeEdges`: exactly `E - 2n + 1` routed edges are neither root edges nor self-edges.
`nfLoop_of_normalized`: every family of isomorphisms that is the identity on the root edges and
the self-edges is its own family of transported loops, so these loops can be any invertible
operators. `generic_commutant`: only the scalars commute with each member of a generic family of
at least two operators. `generic_conj_rank`: the conjugations move such a family in a space of
dimension `d² - 1`. `generic_layer_parameters`: the same count for the layer itself.

"Parameters that no gauge change removes" is read as a codimension. The layers with fixed weights
are the families of edge maps, a space of dimension `E d²`. The gauge orbit of `T` has as tangent
space at `T` the range of `gaugeTangent T`, the derivative of the gauge action at the identity
(`hasDerivAt_gauge`). For generic `T` this range has codimension `(E - 2n) d² + 1`.

`Generic P` is the notion of `OAG/Generic.lean`: `P` holds on an open dense set.
-/
import OAG.Generic

namespace OAG

open Matrix Module Polynomial

/-! ### Two tools -/

section tools

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V]

/-- A continuous function that is a polynomial on the lines through `v₀`, and is nonzero at `v₀`,
is nonzero at generic points. -/
theorem generic_of_line {f : V → ℝ} (hf : Continuous f) {v₀ : V} (h₀ : f v₀ ≠ 0)
    (hp : ∀ v, ∃ q : ℝ[X], ∀ t, q.eval t = f (v + t • (v₀ - v))) : Generic fun v => f v ≠ 0 := by
  refine ⟨{v | f v ≠ 0}, isOpen_ne_fun hf continuous_const, fun v => ?_, fun _ h => h⟩
  obtain ⟨q, hq⟩ := hp v
  have hq0 : q ≠ 0 := by
    intro h0
    have h1 := hq 1
    rw [h0, eval_zero, one_smul, add_sub_cancel] at h1
    exact h₀ h1.symm
  have hd : Dense {t : ℝ | q.IsRoot t}ᶜ :=
    (finite_setOfPred_isRoot hq0).countable.dense_compl ℝ
  have hl : Continuous fun t : ℝ => v + t • (v₀ - v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h2 := image_closure_subset_closure_image hl (Set.mem_image_of_mem _ (hd 0))
  rw [zero_smul, add_zero] at h2
  refine closure_mono ?_ h2
  rintro _ ⟨t, ht, rfl⟩
  exact fun h3 => ht ((hq t).trans h3)

variable [T2Space V] [FiniteDimensional ℝ V]
variable {C N : Type*} [AddCommGroup C] [Module ℝ C] [FiniteDimensional ℝ C]
  [AddCommGroup N] [Module ℝ N]

/-- In a linear family of linear maps with one injective member, generic members are injective. -/
theorem generic_injective (L : V →ₗ[ℝ] C →ₗ[ℝ] N) {v₀ : V} (h : Function.Injective (L v₀)) :
    Generic fun v => Function.Injective (L v) := by
  obtain ⟨P, hP⟩ := (L v₀).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h)
  let b := finBasis ℝ C
  let A : V →ₗ[ℝ] Matrix (Fin (finrank ℝ C)) (Fin (finrank ℝ C)) ℝ :=
    (LinearMap.toMatrix b b).toLinearMap ∘ₗ (LinearMap.llcomp ℝ C N C P) ∘ₗ L
  have hA : ∀ v, A v = LinearMap.toMatrix b b (P ∘ₗ L v) := fun v => rfl
  have hA₀ : A v₀ = 1 := by rw [hA, hP, LinearMap.toMatrix_id]
  refine (generic_of_line (f := fun v => (A v).det)
    (A.continuous_of_finiteDimensional.matrix_det) (v₀ := v₀) (by simp [hA₀]) fun v => ?_).mono
    fun v hv => ?_
  · refine ⟨((A v).map Polynomial.C +
      (X : ℝ[X]) • (A v₀ - A v).map Polynomial.C : Matrix _ _ ℝ[X]).det, fun t => ?_⟩
    rw [← coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp
  · have h1 : IsUnit (LinearMap.toMatrix b b (P ∘ₗ L v)).det := isUnit_iff_ne_zero.mpr hv
    rw [LinearMap.det_toMatrix, ← LinearMap.isUnit_iff_isUnit_det] at h1
    have h2 : Function.Injective (P ∘ₗ L v) := ((Module.End.isUnit_iff _).mp h1).1
    exact Function.Injective.of_comp (f := P) (by simpa using h2)

/-- In a linear family of linear maps that all vanish on `S`, if one member has kernel exactly
`S`, generic members have kernel exactly `S`. -/
theorem generic_ker (L : V →ₗ[ℝ] C →ₗ[ℝ] N) (S : Submodule ℝ C)
    (hS : ∀ v, ∀ x ∈ S, L v x = 0) {v₀ : V} (h : ∀ x, L v₀ x = 0 → x ∈ S) :
    Generic fun v => LinearMap.ker (L v) = S := by
  obtain ⟨D, hD⟩ := S.exists_isCompl
  let L' : V →ₗ[ℝ] D →ₗ[ℝ] N := (LinearMap.lcomp ℝ N D.subtype) ∘ₗ L
  have hL' : ∀ v x, L' v x = L v x := fun v x => rfl
  have h₀ : Function.Injective (L' v₀) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    have h1 : (x : C) ∈ S ⊓ D := ⟨h _ hx, x.2⟩
    rw [hD.inf_eq_bot, Submodule.mem_bot] at h1
    exact (Submodule.mem_bot ℝ).mpr (Subtype.ext h1)
  refine (generic_injective L' h₀).mono fun v hv => le_antisymm (fun x hx => ?_) (hS v)
  obtain ⟨s, hs, e, he, rfl⟩ := Submodule.mem_sup.mp (hD.sup_eq_top ▸ Submodule.mem_top : x ∈ S ⊔ D)
  have h1 : L' v ⟨e, he⟩ = L' v 0 := by
    have h2 : L v (s + e) = 0 := hx
    rw [map_add, hS v s hs, zero_add] at h2
    rw [hL', h2, map_zero]
  have h2 : e = 0 := congrArg Subtype.val (hv h1)
  rw [h2, add_zero]
  exact hs

end tools

/-! ### Simultaneous conjugation -/

section conjugation

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The derivative of the gauge action: along `exp(t X)`, `exp(t Y)` the edge map `T` moves with
velocity `X T - T Y`. The case `X = Y` is conjugation. -/
theorem hasDerivAt_gauge {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (X Y T : A) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X) * T * NormedSpace.exp (t • -Y))
      (X * T - T * Y) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • -Y)) (-Y) 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) (-Y) (0 : ℝ)
  have h3 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X) * T * NormedSpace.exp (t • -Y)) _ 0 :=
    (h1.mul_const T).mul h2
  convert h3 using 1
  simp [sub_eq_add_neg]

/-- `X ↦ (X H_s - H_s X)_s`, the tangent map at the identity of simultaneous conjugation of the
family `H`. -/
def conjTangent (S n : Type*) [Fintype n] :
    (S → Matrix n n ℝ) →ₗ[ℝ] Matrix n n ℝ →ₗ[ℝ] (S → Matrix n n ℝ) :=
  LinearMap.mk₂ ℝ (fun H X s => X * H s - H s * X)
    (fun H H' X => by ext1 s; simp only [Pi.add_apply, mul_add, add_mul]; abel)
    (fun c H X => by ext1 s; simp [smul_sub])
    (fun H X X' => by ext1 s; simp only [Pi.add_apply, mul_add, add_mul]; abel)
    (fun c H X => by ext1 s; simp [smul_sub])

omit [DecidableEq n] in
theorem conjTangent_apply {S : Type*} (H : S → Matrix n n ℝ) (X : Matrix n n ℝ) (s : S) :
    conjTangent S n H X s = X * H s - H s * X := rfl

/-- A matrix that commutes with a diagonal matrix with different entries and with the matrix of
ones is a scalar. -/
theorem scalar_of_commute {δ : n → ℝ} (hδ : Function.Injective δ) {X : Matrix n n ℝ}
    (h1 : X * diagonal δ = diagonal δ * X) (h2 : X * of (fun _ _ => 1) = of (fun _ _ => 1) * X) :
    ∃ c : ℝ, X = c • 1 := by
  have hd : ∀ i j, i ≠ j → X i j = 0 := by
    intro i j hij
    have h := congrFun (congrFun h1 i) j
    rw [mul_diagonal, diagonal_mul] at h
    have h3 : δ i ≠ δ j := fun h0 => hij (hδ h0)
    have h4 : (δ i - δ j) * X i j = 0 := by linear_combination -h
    exact (mul_eq_zero.mp h4).resolve_left (sub_ne_zero.mpr h3)
  have he : ∀ i j, X i i = X j j := by
    intro i j
    have h := congrFun (congrFun h2 i) j
    simp only [Matrix.mul_apply, of_apply, mul_one, one_mul] at h
    rwa [Finset.sum_eq_single i (fun k _ hk => hd i k hk.symm) (by simp),
      Finset.sum_eq_single j (fun k _ hk => hd k j hk) (by simp)] at h
  rcases isEmpty_or_nonempty n with hn | ⟨⟨i₀⟩⟩
  · exact ⟨0, Subsingleton.elim _ _⟩
  · refine ⟨X i₀ i₀, ?_⟩
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simpa using he i i₀
    · simp [hd i j hij, one_apply_ne hij]

/-- An injective real-valued function on a finite type. -/
theorem exists_injective_real (n : Type*) [Finite n] : ∃ δ : n → ℝ, Function.Injective δ :=
  ⟨fun i => ((Finite.equivFin n i : ℕ) : ℝ), fun _ _ h =>
    (Finite.equivFin n).injective (Fin.val_injective (Nat.cast_injective h))⟩

/-- For a generic family of at least two operators the kernel of the tangent map is the line of
scalars. -/
theorem generic_conj_ker {S : Type*} [Finite S] [Nontrivial S] :
    Generic fun H : S → Matrix n n ℝ =>
      LinearMap.ker (conjTangent S n H) = Submodule.span ℝ {1} := by
  classical
  have := Fintype.ofFinite S
  obtain ⟨δ, hδ⟩ := exists_injective_real n
  obtain ⟨s₁, s₂, hs⟩ := exists_pair_ne S
  refine generic_ker (conjTangent S n) _ (fun H x hx => ?_)
    (v₀ := fun s => if s = s₁ then diagonal δ else of fun _ _ => 1) fun X hX => ?_
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    ext1 s
    simp [conjTangent_apply]
  · have h1 := congrFun hX s₁
    have h2 := congrFun hX s₂
    rw [conjTangent_apply, Pi.zero_apply, sub_eq_zero] at h1 h2
    rw [ite_eq_left rfl] at h1
    rw [ite_eq_right hs.symm] at h2
    obtain ⟨c, hc⟩ := scalar_of_commute hδ h1 h2
    exact Submodule.mem_span_singleton.mpr ⟨c, hc.symm⟩

/-- **The paragraph after Proposition 3.6**: two generic operators commute together only with the
scalars. Stated for any family of at least two operators. -/
theorem generic_commutant {S : Type*} [Finite S] [Nontrivial S] :
    Generic fun H : S → Matrix n n ℝ =>
      ∀ X : Matrix n n ℝ, (∀ s, X * H s = H s * X) ↔ ∃ c : ℝ, X = c • 1 := by
  refine (generic_conj_ker (S := S) (n := n)).mono fun H hH X => ⟨fun h => ?_, ?_⟩
  · have h1 : X ∈ LinearMap.ker (conjTangent S n H) := by
      ext1 s
      rw [conjTangent_apply, h s, sub_self, Pi.zero_apply]
    rw [hH] at h1
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h1
    exact ⟨c, hc.symm⟩
  · rintro ⟨c, rfl⟩ s
    simp

omit [DecidableEq n] in
/-- **The paragraph after Proposition 3.6**: simultaneous conjugation has generic orbits of
dimension `d² - 1`. For a generic family of at least two operators the tangent space of the orbit
has dimension `d² - 1`, and its codimension among all families is `|S| d² - (d² - 1)`. -/
theorem generic_conj_rank {S : Type*} [Fintype S] [Nontrivial S] [Nonempty n] :
    Generic fun H : S → Matrix n n ℝ =>
      finrank ℝ (LinearMap.range (conjTangent S n H)) = Fintype.card n ^ 2 - 1 ∧
      finrank ℝ ((S → Matrix n n ℝ) ⧸ LinearMap.range (conjTangent S n H)) =
        Fintype.card S * Fintype.card n ^ 2 - (Fintype.card n ^ 2 - 1) := by
  classical
  refine (generic_conj_ker (S := S) (n := n)).mono fun H hH => ?_
  have h1 := LinearMap.finrank_range_add_finrank_ker (conjTangent S n H)
  rw [hH, finrank_span_singleton one_ne_zero, finrank_matrix, finrank_self, mul_one, ← sq] at h1
  have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.range (conjTangent S n H))
  rw [finrank_pi_fintype] at h2
  simp only [finrank_matrix, finrank_self, mul_one, ← sq, Finset.sum_const, Finset.card_univ,
    smul_eq_mul] at h2
  omega

end conjugation

/-! ### The layer -/

section layer

variable {ι : Type*}

/-- The routed edges `j → i`, as pairs `(i, j)`. -/
abbrev RoutedEdge (routed : ι → ι → Prop) : Type _ := {e : ι × ι // routed e.2 e.1}

/-- **The paragraph after Proposition 3.6**, "their transported loops can be any invertible
operators": a family of isomorphisms of one space that is the identity on the root edges and on
the self-edges is its own family of transported root loops. -/
theorem nfLoop_of_normalized {K W : Type*} [CommRing K] [AddCommGroup W] [Module K W]
    (H : ι → ι → (W ≃ₗ[K] W)) (r : ι) (hroot : ∀ i, H i r = LinearEquiv.refl K W)
    (hself : ∀ i, H i i = LinearEquiv.refl K W) (i j : ι) :
    nfLoop (WQ := fun _ => W) (WK := fun _ => W) H r i j = H i j := by
  ext x
  simp [nfLoop, nfQ, nfK, hroot, hself]

/-- The tangent map at the identity of the gauge action on a family `T` of edge maps:
`(X, Y) ↦ (X_i T_ij - T_ij Y_j)` over the routed edges. -/
def gaugeTangent (routed : ι → ι → Prop) {n : Type*} [Fintype n] :
    (RoutedEdge routed → Matrix n n ℝ) →ₗ[ℝ]
    ((ι → Matrix n n ℝ) × (ι → Matrix n n ℝ)) →ₗ[ℝ] (RoutedEdge routed → Matrix n n ℝ) :=
  LinearMap.mk₂ ℝ (fun T Z e => Z.1 e.1.1 * T e - T e * Z.2 e.1.2)
    (fun T T' Z => by ext1 e; simp only [Pi.add_apply, mul_add, add_mul]; abel)
    (fun c T Z => by ext1 e; simp [smul_sub])
    (fun T Z Z' => by
      ext1 e; simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, mul_add, add_mul]; abel)
    (fun c T Z => by ext1 e; simp [smul_sub])

theorem gaugeTangent_apply (routed : ι → ι → Prop) {n : Type*} [Fintype n]
    (T : RoutedEdge routed → Matrix n n ℝ) (Z : (ι → Matrix n n ℝ) × (ι → Matrix n n ℝ))
    (e : RoutedEdge routed) :
    gaugeTangent routed T Z e = Z.1 e.1.1 * T e - T e * Z.2 e.1.2 := rfl

variable [Fintype ι] [DecidableEq ι] (routed : ι → ι → Prop) [DecidableRel routed]

/-- **The paragraph after Proposition 3.6**: with a root `r`, self-edges and `E` routed edges on
`n` tokens, `E - 2n + 1` routed edges are neither root edges nor self-edges. -/
theorem card_freeEdges (hself : ∀ t, routed t t) (r : ι) (hroot : ∀ i, routed r i) :
    (Finset.univ.filter fun e : RoutedEdge routed => e.1.2 ≠ r ∧ e.1.2 ≠ e.1.1).card +
      2 * Fintype.card ι = Fintype.card (RoutedEdge routed) + 1 := by
  let s : ι → RoutedEdge routed := fun i => ⟨(i, i), hself i⟩
  let t : ι → RoutedEdge routed := fun i => ⟨(i, r), hroot i⟩
  have hs : Function.Injective s := fun i j h => congrArg (fun e => e.1.1) h
  have ht : Function.Injective t := fun i j h => congrArg (fun e => e.1.1) h
  have h1 : (Finset.univ.filter fun e : RoutedEdge routed => ¬ (e.1.2 ≠ r ∧ e.1.2 ≠ e.1.1)) =
      Finset.univ.image s ∪ Finset.univ.image t := by
    ext ⟨⟨i, j⟩, hij⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image,
      s, t, Subtype.mk.injEq, Prod.mk.injEq, exists_eq_left]
    tauto
  have h2 : Finset.univ.image s ∩ Finset.univ.image t = {s r} := by
    ext ⟨⟨i, j⟩, hij⟩
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton, s, t, Subtype.mk.injEq, Prod.mk.injEq, exists_eq_left]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  have h3 := Finset.card_union_add_card_inter (Finset.univ.image s) (Finset.univ.image t)
  rw [← h1, h2, Finset.card_singleton, Finset.card_image_of_injective _ hs,
    Finset.card_image_of_injective _ ht, Finset.card_univ] at h3
  have h4 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    fun e : RoutedEdge routed => e.1.2 ≠ r ∧ e.1.2 ≠ e.1.1
  rw [Finset.card_univ] at h4
  omega

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq ι] in
/-- For generic edge maps on at least `2n + 1` routed edges, only the common scalar gauge acts
trivially. -/
theorem generic_gauge_ker (hself : ∀ t, routed t t) (r : ι) (hroot : ∀ i, routed r i)
    (hE : 2 * Fintype.card ι + 1 ≤ Fintype.card (RoutedEdge routed)) :
    Generic fun T : RoutedEdge routed → Matrix n n ℝ =>
      LinearMap.ker (gaugeTangent routed T) = Submodule.span ℝ {1} := by
  classical
  obtain ⟨δ, hδ⟩ := exists_injective_real n
  have h2 : 1 < (Finset.univ.filter fun e : RoutedEdge routed =>
      e.1.2 ≠ r ∧ e.1.2 ≠ e.1.1).card := by
    have := card_freeEdges routed hself r hroot
    omega
  obtain ⟨e₁, h₁, e₂, h₂, h12⟩ := Finset.one_lt_card.mp h2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
  refine generic_ker (gaugeTangent routed) _ (fun T x hx => ?_)
    (v₀ := fun e => if e = e₁ then diagonal δ else if e = e₂ then of fun _ _ => 1 else 1)
    fun Z hZ => ?_
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    ext1 e
    simp [gaugeTangent_apply]
  · have key := fun e => sub_eq_zero.mp ((gaugeTangent_apply routed _ Z e).symm.trans
      (congrFun hZ e))
    have hs : ∀ i, Z.1 i = Z.2 i := by
      intro i
      have h := key ⟨(i, i), hself i⟩
      have ha : (⟨(i, i), hself i⟩ : RoutedEdge routed) ≠ e₁ := by rintro rfl; exact h₁.2 rfl
      have hb : (⟨(i, i), hself i⟩ : RoutedEdge routed) ≠ e₂ := by rintro rfl; exact h₂.2 rfl
      simpa [ite_eq_right ha, ite_eq_right hb] using h
    have ht : ∀ i, Z.1 i = Z.2 r := by
      intro i
      have h := key ⟨(i, r), hroot i⟩
      have ha : (⟨(i, r), hroot i⟩ : RoutedEdge routed) ≠ e₁ := by rintro rfl; exact h₁.1 rfl
      have hb : (⟨(i, r), hroot i⟩ : RoutedEdge routed) ≠ e₂ := by rintro rfl; exact h₂.1 rfl
      simpa [ite_eq_right ha, ite_eq_right hb] using h
    have ht' : ∀ i, Z.2 i = Z.2 r := fun i => (hs i).symm.trans (ht i)
    have k1 := key e₁
    have k2 := key e₂
    simp only [ite_true] at k1
    simp only [ite_eq_right h12.symm, ite_true] at k2
    rw [ht, ht' e₁.1.2] at k1
    rw [ht, ht' e₂.1.2] at k2
    obtain ⟨c, hc⟩ := scalar_of_commute hδ k1 k2
    refine Submodule.mem_span_singleton.mpr ⟨c, ?_⟩
    ext1
    · funext i; simp [ht i, hc]
    · funext i; simp [ht' i, hc]

omit [DecidableEq ι] in
/-- **The paragraph after Proposition 3.6**, the count. Let every token be routed to itself and
`r` to every token, let there be `n` tokens, fibers of dimension `d ≥ 1` and `E ≥ 2n + 1` routed
edges. For edge maps `T` in an open dense set of the space of all families, whose dimension is
`E d²`:
* every edge map is invertible;
* a gauge `(X, Y)` with `X_i T_ij = T_ij Y_j` on every routed edge is one common scalar;
* the gauge orbit of `T` has a tangent space of dimension `2 n d² - 1`, so its codimension is
  `(E - 2n) d² + 1`. -/
theorem generic_layer_parameters [Nonempty n] (hself : ∀ t, routed t t) (r : ι)
    (hroot : ∀ i, routed r i)
    (hE : 2 * Fintype.card ι + 1 ≤ Fintype.card (RoutedEdge routed)) :
    Generic fun T : RoutedEdge routed → Matrix n n ℝ =>
      (∀ e, (T e).det ≠ 0) ∧
      (∀ X Y : ι → Matrix n n ℝ, (∀ e : RoutedEdge routed, X e.1.1 * T e = T e * Y e.1.2) ↔
        ∃ c : ℝ, (∀ i, X i = c • 1) ∧ ∀ i, Y i = c • 1) ∧
      finrank ℝ (LinearMap.range (gaugeTangent routed T)) =
        2 * Fintype.card ι * Fintype.card n ^ 2 - 1 ∧
      finrank ℝ ((RoutedEdge routed → Matrix n n ℝ) ⧸ LinearMap.range (gaugeTangent routed T)) =
        (Fintype.card (RoutedEdge routed) - 2 * Fintype.card ι) * Fintype.card n ^ 2 + 1 := by
  have : Nonempty ι := ⟨r⟩
  have hdet : Generic fun T : RoutedEdge routed → Matrix n n ℝ => ∀ e, (T e).det ≠ 0 :=
    Generic.all fun e => generic_det (polyMat_head e) ⟨fun _ => 1, by simp⟩
  refine (hdet.and (generic_gauge_ker routed hself r hroot hE)).mono fun T hT =>
    ⟨hT.1, fun X Y => ?_, ?_⟩
  · constructor
    · intro h
      have h1 : (X, Y) ∈ LinearMap.ker (gaugeTangent routed T) := by
        ext1 e
        rw [gaugeTangent_apply]
        exact sub_eq_zero.mpr (h e)
      rw [hT.2] at h1
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h1
      exact ⟨c, fun i => (congrFun (congrArg Prod.fst hc) i).symm,
        fun i => (congrFun (congrArg Prod.snd hc) i).symm⟩
    · rintro ⟨c, hX, hY⟩ e
      rw [hX, hY]
      simp
  · have h1 := LinearMap.finrank_range_add_finrank_ker (gaugeTangent routed T)
    rw [hT.2, finrank_span_singleton one_ne_zero, finrank_prod, finrank_pi_fintype] at h1
    have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.range (gaugeTangent routed T))
    rw [finrank_pi_fintype] at h2
    simp only [finrank_matrix, finrank_self, mul_one, ← sq, Finset.sum_const, Finset.card_univ,
      smul_eq_mul] at h1 h2
    refine ⟨by rw [mul_assoc]; omega, ?_⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_succ_le hE)
    rw [hk, Nat.add_sub_cancel_left]
    rw [hk, add_mul, mul_assoc] at h2
    omega

end layer

/-! ### Edge maps of a whole layer -/

section ranks

variable {H n ι : Type*} [Fintype H] [Fintype n] [DecidableEq n] [Finite ι]

/-- **Section 8**: "the effective edge maps of a whole layer are generically invertible once on
every edge the ranks of the head maps with nonzero weight add up to at least the model width". The
head maps are `M_h = O_h P_h` through a space of dimension `ρ h`. If on every routed edge the ranks
`ρ h` of the heads with nonzero weight add up to at least the model width, then for generic `O_h`,
`P_h` every routed edge map `Σ_h α^h_ij O_h P_h` is invertible. -/
theorem generic_invertible_of_ranks (ρ : H → ℕ) {routed : ι → ι → Prop} (α : H → ι → ι → ℝ)
    (hα : ∀ i j, routed j i →
      Fintype.card n ≤ ∑ h ∈ Finset.univ.filter (fun h => α h i j ≠ 0), ρ h) :
    Generic fun M : (∀ h, Matrix n (Fin (ρ h)) ℝ) × (∀ h, Matrix (Fin (ρ h)) n ℝ) =>
      ∀ i j, routed j i → (∑ h, α h i j • (M.1 h * M.2 h)).det ≠ 0 := by
  classical
  refine Generic.all fun i => Generic.all fun j => ?_
  by_cases hji : routed j i
  swap
  · exact Generic.of_forall fun M h => absurd h hji
  have hcard : Fintype.card n ≤ Fintype.card (Σ h : {h // α h i j ≠ 0}, Fin (ρ h)) := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    refine (hα i j hji).trans_eq ?_
    rw [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let O : ∀ h, Matrix n (Fin (ρ h)) ℝ := fun h => of fun a k =>
    if (⟨(e a).1.1, (e a).2⟩ : Σ h, Fin (ρ h)) = ⟨h, k⟩ then 1 else 0
  let P : ∀ h, Matrix (Fin (ρ h)) n ℝ := fun h => of fun k a =>
    if (⟨(e a).1.1, (e a).2⟩ : Σ h, Fin (ρ h)) = ⟨h, k⟩ then (α h i j)⁻¹ else 0
  have hOP : ∑ h, α h i j • (O h * P h) = 1 := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, O, P, of_apply,
      smul_eq_mul, Finset.mul_sum]
    rw [← Fintype.sum_sigma' (f := fun h k => α h i j *
      ((if (⟨(e a).1.1, (e a).2⟩ : Σ h, Fin (ρ h)) = ⟨h, k⟩ then 1 else 0) *
        if (⟨(e b).1.1, (e b).2⟩ : Σ h, Fin (ρ h)) = ⟨h, k⟩ then (α h i j)⁻¹ else 0)),
      Fintype.sum_eq_single (⟨(e a).1.1, (e a).2⟩ : Σ h, Fin (ρ h))]
    · rcases eq_or_ne a b with rfl | hab
      · simp [(e a).1.2]
      · rw [one_apply_ne hab]
        have hne : (⟨(e b).1.1, (e b).2⟩ : Σ h, Fin (ρ h)) ≠ ⟨(e a).1.1, (e a).2⟩ := by
          intro h0
          apply hab
          apply e.injective
          rcases ha : e a with ⟨⟨h, hh⟩, k⟩
          rcases hb : e b with ⟨⟨h', hh'⟩, k'⟩
          rw [ha, hb] at h0
          simp only [Sigma.mk.injEq] at h0
          obtain ⟨rfl, h0⟩ := h0
          rw [eq_of_heq h0]
        simp [hne]
    · rintro ⟨h, k⟩ hne
      rw [ite_eq_right (Ne.symm hne)]
      simp
  refine (generic_of_line (v₀ := (O, P)) (f := fun M : (∀ h, Matrix n (Fin (ρ h)) ℝ) ×
    (∀ h, Matrix (Fin (ρ h)) n ℝ) => (∑ h, α h i j • (M.1 h * M.2 h)).det) ?_ ?_ ?_).mono
    fun M hM _ => hM
  · refine Continuous.matrix_det (continuous_finsetSum _ fun h _ => ?_)
    have h1 : Continuous fun M : (∀ h, Matrix n (Fin (ρ h)) ℝ) × (∀ h, Matrix (Fin (ρ h)) n ℝ) =>
        M.1 h := (continuous_apply h).comp continuous_fst
    have h2 : Continuous fun M : (∀ h, Matrix n (Fin (ρ h)) ℝ) × (∀ h, Matrix (Fin (ρ h)) n ℝ) =>
        M.2 h := (continuous_apply h).comp continuous_snd
    exact (h1.matrix_mul h2).const_smul (α h i j)
  · simp [hOP]
  · intro M
    refine ⟨(∑ h, (C (α h i j) : ℝ[X]) •
      (((M.1 h).map C + (X : ℝ[X]) • (O h - M.1 h).map C) *
        ((M.2 h).map C + (X : ℝ[X]) • (P h - M.2 h).map C)) : Matrix n n ℝ[X]).det, fun t => ?_⟩
    rw [← coe_evalRingHom, RingHom.map_det]
    congr 1
    ext a b
    simp [Matrix.sum_apply, Matrix.mul_apply, eval_finsetSum]

omit [Finite ι] in
/-- The condition on the weights in `generic_invertible_of_ranks` is needed: if on some edge the
ranks of the heads with nonzero weight add up to less than the model width, the edge map is
singular for all head maps of these ranks. -/
theorem det_eq_zero_of_ranks (ρ : H → ℕ) (α : H → ι → ι → ℝ) {i j : ι}
    (hα : ∑ h ∈ Finset.univ.filter (fun h => α h i j ≠ 0), ρ h < Fintype.card n)
    (O : ∀ h, Matrix n (Fin (ρ h)) ℝ) (P : ∀ h, Matrix (Fin (ρ h)) n ℝ) :
    (∑ h, α h i j • (O h * P h)).det = 0 := by
  classical
  by_contra h0
  have h1 : (∑ h, α h i j • (O h * P h)).rank = Fintype.card n :=
    rank_of_isUnit _ ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h0))
  have h2 : ∑ h, α h i j • (O h * P h) =
      ∑ h ∈ Finset.univ.filter (fun h => α h i j ≠ 0), α h i j • (O h * P h) := by
    refine (Finset.sum_filter_of_ne (p := fun h => α h i j ≠ 0) fun h _ hne h3 => hne ?_).symm
    rw [h3, zero_smul]
  have hadd : ∀ A B : Matrix n n ℝ, (A + B).rank ≤ A.rank + B.rank := by
    intro A B
    rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]
    refine (Submodule.finrank_mono ?_).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
    rintro _ ⟨x, rfl⟩
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have h3 : ∀ s : Finset H, (∑ h ∈ s, α h i j • (O h * P h)).rank ≤ ∑ h ∈ s, ρ h := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      refine (hadd _ _).trans (Nat.add_le_add ?_ ih)
      rw [← Matrix.smul_mul]
      exact (rank_mul_le_right _ _).trans ((rank_le_card_height _).trans_eq (by simp))
  rw [h2] at h1
  exact absurd (h1.symm.le.trans (h3 _)) (not_le.mpr hα)

end ranks

end OAG
