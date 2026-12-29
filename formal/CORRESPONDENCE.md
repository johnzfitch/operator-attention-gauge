# Correspondence between the note and its Lean formalization

This file is for a reader who wants to check that each Lean theorem in `OAG/` states what
the note `operator-attention-gauge.tex` ("When is operator-valued attention more than scalar
attention?") states, so that "it compiles" means the right theorem was proved. For every
numbered statement of the note, in the note's order and with the numbers of the PDF, it gives
the statement as the note makes it, the Lean statement copied verbatim from the source
(signature through `:=`), and an account of every difference between the two. Numbered items
with no formal counterpart say so and say what they rest on. The last section lists every
place where the Lean statement is weaker than, or different from, the note.

## How to check the axioms

From `formal/`, with `~/.elan/bin` on the `PATH`:

    lake env lean OAG/Axioms.lean

prints `#print axioms` for each main theorem. This needs a built project (`lake build`); it
does not rebuild anything. The output is saved in `axioms-round6.log`. Every theorem outside
the Albert files (`OAG/Albert.lean`, `OAG/AlbertDer.lean`, `OAG/AlbertDerDim.lean`,
`OAG/AlbertFromOctonions.lean`) depends on at most Lean's standard axioms `propext`,
`Classical.choice` and `Quot.sound`. The theorems in the Albert files use `native_decide`,
which trusts the compiled evaluator in addition to the kernel. With this toolchain (Lean
4.35.0) that trust shows up in the axiom list as auxiliary axioms named
`<declaration>._native.native_decide.ax_1_1` (for example
`OAG.Albert.cert_minor._native.native_decide.ax_1_1`), one per `native_decide` call.

## Conventions used throughout

Lean's edge family `T i j` is the note's `T_{i<-j}` (or `T_{iQ<-jK}`), a map from the fiber
of the source `j` to the fiber of the receiver `i`. `routed j i` means that `j` is routed as
a source to the receiver `i`, the note's `j -> i`. For linear equivalences,
`LinearEquiv.trans` composes left to right: `a.trans b` is `b ∘ a`, and `e.symm` is `e^{-1}`.
For linear maps, `f ∘ₗ g` is the ordinary composite `f ∘ g`.

Fibers are modules over an arbitrary commutative ring `K` in `Curvature.lean`,
`RoleComplete.lean` and `GaugeReduction.lean`, where the note has finite-dimensional real
vector spaces; this is a generalization throughout and is not repeated below. Where the
note assumes invertibility, Lean uses `LinearEquiv` (`≃ₗ[K]`). In `RoleComplete.lean` and
`GaugeReduction.lean`, the edge family is given as a linear equivalence for every ordered
pair of tokens, routed or not; hypotheses and conclusions are restricted to routed edges or
routed triangles, so the values on unrouted pairs are never used. Under the
hypotheses of Theorem 3.3 this is no restriction: a family of linear maps that is bijective on
the routed edges only extends to all pairs, which is

```lean
theorem exists_equiv_extension (routed : ι → ι → Prop) (hself : ∀ t, routed t t) (r : ι)
    (hroot : ∀ i, routed r i) (E : ∀ i j, WK j →ₗ[K] WQ i)
    (hE : ∀ i j, routed j i → Function.Bijective (E i j)) :
    ∃ T : ∀ i j, WK j ≃ₗ[K] WQ i, ∀ i j, routed j i → (T i j : WK j →ₗ[K] WQ i) = E i j := by
```

in `OAG/Classify.lean`. (Every fiber is isomorphic to the root key fiber, and the extension
uses these isomorphisms on the unrouted pairs.) The statements about direct sums of layers
in `Classify.lean` take plain linear maps and depend on the routed edges only.

The note writes `Γ_t` for the role bridge `T_{t<-t}`; in Lean it is `T t t`. Tokens `1, 2, ...`
of the note's examples are `0, 1, ...` in Lean.

## Definitions the statements rely on

From `OAG/Curvature.lean`:

```lean
def pathCurv (T : ∀ i j, W j →ₗ[K] W i) (i j k : ι) : W k →ₗ[K] W i :=
  T i k - (T i j) ∘ₗ (T j k)

def FlatAt (T : ∀ i j, W j →ₗ[K] W i) (i j k : ι) : Prop := pathCurv T i j k = 0

def cochain (T : ∀ i j, W j →ₗ[K] W i) (u : ∀ i, W i) (i j : ι) : W i :=
  T i j (u j) - u i

def residual (T : ∀ i j, W j →ₗ[K] W i) (u : ∀ i, W i) (i j k : ι) : W i :=
  cochain T u i k - cochain T u i j - T i j (cochain T u j k)

def vertexGauge (B : ∀ i j, W j →ₗ[K] W i) (G : ∀ i, W i ≃ₗ[K] W i) (i j : ι) :
    W j →ₗ[K] W i :=
  (G i : W i →ₗ[K] W i) ∘ₗ B i j ∘ₗ ((G j).symm : W j →ₗ[K] W j)

def leftOnly (B : ∀ i j, W j →ₗ[K] W i) (G : ∀ i, W i →ₗ[K] W i) (i j : ι) :
    W j →ₗ[K] W i :=
  G i ∘ₗ B i j
```

There is no named holonomy in Lean. The note's `H_{ijk} = T_{i<-j} T_{j<-k} T_{i<-k}^{-1}`
appears inline as `T i j ∘ₗ T j k ∘ₗ (e.symm : W i →ₗ[K] W k)`, where `e : W k ≃ₗ[K] W i`
is an equivalence with `T i k = e`.

From `OAG/RoleComplete.lean`:

```lean
def roleHol (T : ∀ i j, WK j ≃ₗ[K] WQ i) (i j k : ι) : WQ i ≃ₗ[K] WQ i :=
  (T i k).symm.trans ((T j k).trans ((T j j).symm.trans (T i j)))

def biGauge (T : ∀ i j, WK j ≃ₗ[K] WQ i) (gQ : ∀ i, WQ i ≃ₗ[K] WQ i)
    (gK : ∀ i, WK i ≃ₗ[K] WK i) (i j : ι) : WK j ≃ₗ[K] WQ i :=
  (gK j).symm.trans ((T i j).trans (gQ i))

def collapsedHol (T : ∀ i j, W j ≃ₗ[K] W i) (i j k : ι) : W i ≃ₗ[K] W i :=
  (T i k).symm.trans ((T j k).trans (T i j))
```

Read right to left as composites, `roleHol T i j k` is `T_{iQ<-jK} ∘ Γ_j^{-1} ∘ T_{jQ<-kK} ∘
T_{iQ<-kK}^{-1}` with `Γ_j = T j j`, which is the note's `H^{QK}_{ijk}` of Definition 3.1.
`biGauge T gQ gK i j` is `g^Q_i ∘ T_{iQ<-jK} ∘ (g^K_j)^{-1}`, and the role bridge `T t t`
transforms as `g^Q_t Γ_t (g^K_t)^{-1}` automatically. `collapsedHol` is the single-fiber
loop `T_{i<-j} T_{j<-k} T_{i<-k}^{-1}`.

From `OAG/GaugeReduction.lean`:

```lean
inductive RPath (routed : ι → ι → Prop) : ι → ι → Type _
  | nil (a : ι) : RPath routed a a
  | cons {a b c : ι} (p : RPath routed a b) (h : routed b c) : RPath routed a c

def comp {a b c : ι} (p : RPath routed a b) : RPath routed b c → RPath routed a c
  | nil _ => p
  | cons q h => cons (p.comp q) h

def single {a b : ι} (h : routed a b) : RPath routed a b := cons (nil a) h

def pathProd (T : ∀ i j, W j ≃ₗ[K] W i) : {a b : ι} → RPath routed a b → (W a ≃ₗ[K] W b)
  | _, _, RPath.nil _ => LinearEquiv.refl K _
  | _, _, RPath.cons (b := b) (c := c) p _ => (pathProd T p).trans (T c b)

inductive Move : {a b : ι} → RPath routed a b → RPath routed a b → Prop
  | back {a x y b : ι} (p : RPath routed a x) (e : routed x y) (e' : routed y x)
      (q : RPath routed x b) :
      Move (p.comp (((RPath.single e).cons e').comp q)) (p.comp q)
  | tri {a i j k b : ι} (p : RPath routed a k) (e₁ : routed k j) (e₂ : routed j i)
      (e₃ : routed k i) (q : RPath routed i b) :
      Move (p.comp (((RPath.single e₁).cons e₂).comp q)) (p.comp ((RPath.single e₃).comp q))
```

An `RPath routed a b` is an edge path from `a` to `b` whose every step `b -> c` is a routed
edge. `Move.back` deletes a backtrack `x -> y -> x` (both edges routed); `Move.tri` replaces
the two-step side `k -> j -> i` of a routed triangle by its direct edge `k -> i`. The
equivalence closure `Relation.EqvGen Move` adds the inverse moves (insertion of a
backtrack, replacement of a direct edge by the two-step side) and finite chains.

From `OAG/Leading.lean` (`A` is a `NormedRing` with `NormedAlgebra ℝ A` and `CompleteSpace A`):

```lean
def Exp2 (f : ℝ → A) (a : A) : Prop :=
  (fun ε : ℝ => f ε - 1 - (ε ^ 2) • a) =O[𝓝 0] fun ε => ε ^ 4
```

`Exp2 f a` says `f(ε) = 1 + ε² a + O(ε⁴)` as `ε -> 0`, in the norm of `A`.

From `OAG/LinearAccess.lean` and `OAG/LinearAccessDim.lean`:

```lean
abbrev Tens (n : ℕ) := EuclideanSpace ℝ (Fin 3 → Fin n)

def permT (σ : Equiv.Perm (Fin 3)) : Tens n →ₗ[ℝ] Tens n where
  toFun t := WithLp.toLp 2 (fun f => t (f ∘ σ))
  map_add' x y := by ext f; simp
  map_smul' c x := by ext f; simp

def s12 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
def s23 : Equiv.Perm (Fin 3) := Equiv.swap 1 2

def symT (n : ℕ) : Submodule ℝ (Tens n) where
  carrier := {t | ∀ σ, permT σ t = t}
  add_mem' ha hb σ := by simp [map_add, ha σ, hb σ]
  zero_mem' σ := by simp
  smul_mem' c t ht σ := by simp [map_smul, ht σ]

def altT (n : ℕ) : Submodule ℝ (Tens n) where
  carrier := {t | ∀ σ, permT σ t = (Equiv.Perm.sign σ : ℝ) • t}
  add_mem' ha hb σ := by simp [map_add, ha σ, hb σ, smul_add]
  zero_mem' σ := by simp
  smul_mem' c t ht σ := by simp [map_smul, ht σ, smul_comm c]

def prodT (a b c : EuclideanSpace ℝ (Fin n)) : Tens n :=
  WithLp.toLp 2 (fun f => a (f 0) * b (f 1) * c (f 2))

def dm (σ : Equiv.Perm (Fin 3)) : Tens n →ₗ[ℝ] Tens n := LinearMap.id - permT σ
def dp (σ : Equiv.Perm (Fin 3)) : Tens n →ₗ[ℝ] Tens n := LinearMap.id + permT σ

noncomputable def stdT (n : ℕ) : Submodule ℝ (Tens n) := (symT n ⊔ altT n)ᗮ
```

A tensor in `V ⊗ V ⊗ V` with `V = ℝⁿ` is a function of three slot indices, with the
standard inner product; `prodT a b c` is `a ⊗ b ⊗ c`; `permT s12` swaps the first two slots
and `permT s23` the last two. `symT n` is `Sym³V` (the trivial isotype) and `altT n` is
`Λ³V` (the sign isotype), both by definition. `stdT n` is defined as the orthogonal
complement of their sum, which is how the note describes the standard isotype ("the
rest").

From `OAG/TwoHead.lean`:

```lean
noncomputable def Jm : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

noncomputable def wUni (i j : Fin 3) : ℝ := if j ≤ i then 1 / ((i : ℝ) + 1) else 0

noncomputable def wPrev (i j : Fin 3) : ℝ :=
  if i = 0 then (if j = 0 then 1 else 0) else if j.val + 1 = i.val then 1 else 0

noncomputable def E (i j : Fin 3) : Matrix (Fin 2) (Fin 2) ℝ := wUni i j • 1 + wPrev i j • Jm
```

From `OAG/Albert.lean` and `OAG/AlbertDer.lean`:

```lean
def sc (i j k : Fin 27) : ℚ := scArr[(i.val * 27 + j.val) * 27 + k.val]!

def jmul (x y : Fin 27 → ℚ) : Fin 27 → ℚ := fun k => ∑ i, ∑ j, x i * y j * sc i j k

def Lmat (u : Fin 27 → ℚ) : Matrix (Fin 27) (Fin 27) ℚ := Matrix.of fun p q => ∑ a, u a * sc a q p

def vbasis (a : Fin 26) : Fin 27 → ℚ :=
  if a.val = 0 then Pi.single 0 1 - Pi.single 1 1
  else if a.val = 1 then Pi.single 1 1 - Pi.single 2 1
  else Pi.single ⟨a.val + 1, by omega⟩ 1

def Pair : Type := {p : Fin 26 × Fin 26 // p.1 < p.2}

def betaMat : Matrix Pair (Fin 27 × Fin 27) ℚ :=
  Matrix.of fun p e =>
    (Lmat (vbasis p.1.1) * Lmat (vbasis p.1.2) - Lmat (vbasis p.1.2) * Lmat (vbasis p.1.1)) e.1 e.2

def Lb (a : Fin 27) : Matrix (Fin 27) (Fin 27) ℚ :=
  Matrix.of fun p q => ((LbArr[a.val]!)[p.val]!)[q.val]!

def Lprod (a b : Fin 27) : Matrix (Fin 27) (Fin 27) ℚ := ∑ k, sc a b k • Lb k

def jordanLin (a b c : Fin 27) : Matrix (Fin 27) (Fin 27) ℚ :=
  (Lb a * Lprod b c - Lprod b c * Lb a) + (Lb b * Lprod c a - Lprod c a * Lb b)
    + (Lb c * Lprod a b - Lprod a b * Lb c)

def IsDer (D : Matrix (Fin 27) (Fin 27) ℚ) : Prop :=
  ∀ i j m : Fin 27,
    ∑ k, sc i j k * D m k = ∑ n, D n i * sc n j m + ∑ n, D n j * sc i n m

def derSub : Submodule ℚ (Matrix (Fin 27) (Fin 27) ℚ) where
  carrier := {D | IsDer D}
  ...

def betaRow (M : Matrix Pair (Fin 27 × Fin 27) ℚ) (p : Pair) : Matrix (Fin 27) (Fin 27) ℚ :=
  Matrix.of fun s t => M p (s, t)
```

(`derSub`'s closure proofs are omitted above.) `sc i j k` is the coefficient of `b_k` in
`b_i ∘ b_j`, read from the string `scStr` of the generated file `OAG/AlbertData.lean`; the
parser silently skips malformed entries, so the theorems are about the table as parsed.
`Lmat u` is the matrix of `L_u` (column `q` is `u ∘ b_q`), and `Lb a` is a tabulated copy of
`L_{b_a}` (`Lb_eq` proves `Lmat (Pi.single a 1) = Lb a`). `vbasis` is the intended basis of
the traceless part `V`: `b_0 - b_1`, `b_1 - b_2`, `b_3, ..., b_26`. `Pair` indexes the basis
`v_a ∧ v_b`, `a < b`, of `Λ²V`, and row `p` of `betaMat` is `[L_{v_a}, L_{v_b}]` flattened.
`IsDer D` says that `D` (acting by `D b_q = Σ_p D_{pq} b_p`) satisfies
`D(b_i ∘ b_j) = D b_i ∘ b_j + b_i ∘ D b_j`, which by bilinearity is the derivation
condition. `vbasis_traceless` (in `OAG/AlbertNorm.lean`, see Example 3.13) proves that `vbasis`
is linearly independent and spans the kernel of the trace `tr27`, the sum of the coefficients of
`b_0, b_1, b_2`. That these are the diagonal matrix units and `b_3, ..., b_26` the off-diagonal
coordinates is tied by `sc_eq_H3` (in `OAG/AlbertFromOctonions.lean`) to the Lean construction of
`H₃(𝕆)`.

From `OAG/NormalForm.lean`, the gauges built from the root and the transported root loops:

```lean
def nfQ (T : ∀ i j, WK j ≃ₗ[K] WQ i) (r i : ι) : WK r ≃ₗ[K] WQ i := T i r

def nfK (T : ∀ i j, WK j ≃ₗ[K] WQ i) (r j : ι) : WK r ≃ₗ[K] WK j :=
  (T j r).trans (T j j).symm

def nfLoop (T : ∀ i j, WK j ≃ₗ[K] WQ i) (r i j : ι) : WK r ≃ₗ[K] WK r :=
  (nfK T r j).trans ((T i j).trans (nfQ T r i).symm)
```

`nfLoop T r i j` is the note's `Ĥ_ij`.

From `OAG/Classify.lean`, direct sums of layers:

```lean
def IsDirectSumOn (routed : ι → ι → Prop) (T : ∀ i j, WK j →ₗ[K] WQ i)
    {U : Type*} [AddCommGroup U] [Module K U] {m : Type*} [DecidableEq m]
    (V : m → Submodule K U) : Prop :=
  DirectSum.IsInternal V ∧
    ∃ (gQ : ∀ i, WQ i ≃ₗ[K] U) (gK : ∀ j, WK j ≃ₗ[K] U),
      ∀ i j, routed j i → ∀ a, ∀ u ∈ V a, gQ i (T i j ((gK j).symm u)) ∈ V a

structure IsFiberSplitting (routed : ι → ι → Prop) (T : ∀ i j, WK j →ₗ[K] WQ i)
    {m : Type*} [DecidableEq m] (UQ : ∀ i, m → Submodule K (WQ i))
    (UK : ∀ j, m → Submodule K (WK j)) : Prop where
  internalQ : ∀ i, DirectSum.IsInternal (UQ i)
  internalK : ∀ j, DirectSum.IsInternal (UK j)
  mapsTo : ∀ i j, routed j i → ∀ a, ∀ x ∈ UK j a, T i j x ∈ UQ i a

def IsSumOfTwo (routed : ι → ι → Prop) (T : ∀ i j, WK j →ₗ[K] WQ i) : Prop :=
  ∃ (UQ : ∀ i, Fin 2 → Submodule K (WQ i)) (UK : ∀ j, Fin 2 → Submodule K (WK j)),
    IsFiberSplitting routed T UQ UK ∧ ∀ a, (∃ i, UQ i a ≠ ⊥) ∨ ∃ j, UK j a ≠ ⊥

def IsScalarSum (routed : ι → ι → Prop) (T : ∀ i j, WK j →ₗ[K] WQ i) : Prop :=
  ∃ (m : ℕ) (V : Fin m → Submodule K (Fin m → K)),
    (∀ a, finrank K (V a) = 1) ∧ IsDirectSumOn routed T V

def LoopsDiagonalizable (routed : ι → ι → Prop) (T : ∀ i j, WK j ≃ₗ[K] WQ i) (r : ι) : Prop :=
  ∃ (m : ℕ) (b : Basis (Fin m) K (WK r)),
    ∀ i j, routed j i → ∀ a, ∃ c : K, nfLoop T r i j (b a) = c • b a

noncomputable def complexify (T : ∀ i j, WK j →ₗ[ℝ] WQ i) (i j : ι) :
    ℂ ⊗[ℝ] WK j →ₗ[ℂ] ℂ ⊗[ℝ] WQ i :=
  (T i j).baseChange ℂ
```

`IsDirectSumOn routed T V` is the definition in the text before Corollary 3.7: after a change
of frames every fiber is `U = ⨁ V a` and every routed edge map preserves every `V a`.
`IsFiberSplitting` says the same inside the original fibers, without the space `U`: every query
fiber and every key fiber is a direct sum of subspaces, and every routed edge map carries the
summand `a` of its source into the summand `a` of its receiver.
`isDirectSumOn_iff_fiberSplitting` (under Corollary 3.7) proves that the two agree.
`IsScalarSum` is a direct sum of layers on lines. All of them see only the routed edges
(`IsDirectSumOn.congr`, `IsSumOfTwo.congr`, `IsScalarSum.congr`).

From `OAG/MatrixLayer.lean`, layers given by square matrices on one space `Kⁿ`:

```lean
def matEdge (E : ι → ι → Matrix n n K) (i j : ι) : (n → K) →ₗ[K] (n → K) := toLin' (E i j)

noncomputable def matLoop (E : ι → ι → Matrix n n K) (r i j : ι) : Matrix n n K :=
  (E i r)⁻¹ * E i j * (E j j)⁻¹ * E j r
```

`nfLoop_matrix` proves that for a family of isomorphisms that agrees with `matEdge E` on the
routed edges, `nfLoop` is `matLoop E r i j` on every routed edge.

## Section 1

### Rotary positions (related work, unnumbered)

**Note.** Read as a family of edge maps, `R_i^{-1} R_j` factors through per-token maps and is flat,
while `e_1^T R(θ_i)^T R(θ_j) e_1 = cos(θ_j - θ_i)` depends on the relative position.

**Lean.** `OAG/GaugedLayer.lean`:

```lean
theorem rotary_flat {K ι W : Type*} [CommRing K] [AddCommGroup W] [Module K W]
    (R : ι → (W ≃ₗ[K] W)) (i j k : ι) :
    roleHol (WQ := fun _ => W) (WK := fun _ => W) (fun i j => (R j).trans (R i).symm) i j k =
      LinearEquiv.refl K W :=

theorem rotary_score (θ θ' : ℝ) :
    let R : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
```

**Differences.** None. The mathematical statements of the abstract and the introduction are those of
the later sections. The remark that the root edges and the self-edges form a spanning tree of a
bipartite graph, with the role-complete loops as the holonomies of its fundamental cycles, is not
formalized; `card_freeEdges` (after Proposition 3.6) has the count of these edges.

## Section 2

### Gauge changes (unnumbered)

**Note.** A gauge change acts by `T_{i<-j} ↦ g^Q_i T_{i<-j} (g^K_j)^{-1}`, `w_j ↦ g^K_j w_j`,
`y_i ↦ g^Q_i y_i`; the layer computes the same thing in new coordinates.

**Lean.** `OAG/GaugedLayer.lean`:

```lean
theorem gauge_layer (T : ∀ i j, WK j ≃ₗ[K] WQ i) (gQ : ∀ i, WQ i ≃ₗ[K] WQ i)
    (gK : ∀ i, WK i ≃ₗ[K] WK i) (i : ι) (s : Finset ι) (α : ι → K) (w : ∀ j, WK j) :
    ∑ j ∈ s, α j • biGauge T gQ gK i j (gK j (w j)) = gQ i (∑ j ∈ s, α j • T i j (w j)) := by
```

**Differences.** None; one receiver `i` with any finite set `s` of sources and any weights.

### Softmax weights with positive scalars (unnumbered)

**Note.** When every `μ_ij` is positive and `α_i = softmax(ℓ_i)`, the coefficients
`α_ij μ_ij`, normalized by their row sum `Z_i`, are `softmax(ℓ_i + log μ_i)`, and the factor
`Z_i` is absorbed into the receiver gauge, `C^Q_i ↦ Z_i C^Q_i`, independently of the source
gauges.

**Lean.** `OAG/Softmax.lean`:

```lean
noncomputable def softmax {ι : Type*} (s : Finset ι) (ℓ : ι → ℝ) (j : ι) : ℝ :=
  Real.exp (ℓ j) / ∑ k ∈ s, Real.exp (ℓ k)

theorem softmax_shift {s : Finset ι} (ℓ μ : ι → ℝ) (hμ : ∀ j ∈ s, 0 < μ j) {j : ι} (hj : j ∈ s) :
    0 < ∑ k ∈ s, softmax s ℓ k * μ k ∧
      softmax s ℓ j * μ j =
        (∑ k ∈ s, softmax s ℓ k * μ k) * softmax s (fun k => ℓ k + Real.log (μ k)) j := by
```

**Differences.** None; the row is one finite set `s` of sources. The statement for the whole
layer, with the new receiver gauge, is `softmax_layer` under Corollary 3.5.

### The two scalar heads (unnumbered)

**Note.** Two heads with scalar value maps `M_1 = I`, `M_2 = 2I` give the edge maps `c_ij I`
with `c_ij = α¹_ij + 2α²_ij`, which for generic weights on three or more causal tokens are not of the form
`C^Q_i (C^K_j)^{-1}`, and yet the layer is scalar attention with weights `c_ij`.

**Lean.** `OAG/Softmax.lean`:

```lean
noncomputable def headScalar (ℓ : Fin 2 → Fin 3 → Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  softmax (Iic i) (ℓ 0 i) j + 2 * softmax (Iic i) (ℓ 1 i) j

theorem scalarHeads_layer (M : Type*) [AddCommGroup M] [Module ℝ M]
    (ℓ : Fin 2 → Fin 3 → Fin 3 → ℝ) (i : Fin 3) (w : Fin 3 → M) :
    ∑ j ∈ Iic i, softmax (Iic i) (ℓ 0 i) j • w j +
        ∑ j ∈ Iic i, softmax (Iic i) (ℓ 1 i) j • ((2 : ℝ) • w j) =
      ∑ j ∈ Iic i, headScalar ℓ i j • w j := by

theorem scalarHeads_factor_iff {K : Type*} [Field K] (M : Type*) [AddCommGroup M] [Module K M]
    [Nontrivial M] (c : Fin 3 → Fin 3 → K) (hc : ∀ i j, j ≤ i → c i j ≠ 0) :
    (∃ CQ CK : Fin 3 → M ≃ₗ[K] M, ∀ i j, j ≤ i → ∀ x, c i j • x = CQ i ((CK j).symm x)) ↔
      c 2 1 * c 1 0 = c 1 1 * c 2 0 := by

theorem scalarHeads_generic (M : Type*) [AddCommGroup M] [Module ℝ M] [Nontrivial M] :
    IsOpen {ℓ : Fin 2 → Fin 3 → Fin 3 → ℝ | ¬ ∃ CQ CK : Fin 3 → M ≃ₗ[ℝ] M,
        ∀ i j, j ≤ i → ∀ x, headScalar ℓ i j • x = CQ i ((CK j).symm x)} ∧
      Dense {ℓ : Fin 2 → Fin 3 → Fin 3 → ℝ | ¬ ∃ CQ CK : Fin 3 → M ≃ₗ[ℝ] M,
        ∀ i j, j ≤ i → ∀ x, headScalar ℓ i j • x = CQ i ((CK j).symm x)} := by
```

**Differences.** Stated on three causal tokens, the smallest causal routing on which the
factorization can fail. "Generic" is an open dense set of logits, with softmax weights; the
exact condition is `scalarHeads_factor_iff`.

### Example 2.1 (one ordinary head)

**Note.** (a) One head with an invertible value-output map `M` is the constant family
`T_{i<-j} = M`; it factors as `C^Q_i (C^K_j)^{-1}` with `C^Q_i = M`, `C^K_j = I`, so it is
removable. (b) Read with one fiber per token and with every token routed to itself, it is not
of the form `C_i C_j^{-1}` unless `M = I`, and its triangle curvature is `M - M²`, zero only
when `M = I`. The mixtures of several heads are Example 3.9.

**Lean.** `OAG/RoleComplete.lean`:

```lean
theorem ordinary_role_flat (M : W ≃ₗ[K] W) (i j k : ι) :
    roleHol (fun (_ : ι) (_ : ι) => M) i j k = LinearEquiv.refl K W := by

theorem ordinary_single_fiber_curvature (M : W →ₗ[K] W) (i j k : ι) :
    pathCurv (W := fun _ : ι => W) (fun _ _ => M) i j k = M - M ∘ₗ M ∧
      (pathCurv (W := fun _ : ι => W) (fun _ _ => M) i j k = 0 ↔ M ∘ₗ M = M) := by

theorem ordinary_factor_only_identity {W₀ : Type*} [AddCommGroup W₀] [Module K W₀]
    (M : W ≃ₗ[K] W) (C : ι → (W₀ ≃ₗ[K] W)) (i : ι)
    (hC : (M : W →ₗ[K] W) = (C i : W₀ →ₗ[K] W) ∘ₗ ((C i).symm : W →ₗ[K] W₀)) :
    (M : W →ₗ[K] W) = LinearMap.id := by
```

`OAG/GaugedLayer.lean`:

```lean
theorem ordinary_factor {W : Type*} [AddCommGroup W] [Module K W] (M : W ≃ₗ[K] W) :
    let CQ : ι → (W ≃ₗ[K] W) :=
```

**Differences.** For (a), `ordinary_factor` is the factorization with `C^Q_i = M`, `C^K_j = I`,
and `ordinary_role_flat` proves that every role-complete loop of the constant family is the
identity, for all `i, j, k`.
For (b), `ordinary_single_fiber_curvature` is stated for any linear `M`, so its zero condition
is `M² = M`, which for invertible `M` is `M = I`; and
`ordinary_factor_only_identity` is stronger than the note: it uses only the self-edge at
one token (`M = C_i C_i^{-1}` forces `M = I`), so it needs only that one token be routed to
itself, not that every token be routed to every token.

### Example 2.2 (the Albert carrier)

Not formalized. It describes the layer of [FitchEdgeTransport], and rests on that paper
for the facts that every factor of `E_{i<-j} = G_i B_{i<-j} G_j^{-1}` is invertible and that the
self-edge is the role bridge.

## Section 3

### Definition 3.1 (the role-complete loop)

**Note.** Each token carries `W^Q_t` and `W^K_t`, cross-role edge maps
`T_{iQ<-jK} : W^K_j -> W^Q_i`, role bridge `Γ_t = T_{t<-t}`, and
`H^{QK}_{ijk} = T_{iQ<-jK} Γ_j^{-1} T_{jQ<-kK} T_{iQ<-kK}^{-1}`.

**Lean.** `roleHol` (definitions section).

**Differences.** No difference beyond notation: `T i j : WK j ≃ₗ[K] WQ i` is
`T_{iQ<-jK}`, `T j j` is `Γ_j`, and `roleHol T i j k` composes the four factors in the
note's order (see the reading under Definitions). The note's definition does not by itself
assume invertibility; Lean's `roleHol` is defined only for an invertible family, which is
what the note uses everywhere it is evaluated.

### Lemma 3.2 (the role-complete loop is gauge covariant)

**Note.** The composite in Definition 3.1 is defined as a map
`W^Q_i -> W^K_k -> W^Q_j -> W^K_j -> W^Q_i`; under independent local gauges
`T_{iQ<-jK} ↦ g^Q_i T_{iQ<-jK} (g^K_j)^{-1}`, `Γ_t ↦ g^Q_t Γ_t (g^K_t)^{-1}`, one has
`H^{QK}_{ijk} ↦ g^Q_i H^{QK}_{ijk} (g^Q_i)^{-1}`. The collapsed single-fiber loop is not
covariant under independent `Q` and `K` gauges unless the two are identified; the
surviving product contains `(g^K_j)^{-1} g^Q_j`.

**Lean.** `OAG/RoleComplete.lean`:

```lean
theorem roleHol_biGauge (T : ∀ i j, WK j ≃ₗ[K] WQ i) (gQ : ∀ i, WQ i ≃ₗ[K] WQ i)
    (gK : ∀ i, WK i ≃ₗ[K] WK i) (i j k : ι) :
    roleHol (biGauge T gQ gK) i j k = (gQ i).symm.trans ((roleHol T i j k).trans (gQ i)) := by

theorem collapsedHol_biGauge (T : ∀ i j, W j ≃ₗ[K] W i) (gQ gK : ∀ i, W i ≃ₗ[K] W i)
    (i j k : ι) :
    collapsedHol (biGauge T gQ gK) i j k =
      (gQ i).symm.trans
        ((T i k).symm.trans ((T j k).trans (((gQ j).trans (gK j).symm).trans
          ((T i j).trans (gQ i))))) := by

theorem collapsedHol_not_covariant :
    let T : Fin 3 → Fin 3 → (ℚ ≃ₗ[ℚ] ℚ) := fun _ _ => LinearEquiv.refl ℚ ℚ
    let gQ : Fin 3 → (ℚ ≃ₗ[ℚ] ℚ) := fun t =>
      if t = 1 then LinearEquiv.smulOfUnit (Units.mk0 (2 : ℚ) (by norm_num)) else LinearEquiv.refl ℚ ℚ
    let gK : Fin 3 → (ℚ ≃ₗ[ℚ] ℚ) := fun _ => LinearEquiv.refl ℚ ℚ
    collapsedHol T 0 1 2 1 = 1 ∧ collapsedHol (biGauge T gQ gK) 0 1 2 1 = 2 := by
```

`OAG/GaugedLayer.lean`, for changes of frame between different spaces and for the exact condition:

```lean
theorem roleHol_frames {WQ' WK' : ι → Type*} [∀ i, AddCommGroup (WQ' i)] [∀ i, Module K (WQ' i)]
    [∀ i, AddCommGroup (WK' i)] [∀ i, Module K (WK' i)] (T : ∀ i j, WK j ≃ₗ[K] WQ i)
    (gQ : ∀ i, WQ i ≃ₗ[K] WQ' i) (gK : ∀ i, WK i ≃ₗ[K] WK' i) (i j k : ι) :
    roleHol (fun i j => (gK j).symm.trans ((T i j).trans (gQ i))) i j k =
      (gQ i).symm.trans ((roleHol T i j k).trans (gQ i)) := by

theorem roleHol_biGauge_iff (T : ∀ i j, WK j ≃ₗ[K] WQ i) (gQ : ∀ i, WQ i ≃ₗ[K] WQ i)
    (gK : ∀ i, WK i ≃ₗ[K] WK i) (i j k : ι) :
    roleHol (biGauge T gQ gK) i j k = LinearEquiv.refl K (WQ i) ↔
      roleHol T i j k = LinearEquiv.refl K (WQ i) := by

theorem collapsedHol_covariant_iff (T : ∀ i j, W j ≃ₗ[K] W i) (gQ gK : ∀ i, W i ≃ₗ[K] W i)
    (i j k : ι) :
    collapsedHol (biGauge T gQ gK) i j k =
        (gQ i).symm.trans ((collapsedHol T i j k).trans (gQ i)) ↔ gQ j = gK j := by
```

**Differences.** The first clause (the composite is defined, with the stated domains) is
the fact that `roleHol` type-checks. `roleHol_biGauge` is the covariance law exactly:
`(gQ i).symm.trans (H.trans (gQ i))` is `g^Q_i ∘ H ∘ (g^Q_i)^{-1}`, and the transformation of
`Γ_t` is not a separate hypothesis because `Γ_t` is the edge map `T t t`. Its gauges are
automorphisms of each fiber, the note's `GL(W^Q_t)` and `GL(W^K_t)`; `roleHol_frames` is the same
law for isomorphisms onto other spaces.

For the second clause, `collapsedHol_biGauge` computes the gauged collapsed loop as
`g^Q_i ∘ T_{i<-j} ∘ ((g^K_j)^{-1} ∘ g^Q_j) ∘ T_{j<-k} ∘ T_{i<-k}^{-1} ∘ (g^Q_i)^{-1}`, which
exhibits the note's factor. `collapsedHol_covariant_iff` is the clause "not covariant unless the
two are identified": for an invertible family the gauged loop is `g^Q_i H (g^Q_i)^{-1}` if and only
if `g^Q_j = g^K_j` at the intermediate token. `collapsedHol_not_covariant` is one concrete instance
(all edges the identity on `ℚ`, `g^Q_1 = 2`, everything else trivial) in which the loop at
`(0, 1, 2)` moves from `1` to `2`, so it is not even conjugate to the original one.

### Theorem 3.3 (role-complete flatness is removability), also Theorem A

**Note.** Let `{T_{iQ<-jK}}` be invertible cross-role edge maps on a routed token set in
which every token is routed to itself, so that the role bridges `Γ_t = T_{tQ<-tK}` exist,
and suppose some token `r` is routed as a source to every token. Then the following are
equivalent: (1) `H^{QK}_{ijr} = I` for every routed edge `j -> i`; (2) there are invertible
`C^Q_i : W^K_r -> W^Q_i` and `C^K_j : W^K_r -> W^K_j`, which may be taken to be
`C^Q_i = T_{iQ<-rK}` and `C^K_j = Γ_j^{-1} T_{jQ<-rK}`, with
`T_{iQ<-jK} = C^Q_i (C^K_j)^{-1}` for every routed edge; (3) `H^{QK}_{ijk} = I` for every
routed triangle. In that case `y_i = Σ_j α_{ij} T_{iQ<-jK} w_j` becomes ordinary scalar
attention in `W^K_r` after `w̃_j = (C^K_j)^{-1} w_j`, `ỹ_i = (C^Q_i)^{-1} y_i`. Theorem A
says the same, with (1) written out as
`T_{iQ<-jK} Γ_j^{-1} T_{jQ<-rK} T_{iQ<-rK}^{-1} = I` for every routed `j -> i`.

**Lean.** `OAG/RoleComplete.lean`:

```lean
theorem starflat_tfae (routed : ι → ι → Prop) (hself : ∀ t, routed t t) (r : ι)
    (hroot : ∀ i, routed r i) (T : ∀ i j, WK j ≃ₗ[K] WQ i) :
    List.TFAE
      [ ∀ i j, routed j i → roleHol T i j r = LinearEquiv.refl K (WQ i),
        ∃ (CQ : ∀ i, WK r ≃ₗ[K] WQ i) (CK : ∀ j, WK r ≃ₗ[K] WK j),
          ∀ i j, routed j i → T i j = (CK j).symm.trans (CQ i),
        ∀ i j k, routed j i → routed k j → routed k i →
          roleHol T i j k = LinearEquiv.refl K (WQ i) ] := by

theorem starflat_explicit (routed : ι → ι → Prop) (r : ι) (T : ∀ i j, WK j ≃ₗ[K] WQ i)
    (h1 : ∀ i j, routed j i → roleHol T i j r = LinearEquiv.refl K (WQ i))
    (i j : ι) (hji : routed j i) :
    T i j = ((T j r).trans (T j j).symm).symm.trans (T i r) := by

theorem starflat_scalar_attention (routed : ι → ι → Prop) (r : ι)
    (T : ∀ i j, WK j ≃ₗ[K] WQ i) (CQ : ∀ i, WK r ≃ₗ[K] WQ i) (CK : ∀ j, WK r ≃ₗ[K] WK j)
    (hC : ∀ i j, routed j i → T i j = (CK j).symm.trans (CQ i))
    (i : ι) (s : Finset ι) (hs : ∀ j ∈ s, routed j i) (α : ι → K) (w : ∀ j, WK j) :
    (CQ i).symm (∑ j ∈ s, α j • T i j (w j)) = ∑ j ∈ s, α j • (CK j).symm (w j) := by
```

**Differences.** The routing hypotheses match the note's. `hself : ∀ t, routed t t` is "every
token is routed to itself", and `hroot : ∀ i, routed r i` is "`r` is routed as a source to
every token" (`routed r i` means `r -> i`). Invertibility is carried by the type of `T`, but
over every ordered pair rather than only routed ones; as explained under Conventions a family
that is invertible on the routed edges only extends to all pairs under `hself` and `hroot`
(`exists_equiv_extension`).

The three conditions match. Condition (1) is `roleHol T i j r = id` for every routed
`j -> i`. Condition (2) has `CQ i : WK r ≃ WQ i`, `CK j : WK r ≃ WK j`, and
`(CK j).symm.trans (CQ i)` is `C^Q_i ∘ (C^K_j)^{-1}`, so the factorization, the domains and
the invertibility are the note's. Condition (3) quantifies over routed triangles
(`j -> i`, `k -> j`, `k -> i`). The explicit choice in (2) is `starflat_explicit`:
`(T j r).trans (T j j).symm` is `Γ_j^{-1} ∘ T_{jQ<-rK} = C^K_j`, and the right side is
`T_{iQ<-rK} ∘ (C^K_j)^{-1} = C^Q_i (C^K_j)^{-1}`; this matches the note. It needs neither
`hself` nor `hroot`, because Lean's `T` is defined on all pairs, so `T i r` and `T j j`
exist whether or not those edges are routed; in the note's setting they exist because of
the routing hypotheses.

The last statement is `starflat_scalar_attention`, for one receiver `i`, any finite set `s`
of routed sources of `i` and any weights `α j` in `K`. The weights are not required to be a
probability vector, so this is more general than the note. The note's weights `α_{ij}`
depend on the receiver; since the statement is for a fixed `i`, writing them as `α j` loses
nothing.

The note's "no reciprocity and no simple-connectivity hypothesis is used" is reflected in
the absence of such hypotheses from `starflat_tfae`.

### Corollary 3.4 (scalar loops are scalar attention), also the second half of Theorem A

**Note.** Under the hypotheses of Theorem 3.3, with nonzero fibers, the following are
equivalent: (1) `H^{QK}_{ijr}` is a scalar multiple of the identity for every routed edge
`j -> i`; (2) there are invertible `C^Q_i : W^K_r -> W^Q_i`, `C^K_j : W^K_r -> W^K_j` and
nonzero scalars `μ_ij` with `T_{iQ<-jK} = μ_ij C^Q_i (C^K_j)^{-1}` for every routed edge;
(3) `H^{QK}_{ijk}` is a scalar multiple of the identity for every routed triangle. In that
case `(C^Q_i)^{-1} y_i = Σ_j α_ij μ_ij (C^K_j)^{-1} w_j`. The test is gauge-covariant
because being scalar is preserved by conjugation (Lemma 3.2).

**Lean.** `OAG/RoleComplete.lean`:

```lean
def IsScalar (μ : Kˣ) {M : Type*} [AddCommGroup M] [Module K M] (f : M ≃ₗ[K] M) : Prop :=
  ∀ x, f x = (μ : K) • x

theorem starproj_tfae (routed : ι → ι → Prop) (hself : ∀ t, routed t t) (r : ι)
    (hroot : ∀ i, routed r i) (T : ∀ i j, WK j ≃ₗ[K] WQ i) :
    List.TFAE
      [ ∀ i j, routed j i → ∃ μ : Kˣ, IsScalar μ (roleHol T i j r),
        ∃ (μ : ι → ι → Kˣ) (CQ : ∀ i, WK r ≃ₗ[K] WQ i) (CK : ∀ j, WK r ≃ₗ[K] WK j),
          ∀ i j, routed j i → ∀ x, T i j x = (μ i j : K) • CQ i ((CK j).symm x),
        ∀ i j k, routed j i → routed k j → routed k i →
          ∃ μ : Kˣ, IsScalar μ (roleHol T i j k) ] := by

theorem starproj_scalar_attention (routed : ι → ι → Prop) (r : ι)
    (T : ∀ i j, WK j ≃ₗ[K] WQ i) (μ : ι → ι → Kˣ) (CQ : ∀ i, WK r ≃ₗ[K] WQ i)
    (CK : ∀ j, WK r ≃ₗ[K] WK j)
    (hC : ∀ i j, routed j i → ∀ x, T i j x = (μ i j : K) • CQ i ((CK j).symm x))
    (i : ι) (s : Finset ι) (hs : ∀ j ∈ s, routed j i) (α : ι → K) (w : ∀ j, WK j) :
    (CQ i).symm (∑ j ∈ s, α j • T i j (w j)) = ∑ j ∈ s, (α j * μ i j) • (CK j).symm (w j) := by
```

**Differences.** The hypotheses are those of `starflat_tfae`, with the same remark about
invertibility on every pair. The scalars are units of `K` in all three conditions. The note
says "a scalar multiple of the identity" in (1) and (3) and derives that the scalar is
nonzero from invertibility of the loop and nonzero fibers; Lean instead asks for a unit
scalar, which over a field is the same thing when the fiber is nonzero, and which avoids
the nonzero-fiber hypothesis (over a general commutative ring an invertible map `c • id`
need not have `c` a unit). The proof of (1) ⇒ (2) uses the same `C^Q_i = T_{iQ<-rK}` and
`C^K_j = Γ_j^{-1} T_{jQ<-rK}` as Theorem 3.3, with `μ_ij` chosen from (1) on routed edges
and `1` elsewhere; the explicit formula is in the proof rather than in a separate theorem.
(2) ⇒ (3) produces the scalar `μ_ij μ_jj^{-1} μ_jk μ_ik^{-1}`, as in the note's proof. The
gauge-covariance sentence is not a separate theorem; it follows from `roleHol_biGauge`.
`starproj_scalar_attention` is the last statement, with arbitrary weights in `K` as for
`starflat_scalar_attention`.

### Corollary 3.5 (positive loops are softmax attention)

**Note.** Under the hypotheses of Theorem 3.3 (every token routed to itself, a root `r`
routed to every token), every `H^{QK}_{ijr}` is a positive multiple of the identity if and
only if the factorization of Corollary 3.4 exists with every `μ_ij > 0`; with softmax
weights the layer is then softmax attention with logits `ℓ_ij + log μ_ij`. After the
corollary: on three causal tokens with every edge map `I` except `T_{3<-2} = -I`, the loop
`H^{QK}_{321} = -I` is scalar but no gauge makes the layer softmax attention with shifted
logits, because the sign of a scalar loop is gauge invariant.

**Lean.** `OAG/NormalForm.lean`, section `positive`, over a field `K` with
`[LinearOrder K] [IsStrictOrderedRing K]`:

```lean
theorem roleHol_of_smulFactor (T : ∀ i j, WK j ≃ₗ[K] WQ i) (r : ι) (μ : ι → ι → K)
    (CQ : ∀ i, WK r ≃ₗ[K] WQ i) (CK : ∀ j, WK r ≃ₗ[K] WK j) (i j k : ι)
    (hjj0 : μ j j ≠ 0) (hik0 : μ i k ≠ 0)
    (hij : ∀ x, T i j x = μ i j • CQ i ((CK j).symm x))
    (hjj : ∀ x, T j j x = μ j j • CQ j ((CK j).symm x))
    (hjk : ∀ x, T j k x = μ j k • CQ j ((CK k).symm x))
    (hik : ∀ x, T i k x = μ i k • CQ i ((CK k).symm x)) (y : WQ i) :
    roleHol T i j k y = (μ i j * μ j k / (μ j j * μ i k)) • y := by

theorem starpos_iff (routed : ι → ι → Prop) (hself : ∀ t, routed t t) (r : ι)
    (hroot : ∀ i, routed r i) (T : ∀ i j, WK j ≃ₗ[K] WQ i) :
    (∀ i j, routed j i → ∃ c : K, 0 < c ∧ ∀ y, roleHol T i j r y = c • y) ↔
      ∃ (μ : ι → ι → K) (CQ : ∀ i, WK r ≃ₗ[K] WQ i) (CK : ∀ j, WK r ≃ₗ[K] WK j),
        (∀ i j, routed j i → 0 < μ i j) ∧
          ∀ i j, routed j i → ∀ x, T i j x = μ i j • CQ i ((CK j).symm x) := by

def negEdge (M : Type*) [AddCommGroup M] [Module K M] (i j : Fin 3) : M ≃ₗ[K] M :=
  if i = 2 ∧ j = 1 then LinearEquiv.neg K else LinearEquiv.refl K M

theorem negEdge_loop (M : Type*) [AddCommGroup M] [Module K M] (y : M) :
    roleHol (WQ := fun _ => M) (WK := fun _ => M) (negEdge (K := K) M) 2 1 0 y = -y := by

theorem negEdge_not_pos (M : Type*) [AddCommGroup M] [Module K M] [Nontrivial M] :
    ¬ ∃ (μ : Fin 3 → Fin 3 → K) (CQ : Fin 3 → (M ≃ₗ[K] M)) (CK : Fin 3 → (M ≃ₗ[K] M)),
      (∀ i j, j ≤ i → 0 < μ i j) ∧
        ∀ i j, j ≤ i → ∀ x, negEdge (K := K) M i j x = μ i j • CQ i ((CK j).symm x) := by
```

**Differences.** `starpos_iff` is the equivalence of the note with the same routing
hypotheses, the same remark about invertibility on every pair as for Theorem 3.3, and the
same gauges in the forward direction (`C^Q_i = T_{iQ<-rK}`, `C^K_j = Γ_j^{-1} T_{jQ<-rK}`,
`μ_ij` the loop scalar on routed edges and `1` elsewhere). It is over any linearly ordered
field rather than `ℝ`. `roleHol_of_smulFactor` is the loop formula
`μ_ij μ_jk μ_jj^{-1} μ_ik^{-1}` used in the converse; it needs the factorization only on the
four edges of the triangle. The counterexample uses tokens `0, 1, 2` for the note's
`1, 2, 3`, any nonzero module `M` for the fiber, and the causal routing `j ≤ i`; it proves
that the loop is `-1` and that no factorization with all `μ_ij > 0` on routed edges exists.

The second sentence of the corollary and the paragraph after it are in `OAG/Softmax.lean`:

```lean
theorem softmax_layer {U : Type*} [AddCommGroup U] [Module ℝ U] (src : ι → Finset ι)
    (hne : ∀ i, (src i).Nonempty) (ℓ μ : ι → ι → ℝ) (hμ : ∀ i, ∀ j ∈ src i, 0 < μ i j)
    (T : ∀ i j, WK j ≃ₗ[ℝ] WQ i) (CQ : ∀ i, U ≃ₗ[ℝ] WQ i) (CK : ∀ j, U ≃ₗ[ℝ] WK j)
    (hT : ∀ i, ∀ j ∈ src i, ∀ x, T i j x = μ i j • CQ i ((CK j).symm x)) :
    ∃ CQ' : ∀ i, U ≃ₗ[ℝ] WQ i,
      (∀ i u, CQ' i u = (∑ k ∈ src i, softmax (src i) (ℓ i) k * μ i k) • CQ i u) ∧
      ∀ i (w : ∀ j, WK j),
        (CQ' i).symm (∑ j ∈ src i, softmax (src i) (ℓ i) j • T i j (w j)) =
          ∑ j ∈ src i, softmax (src i) (fun k => ℓ i k + Real.log (μ i k)) j •
            (CK j).symm (w j) := by

theorem positive_iff_softmax [DecidableEq ι] (src : ι → Finset ι) (hself : ∀ t, t ∈ src t) (r : ι)
    (hroot : ∀ i, r ∈ src i) (ℓ : ι → ι → ℝ) (T : ∀ i j, WK j ≃ₗ[ℝ] WQ i) :
    (∀ i, ∀ j ∈ src i, ∃ c : ℝ, 0 < c ∧ ∀ y, roleHol T i j r y = c • y) ↔
      ∃ (ℓ' : ι → ι → ℝ) (CQ : ∀ i, WK r ≃ₗ[ℝ] WQ i) (CK : ∀ j, WK r ≃ₗ[ℝ] WK j),
        ∀ i (w : ∀ j, WK j),
          (CQ i).symm (∑ j ∈ src i, softmax (src i) (ℓ i) j • T i j (w j)) =
            ∑ j ∈ src i, softmax (src i) (ℓ' i) j • (CK j).symm (w j) := by

theorem scalar_loop_biGauge {K : Type*} [CommRing K] {ι : Type*} {WQ WK : ι → Type*}
    [∀ i, AddCommGroup (WQ i)] [∀ i, Module K (WQ i)] [∀ i, AddCommGroup (WK i)]
    [∀ i, Module K (WK i)] (T : ∀ i j, WK j ≃ₗ[K] WQ i) (gQ : ∀ i, WQ i ≃ₗ[K] WQ i)
    (gK : ∀ i, WK i ≃ₗ[K] WK i) (i j k : ι) (c : K) :
    (∀ y, roleHol (biGauge T gQ gK) i j k y = c • y) ↔ ∀ y, roleHol T i j k y = c • y := by

theorem not_softmax_of_neg_loop [DecidableEq ι] (src : ι → Finset ι) (hself : ∀ t, t ∈ src t)
    (r : ι) (hroot : ∀ i, r ∈ src i) (ℓ : ι → ι → ℝ) (T : ∀ i j, WK j ≃ₗ[ℝ] WQ i) {i j : ι}
    (hj : j ∈ src i) [Nontrivial (WQ i)] (c : ℝ) (hc : c < 0)
    (h : ∀ y, roleHol T i j r y = c • y) :
    ¬ ∃ (ℓ' : ι → ι → ℝ) (CQ : ∀ i, WK r ≃ₗ[ℝ] WQ i) (CK : ∀ j, WK r ≃ₗ[ℝ] WK j),
        ∀ i (w : ∀ j, WK j),
          (CQ i).symm (∑ j ∈ src i, softmax (src i) (ℓ i) j • T i j (w j)) =
            ∑ j ∈ src i, softmax (src i) (ℓ' i) j • (CK j).symm (w j) := by

theorem negEdge_not_softmax (M : Type*) [AddCommGroup M] [Module ℝ M] [Nontrivial M]
    (ℓ : Fin 3 → Fin 3 → ℝ) :
    ¬ ∃ (ℓ' : Fin 3 → Fin 3 → ℝ) (CQ CK : Fin 3 → M ≃ₗ[ℝ] M), ∀ i (w : Fin 3 → M),
      (CQ i).symm (∑ j ∈ Iic i, softmax (Iic i) (ℓ i) j • negEdge (K := ℝ) M i j (w j)) =
        ∑ j ∈ Iic i, softmax (Iic i) (ℓ' i) j • (CK j).symm (w j) :=
```

`softmax_layer` gives the receiver gauge `Z_i C^Q_i` and the logits `ℓ_ij + log μ_ij`.
`positive_iff_softmax` joins both sentences: for softmax weights, all loops through the root
are positive multiples of the identity if and only if some gauge turns the layer into softmax
attention, for some logits. The sources of a receiver are a finite set `src i` that contains
`i` and `r`. `scalar_loop_biGauge` is the gauge invariance of the scalar, and so of its sign,
over any commutative ring. `negEdge_not_softmax` is the conclusion of the example, for all
softmax weights, all logits and all gauges. The gauges of these statements start from the root
fiber `W^K_r`. This loses nothing: gauges from any common space, as in Section 2, give gauges from
`W^K_r` with the same logits, which is

```lean
theorem softmax_common_space (src : ι → Finset ι) (r : ι) (ℓ ℓ' : ι → ι → ℝ)
    (T : ∀ i j, WK j ≃ₗ[ℝ] WQ i) {U : Type*} [AddCommGroup U] [Module ℝ U]
    (CQ : ∀ i, U ≃ₗ[ℝ] WQ i) (CK : ∀ j, U ≃ₗ[ℝ] WK j)
    (h : ∀ i (w : ∀ j, WK j), (CQ i).symm (∑ j ∈ src i, softmax (src i) (ℓ i) j • T i j (w j)) =
      ∑ j ∈ src i, softmax (src i) (ℓ' i) j • (CK j).symm (w j)) :
    ∃ (CQ' : ∀ i, WK r ≃ₗ[ℝ] WQ i) (CK' : ∀ j, WK r ≃ₗ[ℝ] WK j), ∀ i (w : ∀ j, WK j),
      (CQ' i).symm (∑ j ∈ src i, softmax (src i) (ℓ i) j • T i j (w j)) =
        ∑ j ∈ src i, softmax (src i) (ℓ' i) j • (CK' j).symm (w j) := by
```

### Proposition 3.6 (normal form)

**Note.** Under the hypotheses of Theorem 3.3, let `C^Q_i = T_{i<-r}` and
`C^K_j = Γ_j^{-1} T_{j<-r}`, and `Ĥ_ij = (C^Q_i)^{-1} H^{QK}_{ijr} C^Q_i` for every routed
edge. (1) `(C^Q_i)^{-1} T_{i<-j} C^K_j = Ĥ_ij`, and `Ĥ_ir = Ĥ_ii = I`. (2) A gauge change
`(g^Q, g^K)` replaces every `Ĥ_ij` by `g^K_r Ĥ_ij (g^K_r)^{-1}`. (3) Two edge families on the
same routing are gauge transforms of each other if and only if `Ĥ'_ij = g Ĥ_ij g^{-1}` for
one invertible `g` and every routed edge; the proof takes `g^Q_i = C'^Q_i g (C^Q_i)^{-1}`,
`g^K_j = C'^K_j g (C^K_j)^{-1}`.

**Lean.** `OAG/NormalForm.lean`, section `normalForm`, over a commutative ring:

```lean
def nfQ (T : ∀ i j, WK j ≃ₗ[K] WQ i) (r i : ι) : WK r ≃ₗ[K] WQ i := T i r

def nfK (T : ∀ i j, WK j ≃ₗ[K] WQ i) (r j : ι) : WK r ≃ₗ[K] WK j :=
  (T j r).trans (T j j).symm

def nfLoop (T : ∀ i j, WK j ≃ₗ[K] WQ i) (r i j : ι) : WK r ≃ₗ[K] WK r :=
  (nfK T r j).trans ((T i j).trans (nfQ T r i).symm)

theorem nfLoop_eq_roleHol (T : ∀ i j, WK j ≃ₗ[K] WQ i) (r i j : ι) :
    nfLoop T r i j = (T i r).trans ((roleHol T i j r).trans (T i r).symm) := by

theorem nfLoop_root (T : ∀ i j, WK j ≃ₗ[K] WQ i) (r i : ι) :
    nfLoop T r i r = LinearEquiv.refl K (WK r) := by

theorem nfLoop_self (T : ∀ i j, WK j ≃ₗ[K] WQ i) (r i : ι) :
    nfLoop T r i i = LinearEquiv.refl K (WK r) := by

theorem nf_factor (T : ∀ i j, WK j ≃ₗ[K] WQ i) (r i j : ι) :
    T i j = (nfK T r j).symm.trans ((nfLoop T r i j).trans (nfQ T r i)) := by

theorem nfQ_biGauge (T : ∀ i j, WK j ≃ₗ[K] WQ i) (gQ : ∀ i, WQ i ≃ₗ[K] WQ i)
    (gK : ∀ i, WK i ≃ₗ[K] WK i) (r i : ι) :
    nfQ (biGauge T gQ gK) r i = (gK r).symm.trans ((nfQ T r i).trans (gQ i)) := rfl

theorem nfK_biGauge (T : ∀ i j, WK j ≃ₗ[K] WQ i) (gQ : ∀ i, WQ i ≃ₗ[K] WQ i)
    (gK : ∀ i, WK i ≃ₗ[K] WK i) (r j : ι) :
    nfK (biGauge T gQ gK) r j = (gK r).symm.trans ((nfK T r j).trans (gK j)) := by

theorem nfLoop_biGauge (T : ∀ i j, WK j ≃ₗ[K] WQ i) (gQ : ∀ i, WQ i ≃ₗ[K] WQ i)
    (gK : ∀ i, WK i ≃ₗ[K] WK i) (r i j : ι) :
    nfLoop (biGauge T gQ gK) r i j = (gK r).symm.trans ((nfLoop T r i j).trans (gK r)) := by

theorem nf_complete_explicit (T T' : ∀ i j, WK j ≃ₗ[K] WQ i) (r : ι)
    (g : WK r ≃ₗ[K] WK r)
    (hg : ∀ i j, nfLoop T' r i j = g.symm.trans ((nfLoop T r i j).trans g)) (i j : ι) :
    T' i j = biGauge T (fun i => (nfQ T r i).symm.trans (g.trans (nfQ T' r i)))
      (fun j => (nfK T r j).symm.trans (g.trans (nfK T' r j))) i j := by

theorem nf_complete (T T' : ∀ i j, WK j ≃ₗ[K] WQ i) (r : ι) :
    (∃ (gQ : ∀ i, WQ i ≃ₗ[K] WQ i) (gK : ∀ i, WK i ≃ₗ[K] WK i), T' = biGauge T gQ gK) ↔
      ∃ g : WK r ≃ₗ[K] WK r,
        ∀ i j, nfLoop T' r i j = g.symm.trans ((nfLoop T r i j).trans g) := by

theorem nf_complete_routed (routed : ι → ι → Prop) (hself : ∀ t, routed t t) (r : ι)
    (hroot : ∀ i, routed r i) (T T' : ∀ i j, WK j ≃ₗ[K] WQ i) :
    (∃ (gQ : ∀ i, WQ i ≃ₗ[K] WQ i) (gK : ∀ i, WK i ≃ₗ[K] WK i),
        ∀ i j, routed j i → T' i j = biGauge T gQ gK i j) ↔
      ∃ g : WK r ≃ₗ[K] WK r,
        ∀ i j, routed j i → nfLoop T' r i j = g.symm.trans ((nfLoop T r i j).trans g) := by
```

**Differences.** Lean defines `Ĥ_ij` (`nfLoop`) as `(C^Q_i)^{-1} T_{iQ<-jK} C^K_j` and proves
it equal to the note's definition `(C^Q_i)^{-1} H^{QK}_{ijr} C^Q_i` (`nfLoop_eq_roleHol`);
the two together are part (1), and `nf_factor` is (1) solved for `T`. `nfLoop_root` and
`nfLoop_self` are `Ĥ_ir = Ĥ_ii = I`. Part (2) is `nfLoop_biGauge`; the transformation
rules of the root gauges used in the note's proof are `nfQ_biGauge` and `nfK_biGauge`.
Gauges are automorphisms of each fiber, as in `roleHol_biGauge`. Parts
(1) and (2) are stated for all pairs `i j` with no routing hypotheses, since Lean's `T` is
defined on all pairs. Part (3) is `nf_complete_routed`, with hypothesis and conclusion on
routed edges as in the note and the routing hypotheses of Theorem 3.3 (needed so that
`T_{i<-r}`, `T_{j<-r}` and `Γ_j` are among the routed edges on which the two families are
compared). `nf_complete` is the same equivalence over all pairs with equality of the
whole families, and `nf_complete_explicit` gives the note's explicit `g^Q`, `g^K`. The
paragraph after the proposition (the layer as `ỹ_i = Σ_j α_ij Ĥ_ij w̃_j`) is not stated
separately; it is `nf_factor` substituted into the layer, as in
`starflat_scalar_attention`.

### The parameter count after Proposition 3.6 (unnumbered)

**Note.** Let there be `n` tokens, fibers of dimension `d` and `E ≥ 2n + 1` routed edges. The `n`
root edges and `n` self-edges share the edge `r -> r`, so `E - 2n + 1 ≥ 2` edges are neither, and
their transported loops can be any invertible operators. Two generic operators commute together only
with the scalars, so simultaneous conjugation has generic orbits of dimension `d² - 1`, and with the
weights fixed the generic layer has `(E - 2n + 1)d² - (d² - 1) = (E - 2n)d² + 1` parameters that no
gauge change removes: this is the codimension of its gauge orbit.

**Lean.** `OAG/ParameterCount.lean`:

```lean
theorem card_freeEdges (hself : ∀ t, routed t t) (r : ι) (hroot : ∀ i, routed r i) :
    (Finset.univ.filter fun e : RoutedEdge routed => e.1.2 ≠ r ∧ e.1.2 ≠ e.1.1).card +
      2 * Fintype.card ι = Fintype.card (RoutedEdge routed) + 1 := by

theorem nfLoop_of_normalized {K W : Type*} [CommRing K] [AddCommGroup W] [Module K W]
    (H : ι → ι → (W ≃ₗ[K] W)) (r : ι) (hroot : ∀ i, H i r = LinearEquiv.refl K W)
    (hself : ∀ i, H i i = LinearEquiv.refl K W) (i j : ι) :
    nfLoop (WQ := fun _ => W) (WK := fun _ => W) H r i j = H i j :=

def conjTangent (S n : Type*) [Fintype n] :
    (S → Matrix n n ℝ) →ₗ[ℝ] Matrix n n ℝ →ₗ[ℝ] (S → Matrix n n ℝ) :=
  LinearMap.mk₂ ℝ (fun H X s => X * H s - H s * X)
    (fun H H' X => by ext1 s; simp only [Pi.add_apply, mul_add, add_mul]; abel)
    (fun c H X => by ext1 s; simp [smul_sub])
    (fun H X X' => by ext1 s; simp only [Pi.add_apply, mul_add, add_mul]; abel)
    (fun c H X => by ext1 s; simp [smul_sub])

def gaugeTangent (routed : ι → ι → Prop) {n : Type*} [Fintype n] :
    (RoutedEdge routed → Matrix n n ℝ) →ₗ[ℝ]
    ((ι → Matrix n n ℝ) × (ι → Matrix n n ℝ)) →ₗ[ℝ] (RoutedEdge routed → Matrix n n ℝ) :=
  LinearMap.mk₂ ℝ (fun T Z e => Z.1 e.1.1 * T e - T e * Z.2 e.1.2)
    (fun T T' Z => by ext1 e; simp only [Pi.add_apply, mul_add, add_mul]; abel)
    (fun c T Z => by ext1 e; simp [smul_sub])
    (fun T Z Z' => by
      ext1 e; simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, mul_add, add_mul]; abel)
    (fun c T Z => by ext1 e; simp [smul_sub])

theorem hasDerivAt_gauge {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (X Y T : A) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X) * T * NormedSpace.exp (t • -Y))
      (X * T - T * Y) 0 := by

theorem generic_commutant {S : Type*} [Finite S] [Nontrivial S] :
    Generic fun H : S → Matrix n n ℝ =>
      ∀ X : Matrix n n ℝ, (∀ s, X * H s = H s * X) ↔ ∃ c : ℝ, X = c • 1 := by

theorem generic_conj_rank {S : Type*} [Fintype S] [Nontrivial S] [Nonempty n] :
    Generic fun H : S → Matrix n n ℝ =>
      finrank ℝ (LinearMap.range (conjTangent S n H)) = Fintype.card n ^ 2 - 1 ∧
      finrank ℝ ((S → Matrix n n ℝ) ⧸ LinearMap.range (conjTangent S n H)) =
        Fintype.card S * Fintype.card n ^ 2 - (Fintype.card n ^ 2 - 1) := by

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
```

**Differences.** Generic means on an open dense set, as in the note, here of families of real
`d × d` matrices (`Generic`, below under Proposition 3.8). The codimension of the gauge orbit is that
of its tangent space, in the space of all families of edge maps. That tangent space is the range of
`gaugeTangent`, the derivative of the gauge action at the identity (`hasDerivAt_gauge`, on one
edge). `generic_layer_parameters` has the count for the edge maps on the `E` routed edges, with
`d ≥ 1`; its second clause also says that a gauge that fixes a generic layer is one common scalar.
`generic_conj_rank` is the count of the note for the transported loops alone: with
`|S| = E - 2n + 1` its codimension is `(E - 2n)d² + 1` as well. That the orbits are submanifolds
of these dimensions is not stated.

### Corollary 3.7 (classification by transported loops)

**Note.** A layer is a direct sum of layers on `U = U_1 ⊕ ... ⊕ U_m` when after a gauge change
every edge map preserves every `U_a`. Under the hypotheses of Theorem 3.3: (1) the layer is a
direct sum of layers on `U_1 ⊕ ... ⊕ U_m` if and only if
`W^K_r = U'_1 ⊕ ... ⊕ U'_m` with `dim U'_a = dim U_a` and every `U'_a` invariant under every
`Ĥ_ij`; (2) it is a direct sum of real scalar attentions if and only if the `Ĥ_ij` are
simultaneously diagonalizable over `ℝ`, and after complexifying the fibers a direct sum of
complex scalar attentions if and only if they are simultaneously diagonalizable over `ℂ`;
(3) if the `Ĥ_ij` have no common invariant subspace other than `0` and `W^K_r`, the layer is not
a direct sum of two nonzero layers.

**Lean.** `OAG/Classify.lean`. The common hypotheses are `hself : ∀ t, routed t t`,
`hroot : ∀ i, routed r i` and `T : ∀ i j, WK j ≃ₗ[K] WQ i`, over a field `K` (over `ℝ` for
`classify_real` and `classify_complex`), with no finiteness of the token set. The definitions
are above.

```lean
theorem isDirectSumOn_iff_fiberSplitting (routed : ι → ι → Prop)
    (T : ∀ i j, WK j →ₗ[K] WQ i) {U : Type*} [AddCommGroup U] [Module K U] {m : Type*}
    [DecidableEq m] (V : m → Submodule K U) (hV : DirectSum.IsInternal V) :
    IsDirectSumOn routed T V ↔
      ∃ (UQ : ∀ i, m → Submodule K (WQ i)) (UK : ∀ j, m → Submodule K (WK j)),
        IsFiberSplitting routed T UQ UK ∧ (∀ i a, Nonempty (UQ i a ≃ₗ[K] V a)) ∧
          ∀ j a, Nonempty (UK j a ≃ₗ[K] V a) := by

theorem classify {U : Type*} [AddCommGroup U] [Module K U] {m : Type*} [DecidableEq m]
    (V : m → Submodule K U) (hV : DirectSum.IsInternal V) :
    IsDirectSumOn routed (fun i j => (T i j : WK j →ₗ[K] WQ i)) V ↔
      ∃ V' : m → Submodule K (WK r), DirectSum.IsInternal V' ∧
        (∀ a, Nonempty (V' a ≃ₗ[K] V a)) ∧
          ∀ i j, routed j i → ∀ a, ∀ x ∈ V' a, nfLoop T r i j x ∈ V' a := by

theorem classify_finrank {U : Type*} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [FiniteDimensional K (WK r)] {m : Type*} [DecidableEq m] (V : m → Submodule K U)
    (hV : DirectSum.IsInternal V) :
    IsDirectSumOn routed (fun i j => (T i j : WK j →ₗ[K] WQ i)) V ↔
      ∃ V' : m → Submodule K (WK r), DirectSum.IsInternal V' ∧
        (∀ a, finrank K (V' a) = finrank K (V a)) ∧
          ∀ i j, routed j i → ∀ a, ∀ x ∈ V' a, nfLoop T r i j x ∈ V' a := by

theorem classify_scalar :
    IsScalarSum routed (fun i j => (T i j : WK j →ₗ[K] WQ i)) ↔
      LoopsDiagonalizable routed T r := by

theorem classify_real :
    IsScalarSum routed (fun i j => (T i j : WK j →ₗ[ℝ] WQ i)) ↔
      ∃ (m : ℕ) (b : Basis (Fin m) ℝ (WK r)),
        ∀ i j, routed j i → ∀ a, ∃ c : ℝ, nfLoop T r i j (b a) = c • b a :=

theorem classify_complex :
    IsScalarSum routed (complexify fun i j => (T i j : WK j →ₗ[ℝ] WQ i)) ↔
      ∃ (m : ℕ) (b : Basis (Fin m) ℂ (ℂ ⊗[ℝ] WK r)),
        ∀ i j, routed j i → ∀ a, ∃ c : ℂ,
          (nfLoop T r i j : WK r →ₗ[ℝ] WK r).baseChange ℂ (b a) = c • b a := by

theorem isSumOfTwo_iff :
    IsSumOfTwo routed (fun i j => (T i j : WK j →ₗ[K] WQ i)) ↔
      ∃ S S' : Submodule K (WK r), IsCompl S S' ∧ S ≠ ⊥ ∧ S' ≠ ⊥ ∧
        ∀ i j, routed j i →
          (∀ x ∈ S, nfLoop T r i j x ∈ S) ∧ ∀ x ∈ S', nfLoop T r i j x ∈ S' := by

theorem not_isSumOfTwo_of_irreducible
    (hirr : ∀ S : Submodule K (WK r),
      (∀ i j, routed j i → ∀ x ∈ S, nfLoop T r i j x ∈ S) → S = ⊥ ∨ S = ⊤) :
    ¬ IsSumOfTwo routed (fun i j => (T i j : WK j →ₗ[K] WQ i)) := by

theorem not_isSumOfTwo_complexify_of_irreducible
    (hirr : ∀ S : Submodule ℂ (ℂ ⊗[ℝ] WK r),
      (∀ i j, routed j i → ∀ x ∈ S, (nfLoop T r i j : WK r →ₗ[ℝ] WK r).baseChange ℂ x ∈ S) →
        S = ⊥ ∨ S = ⊤) :
    ¬ IsSumOfTwo routed (complexify fun i j => (T i j : WK j →ₗ[ℝ] WQ i)) := by
```

What the words "direct sum of scalar attentions" mean for the layer itself is

```lean
theorem isScalarSum_iff_bases (routed : ι → ι → Prop) (T : ∀ i j, WK j →ₗ[K] WQ i) :
    IsScalarSum routed T ↔
      ∃ (m : ℕ) (bQ : ∀ i, Basis (Fin m) K (WQ i)) (bK : ∀ j, Basis (Fin m) K (WK j))
        (c : ι → ι → Fin m → K),
        ∀ i j, routed j i → ∀ a, T i j (bK j a) = c i j a • bQ i a := by

theorem scalarSum_layer {routed : ι → ι → Prop} {T : ∀ i j, WK j →ₗ[K] WQ i} {m : Type*}
    [Finite m] (bQ : ∀ i, Basis m K (WQ i)) (bK : ∀ j, Basis m K (WK j)) (c : ι → ι → m → K)
    (h : ∀ i j, routed j i → ∀ a, T i j (bK j a) = c i j a • bQ i a)
    (i : ι) (s : Finset ι) (hs : ∀ j ∈ s, routed j i) (α : ι → K) (w : ∀ j, WK j) (a : m) :
    (bQ i).repr (∑ j ∈ s, α j • T i j (w j)) a =
      ∑ j ∈ s, (α j * c i j a) * (bK j).repr (w j) a := by
```

**Differences.** `classify` is part (1) with isomorphic summands in place of equal dimensions,
which also covers infinite-dimensional fibers; `classify_finrank` has the dimensions, for
finite-dimensional `U` and `W^K_r` as in the note. Part (2) is `classify_real` and
`classify_complex`: the complex layer is `complexify T`, the edge maps `T i j` extended to
`ℂ ⊗ W^K_j → ℂ ⊗ W^Q_i`, and the loops are the real loops, extended in the same way. A direct
sum of scalar attentions is a direct sum of layers on lines, `isScalarSum_iff_bases` says that
this is one basis for every fiber in which every routed edge map is diagonal, and
`scalarSum_layer` that then every coordinate of the output is scalar attention with weights
`α_ij c_ij^a`. Part (3) is `not_isSumOfTwo_of_irreducible`; `isSumOfTwo_iff` is the exact
criterion, a pair of complementary nonzero invariant subspaces, and
`not_isSumOfTwo_complexify_of_irreducible` is part (3) over `ℂ`. In `IsSumOfTwo` a layer is
nonzero when one of its fibers is nonzero. With a root, self-edges and invertible edge maps this is
the note's notion, a direct sum of layers on `U_1 ⊕ U_2` with `U_1` and `U_2` nonzero:

```lean
theorem isSumOfTwo_iff_directSum :
    IsSumOfTwo routed (fun i j => (T i j : WK j →ₗ[K] WQ i)) ↔
      ∃ V : Fin 2 → Submodule K (WK r), (∀ a, V a ≠ ⊥) ∧
        IsDirectSumOn routed (fun i j => (T i j : WK j →ₗ[K] WQ i)) V := by
```

On fibers of dimension at least two a direct sum of scalar
attentions is a direct sum of two nonzero layers (`IsScalarSum.isSumOfTwo`).

### The paragraph after Corollary 3.7: two loops with a commutator, and a Jordan block

**Note.** If `Av = av` and `Bv = bv` with `v ≠ 0` then `(AB - BA)v = 0`, so
`det(AB - BA) = 0`; hence two `2 × 2` transported loops whose commutator has nonzero
determinant have no common eigenvector even over `ℂ`, and on a two-dimensional fiber the layer
does not split at all. A single loop `(1 1; 0 1)` preserves a line that has no invariant
complement, so the layer does not split either.

**Lean.** `OAG/ThreeHead.lean`:

```lean
theorem det_commutator_eq_zero {F n : Type*} [Field F] [Fintype n] [DecidableEq n]
    (A B : Matrix n n F) (v : n → F) (hv : v ≠ 0) (a b : F)
    (hA : A *ᵥ v = a • v) (hB : B *ᵥ v = b • v) : (A * B - B * A).det = 0 := by

theorem no_common_eigenvector {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) (h : (A * B - B * A).det ≠ 0) :
    ¬ ∃ (v : n → ℂ) (a b : ℂ), v ≠ 0 ∧
      A.map ((↑) : ℝ → ℂ) *ᵥ v = a • v ∧ B.map ((↑) : ℝ → ℂ) *ᵥ v = b • v := by
```

**Differences.** Both are for square matrices of any size, not only `2 × 2` (the argument
does not use the size). The real-to-complex step is through `Matrix.map` with the
coercion `ℝ → ℂ`.

The rest of the paragraph is in `OAG/Classify.lean` and `OAG/TwoHeadGeneral.lean`:

```lean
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

theorem not_isSumOfTwo_of_unipotent {K : Type*} [Field K] {WQ WK : ι → Type*}
    [∀ i, AddCommGroup (WQ i)] [∀ i, Module K (WQ i)] [∀ i, AddCommGroup (WK i)]
    [∀ i, Module K (WK i)] (T : ∀ i j, WK j ≃ₗ[K] WQ i) (h2 : finrank K (WK r) = 2)
    {i j : ι} (hji : routed j i) (a : K) (N : WK r →ₗ[K] WK r) (hN : N ≠ 0)
    (hN2 : N ∘ₗ N = 0) (hloop : ∀ x, nfLoop T r i j x = a • x + N x) :
    ¬ IsSumOfTwo routed (fun i j => (T i j : WK j →ₗ[K] WQ i)) := by

theorem not_isSumOfTwo_complexify_of_unipotent {WQ WK : ι → Type*}
    [∀ i, AddCommGroup (WQ i)] [∀ i, Module ℝ (WQ i)] [∀ i, AddCommGroup (WK i)]
    [∀ i, Module ℝ (WK i)] (T : ∀ i j, WK j ≃ₗ[ℝ] WQ i) (h2 : finrank ℝ (WK r) = 2)
    {i j : ι} (hji : routed j i) (a : ℝ) (N : WK r →ₗ[ℝ] WK r) (hN : N ≠ 0)
    (hN2 : N ∘ₗ N = 0) (hloop : ∀ x, nfLoop T r i j x = a • x + N x) :
    ¬ IsSumOfTwo routed (complexify fun i j => (T i j : WK j →ₗ[ℝ] WQ i)) := by
```

```lean
noncomputable def EJ (i j : Fin 3) : Matrix (Fin 2) (Fin 2) ℝ :=
  if i = 2 ∧ j = 1 then 1 + (1 : ℝ) • Nm else 1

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
```

`not_split_of_det`: on a two-dimensional fiber, two loops whose commutator has nonzero
determinant exclude every splitting, over `ℝ` and over `ℂ`. `not_isSumOfTwo_of_unipotent` is the
other example, for any loop `a + N` with `N ≠ 0`, `N² = 0`, and `jordan_block` is the loop
`(1 1; 0 1)` of the note on three causal tokens, with its invariant line. `matLoop EJ 0 i j` is
the transported loop of that family.

### Proposition 3.8 (heads that fill the model width)

**Note.** Let `W` have dimension `d` and head `h` have weights `α^h_ij` and value-output
map `M_h = O_h P_h` with `P_h : W -> ℝ^{d_h}`, `O_h : ℝ^{d_h} -> W`, `d_1 + ... + d_H = d`.
Then `E_{i<-j} = Σ_h α^h_ij M_h = O D_ij P` with `O`, `P` square and
`D_ij = diag(α^1_ij I_{d_1}, ..., α^H_ij I_{d_H})`. If `O` and `P` are invertible (which
holds as soon as one edge map is), the gauge `C^Q_i = O`, `C^K_j = P^{-1}` turns every edge
map into `D_ij`, a direct sum of `H` scalar attentions. When the edge maps are invertible
and the weights positive, `P Ĥ_ij P^{-1}` is diagonal with positive entries
`α^h_ij α^h_jr / (α^h_jj α^h_ir)`.

**Lean.** `OAG/HeadWidth.lean`, over `ℝ`, `n` any finite index type:

```lean
theorem headWidth_gauge (O P : (Matrix n n ℝ)ˣ) (e : n → ℝ) :
    ((O⁻¹ : (Matrix n n ℝ)ˣ) : Matrix n n ℝ) *
        ((O : Matrix n n ℝ) * diagonal e * (P : Matrix n n ℝ)) *
        ((P⁻¹ : (Matrix n n ℝ)ˣ) : Matrix n n ℝ) = diagonal e := by

theorem headWidth_transported {ι : Type*} (O P : (Matrix n n ℝ)ˣ) (d : ι → ι → n → ℝ)
    (hd : ∀ i j k, 0 < d i j k) (E : ι → ι → Matrix n n ℝ)
    (hE : ∀ i j, E i j = (O : Matrix n n ℝ) * diagonal (d i j) * (P : Matrix n n ℝ))
    (i j r : ι) :
    (P : Matrix n n ℝ) * ((E i r)⁻¹ * E i j * (E j j)⁻¹ * E j r) *
        ((P⁻¹ : (Matrix n n ℝ)ˣ) : Matrix n n ℝ) =
        diagonal (fun k => d i j k * d j r k / (d j j k * d i r k)) ∧
      ∀ k, 0 < d i j k * d j r k / (d j j k * d i r k) := by

theorem headWidth_loop {ι : Type*} (O P : (Matrix n n ℝ)ˣ) (d : ι → ι → n → ℝ)
    (hd : ∀ i j k, 0 < d i j k) (E : ι → ι → Matrix n n ℝ)
    (hE : ∀ i j, E i j = (O : Matrix n n ℝ) * diagonal (d i j) * (P : Matrix n n ℝ))
    (i j r : ι) :
    E i j * (E j j)⁻¹ * E j r * (E i r)⁻¹ =
        (O : Matrix n n ℝ) * diagonal (fun k => d i j k * d j r k / (d j j k * d i r k)) *
          ((O⁻¹ : (Matrix n n ℝ)ˣ) : Matrix n n ℝ) ∧
      ∀ k, 0 < d i j k * d j r k / (d j j k * d i r k) := by
```

`OAG/HeadSum.lean` (namespace `OAG.HeadSum`) has the proposition in the form of the note, for
heads given by their maps `O_h`, `P_h`, over any field `K`, any finite family of heads `N` and
any spaces `H h` for the `ℝ^{d_h}`. The hypotheses `hd` are `d_1 + ... + d_N = d`.

```lean
def catO (O : ∀ h, H h →ₗ[K] W) : (∀ h, H h) →ₗ[K] W := ∑ h, O h ∘ₗ LinearMap.proj h

def catP (P : ∀ h, W →ₗ[K] H h) : W →ₗ[K] ∀ h, H h := LinearMap.pi P

def blockD (a : N → K) : (∀ h, H h) →ₗ[K] ∀ h, H h :=
  LinearMap.pi fun h => a h • LinearMap.proj h

def edge (α : N → ι → ι → K) (O : ∀ h, H h →ₗ[K] W) (P : ∀ h, W →ₗ[K] H h) (i j : ι) :
    W →ₗ[K] W := ∑ h, α h i j • (O h ∘ₗ P h)

theorem edge_factor (α : N → ι → ι → K) (O : ∀ h, H h →ₗ[K] W) (P : ∀ h, W →ₗ[K] H h)
    (i j : ι) : edge α O P i j = catO O ∘ₗ blockD (fun h => α h i j) ∘ₗ catP P := by

theorem bijective_of_edge [FiniteDimensional K W] [∀ h, FiniteDimensional K (H h)]
    (hd : ∑ h, finrank K (H h) = finrank K W) (α : N → ι → ι → K) (O : ∀ h, H h →ₗ[K] W)
    (P : ∀ h, W →ₗ[K] H h) {i j : ι} (hE : Function.Bijective (edge α O P i j)) :
    Function.Bijective (catO O) ∧ Function.Bijective (catP P) := by

theorem headSum_directSum [FiniteDimensional K W] [∀ h, FiniteDimensional K (H h)]
    (hd : ∑ h, finrank K (H h) = finrank K W) (α : N → ι → ι → K) (O : ∀ h, H h →ₗ[K] W)
    (P : ∀ h, W →ₗ[K] H h) (hE : ∃ i j, Function.Bijective (edge α O P i j))
    (routed : ι → ι → Prop) :
    (∃ (CQ CK : (∀ h, H h) ≃ₗ[K] W), (CQ : (∀ h, H h) →ₗ[K] W) = catO O ∧
        (CK.symm : W →ₗ[K] ∀ h, H h) = catP P ∧
        ∀ i j x h, CQ.symm (edge α O P i j (CK x)) h = α h i j • x h) ∧
      IsDirectSumOn routed (edge α O P) (headSummand K H) ∧ IsScalarSum routed (edge α O P) := by

theorem headSum_layer {CQ CK : (∀ h, H h) ≃ₗ[K] W} {E : ι → ι → W →ₗ[K] W}
    {α : N → ι → ι → K} (h : ∀ i j x h, CQ.symm (E i j (CK x)) h = α h i j • x h)
    (i : ι) (s : Finset ι) (w : ι → W) (k : N) :
    CQ.symm (∑ j ∈ s, E i j (w j)) k = ∑ j ∈ s, α k i j • CK.symm (w j) k := by

theorem headSum_real {N : ℕ} (d : Fin N → ℕ) (hd : ∑ h, d h = finrank ℝ W)
    (α : Fin N → ι → ι → ℝ) (O : ∀ h, (Fin (d h) → ℝ) →ₗ[ℝ] W)
    (P : ∀ h, W →ₗ[ℝ] (Fin (d h) → ℝ)) (hE : ∃ i j, Function.Bijective (edge α O P i j))
    (routed : ι → ι → Prop) :
    (∃ (CQ CK : (∀ h, Fin (d h) → ℝ) ≃ₗ[ℝ] W),
        (CQ : (∀ h, Fin (d h) → ℝ) →ₗ[ℝ] W) = catO O ∧
        (CK.symm : W →ₗ[ℝ] ∀ h, Fin (d h) → ℝ) = catP P ∧
        ∀ i j x h, CQ.symm (edge α O P i j (CK x)) h = α h i j • x h) ∧
      IsDirectSumOn routed (edge α O P) (headSummand ℝ fun h => Fin (d h) → ℝ) ∧
      IsScalarSum routed (edge α O P) :=

theorem headSum_loops (hd : ∑ h, finrank ℝ (H h) = finrank ℝ W) (α : N → ι → ι → ℝ)
    (O : ∀ h, H h →ₗ[ℝ] W) (P : ∀ h, W →ₗ[ℝ] H h) (routed : ι → ι → Prop)
    (hself : ∀ t, routed t t) (r : ι) (hroot : ∀ i, routed r i)
    (hα : ∀ h i j, routed j i → 0 < α h i j) (T : ι → ι → W ≃ₗ[ℝ] W)
    (hT : ∀ i j, routed j i → (T i j : W →ₗ[ℝ] W) = edge α O P i j) :
    ∃ CK : (∀ h, H h) ≃ₗ[ℝ] W, (CK.symm : W →ₗ[ℝ] ∀ h, H h) = catP P ∧
      (∀ i j, routed j i → ∀ x h,
        CK.symm (nfLoop (WQ := fun _ => W) (WK := fun _ => W) T r i j (CK x)) h =
          (α h i j * α h j r / (α h j j * α h i r)) • x h) ∧
      (∀ i j, routed j i → ∀ h, 0 < α h i j * α h j r / (α h j j * α h i r)) ∧
      ∃ (m : ℕ) (b : Basis (Fin m) ℝ W), ∀ i j, routed j i → ∀ a, ∃ c : ℝ, 0 < c ∧
        nfLoop (WQ := fun _ => W) (WK := fun _ => W) T r i j (b a) = c • b a := by
```

The paragraph after the proposition, on the ranks of the head maps:

```lean
theorem finrank_le_sum_rank [FiniteDimensional K W] (α : N → ι → ι → K) (M : N → W →ₗ[K] W)
    {i j : ι} (hE : Function.Bijective (∑ h, α h i j • M h : W →ₗ[K] W)) :
    finrank K W ≤ ∑ h, finrank K (LinearMap.range (M h)) := by

theorem isScalarSum_of_sum_rank [FiniteDimensional K W] (α : N → ι → ι → K) (M : N → W →ₗ[K] W)
    (hr : ∑ h, finrank K (LinearMap.range (M h)) = finrank K W)
    (hE : ∃ i j, Function.Bijective (∑ h, α h i j • M h : W →ₗ[K] W)) (routed : ι → ι → Prop) :
    IsScalarSum routed fun i j => ∑ h, α h i j • M h := by

theorem lt_sum_rank_of_not_isScalarSum [FiniteDimensional K W] (α : N → ι → ι → K)
    (M : N → W →ₗ[K] W) (hE : ∃ i j, Function.Bijective (∑ h, α h i j • M h : W →ₗ[K] W))
    (routed : ι → ι → Prop) (hn : ¬ IsScalarSum routed fun i j => ∑ h, α h i j • M h) :
    finrank K W < ∑ h, finrank K (LinearMap.range (M h)) := by
```

**Differences.** `edge_factor` is the block factorization `Σ_h α^h_ij O_h P_h = O D_ij P`, with
`O = catO O`, `P = catP P` and `D_ij = blockD`. `bijective_of_edge` is "`O` and `P` are
invertible as soon as one edge map is". `headSum_directSum` is the conclusion: in the gauge
`C^Q_i = O`, `C^K_j = P^{-1}` the edge maps are `D_ij`, and the layer is a direct sum of layers
on the head spaces, `headSummand K H h` being the copy of `H h` in the product; each of them is
scalar attention with the weights of head `h` (`headSum_layer`), so the layer is also a direct
sum of scalar attentions on lines. `headSum_real` is the case `H h = ℝ^{d_h}`. `headSum_loops`
is the last sentence, for weights that are positive on the routed edges: `P Ĥ_ij P^{-1}` is
multiplication by `α^h_ij α^h_jr / (α^h_jj α^h_ir) > 0` on head `h`, and one basis of `W`
diagonalizes all loops with positive eigenvalues. It asks for a family `T` of isomorphisms that
agrees with the edge maps on the routed edges, which exists when these are invertible. The
theorems of `OAG/HeadWidth.lean` are the same facts for matrices `E_ij = O D_ij P` with `O`,
`P` invertible and any positive diagonal `D_ij`.

`lt_sum_rank_of_not_isScalarSum` is the sentence that a layer with an invertible edge map is more
than a direct sum of scalar attentions only when `Σ_h rank M_h > d`.

### The paragraphs after Proposition 3.8: two heads, three tokens, and the loop `I + 5N`

**Note.** When the edge maps are invertible and the fiber has dimension at least two, the loops
of two heads always have a common invariant subspace over `ℂ`: with `E = aM_1 + bM_2` one of
the edge maps, `b ≠ 0`, and `A = E^{-1}M_1`, `E^{-1}M_2 = b^{-1}(I - aA)`, so every transported
loop is a polynomial in `A`. Three causal tokens are not enough either, since `2 → 3` is the
only edge that is neither a root edge nor a self-edge. In both cases the layer is a direct sum
of complex scalar attentions when `A`, respectively the single loop, is diagonalizable over
`ℂ`, which holds for generic full-width head maps. Without that it need not split: a uniform
head with `M_1 = I` and a previous-token head with `M_2 = N = (0 1; 0 0)` have six invertible
edge maps and the loop `I + 5N` on `2 → 3`, which has an invariant line and no invariant
complement.

**Lean.** `OAG/TwoHeadGeneral.lean` (namespace `OAG.TwoHeadGeneral`). In the two-head
statements the hypotheses are `hself`, `hroot`, a family `T i j : W ≃ₗ[K] W` and `hT : ∀ i j,
routed j i → T i j = a i j • M₁ + b i j • M₂`, over a field `K` or over `ℝ`.

```lean
theorem twoHead_span {i₀ j₀ : ι} (h₀ : routed j₀ i₀) (hb : b i₀ j₀ ≠ 0) :
    ((T i₀ j₀).symm : W →ₗ[K] W) ∘ₗ M₂ =
        (b i₀ j₀)⁻¹ • ((1 : Module.End K W) - a i₀ j₀ • ((T i₀ j₀).symm : W →ₗ[K] W) ∘ₗ M₁) ∧
      ∀ i j, routed j i → ((T i₀ j₀).symm : W →ₗ[K] W) ∘ₗ (T i j : W →ₗ[K] W) ∈
        Submodule.span K {(1 : Module.End K W), ((T i₀ j₀).symm : W →ₗ[K] W) ∘ₗ M₁} := by

theorem twoHead_adjoin [FiniteDimensional K W] :
    ∃ A : Module.End K W, (A = ((T r r).symm : W →ₗ[K] W) ∘ₗ M₁ ∨
        A = ((T r r).symm : W →ₗ[K] W) ∘ₗ M₂) ∧
      ∀ i j, routed j i →
        (nfLoop (WQ := fun _ => W) (WK := fun _ => W) T r i j : W →ₗ[K] W) ∈
          Algebra.adjoin K {A} := by

theorem twoHead_commute [FiniteDimensional K W] {i j i' j' : ι} (h : routed j i)
    (h' : routed j' i') (w : W) :
    nfLoop (WQ := fun _ => W) (WK := fun _ => W) T r i j
        (nfLoop (WQ := fun _ => W) (WK := fun _ => W) T r i' j' w) =
      nfLoop (WQ := fun _ => W) (WK := fun _ => W) T r i' j'
        (nfLoop (WQ := fun _ => W) (WK := fun _ => W) T r i j w) := by

theorem twoHead_eigenvector [Nontrivial W] :
    ∃ v : ℂ ⊗[ℝ] W, v ≠ 0 ∧ ∀ i j, routed j i → ∃ c : ℂ,
      (nfLoop (WQ := fun _ => W) (WK := fun _ => W) T r i j : W →ₗ[ℝ] W).baseChange ℂ v =
        c • v := by

theorem twoHead_invariant (h2 : 2 ≤ finrank ℝ W) :
    ∃ S : Submodule ℂ (ℂ ⊗[ℝ] W), S ≠ ⊥ ∧ S ≠ ⊤ ∧ ∀ i j, routed j i → ∀ x ∈ S,
      (nfLoop (WQ := fun _ => W) (WK := fun _ => W) T r i j : W →ₗ[ℝ] W).baseChange ℂ x ∈
        S := by

theorem twoHead_scalarSum_complex {i₀ j₀ : ι} (h₀ : routed j₀ i₀) (hb : b i₀ j₀ ≠ 0)
    (hA : ∃ (m : ℕ) (e : Basis (Fin m) ℂ (ℂ ⊗[ℝ] W)), ∀ k, ∃ c : ℂ,
      (((T i₀ j₀).symm : W →ₗ[ℝ] W) ∘ₗ M₁).baseChange ℂ (e k) = c • e k) :
    IsScalarSum (WQ := fun _ => ℂ ⊗[ℝ] W) (WK := fun _ => ℂ ⊗[ℝ] W) routed
      (complexify (WQ := fun _ => W) (WK := fun _ => W) fun i j => (T i j : W →ₗ[ℝ] W)) := by

theorem threeToken_eigenvector {n : ℕ} [NeZero n] (hn : n ≤ 3) {WQ WK : Fin n → Type*}
    [∀ i, AddCommGroup (WQ i)] [∀ i, Module ℝ (WQ i)] [∀ i, AddCommGroup (WK i)]
    [∀ i, Module ℝ (WK i)] [FiniteDimensional ℝ (WK 0)] [Nontrivial (WK 0)]
    (T : ∀ i j, WK j ≃ₗ[ℝ] WQ i) :
    ∃ v : ℂ ⊗[ℝ] WK 0, v ≠ 0 ∧ ∀ i j, j ≤ i → ∃ c : ℂ,
      (nfLoop T 0 i j : WK 0 →ₗ[ℝ] WK 0).baseChange ℂ v = c • v := by

theorem threeToken_scalarSum_complex {WQ WK : Fin 3 → Type*} [∀ i, AddCommGroup (WQ i)]
    [∀ i, Module ℝ (WQ i)] [∀ i, AddCommGroup (WK i)] [∀ i, Module ℝ (WK i)]
    (T : ∀ i j, WK j ≃ₗ[ℝ] WQ i) :
    IsScalarSum (fun j i => j ≤ i) (complexify fun i j => (T i j : WK j →ₗ[ℝ] WQ i)) ↔
      ∃ (m : ℕ) (e : Basis (Fin m) ℂ (ℂ ⊗[ℝ] WK 0)), ∀ k, ∃ c : ℂ,
        (nfLoop T 0 2 1 : WK 0 →ₗ[ℝ] WK 0).baseChange ℂ (e k) = c • e k := by

noncomputable def EN (i j : Fin 3) : Matrix (Fin 2) (Fin 2) ℝ :=
  TwoHead.wUni i j • 1 + TwoHead.wPrev i j • Nm

theorem uniform_nilpotent :
    (∀ i j : Fin 3, j ≤ i → (EN i j).det ≠ 0) ∧ matLoop EN 0 2 1 = 1 + (5 : ℝ) • Nm ∧
      (∀ i j : Fin 3, j ≤ i → ∀ x ∈ ℝ ∙ (![1, 0] : Fin 2 → ℝ),
        matLoop EN 0 i j *ᵥ x ∈ ℝ ∙ (![1, 0] : Fin 2 → ℝ)) ∧
      ¬ IsSumOfTwo (fun j i => j ≤ i) (matEdge EN) ∧
      ¬ IsSumOfTwo (fun j i => j ≤ i) (complexify (matEdge EN)) ∧
      ¬ IsScalarSum (fun j i => j ≤ i) (matEdge EN) ∧
      ¬ IsScalarSum (fun j i => j ≤ i) (complexify (matEdge EN)) := by
```

`OAG/Generic.lean`, for "generic full-width head maps":

```lean
def Generic (P : X → Prop) : Prop := ∃ U : Set X, IsOpen U ∧ Dense U ∧ ∀ x ∈ U, P x

def headEdge {H n ι : Type*} [Fintype H] (α : H → ι → ι → ℝ) (M : H → Matrix n n ℝ)
    (i j : ι) : Matrix n n ℝ := ∑ h, α h i j • M h

def CDiag (A : Matrix n n ℝ) : Prop :=
  ∃ (m : ℕ) (e : Basis (Fin m) ℂ (n → ℂ)) (μ : Fin m → ℂ), ∀ k, cMat A *ᵥ e k = μ k • e k

theorem generic_twoHead [Finite ι] {routed : ι → ι → Prop} (α : Fin 2 → ι → ι → ℝ)
    (hα : ∀ i j, routed j i → ∃ h, α h i j ≠ 0) :
    Generic fun M : Fin 2 → Matrix n n ℝ => (∀ h, (M h).det ≠ 0) ∧
      (∀ i j, routed j i → (headEdge α M i j).det ≠ 0) ∧
      (∀ i j, routed j i → CDiag ((headEdge α M i j)⁻¹ * M 0)) ∧
      IsScalarSum routed (complexify (matEdge (headEdge α M))) := by

theorem generic_threeToken (α : H → Fin 3 → Fin 3 → ℝ) (hα : ∀ i j, j ≤ i → ∃ h, α h i j ≠ 0) :
    Generic fun M : H → Matrix n n ℝ => (∀ h, (M h).det ≠ 0) ∧
      (∀ i j, j ≤ i → (headEdge α M i j).det ≠ 0) ∧ CDiag (matLoop (headEdge α M) 0 2 1) ∧
      IsScalarSum (fun j i => j ≤ i) (complexify (matEdge (headEdge α M))) := by
```

**Differences.** The two-head statements hold for any routing with self-edges and a root and
for any scalars `a`, `b`, not only weights. `twoHead_adjoin` takes `E = T r r`, and `A = E^{-1}M_1`
or `E^{-1}M_2` according to which coefficient is nonzero. `threeToken_eigenvector` covers one, two
and three causal tokens, and `threeToken_scalarSum_complex` is an equivalence. "Generic" is an
open dense set in the space of all families of real `d × d` head maps, for fixed weights that do
not all vanish on any routed edge; on this set the head maps and the edge maps are invertible
as well. `EN` uses the weights of Example 3.9, and `uniform_nilpotent` excludes splittings over
`ℝ` and over `ℂ`.

### Example 3.9 (multi-head mixtures)

**Note.** All on causal tokens with the first token as root. *Heads of rank one*: on `ℝ²`,
`M_1 = diag(1,0)` with uniform weights and `M_2 = diag(0,1)` with weights `(3/4, 1/4)` at token 2
and `(1/6, 2/3, 1/6)` at token 3; the loop on `2 → 3` is `diag(1,12)`, not one scalar attention
but a direct sum of two. *Two heads of full width*: three tokens, a uniform head with `M_1 = I`
and a previous-token head (the first token attending to itself) with `M_2 = Ω`, the rotation by a
right angle; `E_{1<-1} = I+Ω`, `E_{2<-1} = I/2 + Ω`, `E_{2<-2} = I/2`, `E_{3<-1} = I/3`,
`E_{3<-2} = I/3 + Ω`, `E_{3<-3} = I/3`, and the loop on `2 → 3` is `-5I + 5Ω`. The layer is not
scalar attention for any weights and gauges; it is complex scalar attention on `ℂ ≅ ℝ²` with the
complex loop `-5 + 5i`; it is not a direct sum of real scalar attentions; and all of this
persists for weights near these.

**Lean.** `OAG/TwoHead.lean` (tokens `0, 1, 2` are the note's `1, 2, 3`):

```lean
theorem E_00 : E 0 0 = !![1, -1; 1, 1] := by
theorem E_10 : E 1 0 = !![1/2, -1; 1, 1/2] := by
theorem E_11 : E 1 1 = !![1/2, 0; 0, 1/2] := by
theorem E_20 : E 2 0 = !![1/3, 0; 0, 1/3] := by
theorem E_21 : E 2 1 = !![1/3, -1; 1, 1/3] := by
theorem E_22 : E 2 2 = !![1/3, 0; 0, 1/3] := by

theorem loop_value : E 2 1 * (E 1 1)⁻¹ * E 1 0 * (E 2 0)⁻¹ = !![-5, -5; 5, -5] := by

theorem loop_not_scalar : ∀ c : ℝ, (!![-5, -5; 5, -5] : Matrix (Fin 2) (Fin 2) ℝ) ≠ c • 1 := by

theorem not_scalar_attention :
    ¬ ∃ (β : Fin 3 → Fin 3 → ℝ) (CQ CK : Fin 3 → (Matrix (Fin 2) (Fin 2) ℝ)ˣ),
      ∀ i j : Fin 3, j ≤ i → β i j ≠ 0 ∧ E i j = β i j • ((CQ i).val * ((CK j)⁻¹).val) := by
```

`OAG/TwoHeadSplit.lean`, heads of rank one (namespace `OAG.RankOne`):

```lean
noncomputable def wSecond : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 3/4, 1/4, 0; 1/6, 2/3, 1/6]

noncomputable def E (i j : Fin 3) : Matrix (Fin 2) (Fin 2) ℝ :=
  TwoHead.wUni i j • !![1, 0; 0, 0] + wSecond i j • !![0, 0; 0, 1]

theorem E_eq (i j : Fin 3) : E i j = diagonal ![TwoHead.wUni i j, wSecond i j] := by

theorem rows : (∀ i, ∑ j, TwoHead.wUni i j = 1) ∧ ∀ i, ∑ j, wSecond i j = 1 := by

theorem loop_value : matLoop E 0 2 1 = diagonal ![1, 12] := by

theorem not_scalar_attention :
    ¬ ∃ (β : Fin 3 → Fin 3 → ℝ) (CQ CK : Fin 3 → (Matrix (Fin 2) (Fin 2) ℝ)ˣ),
      ∀ i j, causal j i → E i j = β i j • ((CQ i).val * ((CK j)⁻¹).val) := by

theorem directSum :
    IsDirectSumOn causal (matEdge E) (fun a : Fin 2 => ℝ ∙ Pi.basisFun ℝ (Fin 2) a) ∧
      IsScalarSum causal (matEdge E) ∧
      ∀ i j (x : Fin 2 → ℝ),
        E i j *ᵥ x = ![TwoHead.wUni i j * x 0, wSecond i j * x 1] := by
```

`OAG/TwoHeadSplit.lean`, two heads of full width (namespace `OAG.TwoHead`; `causal j i` is
`j ≤ i`):

```lean
theorem matLoop_value : matLoop E 0 2 1 = !![-5, -5; 5, -5] := by

theorem fullWidth_not_split :
    ¬ IsSumOfTwo causal (matEdge E) ∧ ¬ IsScalarSum causal (matEdge E) ∧
      ¬ ∃ (β : Fin 3 → Fin 3 → ℝ) (CQ CK : Fin 3 → (Matrix (Fin 2) (Fin 2) ℝ)ˣ),
        ∀ i j, causal j i → E i j = β i j • ((CQ i).val * ((CK j)⁻¹).val) := by

noncomputable def edgeW (w : Fin 2 → Fin 3 → Fin 3 → ℝ) (i j : Fin 3) :
    Matrix (Fin 2) (Fin 2) ℝ := w 0 i j • 1 + w 1 i j • Jm

noncomputable def w₀ : Fin 2 → Fin 3 → Fin 3 → ℝ := ![wUni, wPrev]

theorem layer_complex (w : Fin 2 → Fin 3 → Fin 3 → ℝ) (i : Fin 3) (z : Fin 3 → ℂ) :
    ∑ j, edgeW w i j *ᵥ cEquiv (z j) =
      cEquiv (∑ j, ((w 0 i j : ℂ) + w 1 i j * Complex.I) * z j) := by

theorem loop_complex (z : ℂ) :
    matLoop E 0 2 1 *ᵥ cEquiv z = cEquiv ((-5 + 5 * Complex.I) * z) := by

theorem fullWidth_complex (w : Fin 2 → Fin 3 → Fin 3 → ℝ) :
    IsScalarSum causal (complexify (matEdge (edgeW w))) := by

theorem fullWidth_nearby :
    ∀ᶠ w in nhds w₀, (∀ i j, causal j i → (edgeW w i j).det ≠ 0) ∧
      ¬ IsSumOfTwo causal (matEdge (edgeW w)) ∧ ¬ IsScalarSum causal (matEdge (edgeW w)) ∧
      ¬ ∃ (β : Fin 3 → Fin 3 → ℝ) (CQ CK : Fin 3 → (Matrix (Fin 2) (Fin 2) ℝ)ˣ),
        ∀ i j, causal j i → edgeW w i j = β i j • ((CQ i).val * ((CK j)⁻¹).val) := by

theorem fullWidth_positive_weights :
    ∃ w : Fin 2 → Fin 3 → Fin 3 → ℝ, (∀ h i j, causal j i → 0 < w h i j) ∧
      (∀ h i j, ¬ causal j i → w h i j = 0) ∧ (∀ h i, ∑ j, w h i j = 1) ∧
      (∀ i j, causal j i → (edgeW w i j).det ≠ 0) ∧
      ¬ IsSumOfTwo causal (matEdge (edgeW w)) ∧ ¬ IsScalarSum causal (matEdge (edgeW w)) ∧
      ¬ ∃ (β : Fin 3 → Fin 3 → ℝ) (CQ CK : Fin 3 → (Matrix (Fin 2) (Fin 2) ℝ)ˣ),
        ∀ i j, causal j i → edgeW w i j = β i j • ((CQ i).val * ((CK j)⁻¹).val) := by
```

**Differences.** For the second instance the matrices of `OAG/TwoHead.lean` match the note's
after the index shift: with `Jm = [[0,-1],[1,0]]`, `E 0 0 = I + J`, `E 1 0 = I/2 + J`, `E 1 1 =
I/2`, `E 2 0 = I/3`, `E 2 1 = I/3 + J`, `E 2 2 = I/3`, and `wUni`, `wPrev` are the uniform and
previous-token heads with the first token attending to itself. The loop in `loop_value` is the
note's loop with the same factors in the same order, and `!![-5, -5; 5, -5]` is `-5I + 5J`.
`not_scalar_attention` states the note's conclusion directly, without going through Corollary
3.4 (which is `starproj_tfae`): there are no nonzero scalar weights `β_{ij}` and invertible
`C^Q_i`, `C^K_j` with `E_{i<-j} = β_{ij} C^Q_i (C^K_j)^{-1}` on every causal edge `j ≤ i`, with
real `β` and real invertible `C^Q`, `C^K`, over fibers `ℝ²`, as in the note. The proof compares
the `(2,1)` entry `5/6` of `E_{3<-2} E_{2<-1}` with the diagonal matrix `E_{3<-1}` and uses
only the four edges of the loop. The gauges are `2 × 2` invertible matrices, i.e. the note's
`C^Q_i : W^K_r -> W^Q_i` with all fibers equal to `ℝ²`.

`matLoop E 0 2 1 = E_{31}^{-1} E_{32} E_{22}^{-1} E_{21}` is the transported loop `Ĥ_32`; it
equals the role-complete loop here because `E_{31}` is a multiple of the identity. In the first
instance the weights of the first token, which the note does not give, are the row `(1)`;
`directSum` states the splitting on the two coordinate axes and the weights of the two
summands. For the second, `layer_complex` says that under `ℂ ≅ ℝ²` the layer with any weights
is multiplication by `α¹_ij + α²_ij i`, `loop_complex` that the loop is `-5 + 5i`, and
`fullWidth_complex` that the complexified layer is a direct sum of complex scalar attentions,
for all weights. `fullWidth_not_split` and `fullWidth_nearby` say more than the note: the layer
is not a direct sum of any two nonzero layers over `ℝ`. "Near" is a neighborhood in the space
of all `2 × 3 × 3` arrays of real numbers, and `fullWidth_positive_weights` gives weights with
every routed entry positive and rows that sum to one.

### Example 3.10 (three heads on four tokens)

**Note.** Four causal tokens, `E_{i<-j} = (1/i) I + p_ij Ω + f_ij D` with
`Ω = [[0,-1],[1,0]]`, `D = diag(1,2)`, `p_ij = 1` when `j = i - 1` or `i = j = 1`,
`f_ij = 1` when `j = 1`. All ten edge maps are invertible; `Ĥ_32`, `Ĥ_42`, `Ĥ_43` are the
stated matrices; the pairwise commutator determinants are `-74689/396900`,
`-308587/56700`, `-68/225`; no two share an eigenvector even over `ℂ`; so by
Corollary 3.7 the layer is not a direct sum of real or complex scalar attentions, nor of any two
smaller layers, in any gauge, and the same holds for nearby weights.

**Lean.** `OAG/ThreeHead.lean` (tokens `0, 1, 2, 3` for the note's `1, 2, 3, 4`):

```lean
noncomputable def E (i j : Fin 4) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / ((i : ℝ) + 1)) • 1 + p i j • Om + f i j • Dm

theorem det_E :
    (E 0 0).det = 7 ∧ (E 1 0).det = 19/4 ∧ (E 1 1).det = 1/4 ∧ (E 2 0).det = 28/9 ∧
      (E 2 1).det = 10/9 ∧ (E 2 2).det = 1/9 ∧ (E 3 0).det = 45/16 ∧ (E 3 1).det = 1/16 ∧
      (E 3 2).det = 17/16 ∧ (E 3 3).det = 1/16 := by

theorem det_E_ne_zero : ∀ i j : Fin 4, j ≤ i → (E i j).det ≠ 0 := by

noncomputable def Hh (i j : Fin 4) : Matrix (Fin 2) (Fin 2) ℝ :=
  (E i 0)⁻¹ * E i j * (E j j)⁻¹ * E j 0

theorem Hh_21 : Hh 2 1 = !![-3/4, -17/4; 11/7, -1/7] := by
theorem Hh_31 : Hh 3 1 = !![3/5, -2/5; 2/9, 5/9] := by
theorem Hh_32 : Hh 3 2 = !![4/5, -28/5; 16/9, 7/9] := by

theorem det_comm_Hh :
    (Hh 2 1 * Hh 3 1 - Hh 3 1 * Hh 2 1).det = -74689/396900 ∧
      (Hh 2 1 * Hh 3 2 - Hh 3 2 * Hh 2 1).det = -308587/56700 ∧
      (Hh 3 1 * Hh 3 2 - Hh 3 2 * Hh 3 1).det = -68/225 := by

theorem no_common_eigenvector_Hh :
    (¬ ∃ (v : Fin 2 → ℂ) (a b : ℂ), v ≠ 0 ∧
      (Hh 2 1).map ((↑) : ℝ → ℂ) *ᵥ v = a • v ∧ (Hh 3 1).map ((↑) : ℝ → ℂ) *ᵥ v = b • v) ∧
    (¬ ∃ (v : Fin 2 → ℂ) (a b : ℂ), v ≠ 0 ∧
      (Hh 2 1).map ((↑) : ℝ → ℂ) *ᵥ v = a • v ∧ (Hh 3 2).map ((↑) : ℝ → ℂ) *ᵥ v = b • v) ∧
    (¬ ∃ (v : Fin 2 → ℂ) (a b : ℂ), v ≠ 0 ∧
      (Hh 3 1).map ((↑) : ℝ → ℂ) *ᵥ v = a • v ∧ (Hh 3 2).map ((↑) : ℝ → ℂ) *ᵥ v = b • v) := by
```

with `Om = !![0, -1; 1, 0]`, `Dm = !![1, 0; 0, 2]`,
`p i j = if j.val + 1 = i.val ∨ (i = 0 ∧ j = 0) then 1 else 0`,
`f _ j = if j = 0 then 1 else 0`, and the ten entry lemmas `E_00` … `E_33` giving the
matrices.

`OAG/ThreeHeadSplit.lean`:

```lean
theorem Hh_eq_nfLoop :
    (∃ T : Fin 4 → Fin 4 → (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ), ∀ i j, causal j i →
      (T i j : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) = toLin' (E i j)) ∧
    ∀ T : Fin 4 → Fin 4 → (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ),
      (∀ i j, causal j i → (T i j : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) = toLin' (E i j)) →
        ∀ i j, causal j i →
          (nfLoop (WQ := fun _ => Fin 2 → ℝ) (WK := fun _ => Fin 2 → ℝ) T 0 i j :
            (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) = toLin' (Hh i j) :=

theorem threeHead_not_split :
    (∀ S : Submodule ℂ (Fin 2 → ℂ), (∀ i j, causal j i → ∀ x ∈ S,
      (Hh i j).map ((↑) : ℝ → ℂ) *ᵥ x ∈ S) → S = ⊥ ∨ S = ⊤) ∧
      ¬ IsSumOfTwo causal (matEdge E) ∧ ¬ IsSumOfTwo causal (complexify (matEdge E)) ∧
      ¬ IsScalarSum causal (matEdge E) ∧ ¬ IsScalarSum causal (complexify (matEdge E)) :=

noncomputable def edgeW (w : Fin 3 → Fin 4 → Fin 4 → ℝ) (i j : Fin 4) :
    Matrix (Fin 2) (Fin 2) ℝ := w 0 i j • 1 + w 1 i j • Om + w 2 i j • Dm

noncomputable def w₀ : Fin 3 → Fin 4 → Fin 4 → ℝ := ![fun i _ => 1 / ((i : ℝ) + 1), p, f]

theorem threeHead_nearby :
    ∀ᶠ w in nhds w₀, (∀ i j, causal j i → (edgeW w i j).det ≠ 0) ∧
      (∀ a b : Fin 4 × Fin 4, a ∈ [(2, 1), (3, 1), (3, 2)] → b ∈ [(2, 1), (3, 1), (3, 2)] →
        a ≠ b → ¬ ∃ (v : Fin 2 → ℂ) (s t : ℂ), v ≠ 0 ∧
          (matLoop (edgeW w) 0 a.1 a.2).map ((↑) : ℝ → ℂ) *ᵥ v = s • v ∧
          (matLoop (edgeW w) 0 b.1 b.2).map ((↑) : ℝ → ℂ) *ᵥ v = t • v) ∧
      ¬ IsSumOfTwo causal (matEdge (edgeW w)) ∧
      ¬ IsSumOfTwo causal (complexify (matEdge (edgeW w))) ∧
      ¬ IsScalarSum causal (matEdge (edgeW w)) ∧
      ¬ IsScalarSum causal (complexify (matEdge (edgeW w))) := by
```

**Differences.** Indices are shifted by one: `Hh 2 1`, `Hh 3 1`, `Hh 3 2` are the note's
`Ĥ_32`, `Ĥ_42`, `Ĥ_43`. `Hh` is written directly as `E_{i1}^{-1} E_ij E_jj^{-1} E_j1`, and
`Hh_eq_nfLoop` proves that these matrices are the transported root loops of Proposition 3.6.
All computations are kernel-checked with `norm_num`, over `ℝ`; no `native_decide`.
`threeHead_not_split` is the conclusion, over `ℝ` and over `ℂ`; a gauge change is part of the
definitions of `IsSumOfTwo` and `IsScalarSum`. `threeHead_nearby` is the last clause, on a
neighborhood of the weights in the space of all `3 × 4 × 4` arrays of real numbers, which
includes softmax weights close to the given ones; it also keeps the invertibility of the ten
edge maps and the statement on common eigenvectors.

### Remark 3.11

**Note.** Under full causal self-attention the first token can serve as the root. The notions
classified in Corollary 3.7 are defined without reference to a root, so its conclusions do not
depend on which root is used, although the transported loops themselves do.

**Lean.** `OAG/Classify.lean`:

```lean
theorem classify_root_indep (r' : ι) (hself : ∀ t, routed t t) (hroot : ∀ i, routed r i)
    (hroot' : ∀ i, routed r' i) {U : Type*} [AddCommGroup U] [Module K U] {m : Type*}
    [DecidableEq m] (V : m → Submodule K U) (hV : DirectSum.IsInternal V) :
    (∃ V' : m → Submodule K (WK r), DirectSum.IsInternal V' ∧
        (∀ a, Nonempty (V' a ≃ₗ[K] V a)) ∧
          ∀ i j, routed j i → ∀ a, ∀ x ∈ V' a, nfLoop T r i j x ∈ V' a) ↔
      ∃ V' : m → Submodule K (WK r'), DirectSum.IsInternal V' ∧
        (∀ a, Nonempty (V' a ≃ₗ[K] V a)) ∧
          ∀ i j, routed j i → ∀ a, ∀ x ∈ V' a, nfLoop T r' i j x ∈ V' a := by
```

```lean
theorem loopsDiagonalizable_root_indep (r' : ι) (hroot' : ∀ i, routed r' i) :
    LoopsDiagonalizable routed T r ↔ LoopsDiagonalizable routed T r' := by
```

`OAG/GaugedLayer.lean`, the last clause:

```lean
noncomputable def twoRoots (i j : Fin 2) : ℝ ≃ₗ[ℝ] ℝ :=
  if i = 1 ∧ j = 0 then LinearEquiv.smulOfNeZero ℝ ℝ 2 two_ne_zero else LinearEquiv.refl ℝ ℝ

theorem nfLoop_root_dep :
    (∀ x, nfLoop (WQ := fun _ => ℝ) (WK := fun _ => ℝ) twoRoots 0 0 1 x = 2 * x) ∧
      ∀ x, nfLoop (WQ := fun _ => ℝ) (WK := fun _ => ℝ) twoRoots 1 0 1 x = x :=
```

**Differences.** `classify_root_indep` is for part (1) of Corollary 3.7 and
`loopsDiagonalizable_root_indep` for part (2). For part (3) the property `IsSumOfTwo` does not
mention a root, and `isSumOfTwo_iff` holds for every root. In `nfLoop_root_dep` both of two tokens
are roots, and the loop on one edge is `2` for the first and `1` for the second. The sentence on
attention sinks is discussion.

### Proposition 3.12 (leading role-complete curvature)

**Note.** Let `X`, `Y` be real vector spaces and `W` finite-dimensional real. Suppose `T_{i<-j}
= T_ε(x_i, y_j)` for a family `T_ε(x, y) ∈ GL(W)` with `log T_ε(x, y) = ε² (b(x, y) + p^Q(x) +
p^K(y)) + O(ε⁴)`, `b : X × Y -> gl(W)` bilinear and `p^Q`, `p^K` arbitrary. Then `log
H^{QK}_{ijk} = ε² b(x_i - x_j, y_j - y_k) + O(ε⁴)`. Equivalently, with `Θ_ijk = (x_i - x_j) ⊗
(y_j - y_k)` and `b̂` the linear map induced by `b`, `log H^{QK}_{ijk} = ε² b̂(Θ_ijk) + O(ε⁴)`,
and every component of `Θ_ijk` in `ker b̂` is invisible at this order. After the proof: a
leading term that is a multiple of the identity is invisible to the projective question, and
the leading invisible space is `b̂^{-1}(ℝI) = ker(Π₀ ∘ b̂)` with `Π₀(Z) = Z - (tr Z / dim W)
I`.

**Lean.** `OAG/Leading.lean`:

```lean
theorem role_leading {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (b : X →ₗ[ℝ] Y →ₗ[ℝ] A) (T : X → Y → ℝ → A) (hT : ∀ x y, Exp2 (T x y) (b x y))
    (x_i x_j : X) (y_j y_k : Y) :
    Exp2 (fun ε => T x_i y_j ε * Ring.inverse (T x_j y_j ε) * T x_j y_k ε *
        Ring.inverse (T x_i y_k ε)) (b (x_i - x_j) (y_j - y_k)) := by

theorem exp_expansion (b : A) (c : ℝ → A) (hc : c =O[𝓝 0] fun _ : ℝ => (1 : ℝ)) :
    Exp2 (fun ε => NormedSpace.exp ((ε ^ 2) • b + (ε ^ 4) • c ε)) b := by
```

`OAG/LeadingLog.lean`, with `p^Q`, `p^K` and the logarithm:

```lean
noncomputable def logOne : A → A :=
  (hasStrictFDerivAt_exp_equiv (A := A)).localInverse exp _ 0

theorem exp_logOne : ∀ᶠ h in 𝓝 (1 : A), exp (logOne h) = h := by

theorem logOne_exp : ∀ᶠ m in 𝓝 (0 : A), logOne (exp m) = m :=

theorem logOne_unique {H M : ℝ → A} (hM : Tendsto M (𝓝 0) (𝓝 0))
    (h : ∀ᶠ ε in 𝓝 0, exp (M ε) = H ε) : ∀ᶠ ε in 𝓝 0, M ε = logOne (H ε) := by

theorem exp2_iff_logOne {f : ℝ → A} (hf : Tendsto f (𝓝 0) (𝓝 1)) (a : A) :
    (fun ε : ℝ => logOne (f ε) - (ε ^ 2) • a) =O[𝓝 0] (fun ε => ε ^ 4) ↔ Exp2 f a := by

theorem role_leading_pq (b : X →ₗ[ℝ] Y →ₗ[ℝ] A) (pQ : X → A) (pK : Y → A) (T : X → Y → ℝ → A)
    (hT : ∀ x y, Exp2 (T x y) (b x y + pQ x + pK y)) (x_i x_j : X) (y_j y_k : Y) :
    Exp2 (fun ε => T x_i y_j ε * Ring.inverse (T x_j y_j ε) * T x_j y_k ε *
        Ring.inverse (T x_i y_k ε)) (b (x_i - x_j) (y_j - y_k)) := by

theorem role_leading_log (b : X →ₗ[ℝ] Y →ₗ[ℝ] A) (pQ : X → A) (pK : Y → A) (T : X → Y → ℝ → A)
    (h1 : ∀ x y, Tendsto (T x y) (𝓝 0) (𝓝 1))
    (hT : ∀ x y, (fun ε : ℝ => logOne (T x y ε) - (ε ^ 2) • (b x y + pQ x + pK y))
      =O[𝓝 0] fun ε => ε ^ 4) (x_i x_j : X) (y_j y_k : Y) :
    Tendsto (fun ε => T x_i y_j ε * Ring.inverse (T x_j y_j ε) * T x_j y_k ε *
        Ring.inverse (T x_i y_k ε)) (𝓝 0) (𝓝 1) ∧
      (fun ε : ℝ => logOne (T x_i y_j ε * Ring.inverse (T x_j y_j ε) * T x_j y_k ε *
        Ring.inverse (T x_i y_k ε)) - (ε ^ 2) • b (x_i - x_j) (y_j - y_k))
        =O[𝓝 0] fun ε => ε ^ 4 := by

theorem role_leading_exp (b : X →ₗ[ℝ] Y →ₗ[ℝ] A) (pQ : X → A) (pK : Y → A) (L : X → Y → ℝ → A)
    (hL : ∀ x y, (fun ε : ℝ => L x y ε - (ε ^ 2) • (b x y + pQ x + pK y))
      =O[𝓝 0] fun ε => ε ^ 4) (x_i x_j : X) (y_j y_k : Y) :
    ∃ M : ℝ → A, (∀ᶠ ε in 𝓝 0, exp (M ε) = exp (L x_i y_j ε) *
        Ring.inverse (exp (L x_j y_j ε)) * exp (L x_j y_k ε) *
        Ring.inverse (exp (L x_i y_k ε))) ∧
      (fun ε : ℝ => M ε - (ε ^ 2) • b (x_i - x_j) (y_j - y_k)) =O[𝓝 0] fun ε => ε ^ 4 := by

theorem leading_tensor (b : X →ₗ[ℝ] Y →ₗ[ℝ] A) (x_i x_j : X) (y_j y_k : Y) :
    TensorProduct.lift b ((x_i - x_j) ⊗ₜ[ℝ] (y_j - y_k)) = b (x_i - x_j) (y_j - y_k) ∧
      ∀ θ θ' : TensorProduct ℝ X Y, (x_i - x_j) ⊗ₜ[ℝ] (y_j - y_k) = θ + θ' →
        θ' ∈ LinearMap.ker (TensorProduct.lift b) →
          b (x_i - x_j) (y_j - y_k) = TensorProduct.lift b θ := by
```

`OAG/Scores.lean`, the projective leading term:

```lean
noncomputable def proj0 : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ where
  toFun Z := Z - ((Fintype.card n : ℝ)⁻¹ * Z.trace) • 1
  map_add' Y Z := by rw [trace_add, mul_add, add_smul]; abel
  map_smul' c Z := by
    rw [trace_smul, smul_eq_mul, RingHom.id_apply, smul_sub, smul_smul]; ring_nf

theorem ker_proj0_comp [Nonempty n] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : V →ₗ[ℝ] Matrix n n ℝ) :
    LinearMap.ker (proj0 ∘ₗ b) = (Submodule.span ℝ {(1 : Matrix n n ℝ)}).comap b := by
```

**Differences.** `role_leading_log` is the proposition as stated. `logOne` is the logarithm near
the identity: the local inverse of `exp` at `0` that the inverse function theorem gives in any
complete normed real algebra. `exp_logOne`, `logOne_exp` and `logOne_unique` say that it is the
logarithm, and `exp2_iff_logOne` that for families tending to the identity
`log T_ε = ε² a + O(ε⁴)` and `T_ε = I + ε² a + O(ε⁴)` are equivalent, which the note states in
Section 7. The hypothesis that `T_ε(x, y)` tends to the identity is explicit in Lean; in the note
it is part of the meaning of the logarithm as `ε -> 0`. `role_leading_exp` says the same without
a logarithm, for `T_ε = exp(L_ε)`. The statement on `ker b̂` is the second part of
`leading_tensor`: dropping a component of `Θ_ijk` in `ker b̂` does not change the leading term.
`role_leading_pq` is the product form with `p^Q` and `p^K`, and `role_leading` its case
`p^Q = p^K = 0`.

In more detail, `role_leading` is the product form that Section 7 of the note describes. Its
hypothesis is `T_ε(x, y) = 1 + ε² b(x, y) + O(ε⁴)` for every pair (`Exp2`), and its
conclusion is that the product `T(x_i, y_j) Γ_j^{-1} T(x_j, y_k) T(x_i, y_k)^{-1}`, with
`Γ_j = T(x_j, y_j)`, is `1 + ε² b(x_i - x_j, y_j - y_k) + O(ε⁴)`. The factors are the
note's `H^{QK}_{ijk}` in the note's order. The algebra `A` is any complete normed
ℝ-algebra (`NormedRing`, `NormedAlgebra ℝ A`, `CompleteSpace A`), for example `End(W)` with
any submultiplicative norm, which is more general than `gl(W)` for finite-dimensional `W`.
`b` is bilinear as a curried linear map `X →ₗ Y →ₗ A`. The big-O is as `ε -> 0` in `ℝ`, in
the norm of `A`, with constants that may depend on the pair `(x, y)`; only four pairs are
used.

Inverses are `Ring.inverse`, which is the true inverse when the argument is a unit and `0`
otherwise. Lean does not assume `T_ε(x, y) ∈ GL(W)`; near `ε = 0` every `T_ε` is a unit
anyway because it tends to `1`, and `Exp2` is a statement about a neighbourhood of `0`, so
this is a harmless generalization rather than a gap.

### Example 3.13 (the Albert carrier: the leading curvature sees one channel)

**Note.** For the compact polar factor on the traceless Albert module `X = Y = V ≅ 𝟐𝟔`, the
small-loop law of [FitchPairChannels] gives `b(u, v) = ½[L_u, L_v]`, antisymmetric, so
`b̂` factors through `Λ²V` and `log H^{QK}_{ijk} = ½ ε² β(Θ_ijk) + O(ε⁴)` with
`β(u ∧ v) = [L_u, L_v]`. Under `F_4`, `Λ²V = 𝟓𝟐 ⊕ 𝟐𝟕𝟑`, and `β` is an isomorphism on the
`𝟓𝟐` and zero on the `𝟐𝟕𝟑` [FitchPairChannels]; so the leading compact curvature sees
exactly the `𝟓𝟐` component and annihilates the `𝟐𝟕𝟑`, and `𝟐𝟕𝟑 = ker β`. (Section 6 adds
that `𝟓𝟐 ≅ 𝔣₄` is the derivation algebra.)

**Lean.** `OAG/Albert.lean`:

```lean
theorem sc_comm : ∀ i j k : Fin 27, sc i j k = sc j i k := by native_decide

theorem sc_unit : ∀ j k : Fin 27, sc 0 j k + sc 1 j k + sc 2 j k = if j = k then 1 else 0 := by

theorem Lmat_mulVec (u x : Fin 27 → ℚ) : (Lmat u).mulVec x = jmul u x := by

theorem rank_beta : betaMat.rank = 52 := by

theorem ker_beta :
    Module.finrank ℚ (LinearMap.ker betaMat.transpose.mulVecLin) = 273 ∧
      Module.finrank ℚ (LinearMap.range betaMat.transpose.mulVecLin) = 52 := by
```

`OAG/AlbertDer.lean`:

```lean
theorem jordan_basis (a b c : Fin 27) : jordanLin a b c = 0 := by

theorem beta_der (p : Pair) : betaRow betaMat p ∈ derSub := by
```

`OAG/AlbertDerDim.lean`:

```lean
noncomputable def betaSpan : (Pair → ℚ) →ₗ[ℚ] Matrix (Fin 27) (Fin 27) ℚ :=
  vecEquiv.symm.toLinearMap ∘ₗ betaMat.transpose.mulVecLin

theorem finrank_der : finrank ℚ derSub = 52 ∧ LinearMap.range betaSpan = derSub := by
```

`OAG/AlbertFromOctonions.lean` defines the Cayley–Dickson algebras `CD k` over `ℚ` with
`(a, b)(c, d) = (ac - d̄ b, da + b c̄)` and `conj (a, b) = (ā, -b)`, the octonions
`Oct := CD 3`, Hermitian matrices `[[d₀, a₂, ā₁], [ā₂, d₁, a₀], [a₁, ā₀, d₂]]` with product
`(XY + YX)/2` (`h3Mul`), and the 27 coordinates `(d₀, d₁, d₂, a₀, a₁, a₂)` (`h3Coord`,
`h3Basis`). Its theorems:

```lean
theorem oct_alternative : ∀ i j k : Fin 8,
    (∀ c, oCoord (oAdd (oAssoc (oUnit i) (oUnit j) (oUnit k))
      (oAssoc (oUnit j) (oUnit i) (oUnit k))) c = 0) ∧
    (∀ c, oCoord (oAdd (oAssoc (oUnit i) (oUnit j) (oUnit k))
      (oAssoc (oUnit i) (oUnit k) (oUnit j))) c = 0) := by

theorem oct_not_assoc : ∃ i j k : Fin 8, ∃ c, oCoord (oAssoc (oUnit i) (oUnit j) (oUnit k)) c ≠ 0 :=

theorem sc_eq_H3 : ∀ i j k : Fin 27, sc i j k = h3Coord (h3Mul (h3Basis i) (h3Basis j)) k := by

theorem jmul_basis (i j : Fin 27) :
    jmul (Pi.single i 1) (Pi.single j 1) = h3Coord (h3Mul (h3Basis i) (h3Basis j)) := by
```

`OAG/AlbertNorm.lean`, on the octonions and on `vbasis`, without `native_decide`:

```lean
def oNorm (x : Oct) : ℚ := ∑ i, oCoord x i ^ 2

theorem oct_norm (x : Oct) :
    oMul x (oConj x) = oReal (oNorm x) ∧ oMul (oConj x) x = oReal (oNorm x) := by

theorem oct_norm_mul (x y : Oct) : oNorm (oMul x y) = oNorm x * oNorm y := by

theorem oct_no_zero_divisors {x y : Oct} (h : oMul x y = oZero) : x = oZero ∨ y = oZero := by

def tr27 : (Fin 27 → ℚ) →ₗ[ℚ] ℚ :=
  (LinearMap.proj 0 : (Fin 27 → ℚ) →ₗ[ℚ] ℚ) + (LinearMap.proj 1 : (Fin 27 → ℚ) →ₗ[ℚ] ℚ) +
    (LinearMap.proj 2 : (Fin 27 → ℚ) →ₗ[ℚ] ℚ)

theorem vbasis_traceless :
    LinearIndependent ℚ vbasis ∧ Submodule.span ℚ (Set.range vbasis) = LinearMap.ker tr27 := by
```

**Differences.** What Lean proves, all over `ℚ` on the parsed table: the table is the
structure-constant table of `H₃(𝕆)` as defined in `AlbertFromOctonions.lean` (`sc_eq_H3`),
where `𝕆` is three Cayley–Dickson doublings of `ℚ` (checked to be alternative and not
associative); the table is commutative (`sc_comm`) with unit `b_0 + b_1 + b_2` (`sc_unit`),
so `b_0, b_1, b_2` are the diagonal matrix units `d_0, d_1, d_2`; it satisfies the
linearized Jordan identity `[L_a, L_{b∘c}] + [L_b, L_{c∘a}] + [L_c, L_{a∘b}] = 0` on all
basis triples (`jordan_basis`), which by trilinearity and characteristic 0 is the Jordan
identity, though that implication is not itself a Lean theorem; the linear map
`Λ²V -> End J`, `c ↦ Σ_{a<b} c_{ab} [L_{v_a}, L_{v_b}]`, has rank 52 and a kernel of
dimension 273 on the 325-dimensional domain (`rank_beta`, `ker_beta`; `betaMat.transpose
.mulVecLin` is that map); and every `[L_{v_a}, L_{v_b}]` is a derivation (`beta_der`), so
the image of `β` is a 52-dimensional space of derivations; and `finrank_der` says that the
derivation algebra of the table (`derSub`, the matrices satisfying the derivation identity
on basis vectors, which by bilinearity is `Der J`) has dimension exactly 52 and equals the
image of `β`.

What Example 3.13 uses and Lean does not prove, or proves only up to a definition the reader
must check:

1. That the table is the Albert algebra. `sc_eq_H3` reduces this to reading the
   definitions in `AlbertFromOctonions.lean` against the textbook construction. The octonions
   are the division algebra and not the split one, by `oct_norm` (the norm is the sum of the
   eight squares) and `oct_no_zero_divisors`; so `H₃` is the algebra whose automorphism group is
   the compact `F_4` the note uses, which is cited.
2. That `Λ²V` has the basis `v_a ∧ v_b`, `a < b`. `vbasis` is a basis of the trace-zero vectors by
   `vbasis_traceless`, and `Pair` indexes the pairs `a < b`; the exterior square itself is not
   constructed.
3. The `F_4`-module statements: that `Λ²V = 𝟓𝟐 ⊕ 𝟐𝟕𝟑` with both summands irreducible, that
   `ker β` is the `𝟐𝟕𝟑` (this needs `β` to be `F_4`-equivariant and the decomposition; Lean
   gives only `dim ker β = 273`), and that `β` is an isomorphism on the `𝟓𝟐`. Lean's rank
   statement is consistent with these and implies that `β` is injective on any complement
   of its kernel, but there is no `F_4` action in the Lean files. These rest on
   [FitchPairChannels].
4. `Der J ≅ 𝔣₄`, the Lie algebra of `F_4 = Aut J`. The dimension count `dim Der J = 52`
   and the equality of `Der J` with the image of `β` are `finrank_der`; the identification
   of `Der J` with the Lie algebra of the compact group `F_4` is cited.
5. The small-loop law `b(u, v) = ½[L_u, L_v]` for the compact polar factor, and the even
   Cartan parity used in Remark 3.14; both rest on [FitchPairChannels].
6. The field: the note's algebra is real, Lean's is rational. Rank and kernel dimension of a
   rational matrix are the same over `ℝ`, which is standard but not stated in Lean.

The dimensions 52 and 273 have a second proof that uses no `native_decide`, on models built
from the octonions instead of this table: `finrank_f4` (`WeightFourDatum/Derivations.lean`),
`D2_surjective` and `finrank_W273` (`WeightFourDatum/TwoFields.lean`), `not_assoc`
(`WeightFourDatum/Octonions.lean`) and `four_rows_occur` (`EiconalAlgebra/AlbertModel.lean`) in
the project `lean/` of the repository `lean-proofs`. That project is separate and nothing here imports it.

### Remark 3.14 (scores at leading order)

**Note.** Fix an inner product on `W`, of dimension `d`, and let `H = I + ε² Z_2 + O(ε⁴)`. The
identity score `c(H) = ½‖I - H‖_F²` satisfies `c(H) = ½ ε⁴ ‖Z_2‖_F² + O(ε⁶)`. The projective
score `q(H) = ‖Π₀(H)‖_F² / (2‖H‖_F²)` is defined for invertible `H`, vanishes exactly when `H`
is a scalar, is unchanged by nonzero scalar multiples and by orthogonal conjugation, and
satisfies `q(H) = (ε⁴/2d) ‖Π₀(Z_2)‖_F² + O(ε⁶)`. If `Z_2 = 0`, respectively `Π₀(Z_2) = 0`, the
scores are `O(ε⁸)`. For `d ≥ 2` neither is invariant under all of `GL(W)`, and no continuous
score that vanishes exactly on the scalars can be: a continuous function that is invariant
under conjugation is constant on the closure of each conjugacy class, and conjugating `(1 t; 0
1)` by `diag(s,1)` and letting `s -> 0` approaches `I`. A measured distance from the scalars is
covariant only under the gauges that preserve the inner product up to a factor.

**Lean.** `OAG/Leading.lean`:

```lean
theorem quartic_score {H : ℝ → A} {Z : A} (hH : Exp2 H Z) :
    (fun ε : ℝ => ‖1 - H ε‖ ^ 2 - ε ^ 4 * ‖Z‖ ^ 2) =O[𝓝 0] fun ε => ε ^ 6 := by
```

`OAG/Scores.lean`, for real matrices with the Frobenius norm:

```lean
theorem frobenius_sq (M : Matrix n n ℝ) : ‖M‖ ^ 2 = (Mᵀ * M).trace := by

noncomputable def idScore (H : Matrix n n ℝ) : ℝ := ‖1 - H‖ ^ 2 / 2

noncomputable def projScore (H : Matrix n n ℝ) : ℝ := ‖proj0 H‖ ^ 2 / (2 * ‖H‖ ^ 2)

theorem idScore_leading (hH : Exp2 H Z) :
    (fun ε : ℝ => idScore (H ε) - 1 / 2 * ε ^ 4 * ‖Z‖ ^ 2) =O[𝓝 0] fun ε => ε ^ 6 := by

theorem idScore_eight (hH : Exp2 H 0) :
    (fun ε : ℝ => idScore (H ε)) =O[𝓝 0] fun ε => ε ^ 8 := by

theorem projScore_eq_zero_iff [Nonempty n] {H : Matrix n n ℝ} (hH : IsUnit H) :
    projScore H = 0 ↔ ∃ c : ℝ, H = c • 1 := by

theorem projScore_smul (H : Matrix n n ℝ) {c : ℝ} (hc : c ≠ 0) :
    projScore (c • H) = projScore H := by

theorem score_orthogonal {U : Matrix n n ℝ} (hU : U ∈ orthogonalGroup n ℝ) (H : Matrix n n ℝ) :
    projScore (U * H * Uᵀ) = projScore H ∧ idScore (U * H * Uᵀ) = idScore H := by

theorem projScore_leading [Nonempty n] (hH : Exp2 H Z) :
    (fun ε : ℝ => projScore (H ε) - ε ^ 4 / (2 * Fintype.card n) * ‖proj0 Z‖ ^ 2)
      =O[𝓝 0] fun ε => ε ^ 6 := by

theorem projScore_eight [Nonempty n] (hH : Exp2 H Z) (hZ : proj0 Z = 0) :
    (fun ε : ℝ => projScore (H ε)) =O[𝓝 0] fun ε => ε ^ 8 := by

theorem invariant_closure {f : Matrix n n ℝ → ℝ} (hf : Continuous f)
    (hinv : ∀ (g : (Matrix n n ℝ)ˣ) H, f (g * H * (g⁻¹ : (Matrix n n ℝ)ˣ)) = f H)
    (H X : Matrix n n ℝ)
    (hX : X ∈ closure {Y | ∃ g : (Matrix n n ℝ)ˣ, Y = g * H * (g⁻¹ : (Matrix n n ℝ)ˣ)}) :
    f X = f H := by

theorem dil_conj {i j : n} (hij : i ≠ j) (s : ℝ) (hs : s ≠ 0) (t : ℝ) :
    (dil i s hs : Matrix n n ℝ) * shear i j t * ((dil i s hs)⁻¹ : (Matrix n n ℝ)ˣ) =
      shear i j (s * t) := by

theorem invariant_shear {f : Matrix n n ℝ → ℝ} (hf : ContinuousOn f {H | IsUnit H})
    (hinv : ∀ (g : (Matrix n n ℝ)ˣ) H, IsUnit H →
      f (g * H * (g⁻¹ : (Matrix n n ℝ)ˣ)) = f H) {i j : n} (hij : i ≠ j) (t : ℝ) :
    f (shear i j t) = f 1 := by

theorem no_invariant_score (hd : 2 ≤ Fintype.card n) :
    ¬ ∃ f : Matrix n n ℝ → ℝ, ContinuousOn f {H | IsUnit H} ∧
      (∀ (g : (Matrix n n ℝ)ˣ) H, IsUnit H → f (g * H * (g⁻¹ : (Matrix n n ℝ)ˣ)) = f H) ∧
      ∀ H, IsUnit H → (f H = 0 ↔ ∃ c : ℝ, H = c • 1) := by

theorem scores_not_invariant (hd : 2 ≤ Fintype.card n) :
    (¬ ∀ (g : (Matrix n n ℝ)ˣ) (H : Matrix n n ℝ), IsUnit H →
      idScore (n := n) (g * H * (g⁻¹ : (Matrix n n ℝ)ˣ)) = idScore H) ∧
    ¬ ∀ (g : (Matrix n n ℝ)ˣ) (H : Matrix n n ℝ), IsUnit H →
      projScore (n := n) (g * H * (g⁻¹ : (Matrix n n ℝ)ˣ)) = projScore H := by
```

**Differences.** The inner product on `W` is fixed by an orthonormal basis, so operators are
matrices over a finite index type `n` and `d = card n`. `quartic_score` is the identity-score
law for the norm of any complete normed real algebra. `idScore_eight` has the hypothesis `H = I
+ O(ε⁴)`, which is `Exp2 H 0`. `no_invariant_score` is stated for functions that are continuous
and invariant on the invertible matrices only, which is more than the note says, since loops
are invertible; `invariant_closure` is the note's sentence for functions on all of `End(W)`.
`score_similarity` says that both scores are also unchanged by conjugation with `c U`, `U`
orthogonal and `c ≠ 0`, that is by every gauge that preserves the inner product up to a factor:

```lean
theorem score_similarity {U : Matrix n n ℝ} (hU : U ∈ orthogonalGroup n ℝ) {c : ℝ} (hc : c ≠ 0)
    (H : Matrix n n ℝ) :
    projScore ((c • U) * H * (c • U)⁻¹) = projScore H ∧
      idScore ((c • U) * H * (c • U)⁻¹) = idScore H := by
```

That no other gauge leaves the scores unchanged is proved in the note and not formalized. The
absence of a third-order term for a compact polar factor is cited [FitchPairChannels] and not
formalized.

### Lemma 3.15 (base and role-twist split of the triangle tensor)

**Note.** Let `X = Y`, `m_t = ½(x_t + y_t)`, `τ_t = x_t - y_t`. Then
`(x_i - x_j) ⊗ (y_j - y_k) = (m_i - m_j) ⊗ (m_j - m_k) + ½(τ_i - τ_j) ⊗ (m_j - m_k)
- ½(m_i - m_j) ⊗ (τ_j - τ_k) - ¼(τ_i - τ_j) ⊗ (τ_j - τ_k)`, exactly; when `b̂` is
antisymmetric the same identity holds with `∧`.

**Lean.** `OAG/Leading.lean`:

```lean
theorem base_twist {X : Type*} [AddCommGroup X] [Module ℝ X] (x y : Fin 3 → X)
    (i j k : Fin 3) :
    let m := fun t => (1 / 2 : ℝ) • (x t + y t)
    let τ := fun t => x t - y t
    (x i - x j) ⊗ₜ[ℝ] (y j - y k) =
      (m i - m j) ⊗ₜ[ℝ] (m j - m k)
        + ((1 / 2 : ℝ) • ((τ i - τ j) ⊗ₜ[ℝ] (m j - m k))
          - (1 / 2 : ℝ) • ((m i - m j) ⊗ₜ[ℝ] (τ j - τ k))
          - (1 / 4 : ℝ) • ((τ i - τ j) ⊗ₜ[ℝ] (τ j - τ k))) := by
```

**Differences.** The identity and its coefficients match the note's. The encodings are
indexed by `Fin 3` rather than by an arbitrary token set; since only the three tokens
`i, j, k` occur, the general case follows by pulling back along a map `Fin 3 -> tokens`,
which is not stated but is immediate. `X` is any real vector space (`Module ℝ X`), as in the
note.

`OAG/LeadingLog.lean` has the wedge form and any set of tokens:

```lean
theorem base_twist_bilin (f : X →ₗ[ℝ] X →ₗ[ℝ] Z) (x y : ι → X) (i j k : ι) :
    let m := fun t => (1 / 2 : ℝ) • (x t + y t)
    let τ := fun t => x t - y t
    f (x i - x j) (y j - y k) = f (m i - m j) (m j - m k) +
      ((1 / 2 : ℝ) • f (τ i - τ j) (m j - m k) - (1 / 2 : ℝ) • f (m i - m j) (τ j - τ k) -
        (1 / 4 : ℝ) • f (τ i - τ j) (τ j - τ k)) := by

theorem base_twist_wedge (x y : ι → X) (i j k : ι) :
    let m := fun t => (1 / 2 : ℝ) • (x t + y t)
    let τ := fun t => x t - y t
    let w := fun u v : X => ExteriorAlgebra.ι ℝ u * ExteriorAlgebra.ι ℝ v
    w (x i - x j) (y j - y k) = w (m i - m j) (m j - m k) +
      ((1 / 2 : ℝ) • w (τ i - τ j) (m j - m k) - (1 / 2 : ℝ) • w (m i - m j) (τ j - τ k) -
        (1 / 4 : ℝ) • w (τ i - τ j) (τ j - τ k)) :=
```

`base_twist_bilin` is the identity for the values of any bilinear map, with tokens from any
type, so it contains the tensor form, the wedge form, and the form `b(·,·)` that Proposition 3.12
uses. The wedge product is the product of the exterior algebra of `X`.

### Remark 3.16

**Note.** `Θ^role` vanishes when `x_t = y_t` for every token. The rest is terminology.

**Lean.** `OAG/LeadingLog.lean`:

```lean
theorem role_twist_eq_zero (f : X →ₗ[ℝ] X →ₗ[ℝ] Z) (x y : ι → X) (h : ∀ t, x t = y t)
    (i j k : ι) :
    let m := fun t => (1 / 2 : ℝ) • (x t + y t)
    let τ := fun t => x t - y t
    (1 / 2 : ℝ) • f (τ i - τ j) (m j - m k) - (1 / 2 : ℝ) • f (m i - m j) (τ j - τ k) -
      (1 / 4 : ℝ) • f (τ i - τ j) (τ j - τ k) = 0 := by
```

**Differences.** Stated for the values of any bilinear map in place of `⊗`.

## Section 4

### The criterion with a root (introduction of the section)

**Note.** Under the hypotheses of Theorem 3.3 the single-fiber criterion needs neither
reciprocity nor filled triangles: flatness on `(i,i,i)` gives `Γ_i = I`, the single-fiber loops are
then the role-complete ones, and the theorem gives `C^Q_i = C^K_i = T_{i<-r}`; the converse is
immediate.

**Lean.** `OAG/SingleFiber.lean`, with `hself : ∀ t, routed t t` and `T : ∀ i j, W j ≃ₗ[K] W i`:

```lean
theorem rooted_iff (r : ι) (hroot : ∀ i, routed r i) :
    List.TFAE
      [ ∀ i j k, routed j i → routed k j → routed k i →
          FlatAt (fun i j => (T i j : W j →ₗ[K] W i)) i j k,
        ∀ i j, routed j i → T i j = (T j r).symm.trans (T i r),
        ∃ C : ∀ i, W r ≃ₗ[K] W i, ∀ i j, routed j i → T i j = (C j).symm.trans (C i) ] := by

theorem roleHol_of_flat
    (h : ∀ i j k, routed j i → routed k j → routed k i →
      FlatAt (fun i j => (T i j : W j →ₗ[K] W i)) i j k) (i j k : ι) (hji : routed j i)
    (hkj : routed k j) (hki : routed k i) :
    roleHol (WQ := W) (WK := W) T i j k = (T i k).symm.trans ((T j k).trans (T i j)) ∧
      roleHol (WQ := W) (WK := W) T i j k = LinearEquiv.refl K (W i) := by
```

**Differences.** The three conditions of `rooted_iff` are flatness on every routed triangle, the
factorization with the explicit `C_i = T_{i<-r}`, and the factorization with some `C_i`.

### Definition 4.1

**Note.** Path curvature `F_{ijk} = T_{i<-k} - T_{i<-j} T_{j<-k}`; when `T_{i<-k}` is
invertible, holonomy `H_{ijk} = T_{i<-j} T_{j<-k} T_{i<-k}^{-1}` with
`F_{ijk} = (I - H_{ijk}) T_{i<-k}`; cochain `d_{ij} = T_{i<-j} u_j - u_i`; triangle
residual `ρ_{ijk} = d_{ik} - d_{ij} - T_{i<-j} d_{jk}`.

**Lean.** `pathCurv`, `FlatAt`, `cochain`, `residual` (definitions section above), and in
`OAG/Curvature.lean`:

```lean
theorem pathCurv_eq_holonomy (T : ∀ i j, W j →ₗ[K] W i) (i j k : ι)
    (e : W k ≃ₗ[K] W i) (he : T i k = e) :
    pathCurv T i j k =
      (LinearMap.id - (T i j ∘ₗ T j k ∘ₗ (e.symm : W i →ₗ[K] W k))) ∘ₗ (e : W k →ₗ[K] W i) := by
```

**Differences.** No difference beyond notation for `F`, `d` and `ρ`. Lean has no named
holonomy; `H_{ijk}` is written inline with an equivalence `e` standing for the invertible
direct edge `T_{i<-k}` (hypothesis `he : T i k = e`), and `pathCurv_eq_holonomy` is the
identity `F = (I - H) T_{i<-k}` that the note includes in the definition.

### Lemma 4.2 (the triangle residual is curvature on a payload)

**Note.** For every vertex field and arbitrary linear edge maps, `ρ_{ijk} = F_{ijk} u_k`.
Hence `ρ_{ijk} = 0` for all vertex fields iff `F_{ijk} = 0`; if `T_{i<-k}` is invertible
this is `H_{ijk} = I`; and if `T_{i<-j} = C_i C_j^{-1}` is factorable both vanish.

**Lean.** `OAG/Curvature.lean`:

```lean
theorem residual_eq_pathCurv (T : ∀ i j, W j →ₗ[K] W i) (u : ∀ i, W i) (i j k : ι) :
    residual T u i j k = pathCurv T i j k (u k) := by

theorem residual_zero_iff (T : ∀ i j, W j →ₗ[K] W i) (i j k : ι) :
    (∀ u : ∀ t, W t, residual T u i j k = 0) ↔ FlatAt T i j k := by

theorem flat_iff_holonomy (T : ∀ i j, W j →ₗ[K] W i) (i j k : ι)
    (e : W k ≃ₗ[K] W i) (he : T i k = e) :
    FlatAt T i j k ↔ T i j ∘ₗ T j k ∘ₗ (e.symm : W i →ₗ[K] W k) = LinearMap.id := by

theorem flat_of_factor {W₀ : Type*} [AddCommGroup W₀] [Module K W₀]
    (C : ∀ i, W₀ ≃ₗ[K] W i) (T : ∀ i j, W j →ₗ[K] W i)
    (hT : ∀ i j, T i j = (C i : W₀ →ₗ[K] W i) ∘ₗ ((C j).symm : W j →ₗ[K] W₀))
    (i j k : ι) : FlatAt T i j k := by
```

`OAG/GaugedLayer.lean`, the last clause for one triangle:

```lean
theorem flat_of_factor_triangle {W₀ : Type*} [AddCommGroup W₀] [Module K W₀]
    (C : ∀ i, W₀ ≃ₗ[K] W i) (T : ∀ i j, W j →ₗ[K] W i) (i j k : ι)
    (hij : T i j = (C i : W₀ →ₗ[K] W i) ∘ₗ ((C j).symm : W j →ₗ[K] W₀))
    (hjk : T j k = (C j : W₀ →ₗ[K] W j) ∘ₗ ((C k).symm : W k →ₗ[K] W₀))
    (hik : T i k = (C i : W₀ →ₗ[K] W i) ∘ₗ ((C k).symm : W k →ₗ[K] W₀)) :
    FlatAt T i j k ∧ (∀ u, residual T u i j k = 0) ∧
      ∀ e : W k ≃ₗ[K] W i, T i k = e →
        T i j ∘ₗ T j k ∘ₗ (e.symm : W i →ₗ[K] W k) = LinearMap.id := by
```

**Differences.** No difference beyond notation; edge maps are arbitrary linear maps, as in the note,
and `residual_zero_iff` uses no invertibility. `flat_of_factor_triangle` asks for the
factorization on the three edges of the triangle only and concludes that the curvature and all
residuals vanish and that the holonomy is the identity. `flat_of_factor` asks for it on every
ordered pair `(i, j)`, including `i = j`.

### Proposition 4.3 (gauge reduction: flat is removable)

**Note.** Let `{T_{i<-j}}` be an invertible edge family on a directed graph with
`T_{j<-i} = T_{i<-j}^{-1}` on every routed edge. Fix a vertex `r` from which every vertex
can be reached along routed edges, and suppose that any two edge paths with the same
endpoints are related by a finite sequence of elementary moves, each inserting or deleting a
backtrack `x -> y -> x`, or replacing the two-step side `k -> j -> i` of a routed triangle by
its direct edge `k -> i` or the reverse. Then `F_{ijk} = 0` on every routed triangle iff
`T_{i<-j} = C_i C_j^{-1}` for invertible `C_i : W_r -> W_i`; in that case the layer is
ordinary scalar attention after the gauge change `w̃_j = C_j^{-1} w_j`,
`ỹ_i = C_i^{-1} y_i`.

**Lean.** `OAG/GaugeReduction.lean`:

```lean
theorem gauge_reduction (T : ∀ i j, W j ≃ₗ[K] W i) (r : ι)
    (hrec : ∀ i j, routed j i → T j i = (T i j).symm)
    (hflat : ∀ i j k, routed j i → routed k j → routed k i → (T j k).trans (T i j) = T i k)
    (hconn : ∀ i, Nonempty (RPath routed r i))
    (hsc : ∀ (a b : ι) (p q : RPath routed a b), Relation.EqvGen Move p q) :
    ∃ C : ∀ i, W r ≃ₗ[K] W i, ∀ i j, routed j i → T i j = (C j).symm.trans (C i) := by

theorem factor_reciprocal_flat {W₀ : Type*} [AddCommGroup W₀] [Module K W₀]
    (C : ∀ i, W₀ ≃ₗ[K] W i) (i j k : ι) :
    ((C i).symm.trans (C j)).symm = (C j).symm.trans (C i) ∧
      ((C k).symm.trans (C j)).trans ((C j).symm.trans (C i)) = (C k).symm.trans (C i) := by
```

The (⇐) direction is also `flat_of_factor` (Lemma 4.2), and the scalar-attention
conclusion is `starflat_scalar_attention` (Theorem 3.3) with `WQ = WK = W` and `CQ = CK = C`.

`OAG/RoutedOnly.lean` has both directions in one statement, for linear maps that matter on the
routed edges only:

```lean
theorem gauge_reduction_iff (E : ∀ i j, W j →ₗ[K] W i) (r : ι)
    (hsymm : ∀ i j, routed j i → routed i j)
    (hrec : ∀ i j, routed j i → E j i ∘ₗ E i j = LinearMap.id)
    (hconn : ∀ i, Nonempty (RPath routed r i))
    (hsc : ∀ (a b : ι) (p q : RPath routed a b), Relation.EqvGen Move p q) :
    (∀ i j k, routed j i → routed k j → routed k i → FlatAt E i j k) ↔
      ∃ C : ∀ i, W r ≃ₗ[K] W i, ∀ i j, routed j i →
        E i j = (C i : W r →ₗ[K] W i) ∘ₗ ((C j).symm : W j →ₗ[K] W r) := by
```

**Differences.** The four hypotheses of `gauge_reduction` match the note's. `hrec` is
reciprocity on every routed edge `j -> i` (`T_{j<-i} = T_{i<-j}^{-1}`). `hflat` is
`T_{i<-j} ∘ T_{j<-k} = T_{i<-k}`, i.e. `F_{ijk} = 0`, on every routed triangle (`j -> i`,
`k -> j`, `k -> i`). `hconn` says every vertex is reached from `r` by an edge path along
routed edges in the source-to-receiver direction. `hsc` is the note's restated hypothesis:
any two edge paths with the same endpoints are related by the equivalence closure of
`Move`, whose generators are deleting a backtrack `x -> y -> x` with both edges routed and
replacing `k -> j -> i` by `k -> i` on a routed triangle; the closure supplies insertion and
the reverse replacement. The conclusion gives `C_i : W_r ≃ W_i` with `T_{i<-j} = C_i ∘
C_j^{-1}` on routed edges, which is the note's.

`gauge_reduction` asks for an equivalence on every ordered pair, routed or not, and is the
direction (⇒) only; `gauge_reduction_iff` removes both restrictions. There `E i j` are linear
maps, `hsymm` is the symmetry of the routing that the note states in parentheses, and
invertibility on the routed edges is part of `hrec`. The (⇐) direction is
`flat_of_factor_routed` which assumes `T_{i<-j} = C_i C_j^{-1}` on routed edges only and
concludes `T_{i<-j} T_{j<-k} = T_{i<-k}` on every routed triangle, the form of `hflat`:

```lean
theorem flat_of_factor_routed {W₀ : Type*} [AddCommGroup W₀] [Module K W₀]
    (C : ∀ i, W₀ ≃ₗ[K] W i) (T : ∀ i j, W j ≃ₗ[K] W i)
    (hT : ∀ i j, routed j i → T i j = (C j).symm.trans (C i))
    (i j k : ι) (hji : routed j i) (hkj : routed k j) (hki : routed k i) :
    (T j k).trans (T i j) = T i k := by
```

The note's
parenthetical identification of the move condition with simple connectivity of the routed
2-complex is not formalized; the Lean hypothesis is the combinatorial form the note
actually states, so the theorem matches the statement and the topological reading is
outside it.

### Corollary 4.4

**Note.** On a complete directed graph with `n ≥ 3` vertices, without self-edges, and an
invertible reciprocal edge family, `F_{ijk} = 0` for every ordered triple of distinct
vertices iff `T_{i<-j} = C_i C_j^{-1}` for all `i ≠ j`.

**Lean.** `OAG/Curvature.lean`:

```lean
theorem complete_graph_factor [DecidableEq ι] (T : ∀ i j, W j ≃ₗ[K] W i) (r : ι)
    (hrec : ∀ i j, i ≠ j → T j i = (T i j).symm)
    (hflat : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ((T i k : W k →ₗ[K] W i)) = (T i j : W j →ₗ[K] W i) ∘ₗ (T j k : W k →ₗ[K] W j)) :
    ∃ C : ∀ i, W r ≃ₗ[K] W i, ∀ i j, i ≠ j →
      (T i j : W j →ₗ[K] W i) = (C i : W r →ₗ[K] W i) ∘ₗ ((C j).symm : W j →ₗ[K] W r) := by
```

`OAG/RoutedOnly.lean`, both directions in one statement, for edge maps on the pairs `i ≠ j` only:

```lean
theorem complete_graph_iff (E : ∀ i j, W j →ₗ[K] W i) (r : ι)
    (hrec : ∀ i j, i ≠ j → E j i ∘ₗ E i j = LinearMap.id) :
    (∀ i j k, i ≠ j → j ≠ k → i ≠ k → FlatAt E i j k) ↔
      ∃ C : ∀ i, W r ≃ₗ[K] W i, ∀ i j, i ≠ j →
        E i j = (C i : W r →ₗ[K] W i) ∘ₗ ((C j).symm : W j →ₗ[K] W r) := by
```

**Differences.** `complete_graph_iff` is the corollary as stated, for any number of tokens. In
`complete_graph_factor`, the (⇒) direction matches the note: the complete graph without
self-edges is modeled as "every pair `i ≠ j` routed" (`hrec` and `hflat` quantify over
distinct indices), and the conclusion is the factorization for all `i ≠ j`, with
`C_i : W_r ≃ W_i` for an arbitrary vertex `r`. The Lean (⇒) does not assume `n ≥ 3`, so it
is slightly stronger (for `n ≤ 2` it is still true, by reciprocity alone). The (⇐)
direction is `flat_of_factor_routed` (Proposition 4.3 above) with `routed j i ↔ j ≠ i`,
which assumes the factorization for `i ≠ j` only. The (⇒) proof is direct (with
`C_i = T_{i<-r}`), not via `gauge_reduction`.

### Remark 4.5

**Note.** For a general routing neither hypothesis of Proposition 4.3 can be dropped. Without
enough 2-cells, a reciprocal invertible family around an unfilled routed `n`-gon, `n ≥ 4`, can
have nontrivial loop product and is then not removable; length 3 is excluded because a routed
3-cycle of a symmetric routing is a routed triangle. Without reciprocity, on two vertices
`T_{r<-j} = A`, `T_{j<-r} = I` has no routed triangle and is removable only when `A = I`.

**Lean.** `OAG/Curvature.lean`:

```lean
theorem twoVertex_not_factor :
    ¬ ∃ C : Fin 2 → (ℚ ≃ₗ[ℚ] ℚ),
      (2 : ℚ) • (LinearMap.id : ℚ →ₗ[ℚ] ℚ) = (C 0 : ℚ →ₗ[ℚ] ℚ) ∘ₗ ((C 1).symm : ℚ →ₗ[ℚ] ℚ) ∧
      (LinearMap.id : ℚ →ₗ[ℚ] ℚ) = (C 1 : ℚ →ₗ[ℚ] ℚ) ∘ₗ ((C 0).symm : ℚ →ₗ[ℚ] ℚ) := by

theorem fourCycle_not_factor :
    let t : Fin 4 → Fin 4 → ℚ := fun i j =>
      if (i, j) = (1, 0) then 2 else if (i, j) = (0, 1) then 1 / 2 else 1
    (∀ i j, (i = j + 1 ∨ j = i + 1) → t i j * t j i = 1) ∧
    t 1 0 * t 0 3 * t 3 2 * t 2 1 ≠ 1 ∧
    ¬ ∃ c : Fin 4 → ℚ, (∀ i, c i ≠ 0) ∧ ∀ i j, (i = j + 1 ∨ j = i + 1) → t i j = c i / c j := by
```

`OAG/SingleFiber.lean`, for every length `n ≥ 4`, every invertible `A` and fibers any module `M`:

```lean
def cycRouted (n : ℕ) (j i : ZMod n) : Prop := i = j + 1 ∨ j = i + 1

def cycProd {n : ℕ} (T : ZMod n → ZMod n → M ≃ₗ[K] M) : ℕ → (M ≃ₗ[K] M)
  | 0 => LinearEquiv.refl K M
  | k + 1 => (cycProd T k).trans (T ((k : ZMod n) + 1) k)

def cycleEdge {n : ℕ} (A : M ≃ₗ[K] M) (i j : ZMod n) : M ≃ₗ[K] M :=
  if i = 0 ∧ j = -1 then A else if i = -1 ∧ j = 0 then A.symm else LinearEquiv.refl K M

theorem cycle_removable_iff (n : ℕ) (hn : 4 ≤ n) (A : M ≃ₗ[K] M) :
    (∀ i j, cycRouted n j i → cycleEdge A j i = (cycleEdge A i j).symm) ∧
      (∀ i, Nonempty (RPath (cycRouted n) 0 i)) ∧
      (∀ i j k, ¬ (cycRouted n j i ∧ cycRouted n k j ∧ cycRouted n k i)) ∧
      cycProd (n := n) (cycleEdge A) n = A ∧
      ((∃ C : ZMod n → M ≃ₗ[K] M, ∀ i j, cycRouted n j i →
        cycleEdge A i j = (C j).symm.trans (C i)) ↔ A = LinearEquiv.refl K M) := by

theorem threeCycle_triangle {ι : Type*} {routed : ι → ι → Prop}
    (hsymm : ∀ i j, routed j i → routed i j) {a b c : ι} (h₁ : routed a b) (h₂ : routed b c)
    (h₃ : routed c a) : routed b c ∧ routed a b ∧ routed a c :=

abbrev twoRouted (j i : Fin 2) : Prop := j ≠ i

def twoEdge (A : M ≃ₗ[K] M) (i j : Fin 2) : M ≃ₗ[K] M :=
  if i = 0 ∧ j = 1 then A else LinearEquiv.refl K M

theorem twoToken_removable_iff (A : M ≃ₗ[K] M) :
    (∀ i j k : Fin 2, ¬ (twoRouted j i ∧ twoRouted k j ∧ twoRouted k i)) ∧
      (∀ a b, Nonempty (RPath twoRouted a b)) ∧
      (∀ (a b : Fin 2) (p q : RPath twoRouted a b), Relation.EqvGen Move p q) ∧
      ((∃ C : Fin 2 → M ≃ₗ[K] M, ∀ i j, twoRouted j i →
        twoEdge A i j = (C j).symm.trans (C i)) ↔ A = LinearEquiv.refl K M) := by
```

**Differences.** `cycle_removable_iff` puts `A` on one edge of the cycle `ℤ/n`, `A^{-1}` on its
reverse and the identity elsewhere, and proves that the family is reciprocal, that every token
can be reached from the root, that there is no routed triangle (so the family is flat), that the
product around the cycle is `A`, and that the family is removable if and only if `A = I`.
`twoToken_removable_iff` is the two-token family; it also proves that every other hypothesis of
Proposition 4.3 holds, so reciprocity is the only one that fails. The two theorems of
`OAG/Curvature.lean` are instances over `ℚ` (`A = 2`; `n = 4`). The reference to the vector
bundle Laplacian is context.

### Remark 4.6

Not formalized. It is discussion: attention edge maps need not be reciprocal, and the
Albert layer's edge operator is not reciprocal, which rests on [FitchEdgeTransport]. That
`T_{i<-j} = exp(X_ij)` with `X_ji = -X_ij` is a reciprocal family is `exp(X) exp(-X) = I`.

### Remark 4.7

**Note.** With self-edges, `F_{iik} = (I - Γ_i) T_{i<-k}`, so if `Γ_i ≠ I` and `T_{i<-k}` is
invertible then `F_{iik} ≠ 0` for every routed `k -> i`, whether or not the family is removable
in the sense of Theorem 3.3.

**Lean.** `OAG/RoleComplete.lean`:

```lean
theorem selfEdge_curvature (T : ∀ i j, W j →ₗ[K] W i) (i k : ι)
    (e : W k ≃ₗ[K] W i) (he : T i k = e) (hV : T i i ≠ LinearMap.id) :
    pathCurv T i i k = (LinearMap.id - T i i) ∘ₗ T i k ∧ pathCurv T i i k ≠ 0 := by
```

**Differences.** `selfEdge_curvature` is the last sentence's formula and non-vanishing, for
one `k` with `T_{i<-k}` invertible, which matches "for every routed `k -> i`" pointwise. The
statement about random families rests on the scripts in `../code/`.

### Remark 4.8

**Note.** Whenever `u_k ∈ ker F_{ijk}` one has `ρ_{ijk} = 0`, even when `F_{ijk} ≠ 0`. When
`T_{i<-k}` is invertible, `ker F_{ijk} = T_{i<-k}^{-1} Fix(H_{ijk})`, so every vector fixed by the
holonomy gives a payload direction on which the residual vanishes. Payloads spanning `W_k`
determine `F_{ijk}` from the residuals; fewer determine only its restriction to their span.

**Lean.** `OAG/SingleFiber.lean`:

```lean
theorem ker_pathCurv (T : ∀ i j, W j →ₗ[K] W i) (i j k : ι) (e : W k ≃ₗ[K] W i)
    (he : T i k = e) :
    LinearMap.ker (pathCurv T i j k) =
      (LinearMap.eqLocus (T i j ∘ₗ T j k ∘ₗ (e.symm : W i →ₗ[K] W k)) LinearMap.id).map
        (e.symm : W i →ₗ[K] W k) := by

theorem residual_of_fixed (T : ∀ i j, W j →ₗ[K] W i) (i j k : ι) (e : W k ≃ₗ[K] W i)
    (he : T i k = e) (u : ∀ t, W t) (y : W i) (hu : u k = e.symm y)
    (hy : T i j (T j k (e.symm y)) = y) : residual T u i j k = 0 := by

theorem residual_eq_iff_span (T T' : ∀ i j, W j →ₗ[K] W i) (i j k : ι) (S : Set (W k)) :
    (∀ u : ∀ t, W t, u k ∈ S → residual T u i j k = residual T' u i j k) ↔
      ∀ x ∈ Submodule.span K S, pathCurv T i j k x = pathCurv T' i j k x := by

theorem determined_iff_span {K V V' : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup V'] [Module K V'] [Nontrivial V'] (S : Set V) :
    (∀ F F' : V →ₗ[K] V', (∀ x ∈ S, F x = F' x) → F = F') ↔ Submodule.span K S = ⊤ := by
```

**Differences.** The first sentence is `residual_eq_pathCurv` (Lemma 4.2). `Fix(H)` is
`LinearMap.eqLocus H id`. `residual_eq_iff_span`: two families have the same residuals on all
payloads from a set `S` if and only if their curvatures agree on the span of `S`;
`determined_iff_span`: the values on `S` determine a linear map into a nonzero space if and only
if `S` spans, over a field.

### Example 4.9 (the Albert carrier: blind payload directions)

Not in this project. It is proved over `ℝ` in `lean/RotationSeparation/FixedFrame.lean` of the
repository `lean-proofs`: `exists_fixed_frame`, `three_le_finrank_fixJ`, `three_le_finrank_ker_of_holonomy`, and
`generic_payload` for edge maps in `F_4`. The last clause is `determined_iff_span`.

### Remark 4.10

**Note.** With `σ_{ij} = T_{i<-j} σ_j` and `ρ^σ_{ijk} = σ_{ik} - σ_{ij} - T_{i<-j} σ_{jk}`,
`ρ^σ_{ijk} = F_{ijk} σ_k - σ_{ij}`, so on a flat family `ρ^σ_{ijk} = -σ_{ij}`, and
a test demanding `ρ^σ = 0` on every routed triangle cannot pass unless `σ_{ij}` vanishes on
every routed edge `j -> i` that is the first edge of a routed triangle; when every token is
routed to itself, that is every routed edge.

**Lean.** `OAG/Curvature.lean`:

```lean
theorem keyResidual_eq (T : ∀ i j, W j →ₗ[K] W i) (σ : ∀ i, W i) (i j k : ι) :
    (T i k (σ k) - T i j (σ j) - T i j (T j k (σ k))) = pathCurv T i j k (σ k) - T i j (σ j) := by

theorem keyResidual_flat (T : ∀ i j, W j →ₗ[K] W i) (σ : ∀ i, W i) (i j k : ι)
    (h : FlatAt T i j k) :
    (T i k (σ k) - T i j (σ j) - T i j (T j k (σ k))) = - T i j (σ j) := by
```

**Differences.** The left side is `ρ^σ_{ijk}` written out (`σ_{ik} = T i k (σ k)`,
`σ_{ij} = T i j (σ j)`, `T_{i<-j} σ_{jk} = T i j (T j k (σ k))`). `keyResidual_flat`
assumes only flatness on the triangle, which is weaker than the note's "factorable", so the
Lean statement is stronger.

The statement about the test, with the routing, is in `OAG/SingleFiber.lean`, for a family that
is flat on every routed triangle:

```lean
theorem keyTest_iff :
    (∀ i j k, routed j i → routed k j → routed k i →
      T i k (σ k) - T i j (σ j) - T i j (T j k (σ k)) = 0) ↔
      ∀ i j, routed j i → (∃ k, routed k j ∧ routed k i) → T i j (σ j) = 0 := by

theorem keyTest_iff_self (hself : ∀ t, routed t t) :
    (∀ i j k, routed j i → routed k j → routed k i →
      T i k (σ k) - T i j (σ j) - T i j (T j k (σ k)) = 0) ↔
      ∀ i j, routed j i → T i j (σ j) = 0 := by
```

These are equivalences: the test passes exactly when `σ_{ij} = 0` on every routed edge that
occurs as the edge `j -> i` of a routed triangle `(i, j, k)`, and with self-edges exactly when
`σ_{ij} = 0` on every routed edge. The sentence on the vertex field `u = σ` is
`residual_eq_pathCurv` (Lemma 4.2). The rest of the remark is discussion.

## Section 5

### Construction 5.1 (context-gauge completion)

**Note.** `E_{i<-j} = G_i B_{i<-j} G_j^{-1}`, equivalently
`Σ_j α_{ij} E_{i<-j} w_j = G_i Σ_j α_{ij} B_{i<-j} w̃_j` with `w̃_j = G_j^{-1} w_j`.

**Lean.** `vertexGauge` (definitions section), and the aggregated form in `OAG/GaugedLayer.lean`:

```lean
theorem vertexGauge_layer (B : ∀ i j, W j →ₗ[K] W i) (G : ∀ i, W i ≃ₗ[K] W i) (i : ι)
    (s : Finset ι) (α : ι → K) (w : ∀ j, W j) :
    ∑ j ∈ s, α j • vertexGauge B G i j (w j) = G i (∑ j ∈ s, α j • B i j ((G j).symm (w j))) := by
```

**Differences.** None: `G i : W i ≃ₗ[K] W i` is the note's `G_i ∈ GL(W_i)`, and `B` is a family of
arbitrary linear maps.

### Lemma 5.2 (vertex gauges conjugate curvature)

**Note.** `F^E_{ijk} = G_i F^B_{ijk} G_k^{-1}`; if the direct edges are invertible,
`H^E_{ijk} = G_i H^B_{ijk} G_i^{-1}`; consequently `F^E = 0 ⇔ F^B = 0`, and `H^E`, `H^B`
have the same conjugacy invariants.

**Lean.** `OAG/Curvature.lean`:

```lean
theorem pathCurv_vertexGauge (B : ∀ i j, W j →ₗ[K] W i) (G : ∀ i, W i ≃ₗ[K] W i)
    (i j k : ι) :
    pathCurv (vertexGauge B G) i j k =
      (G i : W i →ₗ[K] W i) ∘ₗ pathCurv B i j k ∘ₗ ((G k).symm : W k →ₗ[K] W k) := by

theorem flat_vertexGauge_iff (B : ∀ i j, W j →ₗ[K] W i) (G : ∀ i, W i ≃ₗ[K] W i)
    (i j k : ι) : FlatAt (vertexGauge B G) i j k ↔ FlatAt B i j k := by

theorem holonomy_vertexGauge (B : ∀ i j, W j →ₗ[K] W i) (G : ∀ i, W i ≃ₗ[K] W i)
    (i j k : ι) (e : W k ≃ₗ[K] W i) :
    vertexGauge B G i j ∘ₗ vertexGauge B G j k ∘ₗ
        (((G k).symm.trans (e.trans (G i))).symm : W i →ₗ[K] W k) =
      (G i : W i →ₗ[K] W i) ∘ₗ (B i j ∘ₗ B j k ∘ₗ (e.symm : W i →ₗ[K] W k)) ∘ₗ
        ((G i).symm : W i →ₗ[K] W i) := by

theorem vertexGauge_direct (B : ∀ i j, W j →ₗ[K] W i) (G : ∀ i, W i ≃ₗ[K] W i)
    (i k : ι) (e : W k ≃ₗ[K] W i) (he : B i k = e) :
    vertexGauge B G i k = (((G k).symm.trans (e.trans (G i))) : W k →ₗ[K] W i) := by
```

`OAG/GaugedLayer.lean`, the holonomy identity in one statement:

```lean
theorem holonomy_vertexGauge_eq (B : ∀ i j, W j →ₗ[K] W i) (G : ∀ i, W i ≃ₗ[K] W i)
    (i j k : ι) (e e' : W k ≃ₗ[K] W i) (he : B i k = e) (he' : vertexGauge B G i k = e') :
    vertexGauge B G i j ∘ₗ vertexGauge B G j k ∘ₗ (e'.symm : W i →ₗ[K] W k) =
      (G i : W i →ₗ[K] W i) ∘ₗ (B i j ∘ₗ B j k ∘ₗ (e.symm : W i →ₗ[K] W k)) ∘ₗ
        ((G i).symm : W i →ₗ[K] W i) := by
```

**Differences.** The curvature identity and the flatness equivalence match the note exactly.
`holonomy_vertexGauge_eq` is `H^E = G_i H^B G_i^{-1}`, with `e` and `e'` the direct edges of `B` and
of `E` as isomorphisms; only the direct edge is assumed invertible. `holonomy_vertexGauge` is the
same identity for an arbitrary equivalence `e`, and `vertexGauge_direct` identifies the gauged
direct edge. "Same conjugacy invariants" is not stated separately; it is the definition of
conjugacy.

### The paragraph after Lemma 5.2

**Note.** A vertex gauge is the bi-gauge with `g^Q_t = g^K_t = G_t`, so the role-complete
loops of `E` are those of `B` conjugated by `G_i`, and Theorem 3.3 gives the same verdict
for `E` as for `B`.

**Lean.** `OAG/RoleComplete.lean`:

```lean
theorem roleHol_vertexGauge (B : ∀ i j, W j ≃ₗ[K] W i) (G : ∀ i, W i ≃ₗ[K] W i)
    (i j k : ι) :
    roleHol (biGauge B G G) i j k = (G i).symm.trans ((roleHol B i j k).trans (G i)) :=
```

`OAG/GaugedLayer.lean`:

```lean
theorem vertexGauge_eq_biGauge (B : ∀ i j, W j ≃ₗ[K] W i) (G : ∀ i, W i ≃ₗ[K] W i) (i j : ι) :
    vertexGauge (fun i j => (B i j : W j →ₗ[K] W i)) G i j =
      (biGauge B G G i j : W j →ₗ[K] W i) :=
```

**Differences.** `B` must be invertible on every pair (as for every `roleHol` statement).
The family is written `biGauge B G G`, which is the `vertexGauge B G` of Construction 5.1
(`vertexGauge_eq_biGauge`). "The same verdict" is `roleHol_biGauge_iff` (Lemma 3.2) with
`g^Q = g^K = G`: a role-complete loop of `E` is the identity if and only if that of `B` is.

### Proposition 5.3 (receiver-side context creates single-fiber curvature)

**Note.** With `Ê_{i<-j} = G_i B_{i<-j}`,
`F^Ê_{ijk} = G_i (B_{i<-k} - B_{i<-j} G_j B_{j<-k})`; if `B` is flat,
`F^Ê_{ijk} = G_i B_{i<-j} (I - G_j) B_{j<-k}`, which is nonzero whenever `G_j ≠ I` and the
edges are invertible.

**Lean.** `OAG/Curvature.lean`:

```lean
theorem pathCurv_leftOnly (B : ∀ i j, W j →ₗ[K] W i) (G : ∀ i, W i →ₗ[K] W i)
    (i j k : ι) :
    pathCurv (leftOnly B G) i j k = G i ∘ₗ (B i k - B i j ∘ₗ G j ∘ₗ B j k) := by

theorem pathCurv_leftOnly_flat (B : ∀ i j, W j →ₗ[K] W i) (G : ∀ i, W i →ₗ[K] W i)
    (i j k : ι) (h : FlatAt B i j k) :
    pathCurv (leftOnly B G) i j k = G i ∘ₗ B i j ∘ₗ (LinearMap.id - G j) ∘ₗ B j k := by

theorem leftOnly_curved (B : ∀ i j, W j →ₗ[K] W i) (G : ∀ i, W i →ₗ[K] W i)
    (i j k : ι) (h : FlatAt B i j k)
    (gi : W i ≃ₗ[K] W i) (hgi : G i = gi)
    (bij : W j ≃ₗ[K] W i) (hbij : B i j = bij)
    (bjk : W k ≃ₗ[K] W j) (hbjk : B j k = bjk)
    (hG : G j ≠ LinearMap.id) : ¬ FlatAt (leftOnly B G) i j k := by
```

**Differences.** No difference beyond notation in the two formulas, which Lean proves for
arbitrary linear `G` (the note has `G_i ∈ GL(W_i)`), so they are slightly more general. For
the last clause, Lean assumes `B` flat on the triangle, `G_i`, `B_{i<-j}` and `B_{j<-k}`
invertible, and `G_j ≠ I`; it does not need `B_{i<-k}` invertible. The note's "the edges are
invertible" together with its standing `G_i ∈ GL(W_i)` covers these hypotheses, so the Lean
version matches or is slightly stronger.

### Remark 5.4

**Note.** Read with roles, `Ê_{iQ<-jK} = G_i B_{i<-j}` is the bi-gauge transform of `B`
with `g^Q_t = G_t`, `g^K_t = I`, its role bridge being `G_j B_{j<-j}`; its role-complete
loops are `G_i H^{QK}_{ijk}(B) G_i^{-1}`, and they are the identity whenever those of `B`
are. So the curvature of Proposition 5.3 belongs to the single-fiber reading; a single-fiber
vertex gauge cannot remove it.

**Lean.** `OAG/RoleComplete.lean`:

```lean
theorem roleHol_leftOnly (B : ∀ i j, W j ≃ₗ[K] W i) (G : ∀ i, W i ≃ₗ[K] W i)
    (i j k : ι) :
    roleHol (fun i j => (B i j).trans (G i)) i j k =
      (G i).symm.trans ((roleHol B i j k).trans (G i)) := by

theorem roleHol_leftOnly_flat (B : ∀ i j, W j ≃ₗ[K] W i) (G : ∀ i, W i ≃ₗ[K] W i)
    (i j k : ι) (h : roleHol B i j k = LinearEquiv.refl K (W i)) :
    roleHol (fun i j => (B i j).trans (G i)) i j k = LinearEquiv.refl K (W i) := by
```

**Differences.** No difference beyond notation: `(B i j).trans (G i)` is `G_i ∘ B_{i<-j}`,
read as a role family with `WQ = WK = W`, so its role bridge is `G_j ∘ B_{j<-j}`, and the
conclusion is conjugation by `G_i`. As everywhere in `RoleComplete.lean`, `B` is invertible
on every pair. That no single-fiber vertex gauge removes the curvature of the left-only
family is `flat_vertexGauge_iff` (Lemma 5.2) applied to that family.

### Example 5.5 (the Albert layer: the context operator)

Not formalized. The form of `G_i` rests on [FitchEdgeTransport, FitchPairChannels], and the
numbers come from the scripts in `../code/`.

## Section 6

### Proposition 6.1 (linear access to `V^{⊗3}`)

**Note.** Let `V` be a finite-dimensional real inner-product space, `n = dim V`, with `S_3`
permuting the factors of `V^{⊗3}`. A linear readout of `(a ∧ b) ⊗ c` realizes exactly the
trilinear functionals in `im(I - s_12)`, and of `a ⊗ (b ∧ c)` exactly those in
`im(I - s_23)`. Together the two placements realize
`im(I - s_12) + im(I - s_23) = (Sym³V)^⊥`, and dually the two placements of the symmetric
feature realize `(Λ³V)^⊥`. In particular no linear readout of alternating features, in
either or both placements, represents a nonzero totally symmetric trilinear form, and no
linear readout of symmetric features represents a nonzero totally alternating one. The
trivial, sign and standard isotypes have dimensions `C(n+2,3)`, `C(n,3)` and
`(2/3) n (n² - 1)`, so `dim im(I - s_12) = C(n,3) + (1/3) n (n² - 1) = n C(n,2)` and
`dim (Sym³V)^⊥ = n³ - C(n+2,3)`.

**Lean.** `OAG/LinearAccess.lean`:

```lean
theorem alternating_access :
    LinearMap.range (LinearMap.id - permT (n := n) s12) ⊔
      LinearMap.range (LinearMap.id - permT (n := n) s23) = (symT n)ᗮ := by

theorem symmetric_access :
    LinearMap.range (LinearMap.id + permT (n := n) s12) ⊔
      LinearMap.range (LinearMap.id + permT (n := n) s23) = (altT n)ᗮ := by

theorem alt_feature (a b c : EuclideanSpace ℝ (Fin n)) :
    (LinearMap.id - permT (n := n) s12 : Tens n →ₗ[ℝ] Tens n) (prodT a b c) =
        prodT a b c - prodT b a c ∧
      (LinearMap.id - permT (n := n) s23 : Tens n →ₗ[ℝ] Tens n) (prodT a b c) =
        prodT a b c - prodT a c b := by

theorem readout_coeff (σ : Equiv.Perm (Fin 3)) (hσ : σ * σ = 1) :
    (∀ φ : Tens n, ∃ c ∈ LinearMap.range (dm σ),
        ∀ t, ⟪φ, (dm σ) t⟫_ℝ = ⟪c, t⟫_ℝ) ∧
    (∀ c ∈ LinearMap.range (dm (n := n) σ), ∃ φ : Tens n,
        ∀ t, ⟪φ, (dm σ) t⟫_ℝ = ⟪c, t⟫_ℝ) := by

theorem no_symmetric_from_alternating (φ₁ φ₂ c : Tens n) (hc : c ∈ symT n)
    (h : ∀ t, ⟪φ₁, (dm s12) t⟫_ℝ + ⟪φ₂, (dm s23) t⟫_ℝ =
      ⟪c, t⟫_ℝ) : c = 0 := by

theorem no_alternating_from_symmetric (φ₁ φ₂ c : Tens n) (hc : c ∈ altT n)
    (h : ∀ t, ⟪φ₁, (dp s12) t⟫_ℝ + ⟪φ₂, (dp s23) t⟫_ℝ =
      ⟪c, t⟫_ℝ) : c = 0 := by
```

`OAG/LinearAccessDim.lean`:

```lean
theorem linaccess_dims :
    finrank ℝ (symT n) = (n + 2).choose 3 ∧
    finrank ℝ (altT n) = n.choose 3 ∧
    (finrank ℝ (stdT n) : ℝ) = 2 / 3 * n * (n ^ 2 - 1) ∧
    (finrank ℝ (LinearMap.range (dm (n := n) s12)) : ℝ) =
      (n.choose 3 : ℝ) + 1 / 3 * n * (n ^ 2 - 1) ∧
    finrank ℝ (LinearMap.range (dm (n := n) s12)) = n * n.choose 2 ∧
    finrank ℝ (symT n)ᗮ = n ^ 3 - (n + 2).choose 3 := by
```

`OAG/Isotypes.lean`, the realized functionals, on the features themselves:

```lean
theorem realized_alt (σ : Equiv.Perm (Fin 3)) (hσ : σ * σ = 1) (C : Tens n) :
    (∃ φ : Tens n, ∀ a b c, ⟪φ, dm σ (prodT a b c)⟫_ℝ = ⟪C, prodT a b c⟫_ℝ) ↔
      C ∈ LinearMap.range (dm σ) :=

theorem realized_sym (σ : Equiv.Perm (Fin 3)) (hσ : σ * σ = 1) (C : Tens n) :
    (∃ φ : Tens n, ∀ a b c, ⟪φ, dp σ (prodT a b c)⟫_ℝ = ⟪C, prodT a b c⟫_ℝ) ↔
      C ∈ LinearMap.range (dp σ) :=

theorem realized_alt_both (C : Tens n) :
    (∃ φ₁ φ₂ : Tens n, ∀ a b c, ⟪φ₁, dm s12 (prodT a b c)⟫_ℝ + ⟪φ₂, dm s23 (prodT a b c)⟫_ℝ =
      ⟪C, prodT a b c⟫_ℝ) ↔ C ∈ (symT n)ᗮ := by

theorem realized_sym_both (C : Tens n) :
    (∃ φ₁ φ₂ : Tens n, ∀ a b c, ⟪φ₁, dp s12 (prodT a b c)⟫_ℝ + ⟪φ₂, dp s23 (prodT a b c)⟫_ℝ =
      ⟪C, prodT a b c⟫_ℝ) ↔ C ∈ (altT n)ᗮ := by

theorem finrank_range_dm_s23 :
    finrank ℝ (LinearMap.range (dm (n := n) s23)) = n * n.choose 2 :=
```

**Differences.** The space is `V = ℝⁿ` with the standard inner product and
`V^{⊗3} = EuclideanSpace ℝ (Fin 3 → Fin n)`. Every `n`-dimensional real inner-product
space is isometric to `ℝⁿ`, so this loses nothing, but the transfer is not stated. A
trilinear functional is identified with its coefficient tensor through the inner product,
as in the note.

`alt_feature` shows that the feature is `(I - s_12)(a ⊗ b ⊗ c) = a ⊗ b ⊗ c - b ⊗ a ⊗ c`, i.e.
Lean's `a ∧ b` is `a ⊗ b - b ⊗ a`. In `realized_alt` a readout `φ` of the feature is the
trilinear function `(a, b, c) ↦ ⟪φ, (I - s)(a ⊗ b ⊗ c)⟫`, and the functionals of this form are
exactly those with coefficient tensor in `im(I - s)`, for `s = s_12` and for `s = s_23`;
`realized_sym` is the same for the symmetric features. `realized_alt_both` and
`realized_sym_both` are the "together" statements for sums of readouts of the two placements, and
`alternating_access` and `symmetric_access` the equalities of subspaces behind them, with `⊔` for
the note's sum. `readout_coeff` is the version of `realized_alt` for all tensors `t` in place of
the products `a ⊗ b ⊗ c`. The "in particular" sentences match `no_symmetric_from_alternating` and
`no_alternating_from_symmetric`, which allow both placements at once; "either" is the case
`φ₂ = 0` or `φ₁ = 0`. `im(I - s_12) = Λ²V ⊗ V`, the tensors antisymmetric in the first two slots,
is `range_dm_eq_ker` (next section).

The dimension formulas in `linaccess_dims` match the note's formulas exactly:
`C(n+2,3)` for `Sym³V`, `C(n,3)` for `Λ³V`, `(2/3) n (n² - 1)` for the standard isotype (as
a real number), `C(n,3) + (1/3) n (n² - 1)` and `n C(n,2)` for `im(I - s_12)` (the first in
`ℝ`, the second in `ℕ`), and `n³ - C(n+2,3)` for `(Sym³V)^⊥` (natural-number subtraction,
which does not truncate here because the proof derives it from
`dim Sym³V + dim (Sym³V)^⊥ = n³`). `finrank_range_dm_s23` is the dimension `n C(n,2)` of the other
placement. `stdT n` is defined as `(Sym³V ⊕ Λ³V)^⊥`, the note's "the rest"; `mem_stdT_iff` (next
section) describes it by the action of `S₃`.

### The worked case `n = 26` and the paragraphs after it (unnumbered)

**Note.** For `n = 26` the isotypes have dimensions `3276`, `2600` and `11700`; either
placement realizes `8450 = 325·26` dimensions, and the two together `14300 = 17576 - 3276 =
8450 + 8450 - 2600`, the two images intersecting exactly in the sign isotype. Nonlinear heads
are outside the proposition: on triples with `a, b, c` linearly independent the two alternating
features determine `a ⊗ b ⊗ c`, while they vanish when `a = b = c`. `I - s_12` is `2I` on the sign
isotype, zero on the trivial one and of rank one on each copy of the two-dimensional standard
representation, so `im(I - s_12)` is the sign isotype plus half of the standard one. With identity
covariance the best `R²` of a linear readout on a target with coefficient tensor `C` is
`‖PC‖²/‖C‖²`, `P` the projector onto the realized functionals. For the targets in the `𝟐𝟕𝟑` inside
`V ⊗ 𝔣₄`, antisymmetric in the last two slots, a third standard and two thirds sign isotype, the
ceilings are `3/4` for `(a ∧ b) ⊗ c`, `1` for `a ⊗ (b ∧ c)`, `1/3` for symmetric features in both
placements, `1/4` for the symmetric feature in slots 1 and 2 and `0` in slots 2 and 3.

**Lean.** `OAG/Placements.lean`:

```lean
theorem range_dm_eq_ker (σ : Equiv.Perm (Fin 3)) (hσ : σ * σ = 1) :
    LinearMap.range (dm (n := n) σ) = LinearMap.ker (dp σ) := by

theorem range_dm_inf :
    LinearMap.range (dm (n := n) s12) ⊓ LinearMap.range (dm (n := n) s23) = altT n := by

theorem range_dp_inf :
    LinearMap.range (dp (n := n) s12) ⊓ LinearMap.range (dp (n := n) s23) = symT n := by

theorem placements_26 :
    finrank ℝ (symT 26) = 3276 ∧ finrank ℝ (altT 26) = 2600 ∧ finrank ℝ (stdT 26) = 11700 ∧
      finrank ℝ (LinearMap.range (dm (n := 26) s12)) = 8450 ∧
      finrank ℝ (LinearMap.range (dm (n := 26) s12) ⊔ LinearMap.range (dm (n := 26) s23) :
        Submodule ℝ (Tens 26)) = 14300 ∧
      finrank ℝ (LinearMap.range (dm (n := 26) s12) ⊓ LinearMap.range (dm (n := 26) s23) :
        Submodule ℝ (Tens 26)) = 2600 := by

theorem alternating_determines (h : LinearIndependent ℝ ![a, b, c])
    (h1 : dm s12 (prodT a b c) = dm s12 (prodT a' b' c'))
    (h2 : dm s23 (prodT a b c) = dm s23 (prodT a' b' c')) : prodT a b c = prodT a' b' c' := by

theorem alternating_vanish (a : EuclideanSpace ℝ (Fin n)) :
    dm s12 (prodT a a a) = 0 ∧ dm s23 (prodT a a a) = 0 ∧
      ∀ t : ℝ, prodT (t • a) (t • a) (t • a) = t ^ 3 • prodT a a a := by
```

`OAG/Isotypes.lean`, the isotypes and the ceilings:

```lean
theorem dm_isotypes :
    (∀ t ∈ altT n, dm s12 t = (2 : ℝ) • t) ∧ ∀ t ∈ symT n, dm s12 t = 0 := by

theorem mem_stdT_iff (t : Tens n) :
    t ∈ stdT n ↔ t + permT (s12 * s23) t + permT (s23 * s12) t = 0 := by

theorem two_mul_finrank_map_dm {U : Submodule ℝ (Tens n)}
    (hU : ∀ σ, ∀ t ∈ U, permT σ t ∈ U) (hle : U ≤ stdT n) :
    2 * finrank ℝ (U.map (dm s12)) = finrank ℝ U := by

theorem finrank_map_dm_of_two {U : Submodule ℝ (Tens n)}
    (hU : ∀ σ, ∀ t ∈ U, permT σ t ∈ U) (hle : U ≤ stdT n) (h2 : finrank ℝ U = 2) :
    finrank ℝ (U.map (dm s12)) = 1 := by

theorem range_dm_eq_sup :
    LinearMap.range (dm (n := n) s12) = altT n ⊔ (stdT n).map (dm s12) ∧
      (stdT n).map (dm s12) ≤ stdT n ∧ Disjoint (altT n) ((stdT n).map (dm s12)) ∧
      2 * finrank ℝ ((stdT n).map (dm s12)) = finrank ℝ (stdT n) :=

theorem ceiling_eq (S : Submodule ℝ (Tens n)) (C : Tens n) :
    (∀ D ∈ S, ‖C‖ ^ 2 - ‖S.starProjection C‖ ^ 2 ≤ ‖C - D‖ ^ 2) ∧
      ‖C - S.starProjection C‖ ^ 2 = ‖C‖ ^ 2 - ‖S.starProjection C‖ ^ 2 := by

theorem ceilings {C : Tens n} (h23 : permT s23 C = -C)
    (hsign : ‖(altT n).starProjection C‖ ^ 2 = 2 / 3 * ‖C‖ ^ 2) :
    ‖(LinearMap.range (dm s12)).starProjection C‖ ^ 2 = 3 / 4 * ‖C‖ ^ 2 ∧
      ‖(LinearMap.range (dm s23)).starProjection C‖ ^ 2 = 1 * ‖C‖ ^ 2 ∧
      ‖(LinearMap.range (dp s12) ⊔ LinearMap.range (dp s23)).starProjection C‖ ^ 2 =
        1 / 3 * ‖C‖ ^ 2 ∧
      ‖(LinearMap.range (dp s12)).starProjection C‖ ^ 2 = 1 / 4 * ‖C‖ ^ 2 ∧
      ‖(LinearMap.range (dp s23)).starProjection C‖ ^ 2 = 0 * ‖C‖ ^ 2 := by
```

**Differences.** `alternating_determines` says that two triples with the same two features have
the same tensor `a ⊗ b ⊗ c` when the first of them is linearly independent; no reconstruction
formula is given. `mem_stdT_iff` says that `stdT` consists of the tensors killed by `1 + c + c²`,
`c` the three-cycle. On an irreducible representation of `S₃` this element is `3` when the
three-cycles act trivially (the trivial and the sign representation) and `0` on the standard one, so
`stdT` is the standard isotype; that sentence about `S₃` is not itself a Lean theorem.
`finrank_map_dm_of_two` is the rank one on every two-dimensional subspace of `stdT` that the slot
permutations preserve, and `range_dm_eq_sup` the decomposition of `im(I - s_12)`.

`ceiling_eq` says that `‖C - D‖²` over the realized functionals `D` has the least value
`‖C‖² - ‖PC‖²`, and `ceilings` has the five ratios.

`OAG/Ceilings.lean`, the same as statements on a population. `tri C (a, b, c)` is
`⟪C, a ⊗ b ⊗ c⟫` and `rSq ν y z` is one minus the mean squared error of `z` over the variance of `y`:

```lean
noncomputable def rSq (ν : Measure Ω) (y z : Ω → ℝ) : ℝ :=
  1 - (∫ p, (y p - z p) ^ 2 ∂ν) / ∫ p, (y p - ∫ q, y q ∂ν) ^ 2 ∂ν

noncomputable def tri (C : Tens n)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪C, prodT p.1 p.2.1 p.2.2⟫_ℝ

theorem white_ceiling (S : Submodule ℝ (Tens n)) {C : Tens n} (hC : C ≠ 0) :
    IsGreatest {R | ∃ D ∈ S, ∃ r : ℝ,
        R = rSq (μ.prod (μ.prod μ)) (tri C) fun p => tri D p + r}
      (‖S.starProjection C‖ ^ 2 / ‖C‖ ^ 2) := by

theorem stdGaussian_white (n : ℕ) :
    (∀ i, MemLp (fun x : EuclideanSpace ℝ (Fin n) => x i) 2
      (stdGaussian (EuclideanSpace ℝ (Fin n)))) ∧
      (∀ i, ∫ x, x i ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) = 0) ∧
      ∀ i j, ∫ x, x i * x j ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) = if i = j then 1 else 0 := by

theorem gaussian_ceilings {n : ℕ} {C : Tens n} (hC : C ≠ 0) (h23 : permT s23 C = -C)
    (hsign : ‖(altT n).starProjection C‖ ^ 2 = 2 / 3 * ‖C‖ ^ 2) :
    let γ :=

theorem zero_ceiling_alt (hτ : MeasurePreserving (fun p : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => (p.2.1, p.1, p.2.2)) ν ν)
    (hφ : ∀ φ : Tens n, MemLp (fun p => ⟪φ, dm s12 (prodT p.1 p.2.1 p.2.2)⟫_ℝ) 2 ν)
    {y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hy : MemLp y 2 ν) (hsymm : ∀ a b c, y (b, a, c) = y (a, b, c))
    (hv : 0 < ∫ p, (y p - ∫ q, y q ∂ν) ^ 2 ∂ν) :
    IsGreatest {R | ∃ (φ : Tens n) (r : ℝ),
      R = rSq ν y fun p => ⟪φ, dm s12 (prodT p.1 p.2.1 p.2.2)⟫_ℝ + r} 0 := by

theorem zero_ceiling_no_intercept (hτ : MeasurePreserving (fun p : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => (p.2.1, p.1, p.2.2)) ν ν)
    (hφ : ∀ φ : Tens n, MemLp (fun p => ⟪φ, dm s12 (prodT p.1 p.2.1 p.2.2)⟫_ℝ) 2 ν)
    {y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hy : MemLp y 2 ν) (hsymm : ∀ a b c, y (b, a, c) = y (a, b, c))
    (hv : 0 < ∫ p, (y p - ∫ q, y q ∂ν) ^ 2 ∂ν) :
    IsGreatest {R | ∃ φ : Tens n, R = rSq ν y fun p => ⟪φ, dm s12 (prodT p.1 p.2.1 p.2.2)⟫_ℝ}
      (-(∫ q, y q ∂ν) ^ 2 / ∫ p, (y p - ∫ q, y q ∂ν) ^ 2 ∂ν) := by

theorem zero_ceiling_sym (hτ : MeasurePreserving (fun p : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => (p.1, p.2.2, p.2.1)) ν ν)
    (hφ : ∀ φ : Tens n, MemLp (fun p => ⟪φ, dp s23 (prodT p.1 p.2.1 p.2.2)⟫_ℝ) 2 ν)
    {y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hy : MemLp y 2 ν) (hanti : ∀ a b c, y (a, c, b) = -y (a, b, c))
    (hv : 0 < ∫ p, (y p - ∫ q, y q ∂ν) ^ 2 ∂ν) :
    IsGreatest {R | ∃ (φ : Tens n) (r : ℝ),
      R = rSq ν y fun p => ⟪φ, dp s23 (prodT p.1 p.2.1 p.2.2)⟫_ℝ + r} 0 := by
```

In `white_ceiling` the slots are independent with one common law `μ` of mean zero and identity
covariance; `stdGaussian_white` says that the standard Gaussian is such a law.
`gaussian_ceilings` has the five numbers for one target `C ≠ 0` with the two stated properties; for a
subspace of such targets the average is the same number. The zero ceilings only need the
population to be invariant under the exchange of the two slots of the feature, which is less than
exchangeability of all three, and only that the target changes in the stated way under that
exchange. Not formalized: the `F_4` facts about `V` (the only invariant trilinear form is the
polarized cubic norm, and the `𝟐𝟕𝟑` inside `V ⊗ 𝔣₄` has the two stated properties;
[FitchPairChannels]), and the training check, which rests on the scripts in `../code/`.

### Paragraph "Reading the alternating part from the weights"

**Note.** With `B = S + A`, `S` symmetric and `A` antisymmetric, only `S` contributes to `x^T B y`
when `x = y`. A real antisymmetric matrix of rank `2m` is
`A = Σ_k σ_k (u_k v_k^T - v_k u_k^T)` with `σ_1 ≥ ... ≥ σ_m > 0` and `u_1, v_1, ..., u_m, v_m`
orthonormal [hornjohnson], so that
`x^T A y = Σ_k σ_k (⟨u_k, x⟩⟨v_k, y⟩ - ⟨v_k, x⟩⟨u_k, y⟩)`. The nonzero eigenvalues of `A` are
`±iσ_k`, its nonzero singular values the `σ_k`, each twice, and the planes `span(u_k, v_k)` are
determined by `A` when the `σ_k` are distinct. With `B = I`, `P = I` and `Q = Ω` the
same pairing is symmetric in one pair of frames and antisymmetric in another.

**Lean.** `OAG/Antisymmetric.lean` (`skew_canonical` is the same for an operator of a
finite-dimensional real inner-product space) and `OAG/Isotypes.lean`:

```lean
theorem antisymmetric_canonical {n : Type*} [Fintype n] (A : Matrix n n ℝ)
    (hA : Aᵀ = -A) :
    ∃ (m : ℕ) (σ : Fin m → ℝ) (u v : Fin m → EuclideanSpace ℝ n), (∀ k, 0 < σ k) ∧ Antitone σ ∧
      Orthonormal ℝ (Sum.elim u v) ∧
      A = ∑ k, σ k • (vecMulVec (u k) (v k) - vecMulVec (v k) (u k)) ∧
      A.rank = 2 * m ∧
      (∀ x y : n → ℝ, x ⬝ᵥ A *ᵥ y =
        ∑ k, σ k * ((u k ⬝ᵥ x) * (v k ⬝ᵥ y) - (v k ⬝ᵥ x) * (u k ⬝ᵥ y))) ∧
      ∀ k, A *ᵥ v k = σ k • (u k).ofLp ∧ A *ᵥ u k = -(σ k • (v k).ofLp) := by
```

```lean
theorem only_symmetric {m : Type*} [Fintype m] (S A : Matrix m m ℝ) (hA : A.transpose = -A)
    (x : m → ℝ) : x ⬝ᵥ (S + A).mulVec x = x ⬝ᵥ S.mulVec x := by

theorem frames_example :
    let B : Matrix (Fin 2) (Fin 2) ℝ :=
```

The sentences after the display:

```lean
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
```

**Differences.** None in content. The last hypothesis of `antisymmetric_spectrum` is the last clause
of `antisymmetric_canonical`. The singular values are read from `Aᵀ A`: `u_k` and `v_k` are
eigenvectors with eigenvalue `σ_k²`, and `A` is zero on their orthogonal complement. That the planes
are determined by `A` when the `σ_k` are distinct is the last clause: the plane of `σ_k` is the
eigenspace of `Aᵀ A` for `σ_k²`. That the coefficient tensor of a readout of `(a ∧ b) ⊗ c` is
antisymmetric in its first two slots is `realized_alt` with `range_dm_eq_ker`.

## Section 8

### The bound on tokens and heads (unnumbered)

**Note.** When the edge maps are invertible, a multi-head layer on causal tokens whose loops have
no common invariant subspace over `ℂ`, on a fiber of dimension at least two, needs at least four
tokens and at least three heads; Example 3.10 meets both bounds.

**Lean.** `OAG/TwoHeadGeneral.lean`:

```lean
theorem needs_four_tokens_three_heads [FiniteDimensional ℝ W] (h2 : 2 ≤ finrank ℝ W)
    {n N : ℕ} [NeZero n] (α : Fin N → Fin n → Fin n → ℝ) (M : Fin N → W →ₗ[ℝ] W)
    (T : Fin n → Fin n → W ≃ₗ[ℝ] W)
    (hT : ∀ i j, j ≤ i → (T i j : W →ₗ[ℝ] W) = ∑ h, α h i j • M h)
    (hirr : ∀ S : Submodule ℂ (ℂ ⊗[ℝ] W), (∀ i j, j ≤ i → ∀ x ∈ S,
      (nfLoop (WQ := fun _ => W) (WK := fun _ => W) T 0 i j : W →ₗ[ℝ] W).baseChange ℂ x ∈ S) →
        S = ⊥ ∨ S = ⊤) : 4 ≤ n ∧ 3 ≤ N := by
```

**Differences.** None in content. The hypothesis is the statement that every subspace of
`ℂ ⊗ W` invariant under all loops is `0` or everything; `threeHead_not_split` proves it for
Example 3.10. The other sentences of Section 8 on heads that fill the model width, on two
overlapping heads and on generic head maps are `headSum_directSum`, `twoHead_commute` and
`generic_twoHead` above.

### Generic invertibility of the edge maps of a whole layer (unnumbered)

**Note.** The effective edge maps of a whole layer are generically invertible once on every edge the
ranks of the head maps with nonzero weight add up to at least the model width.

**Lean.** `OAG/ParameterCount.lean`:

```lean
theorem generic_invertible_of_ranks (ρ : H → ℕ) {routed : ι → ι → Prop} (α : H → ι → ι → ℝ)
    (hα : ∀ i j, routed j i →
      Fintype.card n ≤ ∑ h ∈ Finset.univ.filter (fun h => α h i j ≠ 0), ρ h) :
    Generic fun M : (∀ h, Matrix n (Fin (ρ h)) ℝ) × (∀ h, Matrix (Fin (ρ h)) n ℝ) =>
      ∀ i j, routed j i → (∑ h, α h i j • (M.1 h * M.2 h)).det ≠ 0 := by

theorem det_eq_zero_of_ranks (ρ : H → ℕ) (α : H → ι → ι → ℝ) {i j : ι}
    (hα : ∑ h ∈ Finset.univ.filter (fun h => α h i j ≠ 0), ρ h < Fintype.card n)
    (O : ∀ h, Matrix n (Fin (ρ h)) ℝ) (P : ∀ h, Matrix (Fin (ρ h)) n ℝ) :
    (∑ h, α h i j • (O h * P h)).det = 0 := by
```

**Differences.** The head maps are `M_h = O_h P_h` through a space of dimension `ρ h`, and "generic"
is an open dense set of the pairs `(O, P)`. On each routed edge only the heads with nonzero weight
count; for softmax weights these are all heads. `det_eq_zero_of_ranks` shows that this condition is
needed: when the ranks of the heads with nonzero weight add up to less than the width, the edge map
is singular for every choice of head maps.

## Every place where the Lean statement is weaker than or different from the note

Generalizations that only make Lean stronger (commutative ring instead of real field, arbitrary
linear maps where the note assumes invertible ones, a complete normed algebra instead of `gl(W)`)
are not repeated here.

1. The edge family is given as an isomorphism on every ordered pair, routed or not, in Theorem
   3.3, Lemma 3.2, Corollaries 3.4, 3.5 and 3.7, Proposition 3.6, Remark 5.4 and the paragraph
   after Lemma 5.2, while the note assumes invertibility on routed edges only. With self-edges
   and a root the extension exists (`exists_equiv_extension`). Proposition 4.3 and Corollary 4.4
   are also stated for maps on the routed edges (`gauge_reduction_iff`, `complete_graph_iff`).
2. Section 2, the two scalar heads (`scalarHeads_factor_iff`, `scalarHeads_generic`): on three
   causal tokens.
3. Proposition 4.3: the identification of the move condition with simple connectivity is not
   formalized. The Lean hypothesis `hsc` is exactly the note's combinatorial hypothesis, so this
   concerns only the parenthetical remark.
4. Corollary 3.4 (`starproj_tfae`, `starproj_scalar_attention`): the scalars are units of `K` in
   all three conditions, where the note says "scalar multiple" and derives nonzero from
   invertibility with nonzero fibers; over a field and nonzero fibers the two agree.
5. Proposition 3.6: parts (1) and (2) are stated for all pairs, (3) both on routed edges and on all
   pairs. The parameter count after it is a codimension of tangent spaces
   (`generic_layer_parameters`).
6. "Generic" (the paragraphs after Propositions 3.6 and 3.8, Section 8) is an open dense set of
   real matrices, for fixed weights.
7. Proposition 3.12 (`role_leading_log`): the hypothesis that `T_ε(x, y)` tends to the identity is
   explicit.
8. Remark 3.14 (`OAG/Scores.lean`): `W` is `ℝⁿ` with an orthonormal basis, so operators are
   matrices.
9. Example 3.13 (`sc_eq_H3`, `rank_beta`, `ker_beta`, `beta_der`, `finrank_der`,
   `jordan_basis`, `sc_comm`, `sc_unit`): over `ℚ`; the table is `H₃(𝕆)` by `sc_eq_H3` only up to
   reading the Lean definitions of the octonions and of `H₃`; the `F_4`
   decomposition `Λ²V = 𝟓𝟐 ⊕ 𝟐𝟕𝟑`, irreducibility, `ker β = 𝟐𝟕𝟑` as an `F_4`-module, `Der J ≅ 𝔣₄`
   (beyond `dim Der J = 52`, which is `finrank_der`), the small-loop law and the Cartan parity are
   cited.
10. Proposition 6.1: `V = ℝⁿ` only. That the tensors killed by `1 + c + c²` form the standard
    isotype is read off the character table of `S₃`. The ceilings are stated for one target with the
    properties of the `𝟐𝟕𝟑`; that the `𝟐𝟕𝟑` has them is cited.
11. Not formalized at all: Examples 2.2 and 5.5, Remark 4.6, the reading of Theorem 3.3 on a
    bipartite graph in Section 1, and the numerical checks of Section 7. Example 4.9 is proved in
    `lean/RotationSeparation`, not here.
