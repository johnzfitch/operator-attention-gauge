/-
Two further checks on the Albert table of `OAG/Albert.lean`.

1. The table is a Jordan algebra: the linearized Jordan identity
   `[L_a, L_{b∘c}] + [L_b, L_{c∘a}] + [L_c, L_{a∘b}] = 0` holds on all basis triples. Over `ℚ`
   (characteristic 0) this is equivalent to `[L_x, L_{x²}] = 0` for all `x`.
2. The image of `β` consists of derivations: every `[L_{v_a}, L_{v_b}]` satisfies
   `D(x ∘ y) = D x ∘ y + x ∘ D y`. With `rank_beta`, the image of `β` is a 52-dimensional
   space of derivations of `J`. That `Der J` itself has dimension 52, so that the image is all
   of `Der J`, is `finrank_der` in `OAG/AlbertDerDim.lean`.

Both use `native_decide` for the finite computation.
-/
import OAG.Albert

-- `native_decide` is used deliberately for the finite checks; see the module docstring.
set_option linter.style.native false

namespace OAG.Albert

open Matrix

/-! ### Jordan identity -/

/-- `L` of a basis vector, tabulated. -/
def LbArr : Array (Array (Array ℚ)) :=
  Array.ofFn fun a : Fin 27 => Array.ofFn fun p : Fin 27 => Array.ofFn fun q : Fin 27 => sc a q p

def Lb (a : Fin 27) : Matrix (Fin 27) (Fin 27) ℚ :=
  Matrix.of fun p q => ((LbArr[a.val]!)[p.val]!)[q.val]!

theorem Lb_eq : ∀ a : Fin 27, Lmat (Pi.single a 1) = Lb a := by native_decide

/-- `L_{b_a ∘ b_b} = Σ_k sc a b k • L_{b_k}`. -/
def Lprod (a b : Fin 27) : Matrix (Fin 27) (Fin 27) ℚ := ∑ k, sc a b k • Lb k

/-- The linearized Jordan expression on three basis vectors. -/
def jordanLin (a b c : Fin 27) : Matrix (Fin 27) (Fin 27) ℚ :=
  (Lb a * Lprod b c - Lprod b c * Lb a) + (Lb b * Lprod c a - Lprod c a * Lb b)
    + (Lb c * Lprod a b - Lprod a b * Lb c)

/-! Tabulated copies, so that compiled evaluation does not recompute `Lprod` entry by entry. -/

def LprodArr : Array (Array (Array (Array ℚ))) :=
  Array.ofFn fun a : Fin 27 => Array.ofFn fun b : Fin 27 => Array.ofFn fun p : Fin 27 =>
    Array.ofFn fun q : Fin 27 => Lprod a b p q

def LprodTab (a b : Fin 27) : Matrix (Fin 27) (Fin 27) ℚ :=
  Matrix.of fun p q => (((LprodArr[a.val]!)[b.val]!)[p.val]!)[q.val]!

theorem Lprod_eq_tab : ∀ a b : Fin 27, Lprod a b = LprodTab a b := by native_decide

def jordanLinT (a b c : Fin 27) : Matrix (Fin 27) (Fin 27) ℚ :=
  (Lb a * LprodTab b c - LprodTab b c * Lb a) + (Lb b * LprodTab c a - LprodTab c a * Lb b)
    + (Lb c * LprodTab a b - LprodTab a b * Lb c)

theorem jordanLin_eq_T (a b c : Fin 27) : jordanLin a b c = jordanLinT a b c := by
  simp only [jordanLin, jordanLinT, Lprod_eq_tab]

/-! One check per first index, so that the checks can be elaborated in parallel. -/

theorem jordanT_0 : ∀ b c : Fin 27, (0 : Fin 27) ≤ b → b ≤ c → jordanLinT 0 b c = 0 := by
  native_decide

theorem jordanT_1 : ∀ b c : Fin 27, (1 : Fin 27) ≤ b → b ≤ c → jordanLinT 1 b c = 0 := by
  native_decide

theorem jordanT_2 : ∀ b c : Fin 27, (2 : Fin 27) ≤ b → b ≤ c → jordanLinT 2 b c = 0 := by
  native_decide

theorem jordanT_3 : ∀ b c : Fin 27, (3 : Fin 27) ≤ b → b ≤ c → jordanLinT 3 b c = 0 := by
  native_decide

theorem jordanT_4 : ∀ b c : Fin 27, (4 : Fin 27) ≤ b → b ≤ c → jordanLinT 4 b c = 0 := by
  native_decide

theorem jordanT_5 : ∀ b c : Fin 27, (5 : Fin 27) ≤ b → b ≤ c → jordanLinT 5 b c = 0 := by
  native_decide

theorem jordanT_6 : ∀ b c : Fin 27, (6 : Fin 27) ≤ b → b ≤ c → jordanLinT 6 b c = 0 := by
  native_decide

theorem jordanT_7 : ∀ b c : Fin 27, (7 : Fin 27) ≤ b → b ≤ c → jordanLinT 7 b c = 0 := by
  native_decide

theorem jordanT_8 : ∀ b c : Fin 27, (8 : Fin 27) ≤ b → b ≤ c → jordanLinT 8 b c = 0 := by
  native_decide

theorem jordanT_9 : ∀ b c : Fin 27, (9 : Fin 27) ≤ b → b ≤ c → jordanLinT 9 b c = 0 := by
  native_decide

theorem jordanT_10 : ∀ b c : Fin 27, (10 : Fin 27) ≤ b → b ≤ c → jordanLinT 10 b c = 0 := by
  native_decide

theorem jordanT_11 : ∀ b c : Fin 27, (11 : Fin 27) ≤ b → b ≤ c → jordanLinT 11 b c = 0 := by
  native_decide

theorem jordanT_12 : ∀ b c : Fin 27, (12 : Fin 27) ≤ b → b ≤ c → jordanLinT 12 b c = 0 := by
  native_decide

theorem jordanT_13 : ∀ b c : Fin 27, (13 : Fin 27) ≤ b → b ≤ c → jordanLinT 13 b c = 0 := by
  native_decide

theorem jordanT_14 : ∀ b c : Fin 27, (14 : Fin 27) ≤ b → b ≤ c → jordanLinT 14 b c = 0 := by
  native_decide

theorem jordanT_15 : ∀ b c : Fin 27, (15 : Fin 27) ≤ b → b ≤ c → jordanLinT 15 b c = 0 := by
  native_decide

theorem jordanT_16 : ∀ b c : Fin 27, (16 : Fin 27) ≤ b → b ≤ c → jordanLinT 16 b c = 0 := by
  native_decide

theorem jordanT_17 : ∀ b c : Fin 27, (17 : Fin 27) ≤ b → b ≤ c → jordanLinT 17 b c = 0 := by
  native_decide

theorem jordanT_18 : ∀ b c : Fin 27, (18 : Fin 27) ≤ b → b ≤ c → jordanLinT 18 b c = 0 := by
  native_decide

theorem jordanT_19 : ∀ b c : Fin 27, (19 : Fin 27) ≤ b → b ≤ c → jordanLinT 19 b c = 0 := by
  native_decide

theorem jordanT_20 : ∀ b c : Fin 27, (20 : Fin 27) ≤ b → b ≤ c → jordanLinT 20 b c = 0 := by
  native_decide

theorem jordanT_21 : ∀ b c : Fin 27, (21 : Fin 27) ≤ b → b ≤ c → jordanLinT 21 b c = 0 := by
  native_decide

theorem jordanT_22 : ∀ b c : Fin 27, (22 : Fin 27) ≤ b → b ≤ c → jordanLinT 22 b c = 0 := by
  native_decide

theorem jordanT_23 : ∀ b c : Fin 27, (23 : Fin 27) ≤ b → b ≤ c → jordanLinT 23 b c = 0 := by
  native_decide

theorem jordanT_24 : ∀ b c : Fin 27, (24 : Fin 27) ≤ b → b ≤ c → jordanLinT 24 b c = 0 := by
  native_decide

theorem jordanT_25 : ∀ b c : Fin 27, (25 : Fin 27) ≤ b → b ≤ c → jordanLinT 25 b c = 0 := by
  native_decide

theorem jordanT_26 : ∀ b c : Fin 27, (26 : Fin 27) ≤ b → b ≤ c → jordanLinT 26 b c = 0 := by
  native_decide

/-- The linearized Jordan identity on all basis triples `a ≤ b ≤ c`. -/
theorem jordan_sorted (a b c : Fin 27) (hab : a ≤ b) (hbc : b ≤ c) : jordanLin a b c = 0 := by
  rw [jordanLin_eq_T]
  fin_cases a
  · exact jordanT_0 b c hab hbc
  · exact jordanT_1 b c hab hbc
  · exact jordanT_2 b c hab hbc
  · exact jordanT_3 b c hab hbc
  · exact jordanT_4 b c hab hbc
  · exact jordanT_5 b c hab hbc
  · exact jordanT_6 b c hab hbc
  · exact jordanT_7 b c hab hbc
  · exact jordanT_8 b c hab hbc
  · exact jordanT_9 b c hab hbc
  · exact jordanT_10 b c hab hbc
  · exact jordanT_11 b c hab hbc
  · exact jordanT_12 b c hab hbc
  · exact jordanT_13 b c hab hbc
  · exact jordanT_14 b c hab hbc
  · exact jordanT_15 b c hab hbc
  · exact jordanT_16 b c hab hbc
  · exact jordanT_17 b c hab hbc
  · exact jordanT_18 b c hab hbc
  · exact jordanT_19 b c hab hbc
  · exact jordanT_20 b c hab hbc
  · exact jordanT_21 b c hab hbc
  · exact jordanT_22 b c hab hbc
  · exact jordanT_23 b c hab hbc
  · exact jordanT_24 b c hab hbc
  · exact jordanT_25 b c hab hbc
  · exact jordanT_26 b c hab hbc

theorem Lprod_comm (a b : Fin 27) : Lprod a b = Lprod b a := by
  simp only [Lprod, sc_comm a b]

theorem jordanLin_swap12 (a b c : Fin 27) : jordanLin a b c = jordanLin b a c := by
  unfold jordanLin
  conv_rhs => rw [Lprod_comm a c, Lprod_comm c b, Lprod_comm b a]
  abel

theorem jordanLin_swap23 (a b c : Fin 27) : jordanLin a b c = jordanLin a c b := by
  unfold jordanLin
  conv_rhs => rw [Lprod_comm c b, Lprod_comm b a, Lprod_comm a c]
  abel

/-- The linearized Jordan identity on all basis triples. -/
theorem jordan_basis (a b c : Fin 27) : jordanLin a b c = 0 := by
  rcases le_total a b with hab | hab <;> rcases le_total b c with hbc | hbc <;>
    rcases le_total a c with hac | hac
  all_goals first
    | exact jordan_sorted a b c hab hbc
    | (rw [jordanLin_swap23]; exact jordan_sorted a c b hac hbc)
    | (rw [jordanLin_swap12]; exact jordan_sorted b a c hab hac)
    | (rw [jordanLin_swap12, jordanLin_swap23]; exact jordan_sorted b c a hbc hac)
    | (rw [jordanLin_swap23, jordanLin_swap12]; exact jordan_sorted c a b hac hab)
    | (rw [jordanLin_swap12, jordanLin_swap23, jordanLin_swap12]; exact jordan_sorted c b a hbc hab)

/-! ### The image of β consists of derivations -/

/-- `D` (acting by `D b_q = Σ_p D_{pq} b_p`) is a derivation of the table, on basis vectors. -/
def IsDer (D : Matrix (Fin 27) (Fin 27) ℚ) : Prop :=
  ∀ i j m : Fin 27,
    ∑ k, sc i j k * D m k = ∑ n, D n i * sc n j m + ∑ n, D n j * sc i n m

instance (D : Matrix (Fin 27) (Fin 27) ℚ) : Decidable (IsDer D) := by
  unfold IsDer; infer_instance

/-- The derivations form a subspace. -/
def derSub : Submodule ℚ (Matrix (Fin 27) (Fin 27) ℚ) where
  carrier := {D | IsDer D}
  add_mem' {D E} hD hE i j m := by
    have h1 := hD i j m
    have h2 := hE i j m
    simp only [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib, h1, h2]
    ring
  zero_mem' i j m := by simp
  smul_mem' c D hD i j m := by
    have h1 := hD i j m
    simp only [Matrix.smul_apply, smul_eq_mul]
    simp only [mul_left_comm _ c, ← Finset.mul_sum, mul_assoc c, h1]
    ring

/-- Row `p` of `β`, as a matrix. -/
def betaRow (M : Matrix Pair (Fin 27 × Fin 27) ℚ) (p : Pair) : Matrix (Fin 27) (Fin 27) ℚ :=
  Matrix.of fun s t => M p (s, t)

/-- The 52 certificate rows are derivations. -/
theorem certRows_der : ∀ k : Fin 52, IsDer (betaRow betaTab (R k)) := by native_decide

/-- Every `[L_{v_a}, L_{v_b}]` is a derivation of `J`. -/
theorem beta_der (p : Pair) : betaRow betaMat p ∈ derSub := by
  rw [betaMat_eq_betaTab, cert_factor]
  have : betaRow (Xmat * betaTab.submatrix R id) p = ∑ k, Xmat p k • betaRow betaTab (R k) := by
    ext s t
    simp [betaRow, Matrix.mul_apply, Matrix.sum_apply]
  rw [this]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (certRows_der k)

end OAG.Albert
