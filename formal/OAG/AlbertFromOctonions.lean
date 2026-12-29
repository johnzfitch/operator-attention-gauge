/-
The Albert table of `OAG/AlbertData.lean` is the structure-constant table of `H₃(𝕆)`,
built here from scratch, so that "the table is the Albert algebra" holds by construction
rather than by trust in the external generator.

* The octonions are three Cayley–Dickson doublings of `ℚ`, with
  `(a, b)(c, d) = (ac - d̄ b, d a + b c̄)` and `conj (a, b) = (ā, -b)`, which is the
  standard construction of the octonions. As checks on the definition, `oct_alternative`
  shows that the associator is alternating on basis elements (so the algebra is
  alternative, the associator being trilinear) and `oct_not_assoc` that it is not
  associative.
* `H₃(𝕆)` is the space of Hermitian 3 × 3 octonion matrices
  `[[d₀, a₂, ā₁], [ā₂, d₁, a₀], [a₁, ā₀, d₂]]` with `X ∘ Y = (XY + YX)/2`, in the
  coordinates `(d₀, d₁, d₂, a₀, a₁, a₂)`.

`sc_eq_H3` says the imported structure constants are those of this product. The check
uses `native_decide`.
-/
import OAG.Albert

-- `native_decide` is used deliberately for the finite checks; see the module docstring.
set_option linter.style.native false

namespace OAG.Albert

/-! ### Cayley–Dickson doubling -/

/-- The level-`k` Cayley–Dickson algebra over `ℚ`, as nested pairs (dimension `2^k`). -/
def CD : ℕ → Type
  | 0 => ℚ
  | k + 1 => CD k × CD k

def cdZero : (k : ℕ) → CD k
  | 0 => (0 : ℚ)
  | k + 1 => (cdZero k, cdZero k)

def cdAdd : (k : ℕ) → CD k → CD k → CD k
  | 0, a, b => (show ℚ from a) + (show ℚ from b)
  | k + 1, x, y => (cdAdd k x.1 y.1, cdAdd k x.2 y.2)

def cdNeg : (k : ℕ) → CD k → CD k
  | 0, a => -(show ℚ from a)
  | k + 1, x => (cdNeg k x.1, cdNeg k x.2)

def cdSmul : (k : ℕ) → ℚ → CD k → CD k
  | 0, r, a => r * (show ℚ from a)
  | k + 1, r, x => (cdSmul k r x.1, cdSmul k r x.2)

def cdConj : (k : ℕ) → CD k → CD k
  | 0, a => a
  | k + 1, x => (cdConj k x.1, cdNeg k x.2)

/-- `(a, b)(c, d) = (ac - d̄ b, d a + b c̄)`. -/
def cdMul : (k : ℕ) → CD k → CD k → CD k
  | 0, a, b => (show ℚ from a) * (show ℚ from b)
  | k + 1, x, y =>
    (cdAdd k (cdMul k x.1 y.1) (cdNeg k (cdMul k (cdConj k y.2) x.2)),
      cdAdd k (cdMul k y.2 x.1) (cdMul k x.2 (cdConj k y.1)))

/-- The coordinates; index `i < 2^k` reads the first half, the rest the second half. -/
def cdCoord : (k : ℕ) → CD k → ℕ → ℚ
  | 0, a, _ => (show ℚ from a)
  | k + 1, x, i => if i < 2 ^ k then cdCoord k x.1 i else cdCoord k x.2 (i - 2 ^ k)

/-- The `i`-th basis element. -/
def cdUnit : (k : ℕ) → ℕ → CD k
  | 0, _ => (1 : ℚ)
  | k + 1, i => if i < 2 ^ k then (cdUnit k i, cdZero k) else (cdZero k, cdUnit k (i - 2 ^ k))

/-! ### The octonions -/

abbrev Oct := CD 3

def oZero : Oct := cdZero 3
def oAdd : Oct → Oct → Oct := cdAdd 3
def oSub (x y : Oct) : Oct := cdAdd 3 x (cdNeg 3 y)
def oMul : Oct → Oct → Oct := cdMul 3
def oConj : Oct → Oct := cdConj 3
def oSmul : ℚ → Oct → Oct := cdSmul 3
def oReal (r : ℚ) : Oct := cdSmul 3 r (cdUnit 3 0)
def oCoord (x : Oct) (i : Fin 8) : ℚ := cdCoord 3 x i.val
def oUnit (i : Fin 8) : Oct := cdUnit 3 i.val

/-- The associator `(xy)z - x(yz)`. -/
def oAssoc (x y z : Oct) : Oct := oSub (oMul (oMul x y) z) (oMul x (oMul y z))

/-- The associator is alternating on basis elements, so the algebra is alternative. -/
theorem oct_alternative : ∀ i j k : Fin 8,
    (∀ c, oCoord (oAdd (oAssoc (oUnit i) (oUnit j) (oUnit k))
      (oAssoc (oUnit j) (oUnit i) (oUnit k))) c = 0) ∧
    (∀ c, oCoord (oAdd (oAssoc (oUnit i) (oUnit j) (oUnit k))
      (oAssoc (oUnit i) (oUnit k) (oUnit j))) c = 0) := by
  native_decide

/-- The octonions are not associative. -/
theorem oct_not_assoc : ∃ i j k : Fin 8, ∃ c, oCoord (oAssoc (oUnit i) (oUnit j) (oUnit k)) c ≠ 0 :=
  by native_decide

/-! ### `H₃(𝕆)` -/

/-- A Hermitian octonion matrix `[[d₀, a₂, ā₁], [ā₂, d₁, a₀], [a₁, ā₀, d₂]]`. -/
structure H3 where
  d : Fin 3 → ℚ
  a : Fin 3 → Oct

/-- Its matrix entries. -/
def H3.ent (X : H3) : Fin 3 → Fin 3 → Oct
  | 0, 0 => oReal (X.d 0) | 0, 1 => X.a 2 | 0, 2 => oConj (X.a 1)
  | 1, 0 => oConj (X.a 2) | 1, 1 => oReal (X.d 1) | 1, 2 => X.a 0
  | 2, 0 => X.a 1 | 2, 1 => oConj (X.a 0) | 2, 2 => oReal (X.d 2)

/-- The `(i, j)` entry of the matrix product `XY`. -/
def matMulEnt (X Y : H3) (i j : Fin 3) : Oct :=
  oAdd (oAdd (oMul (X.ent i 0) (Y.ent 0 j)) (oMul (X.ent i 1) (Y.ent 1 j)))
    (oMul (X.ent i 2) (Y.ent 2 j))

/-- The `(i, j)` entry of `(XY + YX)/2`. -/
def jordanEnt (X Y : H3) (i j : Fin 3) : Oct :=
  oSmul (1 / 2) (oAdd (matMulEnt X Y i j) (matMulEnt Y X i j))

/-- The Jordan product, read back from the entries `(0,0), (1,1), (2,2), (1,2), (2,0), (0,1)`. -/
def h3Mul (X Y : H3) : H3 where
  d i := oCoord (jordanEnt X Y i i) 0
  a := ![jordanEnt X Y 1 2, jordanEnt X Y 2 0, jordanEnt X Y 0 1]

/-- The 27 coordinates `(d₀, d₁, d₂, a₀, a₁, a₂)`. -/
def h3Coord (X : H3) (k : Fin 27) : ℚ :=
  if h : k.val < 3 then X.d ⟨k.val, h⟩
  else oCoord (X.a ⟨(k.val - 3) / 8, by omega⟩) ⟨(k.val - 3) % 8, Nat.mod_lt _ (by norm_num)⟩

/-- The 27 basis elements, in the same order. -/
def h3Basis (k : Fin 27) : H3 :=
  if h : k.val < 3 then ⟨fun i => if i.val = k.val then 1 else 0, fun _ => oZero⟩
  else ⟨fun _ => 0, fun s => if s.val = (k.val - 3) / 8 then oUnit ⟨(k.val - 3) % 8,
    Nat.mod_lt _ (by norm_num)⟩ else oZero⟩

/-- The imported structure constants are those of `H₃(𝕆)`:
`b_i ∘ b_j = Σ_k sc i j k b_k`. -/
theorem sc_eq_H3 : ∀ i j k : Fin 27, sc i j k = h3Coord (h3Mul (h3Basis i) (h3Basis j)) k := by
  native_decide

/-- Hence the Jordan product on coordinates, `jmul`, is the product of `H₃(𝕆)` on basis
vectors. -/
theorem jmul_basis (i j : Fin 27) :
    jmul (Pi.single i 1) (Pi.single j 1) = h3Coord (h3Mul (h3Basis i) (h3Basis j)) := by
  funext k
  simp [jmul, Pi.single_apply, sc_eq_H3]

end OAG.Albert
