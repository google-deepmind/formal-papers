module

public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import PaperLib.LinearAlgebra.Matrix.Permutative.Basic

/-!
# Row-Circulant Permutative Matrices and Order-Three Curve Families

Permutativity of row-circulant matrices of arbitrary order, together with the parameterized
`3 × 3` row-circulant matrices `Matrix.opmThreeCirculantPlus` and
`Matrix.opmThreeCirculantMinus` and the four algebraic curve families
`Matrix.opmThreeFamilyX₁`, `Matrix.opmThreeFamilyYNeg₁`, `Matrix.opmThreeFamilyZ₁`, and
`Matrix.opmThreeFamilyWNeg₁` of order-three orthogonal permutative matrices over a commutative
ring, proved under standard Lean axioms.

## Main declarations

- Row-circulant permutativity and order-`3` curve families:
  `Matrix.isPermutative_rowCirculant`, `Matrix.rowCirculant_fin_three_eq_of`,
  `Matrix.opmThreeCirculantPlus`, `Matrix.opmThreeCirculantPlus_def`,
  `Matrix.opmThreeCirculantPlus_apply`, `Matrix.opmThreeCirculantPlus_eq_of`,
  `Matrix.isPermutative_opmThreeCirculantPlus`, `Matrix.opmThreeCirculantPlus_one_zero`,
  `Matrix.opmThreeCirculantMinus`, `Matrix.opmThreeCirculantMinus_def`,
  `Matrix.opmThreeCirculantMinus_apply`, `Matrix.opmThreeCirculantMinus_eq_of`,
  `Matrix.isPermutative_opmThreeCirculantMinus`, `Matrix.neg_opmThreeCirculantPlus`,
  `Matrix.neg_opmThreeCirculantMinus`, `Matrix.opmThreeFamilyX₁`, `Matrix.opmThreeFamilyX₁_def`,
  `Matrix.mem_opmThreeFamilyX₁_iff`, `Matrix.opmThreeCirculantPlus_mem_opmThreeFamilyX₁_iff`,
  `Matrix.one_mem_opmThreeFamilyX₁`, `Matrix.opmThreeFamilyYNeg₁`,
  `Matrix.opmThreeFamilyYNeg₁_def`, `Matrix.mem_opmThreeFamilyYNeg₁_iff`,
  `Matrix.opmThreeCirculantMinus_mem_opmThreeFamilyYNeg₁_iff`, `Matrix.opmThreeFamilyZ₁`,
  `Matrix.opmThreeFamilyZ₁_def`, `Matrix.mem_opmThreeFamilyZ₁_iff`, `Matrix.opmThreeFamilyWNeg₁`,
  `Matrix.opmThreeFamilyWNeg₁_def`, `Matrix.mem_opmThreeFamilyWNeg₁_iff`,
  `Matrix.neg_mem_opmThreeFamilyX₁_iff`, `Matrix.neg_mem_opmThreeFamilyZ₁_iff`.
- Permutation-span expansions, marginal sums, orthogonality, determinants, and symmetry:
  `Matrix.rowCirculant_fin_three_eq_smul_permMatrix`,
  `Matrix.swap_one_two_permMatrix_mul_rowCirculant_fin_three`,
  `Matrix.rowCirculant_fin_three_mem_permSpan`, `Matrix.sum_row_opmThreeCirculantPlus`,
  `Matrix.sum_col_opmThreeCirculantPlus`, `Matrix.sum_row_opmThreeCirculantMinus`,
  `Matrix.sum_col_opmThreeCirculantMinus`, `Matrix.opmThreeCirculantPlus_eq_smul_permMatrix`,
  `Matrix.opmThreeCirculantMinus_eq_smul_permMatrix`,
  `Matrix.swap_one_two_permMatrix_mul_opmThreeCirculantPlus`,
  `Matrix.swap_one_two_permMatrix_mul_opmThreeCirculantMinus`,
  `Matrix.transpose_opmThreeCirculantPlus`, `Matrix.conj_swap_one_two_opmThreeCirculantPlus`,
  `Matrix.transpose_opmThreeCirculantPlus_eq_conj_swap_one_two`,
  `Matrix.transpose_opmThreeCirculantMinus`, `Matrix.conj_swap_one_two_opmThreeCirculantMinus`,
  `Matrix.transpose_opmThreeCirculantMinus_eq_conj_swap_one_two`,
  `Matrix.sum_row_sq_opmThreeCirculantPlus`, `Matrix.sum_col_sq_opmThreeCirculantPlus`,
  `Matrix.sum_row_mul_opmThreeCirculantPlus_of_ne`,
  `Matrix.sum_col_mul_opmThreeCirculantPlus_of_ne`,
  `Matrix.opmThreeCirculantPlus_mem_orthogonalGroup_iff`,
  `Matrix.sum_row_sq_opmThreeCirculantMinus`, `Matrix.sum_col_sq_opmThreeCirculantMinus`,
  `Matrix.sum_row_mul_opmThreeCirculantMinus_of_ne`,
  `Matrix.sum_col_mul_opmThreeCirculantMinus_of_ne`,
  `Matrix.opmThreeCirculantMinus_mem_orthogonalGroup_iff`,
  `Matrix.mem_permSpan_of_mem_opmThreeFamilyX₁`,
  `Matrix.mem_permSpan_of_mem_opmThreeFamilyYNeg₁`,
  `Matrix.mem_permSpan_of_mem_opmThreeFamilyZ₁`,
  `Matrix.mem_permSpan_of_mem_opmThreeFamilyWNeg₁`,
  `Matrix.isOrthogonalPermutative_of_mem_opmThreeFamilyX₁`,
  `Matrix.isOrthogonalPermutative_of_mem_opmThreeFamilyYNeg₁`,
  `Matrix.isOrthogonalPermutative_of_mem_opmThreeFamilyZ₁`,
  `Matrix.isOrthogonalPermutative_of_mem_opmThreeFamilyWNeg₁`,
  `Matrix.sum_row_eq_one_of_mem_opmThreeFamilyX₁`,
  `Matrix.sum_col_eq_one_of_mem_opmThreeFamilyX₁`,
  `Matrix.sum_row_eq_neg_one_of_mem_opmThreeFamilyYNeg₁`,
  `Matrix.sum_col_eq_neg_one_of_mem_opmThreeFamilyYNeg₁`,
  `Matrix.sum_row_eq_one_of_mem_opmThreeFamilyZ₁`,
  `Matrix.sum_col_eq_one_of_mem_opmThreeFamilyZ₁`,
  `Matrix.sum_row_eq_neg_one_of_mem_opmThreeFamilyWNeg₁`,
  `Matrix.sum_col_eq_neg_one_of_mem_opmThreeFamilyWNeg₁`,
  `Matrix.det_opmThreeCirculantPlus`, `Matrix.det_opmThreeCirculantMinus`,
  `Matrix.det_eq_one_of_mem_opmThreeFamilyX₁`, `Matrix.det_eq_neg_one_of_mem_opmThreeFamilyYNeg₁`,
  `Matrix.det_eq_neg_one_of_mem_opmThreeFamilyZ₁`, `Matrix.det_eq_one_of_mem_opmThreeFamilyWNeg₁`,
  `Matrix.conj_swap_one_two_mem_opmThreeFamilyX₁_iff`,
  `Matrix.conj_swap_one_two_mem_opmThreeFamilyYNeg₁_iff`,
  `Matrix.image_conj_swap_one_two_opmThreeFamilyX₁`,
  `Matrix.image_conj_swap_one_two_opmThreeFamilyYNeg₁`,
  `Matrix.transpose_eq_self_of_mem_opmThreeFamilyZ₁`, `Matrix.isSymm_of_mem_opmThreeFamilyZ₁`,
  `Matrix.transpose_eq_self_of_mem_opmThreeFamilyWNeg₁`,
  `Matrix.isSymm_of_mem_opmThreeFamilyWNeg₁`.

## References

* Amrita Mandal, Bibhas Adhikari, *A characterization of orthogonal permutative matrices of
  order 4*, arXiv:2303.06467 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### 1. Row-circulant permutativity and order-3 algebraic curve families -/

section OrderThreeFamilies

/-- Every row-circulant matrix is permutative. -/
theorem isPermutative_rowCirculant {R : Type*} {n : ℕ} (a : Fin n → R) :
    (rowCirculant a).IsPermutative := by
  rw [isPermutative_iff]
  intro i₁ i₂
  have : NeZero n := ⟨i₁.pos.ne'⟩
  refine ⟨Equiv.addRight (i₁ - i₂), fun j ↦ ?_⟩
  simp only [rowCirculant_apply, Equiv.coe_addRight]
  congr 1
  abel

/-- Explicit `3 × 3` entry presentation of `Matrix.rowCirculant a` for `a : Fin 3 → R`. -/
theorem rowCirculant_fin_three_eq_of {R : Type*} (a : Fin 3 → R) :
    rowCirculant a = Matrix.of ![![a 0, a 1, a 2], ![a 2, a 0, a 1], ![a 1, a 2, a 0]] := by
  ext i j
  rw [rowCirculant_apply]
  fin_cases i <;> fin_cases j <;> rfl

/-- The `3 × 3` row-circulant matrix `C_+(x, y)` with first row `(x, y, 1 - x - y)`. -/
def opmThreeCirculantPlus {R : Type*} [Ring R] (x y : R) : Matrix (Fin 3) (Fin 3) R :=
  rowCirculant ![x, y, 1 - x - y]

/-- Definitional characterization of `Matrix.opmThreeCirculantPlus`. -/
theorem opmThreeCirculantPlus_def {R : Type*} [Ring R] (x y : R) :
    opmThreeCirculantPlus x y = rowCirculant ![x, y, 1 - x - y] := by
  rfl

/-- Entrywise evaluation of `Matrix.opmThreeCirculantPlus`. -/
@[simp, grind =]
theorem opmThreeCirculantPlus_apply {R : Type*} [Ring R] (x y : R) (i j : Fin 3) :
    opmThreeCirculantPlus x y i j = (![x, y, 1 - x - y] : Fin 3 → R) (j - i) := by
  rw [opmThreeCirculantPlus_def, rowCirculant_apply]

/-- Explicit `3 × 3` entry presentation of `Matrix.opmThreeCirculantPlus`. -/
theorem opmThreeCirculantPlus_eq_of {R : Type*} [Ring R] (x y : R) :
    opmThreeCirculantPlus x y =
      Matrix.of ![![x, y, 1 - x - y], ![1 - x - y, x, y], ![y, 1 - x - y, x]] :=
  rowCirculant_fin_three_eq_of _

/-- Every matrix `Matrix.opmThreeCirculantPlus x y` is permutative. -/
theorem isPermutative_opmThreeCirculantPlus {R : Type*} [Ring R] (x y : R) :
    (opmThreeCirculantPlus x y).IsPermutative :=
  isPermutative_rowCirculant _

/-- Evaluating `Matrix.opmThreeCirculantPlus` at `(1, 0)` yields the `3 × 3` identity matrix. -/
@[simp]
theorem opmThreeCirculantPlus_one_zero {R : Type*} [Ring R] :
    opmThreeCirculantPlus (1 : R) 0 = 1 := by
  rw [opmThreeCirculantPlus_eq_of]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The `3 × 3` row-circulant matrix `C_-(x, y)` with first row `(x, y, -1 - x - y)`. -/
def opmThreeCirculantMinus {R : Type*} [Ring R] (x y : R) : Matrix (Fin 3) (Fin 3) R :=
  rowCirculant ![x, y, -1 - x - y]

/-- Definitional characterization of `Matrix.opmThreeCirculantMinus`. -/
theorem opmThreeCirculantMinus_def {R : Type*} [Ring R] (x y : R) :
    opmThreeCirculantMinus x y = rowCirculant ![x, y, -1 - x - y] := by
  rfl

/-- Entrywise evaluation of `Matrix.opmThreeCirculantMinus`. -/
@[simp, grind =]
theorem opmThreeCirculantMinus_apply {R : Type*} [Ring R] (x y : R) (i j : Fin 3) :
    opmThreeCirculantMinus x y i j = (![x, y, -1 - x - y] : Fin 3 → R) (j - i) := by
  rw [opmThreeCirculantMinus_def, rowCirculant_apply]

/-- Explicit `3 × 3` entry presentation of `Matrix.opmThreeCirculantMinus`. -/
theorem opmThreeCirculantMinus_eq_of {R : Type*} [Ring R] (x y : R) :
    opmThreeCirculantMinus x y =
      Matrix.of ![![x, y, -1 - x - y], ![-1 - x - y, x, y], ![y, -1 - x - y, x]] :=
  rowCirculant_fin_three_eq_of _

/-- Every matrix `Matrix.opmThreeCirculantMinus x y` is permutative. -/
theorem isPermutative_opmThreeCirculantMinus {R : Type*} [Ring R] (x y : R) :
    (opmThreeCirculantMinus x y).IsPermutative :=
  isPermutative_rowCirculant _

/-- Negating `Matrix.opmThreeCirculantPlus x y` yields `Matrix.opmThreeCirculantMinus (-x) (-y)`. -/
theorem neg_opmThreeCirculantPlus {R : Type*} [Ring R] (x y : R) :
    -opmThreeCirculantPlus x y = opmThreeCirculantMinus (-x) (-y) := by
  rw [opmThreeCirculantPlus_eq_of, opmThreeCirculantMinus_eq_of]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> abel

/-- Negating `Matrix.opmThreeCirculantMinus x y` yields `Matrix.opmThreeCirculantPlus (-x) (-y)`. -/
theorem neg_opmThreeCirculantMinus {R : Type*} [Ring R] (x y : R) :
    -opmThreeCirculantMinus x y = opmThreeCirculantPlus (-x) (-y) := by
  rw [opmThreeCirculantMinus_eq_of, opmThreeCirculantPlus_eq_of]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> abel

/-- First algebraic curve family `X̄₁` of order-`3` OPMs: `C_+(x, y)` with
`x ^ 2 + y ^ 2 - x - y + x * y = 0`. -/
def opmThreeFamilyX₁ (R : Type*) [CommRing R] : Set (Matrix (Fin 3) (Fin 3) R) :=
  {A | ∃ x y : R, x ^ 2 + y ^ 2 - x - y + x * y = 0 ∧ A = opmThreeCirculantPlus x y}

/-- Definitional characterization of `Matrix.opmThreeFamilyX₁`. -/
theorem opmThreeFamilyX₁_def (R : Type*) [CommRing R] :
    opmThreeFamilyX₁ R =
      {A | ∃ x y : R, x ^ 2 + y ^ 2 - x - y + x * y = 0 ∧ A = opmThreeCirculantPlus x y} := by
  rfl

/-- Membership characterization for `Matrix.opmThreeFamilyX₁`. -/
@[simp, grind =]
theorem mem_opmThreeFamilyX₁_iff {R : Type*} [CommRing R] {A : Matrix (Fin 3) (Fin 3) R} :
    A ∈ opmThreeFamilyX₁ R ↔
      ∃ x y : R, x ^ 2 + y ^ 2 - x - y + x * y = 0 ∧ A = opmThreeCirculantPlus x y := by
  rfl

/-- `Matrix.opmThreeCirculantPlus x y` belongs to `Matrix.opmThreeFamilyX₁ R` if and only if
`x ^ 2 + y ^ 2 - x - y + x * y = 0`. -/
theorem opmThreeCirculantPlus_mem_opmThreeFamilyX₁_iff {R : Type*} [CommRing R] (x y : R) :
    opmThreeCirculantPlus x y ∈ opmThreeFamilyX₁ R ↔ x ^ 2 + y ^ 2 - x - y + x * y = 0 := by
  refine ⟨fun ⟨x', y', hq, heq⟩ ↦ ?_, fun h ↦ ⟨x, y, h, rfl⟩⟩
  have h00 : x = x' := by simpa using congrFun (congrFun heq 0) 0
  have h01 : y = y' := by simpa using congrFun (congrFun heq 0) 1
  rwa [h00, h01]

/-- The `3 × 3` identity matrix belongs to `Matrix.opmThreeFamilyX₁ R`. -/
theorem one_mem_opmThreeFamilyX₁ (R : Type*) [CommRing R] :
    (1 : Matrix (Fin 3) (Fin 3) R) ∈ opmThreeFamilyX₁ R := by
  rw [← opmThreeCirculantPlus_one_zero, opmThreeCirculantPlus_mem_opmThreeFamilyX₁_iff]
  ring

/-- Second algebraic curve family `Ȳ₋₁` of order-`3` OPMs: `C_-(x, y)` with
`x ^ 2 + y ^ 2 + x + y + x * y = 0`. -/
def opmThreeFamilyYNeg₁ (R : Type*) [CommRing R] : Set (Matrix (Fin 3) (Fin 3) R) :=
  {A | ∃ x y : R, x ^ 2 + y ^ 2 + x + y + x * y = 0 ∧ A = opmThreeCirculantMinus x y}

/-- Definitional characterization of `Matrix.opmThreeFamilyYNeg₁`. -/
theorem opmThreeFamilyYNeg₁_def (R : Type*) [CommRing R] :
    opmThreeFamilyYNeg₁ R =
      {A | ∃ x y : R, x ^ 2 + y ^ 2 + x + y + x * y = 0 ∧ A = opmThreeCirculantMinus x y} := by
  rfl

/-- Membership characterization for `Matrix.opmThreeFamilyYNeg₁`. -/
@[simp, grind =]
theorem mem_opmThreeFamilyYNeg₁_iff {R : Type*} [CommRing R] {A : Matrix (Fin 3) (Fin 3) R} :
    A ∈ opmThreeFamilyYNeg₁ R ↔
      ∃ x y : R, x ^ 2 + y ^ 2 + x + y + x * y = 0 ∧ A = opmThreeCirculantMinus x y := by
  rfl

/-- `Matrix.opmThreeCirculantMinus x y` belongs to `Matrix.opmThreeFamilyYNeg₁ R` if and only if
`x ^ 2 + y ^ 2 + x + y + x * y = 0`. -/
theorem opmThreeCirculantMinus_mem_opmThreeFamilyYNeg₁_iff {R : Type*} [CommRing R] (x y : R) :
    opmThreeCirculantMinus x y ∈ opmThreeFamilyYNeg₁ R ↔ x ^ 2 + y ^ 2 + x + y + x * y = 0 := by
  refine ⟨fun ⟨x', y', hq, heq⟩ ↦ ?_, fun h ↦ ⟨x, y, h, rfl⟩⟩
  have h00 : x = x' := by simpa using congrFun (congrFun heq 0) 0
  have h01 : y = y' := by simpa using congrFun (congrFun heq 0) 1
  rwa [h00, h01]

/-- Third algebraic curve family `Z̄₁`: left translates `P_{(12)} * B` of
`B ∈ opmThreeFamilyX₁ R`. -/
def opmThreeFamilyZ₁ (R : Type*) [CommRing R] : Set (Matrix (Fin 3) (Fin 3) R) :=
  {A | ∃ B ∈ opmThreeFamilyX₁ R, A = (Equiv.swap (1 : Fin 3) 2).permMatrix R * B}

/-- Definitional characterization of `Matrix.opmThreeFamilyZ₁`. -/
theorem opmThreeFamilyZ₁_def (R : Type*) [CommRing R] :
    opmThreeFamilyZ₁ R =
      {A | ∃ B ∈ opmThreeFamilyX₁ R, A = (Equiv.swap (1 : Fin 3) 2).permMatrix R * B} := by
  rfl

/-- Membership characterization for `Matrix.opmThreeFamilyZ₁`. -/
@[simp, grind =]
theorem mem_opmThreeFamilyZ₁_iff {R : Type*} [CommRing R] {A : Matrix (Fin 3) (Fin 3) R} :
    A ∈ opmThreeFamilyZ₁ R ↔
      ∃ B ∈ opmThreeFamilyX₁ R, A = (Equiv.swap (1 : Fin 3) 2).permMatrix R * B := by
  rfl

/-- Fourth algebraic curve family `W̄₋₁`: left translates `P_{(12)} * B` of
`B ∈ opmThreeFamilyYNeg₁ R`. -/
def opmThreeFamilyWNeg₁ (R : Type*) [CommRing R] : Set (Matrix (Fin 3) (Fin 3) R) :=
  {A | ∃ B ∈ opmThreeFamilyYNeg₁ R, A = (Equiv.swap (1 : Fin 3) 2).permMatrix R * B}

/-- Definitional characterization of `Matrix.opmThreeFamilyWNeg₁`. -/
theorem opmThreeFamilyWNeg₁_def (R : Type*) [CommRing R] :
    opmThreeFamilyWNeg₁ R =
      {A | ∃ B ∈ opmThreeFamilyYNeg₁ R, A = (Equiv.swap (1 : Fin 3) 2).permMatrix R * B} := by
  rfl

/-- Membership characterization for `Matrix.opmThreeFamilyWNeg₁`. -/
@[simp, grind =]
theorem mem_opmThreeFamilyWNeg₁_iff {R : Type*} [CommRing R] {A : Matrix (Fin 3) (Fin 3) R} :
    A ∈ opmThreeFamilyWNeg₁ R ↔
      ∃ B ∈ opmThreeFamilyYNeg₁ R, A = (Equiv.swap (1 : Fin 3) 2).permMatrix R * B := by
  rfl

/-- Negation interchanges `Matrix.opmThreeFamilyX₁ R` and `Matrix.opmThreeFamilyYNeg₁ R`. -/
theorem neg_mem_opmThreeFamilyX₁_iff {R : Type*} [CommRing R] {A : Matrix (Fin 3) (Fin 3) R} :
    -A ∈ opmThreeFamilyX₁ R ↔ A ∈ opmThreeFamilyYNeg₁ R := by
  constructor
  · rintro ⟨u, v, hq, heq⟩
    refine ⟨-u, -v, by linear_combination hq, ?_⟩
    rw [← neg_opmThreeCirculantPlus, ← heq, neg_neg]
  · rintro ⟨x, y, hq, rfl⟩
    exact ⟨-x, -y, by linear_combination hq, neg_opmThreeCirculantMinus x y⟩

/-- Negation interchanges `Matrix.opmThreeFamilyZ₁ R` and `Matrix.opmThreeFamilyWNeg₁ R`. -/
theorem neg_mem_opmThreeFamilyZ₁_iff {R : Type*} [CommRing R] {A : Matrix (Fin 3) (Fin 3) R} :
    -A ∈ opmThreeFamilyZ₁ R ↔ A ∈ opmThreeFamilyWNeg₁ R := by
  constructor
  · rintro ⟨B, hB, heq⟩
    refine ⟨-B, neg_mem_opmThreeFamilyX₁_iff.mp (by rwa [neg_neg]), ?_⟩
    rw [Matrix.mul_neg, ← heq, neg_neg]
  · rintro ⟨B, hB, rfl⟩
    exact ⟨-B, neg_mem_opmThreeFamilyX₁_iff.mpr hB, (Matrix.mul_neg _ _).symm⟩

end OrderThreeFamilies

/-! ### 2. Permutation-span expansions, marginal sums, orthogonality, and symmetry -/

section OrderThreeCirculantSemiring

variable {R : Type*} [Semiring R]

private lemma permMatrix_apply_ite {n : Type*} [DecidableEq n] (σ : Equiv.Perm n) (i j : n) :
    σ.permMatrix R i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]

/-- Every `3 × 3` row-circulant matrix expands in `1`, `P_{(012)}`, and `P_{(021)}`. -/
theorem rowCirculant_fin_three_eq_smul_permMatrix (a : Fin 3 → R) :
    rowCirculant a =
      a 0 • (1 : Matrix (Fin 3) (Fin 3) R) +
        a 1 • (Equiv.addRight (1 : Fin 3)).permMatrix R +
        a 2 • (Equiv.addRight (2 : Fin 3)).permMatrix R := by
  rw [rowCirculant_fin_three_eq_of]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    permMatrix_apply_ite, Equiv.coe_addRight]
  fin_cases i <;> fin_cases j <;> simp

/-- Left-multiplying a `3 × 3` row-circulant matrix by `P_{(12)}` expands it in `P_{(12)}`,
`P_{(01)}`, and `P_{(02)}`. -/
theorem swap_one_two_permMatrix_mul_rowCirculant_fin_three (a : Fin 3 → R) :
    (Equiv.swap (1 : Fin 3) 2).permMatrix R * rowCirculant a =
      a 0 • (Equiv.swap (1 : Fin 3) 2).permMatrix R +
        a 1 • (Equiv.swap (0 : Fin 3) 1).permMatrix R +
        a 2 • (Equiv.swap (0 : Fin 3) 2).permMatrix R := by
  ext i j
  rw [permMatrix_mul_apply, rowCirculant_fin_three_eq_of]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, permMatrix_apply_ite]
  fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_def]

/-- Every `3 × 3` row-circulant matrix belongs to `Matrix.permSpan (Fin 3) R`. -/
theorem rowCirculant_fin_three_mem_permSpan (a : Fin 3 → R) :
    rowCirculant a ∈ permSpan (Fin 3) R := by
  rw [rowCirculant_fin_three_eq_smul_permMatrix]
  exact add_mem (add_mem (Submodule.smul_mem _ _ one_mem_permSpan)
    (Submodule.smul_mem _ _ (permMatrix_mem_permSpan _)))
    (Submodule.smul_mem _ _ (permMatrix_mem_permSpan _))

end OrderThreeCirculantSemiring

section OrderThreeCirculantRing

variable {R : Type*} [Ring R]

/-- Every row sum of `Matrix.opmThreeCirculantPlus x y` equals `1`. -/
theorem sum_row_opmThreeCirculantPlus (x y : R) (i : Fin 3) :
    ∑ j : Fin 3, opmThreeCirculantPlus x y i j = 1 := by
  rw [opmThreeCirculantPlus_eq_of]
  fin_cases i <;> simp [Fin.sum_univ_three]
  abel

/-- Every column sum of `Matrix.opmThreeCirculantPlus x y` equals `1`. -/
theorem sum_col_opmThreeCirculantPlus (x y : R) (j : Fin 3) :
    ∑ i : Fin 3, opmThreeCirculantPlus x y i j = 1 := by
  rw [opmThreeCirculantPlus_eq_of]
  fin_cases j <;> simp [Fin.sum_univ_three] <;> abel

/-- Every row sum of `Matrix.opmThreeCirculantMinus x y` equals `-1`. -/
theorem sum_row_opmThreeCirculantMinus (x y : R) (i : Fin 3) :
    ∑ j : Fin 3, opmThreeCirculantMinus x y i j = -1 := by
  rw [opmThreeCirculantMinus_eq_of]
  fin_cases i <;> simp [Fin.sum_univ_three]
  abel

/-- Every column sum of `Matrix.opmThreeCirculantMinus x y` equals `-1`. -/
theorem sum_col_opmThreeCirculantMinus (x y : R) (j : Fin 3) :
    ∑ i : Fin 3, opmThreeCirculantMinus x y i j = -1 := by
  rw [opmThreeCirculantMinus_eq_of]
  fin_cases j <;> simp [Fin.sum_univ_three] <;> abel

/-- Expansion of `Matrix.opmThreeCirculantPlus x y` in `1`, `P_{(012)}`, and `P_{(021)}`. -/
theorem opmThreeCirculantPlus_eq_smul_permMatrix (x y : R) :
    opmThreeCirculantPlus x y =
      x • (1 : Matrix (Fin 3) (Fin 3) R) + y • (Equiv.addRight (1 : Fin 3)).permMatrix R +
        (1 - x - y) • (Equiv.addRight (2 : Fin 3)).permMatrix R :=
  rowCirculant_fin_three_eq_smul_permMatrix ![x, y, 1 - x - y]

/-- Expansion of `Matrix.opmThreeCirculantMinus x y` in `1`, `P_{(012)}`, and `P_{(021)}`. -/
theorem opmThreeCirculantMinus_eq_smul_permMatrix (x y : R) :
    opmThreeCirculantMinus x y =
      x • (1 : Matrix (Fin 3) (Fin 3) R) + y • (Equiv.addRight (1 : Fin 3)).permMatrix R +
        (-1 - x - y) • (Equiv.addRight (2 : Fin 3)).permMatrix R :=
  rowCirculant_fin_three_eq_smul_permMatrix ![x, y, -1 - x - y]

/-- Expansion of `P_{(12)} * opmThreeCirculantPlus x y` in `P_{(12)}`, `P_{(01)}`, `P_{(02)}`. -/
theorem swap_one_two_permMatrix_mul_opmThreeCirculantPlus (x y : R) :
    (Equiv.swap (1 : Fin 3) 2).permMatrix R * opmThreeCirculantPlus x y =
      x • (Equiv.swap (1 : Fin 3) 2).permMatrix R + y • (Equiv.swap (0 : Fin 3) 1).permMatrix R +
        (1 - x - y) • (Equiv.swap (0 : Fin 3) 2).permMatrix R :=
  swap_one_two_permMatrix_mul_rowCirculant_fin_three ![x, y, 1 - x - y]

/-- Expansion of `P_{(12)} * opmThreeCirculantMinus x y` in `P_{(12)}`, `P_{(01)}`, `P_{(02)}`. -/
theorem swap_one_two_permMatrix_mul_opmThreeCirculantMinus (x y : R) :
    (Equiv.swap (1 : Fin 3) 2).permMatrix R * opmThreeCirculantMinus x y =
      x • (Equiv.swap (1 : Fin 3) 2).permMatrix R + y • (Equiv.swap (0 : Fin 3) 1).permMatrix R +
        (-1 - x - y) • (Equiv.swap (0 : Fin 3) 2).permMatrix R :=
  swap_one_two_permMatrix_mul_rowCirculant_fin_three ![x, y, -1 - x - y]

/-- Transpose identity `(opmThreeCirculantPlus x y)ᵀ = opmThreeCirculantPlus x (1 - x - y)`. -/
theorem transpose_opmThreeCirculantPlus (x y : R) :
    (opmThreeCirculantPlus x y)ᵀ = opmThreeCirculantPlus x (1 - x - y) := by
  rw [opmThreeCirculantPlus_eq_of, opmThreeCirculantPlus_eq_of]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Conjugating `opmThreeCirculantPlus x y` by `P_{(12)}` yields `C_+(x, 1 - x - y)`. -/
theorem conj_swap_one_two_opmThreeCirculantPlus (x y : R) :
    (Equiv.swap (1 : Fin 3) 2).permMatrix R * opmThreeCirculantPlus x y *
      (Equiv.swap (1 : Fin 3) 2).permMatrix R = opmThreeCirculantPlus x (1 - x - y) := by
  ext i j
  rw [mul_permMatrix_apply, permMatrix_mul_apply,
    opmThreeCirculantPlus_eq_of, opmThreeCirculantPlus_eq_of]
  fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_def]

/-- Transposing `Matrix.opmThreeCirculantPlus x y` equals conjugating it by `P_{(12)}`. -/
theorem transpose_opmThreeCirculantPlus_eq_conj_swap_one_two (x y : R) :
    (opmThreeCirculantPlus x y)ᵀ =
      (Equiv.swap (1 : Fin 3) 2).permMatrix R * opmThreeCirculantPlus x y *
        (Equiv.swap (1 : Fin 3) 2).permMatrix R := by
  rw [transpose_opmThreeCirculantPlus, conj_swap_one_two_opmThreeCirculantPlus]

/-- Transpose identity `(opmThreeCirculantMinus x y)ᵀ = opmThreeCirculantMinus x (-1 - x - y)`. -/
theorem transpose_opmThreeCirculantMinus (x y : R) :
    (opmThreeCirculantMinus x y)ᵀ = opmThreeCirculantMinus x (-1 - x - y) := by
  rw [opmThreeCirculantMinus_eq_of, opmThreeCirculantMinus_eq_of]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Conjugating `opmThreeCirculantMinus x y` by `P_{(12)}` yields `C_-(x, -1 - x - y)`. -/
theorem conj_swap_one_two_opmThreeCirculantMinus (x y : R) :
    (Equiv.swap (1 : Fin 3) 2).permMatrix R * opmThreeCirculantMinus x y *
      (Equiv.swap (1 : Fin 3) 2).permMatrix R = opmThreeCirculantMinus x (-1 - x - y) := by
  ext i j
  rw [mul_permMatrix_apply, permMatrix_mul_apply,
    opmThreeCirculantMinus_eq_of, opmThreeCirculantMinus_eq_of]
  fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_def]

/-- Transposing `Matrix.opmThreeCirculantMinus x y` equals conjugating it by `P_{(12)}`. -/
theorem transpose_opmThreeCirculantMinus_eq_conj_swap_one_two (x y : R) :
    (opmThreeCirculantMinus x y)ᵀ =
      (Equiv.swap (1 : Fin 3) 2).permMatrix R * opmThreeCirculantMinus x y *
        (Equiv.swap (1 : Fin 3) 2).permMatrix R := by
  rw [transpose_opmThreeCirculantMinus, conj_swap_one_two_opmThreeCirculantMinus]

end OrderThreeCirculantRing

section OrderThreeCirculantCommRing

variable {R : Type*} [CommRing R]

/-- Squared Euclidean norm of any row of `Matrix.opmThreeCirculantPlus x y`. -/
theorem sum_row_sq_opmThreeCirculantPlus (x y : R) (i : Fin 3) :
    ∑ j : Fin 3, (opmThreeCirculantPlus x y i j) ^ 2 =
      1 + 2 * (x ^ 2 + y ^ 2 - x - y + x * y) := by
  rw [opmThreeCirculantPlus_eq_of]
  fin_cases i <;> simp [Fin.sum_univ_three] <;> ring

/-- Squared Euclidean norm of any column of `Matrix.opmThreeCirculantPlus x y`. -/
theorem sum_col_sq_opmThreeCirculantPlus (x y : R) (j : Fin 3) :
    ∑ i : Fin 3, (opmThreeCirculantPlus x y i j) ^ 2 =
      1 + 2 * (x ^ 2 + y ^ 2 - x - y + x * y) := by
  rw [opmThreeCirculantPlus_eq_of]
  fin_cases j <;> simp [Fin.sum_univ_three] <;> ring

/-- Dot product of any two distinct rows of `Matrix.opmThreeCirculantPlus x y`. -/
theorem sum_row_mul_opmThreeCirculantPlus_of_ne (x y : R) {i₁ i₂ : Fin 3} (hne : i₁ ≠ i₂) :
    ∑ j : Fin 3, opmThreeCirculantPlus x y i₁ j * opmThreeCirculantPlus x y i₂ j =
      -(x ^ 2 + y ^ 2 - x - y + x * y) := by
  rw [opmThreeCirculantPlus_eq_of]
  fin_cases i₁ <;> fin_cases i₂ <;> simp at hne ⊢ <;> simp [Fin.sum_univ_three] <;> ring

/-- Dot product of any two distinct columns of `Matrix.opmThreeCirculantPlus x y`. -/
theorem sum_col_mul_opmThreeCirculantPlus_of_ne (x y : R) {j₁ j₂ : Fin 3} (hne : j₁ ≠ j₂) :
    ∑ i : Fin 3, opmThreeCirculantPlus x y i j₁ * opmThreeCirculantPlus x y i j₂ =
      -(x ^ 2 + y ^ 2 - x - y + x * y) := by
  rw [opmThreeCirculantPlus_eq_of]
  fin_cases j₁ <;> fin_cases j₂ <;> simp at hne ⊢ <;> simp [Fin.sum_univ_three] <;> ring

/-- `Matrix.opmThreeCirculantPlus x y` is orthogonal iff `x ^ 2 + y ^ 2 - x - y + x * y = 0`. -/
theorem opmThreeCirculantPlus_mem_orthogonalGroup_iff (x y : R) :
    opmThreeCirculantPlus x y ∈ Matrix.orthogonalGroup (Fin 3) R ↔
      x ^ 2 + y ^ 2 - x - y + x * y = 0 := by
  rw [mem_orthogonalGroup_iff]
  refine ⟨fun h ↦ ?_, fun hq ↦ ?_⟩
  · have h01 := congrFun (congrFun h 0) 1
    rw [Matrix.mul_apply] at h01
    simp only [transpose_apply, Matrix.one_apply, Fin.zero_ne_one, ↓reduceIte] at h01
    linear_combination -h01 + sum_row_mul_opmThreeCirculantPlus_of_ne x y (i₁ := 0) (i₂ := 1)
      (by decide)
  · ext i j
    rw [Matrix.mul_apply]
    simp only [transpose_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, ← sq]
      rw [sum_row_sq_opmThreeCirculantPlus, hq]
      ring
    · simp only [hij, ↓reduceIte]
      rw [sum_row_mul_opmThreeCirculantPlus_of_ne x y hij, hq, neg_zero]

/-- Squared Euclidean norm of any row of `Matrix.opmThreeCirculantMinus x y`. -/
theorem sum_row_sq_opmThreeCirculantMinus (x y : R) (i : Fin 3) :
    ∑ j : Fin 3, (opmThreeCirculantMinus x y i j) ^ 2 =
      1 + 2 * (x ^ 2 + y ^ 2 + x + y + x * y) := by
  have h := sum_row_sq_opmThreeCirculantPlus (-x) (-y) i
  simp_rw [← neg_opmThreeCirculantMinus, Matrix.neg_apply, neg_sq] at h
  linear_combination h

/-- Squared Euclidean norm of any column of `Matrix.opmThreeCirculantMinus x y`. -/
theorem sum_col_sq_opmThreeCirculantMinus (x y : R) (j : Fin 3) :
    ∑ i : Fin 3, (opmThreeCirculantMinus x y i j) ^ 2 =
      1 + 2 * (x ^ 2 + y ^ 2 + x + y + x * y) := by
  have h := sum_col_sq_opmThreeCirculantPlus (-x) (-y) j
  simp_rw [← neg_opmThreeCirculantMinus, Matrix.neg_apply, neg_sq] at h
  linear_combination h

/-- Dot product of any two distinct rows of `Matrix.opmThreeCirculantMinus x y`. -/
theorem sum_row_mul_opmThreeCirculantMinus_of_ne (x y : R) {i₁ i₂ : Fin 3} (hne : i₁ ≠ i₂) :
    ∑ j : Fin 3, opmThreeCirculantMinus x y i₁ j * opmThreeCirculantMinus x y i₂ j =
      -(x ^ 2 + y ^ 2 + x + y + x * y) := by
  have h := sum_row_mul_opmThreeCirculantPlus_of_ne (-x) (-y) hne
  simp_rw [← neg_opmThreeCirculantMinus, Matrix.neg_apply, neg_mul_neg] at h
  linear_combination h

/-- Dot product of any two distinct columns of `Matrix.opmThreeCirculantMinus x y`. -/
theorem sum_col_mul_opmThreeCirculantMinus_of_ne (x y : R) {j₁ j₂ : Fin 3} (hne : j₁ ≠ j₂) :
    ∑ i : Fin 3, opmThreeCirculantMinus x y i j₁ * opmThreeCirculantMinus x y i j₂ =
      -(x ^ 2 + y ^ 2 + x + y + x * y) := by
  have h := sum_col_mul_opmThreeCirculantPlus_of_ne (-x) (-y) hne
  simp_rw [← neg_opmThreeCirculantMinus, Matrix.neg_apply, neg_mul_neg] at h
  linear_combination h

/-- `Matrix.opmThreeCirculantMinus x y` is orthogonal iff `x ^ 2 + y ^ 2 + x + y + x * y = 0`. -/
theorem opmThreeCirculantMinus_mem_orthogonalGroup_iff (x y : R) :
    opmThreeCirculantMinus x y ∈ Matrix.orthogonalGroup (Fin 3) R ↔
      x ^ 2 + y ^ 2 + x + y + x * y = 0 := by
  have hneg : opmThreeCirculantMinus x y ∈ Matrix.orthogonalGroup (Fin 3) R ↔
      -opmThreeCirculantMinus x y ∈ Matrix.orthogonalGroup (Fin 3) R := by
    simp only [mem_orthogonalGroup_iff, transpose_neg, neg_mul_neg]
  rw [hneg, neg_opmThreeCirculantMinus, opmThreeCirculantPlus_mem_orthogonalGroup_iff]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- Every matrix in `Matrix.opmThreeFamilyX₁ R` belongs to `Matrix.permSpan (Fin 3) R`. -/
theorem mem_permSpan_of_mem_opmThreeFamilyX₁ {A : Matrix (Fin 3) (Fin 3) R}
    (hA : A ∈ opmThreeFamilyX₁ R) : A ∈ permSpan (Fin 3) R := by
  obtain ⟨x, y, _, rfl⟩ := hA
  exact rowCirculant_fin_three_mem_permSpan _

/-- Every matrix in `Matrix.opmThreeFamilyYNeg₁ R` belongs to `Matrix.permSpan (Fin 3) R`. -/
theorem mem_permSpan_of_mem_opmThreeFamilyYNeg₁ {A : Matrix (Fin 3) (Fin 3) R}
    (hA : A ∈ opmThreeFamilyYNeg₁ R) : A ∈ permSpan (Fin 3) R := by
  obtain ⟨x, y, _, rfl⟩ := hA
  exact rowCirculant_fin_three_mem_permSpan _

/-- Every matrix in `Matrix.opmThreeFamilyZ₁ R` belongs to `Matrix.permSpan (Fin 3) R`. -/
theorem mem_permSpan_of_mem_opmThreeFamilyZ₁ {A : Matrix (Fin 3) (Fin 3) R}
    (hA : A ∈ opmThreeFamilyZ₁ R) : A ∈ permSpan (Fin 3) R := by
  obtain ⟨B, hB, rfl⟩ := hA
  exact mul_mem_permSpan (permMatrix_mem_permSpan _) (mem_permSpan_of_mem_opmThreeFamilyX₁ hB)

/-- Every matrix in `Matrix.opmThreeFamilyWNeg₁ R` belongs to `Matrix.permSpan (Fin 3) R`. -/
theorem mem_permSpan_of_mem_opmThreeFamilyWNeg₁ {A : Matrix (Fin 3) (Fin 3) R}
    (hA : A ∈ opmThreeFamilyWNeg₁ R) : A ∈ permSpan (Fin 3) R := by
  obtain ⟨B, hB, rfl⟩ := hA
  exact mul_mem_permSpan (permMatrix_mem_permSpan _) (mem_permSpan_of_mem_opmThreeFamilyYNeg₁ hB)

/-- Every matrix in `Matrix.opmThreeFamilyX₁ R` is orthogonal permutative. -/
theorem isOrthogonalPermutative_of_mem_opmThreeFamilyX₁ {A : Matrix (Fin 3) (Fin 3) R}
    (hA : A ∈ opmThreeFamilyX₁ R) : A.IsOrthogonalPermutative := by
  obtain ⟨x, y, hq, rfl⟩ := hA
  exact (isOrthogonalPermutative_iff _).mpr
    ⟨(opmThreeCirculantPlus_mem_orthogonalGroup_iff x y).mpr hq,
      isPermutative_opmThreeCirculantPlus x y⟩

/-- Every matrix in `Matrix.opmThreeFamilyYNeg₁ R` is orthogonal permutative. -/
theorem isOrthogonalPermutative_of_mem_opmThreeFamilyYNeg₁ {A : Matrix (Fin 3) (Fin 3) R}
    (hA : A ∈ opmThreeFamilyYNeg₁ R) : A.IsOrthogonalPermutative := by
  simpa using
    (isOrthogonalPermutative_of_mem_opmThreeFamilyX₁ (neg_mem_opmThreeFamilyX₁_iff.mpr hA)).neg

/-- Every matrix in `Matrix.opmThreeFamilyZ₁ R` is orthogonal permutative. -/
theorem isOrthogonalPermutative_of_mem_opmThreeFamilyZ₁ {A : Matrix (Fin 3) (Fin 3) R}
    (hA : A ∈ opmThreeFamilyZ₁ R) : A.IsOrthogonalPermutative := by
  obtain ⟨B, hB, rfl⟩ := hA
  exact (isOrthogonalPermutative_of_mem_opmThreeFamilyX₁ hB).permMatrix_mul _

/-- Every matrix in `Matrix.opmThreeFamilyWNeg₁ R` is orthogonal permutative. -/
theorem isOrthogonalPermutative_of_mem_opmThreeFamilyWNeg₁ {A : Matrix (Fin 3) (Fin 3) R}
    (hA : A ∈ opmThreeFamilyWNeg₁ R) : A.IsOrthogonalPermutative := by
  obtain ⟨B, hB, rfl⟩ := hA
  exact (isOrthogonalPermutative_of_mem_opmThreeFamilyYNeg₁ hB).permMatrix_mul _

/-- Every row sum of a matrix in `Matrix.opmThreeFamilyX₁ R` equals `1`. -/
theorem sum_row_eq_one_of_mem_opmThreeFamilyX₁ {A : Matrix (Fin 3) (Fin 3) R}
    (hA : A ∈ opmThreeFamilyX₁ R) (i : Fin 3) : ∑ j : Fin 3, A i j = 1 := by
  obtain ⟨x, y, _, rfl⟩ := hA
  exact sum_row_opmThreeCirculantPlus x y i

/-- Every column sum of a matrix in `Matrix.opmThreeFamilyX₁ R` equals `1`. -/
theorem sum_col_eq_one_of_mem_opmThreeFamilyX₁ {A : Matrix (Fin 3) (Fin 3) R}
    (hA : A ∈ opmThreeFamilyX₁ R) (j : Fin 3) : ∑ i : Fin 3, A i j = 1 := by
  obtain ⟨x, y, _, rfl⟩ := hA
  exact sum_col_opmThreeCirculantPlus x y j

/-- Every row sum of a matrix in `Matrix.opmThreeFamilyYNeg₁ R` equals `-1`. -/
theorem sum_row_eq_neg_one_of_mem_opmThreeFamilyYNeg₁ {A : Matrix (Fin 3) (Fin 3) R}
    (hA : A ∈ opmThreeFamilyYNeg₁ R) (i : Fin 3) : ∑ j : Fin 3, A i j = -1 := by
  obtain ⟨x, y, _, rfl⟩ := hA
  exact sum_row_opmThreeCirculantMinus x y i

/-- Every column sum of a matrix in `Matrix.opmThreeFamilyYNeg₁ R` equals `-1`. -/
theorem sum_col_eq_neg_one_of_mem_opmThreeFamilyYNeg₁ {A : Matrix (Fin 3) (Fin 3) R}
    (hA : A ∈ opmThreeFamilyYNeg₁ R) (j : Fin 3) : ∑ i : Fin 3, A i j = -1 := by
  obtain ⟨x, y, _, rfl⟩ := hA
  exact sum_col_opmThreeCirculantMinus x y j

/-- Every row sum of a matrix in `Matrix.opmThreeFamilyZ₁ R` equals `1`. -/
theorem sum_row_eq_one_of_mem_opmThreeFamilyZ₁ {A : Matrix (Fin 3) (Fin 3) R}
    (hA : A ∈ opmThreeFamilyZ₁ R) (i : Fin 3) : ∑ j : Fin 3, A i j = 1 := by
  obtain ⟨B, hB, rfl⟩ := hA
  simp_rw [permMatrix_mul_apply]
  exact sum_row_eq_one_of_mem_opmThreeFamilyX₁ hB _

/-- Every column sum of a matrix in `Matrix.opmThreeFamilyZ₁ R` equals `1`. -/
theorem sum_col_eq_one_of_mem_opmThreeFamilyZ₁ {A : Matrix (Fin 3) (Fin 3) R}
    (hA : A ∈ opmThreeFamilyZ₁ R) (j : Fin 3) : ∑ i : Fin 3, A i j = 1 := by
  obtain ⟨B, hB, rfl⟩ := hA
  simp_rw [permMatrix_mul_apply]
  rw [Equiv.sum_comp (Equiv.swap (1 : Fin 3) 2) fun i ↦ B i j]
  exact sum_col_eq_one_of_mem_opmThreeFamilyX₁ hB j

/-- Every row sum of a matrix in `Matrix.opmThreeFamilyWNeg₁ R` equals `-1`. -/
theorem sum_row_eq_neg_one_of_mem_opmThreeFamilyWNeg₁ {A : Matrix (Fin 3) (Fin 3) R}
    (hA : A ∈ opmThreeFamilyWNeg₁ R) (i : Fin 3) : ∑ j : Fin 3, A i j = -1 := by
  obtain ⟨B, hB, rfl⟩ := hA
  simp_rw [permMatrix_mul_apply]
  exact sum_row_eq_neg_one_of_mem_opmThreeFamilyYNeg₁ hB _

/-- Every column sum of a matrix in `Matrix.opmThreeFamilyWNeg₁ R` equals `-1`. -/
theorem sum_col_eq_neg_one_of_mem_opmThreeFamilyWNeg₁ {A : Matrix (Fin 3) (Fin 3) R}
    (hA : A ∈ opmThreeFamilyWNeg₁ R) (j : Fin 3) : ∑ i : Fin 3, A i j = -1 := by
  obtain ⟨B, hB, rfl⟩ := hA
  simp_rw [permMatrix_mul_apply]
  rw [Equiv.sum_comp (Equiv.swap (1 : Fin 3) 2) fun i ↦ B i j]
  exact sum_col_eq_neg_one_of_mem_opmThreeFamilyYNeg₁ hB j

private lemma det_swap_one_two_permMatrix :
    ((Equiv.swap (1 : Fin 3) 2).permMatrix R).det = -1 := by
  rw [det_fin_three]
  simp [Equiv.swap_apply_def]

private lemma det_neg_fin_three (A : Matrix (Fin 3) (Fin 3) R) : (-A).det = -A.det := by
  rw [det_neg, Fintype.card_fin]
  ring

/-- Polynomial formula for the determinant of `Matrix.opmThreeCirculantPlus x y`. -/
theorem det_opmThreeCirculantPlus (x y : R) :
    (opmThreeCirculantPlus x y).det = 1 + 3 * (x ^ 2 + y ^ 2 - x - y + x * y) := by
  rw [opmThreeCirculantPlus_eq_of, det_fin_three]
  simp only [of_apply, cons_val_zero, cons_val_one, cons_val]
  ring

/-- Polynomial formula for the determinant of `Matrix.opmThreeCirculantMinus x y`. -/
theorem det_opmThreeCirculantMinus (x y : R) :
    (opmThreeCirculantMinus x y).det = -1 - 3 * (x ^ 2 + y ^ 2 + x + y + x * y) := by
  have h := det_opmThreeCirculantPlus (-x) (-y)
  rw [← neg_opmThreeCirculantMinus, det_neg_fin_three] at h
  linear_combination -h

/-- Every matrix in `Matrix.opmThreeFamilyX₁ R` has determinant `1`. -/
theorem det_eq_one_of_mem_opmThreeFamilyX₁ {A : Matrix (Fin 3) (Fin 3) R}
    (hA : A ∈ opmThreeFamilyX₁ R) : A.det = 1 := by
  obtain ⟨x, y, hq, rfl⟩ := hA
  rw [det_opmThreeCirculantPlus, hq]
  ring

/-- Every matrix in `Matrix.opmThreeFamilyYNeg₁ R` has determinant `-1`. -/
theorem det_eq_neg_one_of_mem_opmThreeFamilyYNeg₁ {A : Matrix (Fin 3) (Fin 3) R}
    (hA : A ∈ opmThreeFamilyYNeg₁ R) : A.det = -1 := by
  have h := det_eq_one_of_mem_opmThreeFamilyX₁ (neg_mem_opmThreeFamilyX₁_iff.mpr hA)
  rw [det_neg_fin_three] at h
  linear_combination -h

/-- Every matrix in `Matrix.opmThreeFamilyZ₁ R` has determinant `-1`. -/
theorem det_eq_neg_one_of_mem_opmThreeFamilyZ₁ {A : Matrix (Fin 3) (Fin 3) R}
    (hA : A ∈ opmThreeFamilyZ₁ R) : A.det = -1 := by
  obtain ⟨B, hB, rfl⟩ := hA
  rw [det_mul, det_swap_one_two_permMatrix, det_eq_one_of_mem_opmThreeFamilyX₁ hB, mul_one]

/-- Every matrix in `Matrix.opmThreeFamilyWNeg₁ R` has determinant `1`. -/
theorem det_eq_one_of_mem_opmThreeFamilyWNeg₁ {A : Matrix (Fin 3) (Fin 3) R}
    (hA : A ∈ opmThreeFamilyWNeg₁ R) : A.det = 1 := by
  have h := det_eq_neg_one_of_mem_opmThreeFamilyZ₁ (neg_mem_opmThreeFamilyZ₁_iff.mpr hA)
  rw [det_neg_fin_three] at h
  linear_combination -h

private lemma swap_one_two_permMatrix_mul_self :
    (Equiv.swap (1 : Fin 3) 2).permMatrix R * (Equiv.swap (1 : Fin 3) 2).permMatrix R = 1 := by
  rw [← permMatrix_mul, Equiv.swap_mul_self, permMatrix_one]

private lemma swap_one_two_permMatrix_conj_involutive (A : Matrix (Fin 3) (Fin 3) R) :
    (Equiv.swap (1 : Fin 3) 2).permMatrix R *
      ((Equiv.swap (1 : Fin 3) 2).permMatrix R * A * (Equiv.swap (1 : Fin 3) 2).permMatrix R) *
      (Equiv.swap (1 : Fin 3) 2).permMatrix R = A := by
  calc _ = ((Equiv.swap (1 : Fin 3) 2).permMatrix R *
          (Equiv.swap (1 : Fin 3) 2).permMatrix R) * A *
          ((Equiv.swap (1 : Fin 3) 2).permMatrix R *
          (Equiv.swap (1 : Fin 3) 2).permMatrix R) := by simp only [Matrix.mul_assoc]
    _ = A := by rw [swap_one_two_permMatrix_mul_self, Matrix.one_mul, Matrix.mul_one]

private lemma transpose_swap_one_two_permMatrix :
    ((Equiv.swap (1 : Fin 3) 2).permMatrix R)ᵀ = (Equiv.swap (1 : Fin 3) 2).permMatrix R := by
  rw [transpose_permMatrix, Equiv.Perm.inv_def, Equiv.symm_swap]

private lemma transpose_mem_X₁_iff {A : Matrix (Fin 3) (Fin 3) R} :
    Aᵀ ∈ opmThreeFamilyX₁ R ↔ A ∈ opmThreeFamilyX₁ R := by
  have hfwd : ∀ {M : Matrix (Fin 3) (Fin 3) R},
      M ∈ opmThreeFamilyX₁ R → Mᵀ ∈ opmThreeFamilyX₁ R := by
    rintro _ ⟨x, y, hq, rfl⟩
    rw [transpose_opmThreeCirculantPlus]
    exact ⟨x, 1 - x - y, by linear_combination hq, rfl⟩
  exact ⟨fun h ↦ by simpa using hfwd h, hfwd⟩

/-- Conjugation by `P_{(12)}` preserves membership in `Matrix.opmThreeFamilyX₁ R`. -/
theorem conj_swap_one_two_mem_opmThreeFamilyX₁_iff {A : Matrix (Fin 3) (Fin 3) R} :
    (Equiv.swap (1 : Fin 3) 2).permMatrix R * A * (Equiv.swap (1 : Fin 3) 2).permMatrix R ∈
      opmThreeFamilyX₁ R ↔ A ∈ opmThreeFamilyX₁ R := by
  have hfwd : ∀ {M : Matrix (Fin 3) (Fin 3) R}, M ∈ opmThreeFamilyX₁ R →
      (Equiv.swap (1 : Fin 3) 2).permMatrix R * M * (Equiv.swap (1 : Fin 3) 2).permMatrix R ∈
        opmThreeFamilyX₁ R := by
    rintro _ ⟨x, y, hq, rfl⟩
    rw [← transpose_opmThreeCirculantPlus_eq_conj_swap_one_two]
    exact transpose_mem_X₁_iff.mpr ⟨x, y, hq, rfl⟩
  exact ⟨fun h ↦ by simpa [swap_one_two_permMatrix_conj_involutive] using hfwd h, hfwd⟩

/-- Conjugation by `P_{(12)}` preserves membership in `Matrix.opmThreeFamilyYNeg₁ R`. -/
theorem conj_swap_one_two_mem_opmThreeFamilyYNeg₁_iff {A : Matrix (Fin 3) (Fin 3) R} :
    (Equiv.swap (1 : Fin 3) 2).permMatrix R * A * (Equiv.swap (1 : Fin 3) 2).permMatrix R ∈
      opmThreeFamilyYNeg₁ R ↔ A ∈ opmThreeFamilyYNeg₁ R := by
  rw [← neg_mem_opmThreeFamilyX₁_iff, ← Matrix.neg_mul, ← Matrix.mul_neg _ A,
    conj_swap_one_two_mem_opmThreeFamilyX₁_iff, neg_mem_opmThreeFamilyX₁_iff]

/-- Set-level conjugation invariance
`P_{(12)} * opmThreeFamilyX₁ R * P_{(12)} = opmThreeFamilyX₁ R`. -/
theorem image_conj_swap_one_two_opmThreeFamilyX₁ :
    (fun A ↦ (Equiv.swap (1 : Fin 3) 2).permMatrix R * A *
      (Equiv.swap (1 : Fin 3) 2).permMatrix R) '' opmThreeFamilyX₁ R = opmThreeFamilyX₁ R := by
  ext A
  refine ⟨fun ⟨B, hB, h⟩ ↦ h ▸ conj_swap_one_two_mem_opmThreeFamilyX₁_iff.mpr hB,
    fun hA ↦ ⟨_, conj_swap_one_two_mem_opmThreeFamilyX₁_iff.mpr hA,
      swap_one_two_permMatrix_conj_involutive A⟩⟩

/-- Set-level conjugation invariance
`P_{(12)} * opmThreeFamilyYNeg₁ R * P_{(12)} = opmThreeFamilyYNeg₁ R`. -/
theorem image_conj_swap_one_two_opmThreeFamilyYNeg₁ :
    (fun A ↦ (Equiv.swap (1 : Fin 3) 2).permMatrix R * A *
      (Equiv.swap (1 : Fin 3) 2).permMatrix R) '' opmThreeFamilyYNeg₁ R =
      opmThreeFamilyYNeg₁ R := by
  ext A
  refine ⟨fun ⟨B, hB, h⟩ ↦ h ▸ conj_swap_one_two_mem_opmThreeFamilyYNeg₁_iff.mpr hB,
    fun hA ↦ ⟨_, conj_swap_one_two_mem_opmThreeFamilyYNeg₁_iff.mpr hA,
      swap_one_two_permMatrix_conj_involutive A⟩⟩

/-- Every matrix in `Matrix.opmThreeFamilyZ₁ R` equals its transpose. -/
theorem transpose_eq_self_of_mem_opmThreeFamilyZ₁ {A : Matrix (Fin 3) (Fin 3) R}
    (hA : A ∈ opmThreeFamilyZ₁ R) : Aᵀ = A := by
  obtain ⟨_, ⟨x, y, _, rfl⟩, rfl⟩ := hA
  rw [transpose_mul, transpose_swap_one_two_permMatrix,
    transpose_opmThreeCirculantPlus_eq_conj_swap_one_two, Matrix.mul_assoc,
    swap_one_two_permMatrix_mul_self, Matrix.mul_one]

/-- Every matrix in `Matrix.opmThreeFamilyZ₁ R` is symmetric. -/
theorem isSymm_of_mem_opmThreeFamilyZ₁ {A : Matrix (Fin 3) (Fin 3) R}
    (hA : A ∈ opmThreeFamilyZ₁ R) : A.IsSymm :=
  transpose_eq_self_of_mem_opmThreeFamilyZ₁ hA

/-- Every matrix in `Matrix.opmThreeFamilyWNeg₁ R` equals its transpose. -/
theorem transpose_eq_self_of_mem_opmThreeFamilyWNeg₁ {A : Matrix (Fin 3) (Fin 3) R}
    (hA : A ∈ opmThreeFamilyWNeg₁ R) : Aᵀ = A := by
  have h := transpose_eq_self_of_mem_opmThreeFamilyZ₁ (neg_mem_opmThreeFamilyZ₁_iff.mpr hA)
  rw [transpose_neg, neg_inj] at h
  exact h

/-- Every matrix in `Matrix.opmThreeFamilyWNeg₁ R` is symmetric. -/
theorem isSymm_of_mem_opmThreeFamilyWNeg₁ {A : Matrix (Fin 3) (Fin 3) R}
    (hA : A ∈ opmThreeFamilyWNeg₁ R) : A.IsSymm :=
  transpose_eq_self_of_mem_opmThreeFamilyWNeg₁ hA

end OrderThreeCirculantCommRing

end Matrix
