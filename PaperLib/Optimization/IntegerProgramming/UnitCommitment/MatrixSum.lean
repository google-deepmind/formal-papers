module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.Order.Filter.Extr

/-!
# Matrix Summation, Entrywise Ratios, and Binary-Box Optimization

Reusable matrix-aggregation, Hadamard-product bounding, entrywise-ratio, and binary/unit-box
optimization foundations built on canonical `Mathlib` carriers (`Matrix`, `Matrix.hadamard`,
`Matrix.mulVec`, `Matrix.vecMul`, `Matrix.trace`, `Convex`, and `IsMaxOn`).

## Main definitions

- **Row, column, and grand sums**: `PaperLib.UnitCommitment.rowSum`,
  `PaperLib.UnitCommitment.colSum`, `PaperLib.UnitCommitment.grandSum`,
  `PaperLib.UnitCommitment.rowSumLinearMap`, `PaperLib.UnitCommitment.colSumLinearMap`,
  `PaperLib.UnitCommitment.grandSumLinearMap`.
- **Entrywise ratios**: `PaperLib.UnitCommitment.entrywiseVecDiv`,
  `PaperLib.UnitCommitment.entrywiseDiv`.
- **Binary and unit-box predicates**: `PaperLib.UnitCommitment.IsBinaryVec`,
  `PaperLib.UnitCommitment.IsUnitBoxVec`, `PaperLib.UnitCommitment.IsBinaryMatrix`,
  `PaperLib.UnitCommitment.IsUnitBoxMatrix`.

## Main results

- **Sum linearity, transposition, and matrix identities**:
  `PaperLib.UnitCommitment.rowSum_apply`, `PaperLib.UnitCommitment.colSum_apply`,
  `PaperLib.UnitCommitment.grandSum_def`, `PaperLib.UnitCommitment.rowSum_zero`,
  `PaperLib.UnitCommitment.colSum_zero`, `PaperLib.UnitCommitment.grandSum_zero`,
  `PaperLib.UnitCommitment.rowSum_add`, `PaperLib.UnitCommitment.colSum_add`,
  `PaperLib.UnitCommitment.grandSum_add`, `PaperLib.UnitCommitment.rowSum_smul`,
  `PaperLib.UnitCommitment.colSum_smul`, `PaperLib.UnitCommitment.grandSum_smul`,
  `PaperLib.UnitCommitment.rowSum_transpose`, `PaperLib.UnitCommitment.colSum_transpose`,
  `PaperLib.UnitCommitment.grandSum_transpose`, `PaperLib.UnitCommitment.grandSum_eq_sum_rowSum`,
  `PaperLib.UnitCommitment.grandSum_eq_sum_colSum`,
  `PaperLib.UnitCommitment.rowSumLinearMap_apply`, `PaperLib.UnitCommitment.colSumLinearMap_apply`,
  `PaperLib.UnitCommitment.grandSumLinearMap_apply`, `PaperLib.UnitCommitment.rowSum_neg`,
  `PaperLib.UnitCommitment.colSum_neg`, `PaperLib.UnitCommitment.grandSum_neg`,
  `PaperLib.UnitCommitment.rowSum_sub`, `PaperLib.UnitCommitment.colSum_sub`,
  `PaperLib.UnitCommitment.grandSum_sub`, `PaperLib.UnitCommitment.rowSum_eq_mulVec_one`,
  `PaperLib.UnitCommitment.colSum_eq_vecMul_one`,
  `PaperLib.UnitCommitment.grandSum_eq_dotProduct_rowSum`,
  `PaperLib.UnitCommitment.grandSum_eq_dotProduct_colSum`,
  `PaperLib.UnitCommitment.grandSum_hadamard_eq_trace`, `PaperLib.UnitCommitment.grandSum_of_one`,
  `PaperLib.UnitCommitment.grandSum_hadamard_rowWeight`.
- **Order and Hadamard bounds**: `PaperLib.UnitCommitment.rowSum_mono`,
  `PaperLib.UnitCommitment.colSum_mono`, `PaperLib.UnitCommitment.grandSum_mono`,
  `PaperLib.UnitCommitment.rowSum_nonneg`, `PaperLib.UnitCommitment.colSum_nonneg`,
  `PaperLib.UnitCommitment.grandSum_nonneg`, `PaperLib.UnitCommitment.hadamard_nonneg`,
  `PaperLib.UnitCommitment.hadamard_le_of_nonneg_of_le_one`,
  `PaperLib.UnitCommitment.rowSum_hadamard_le_rowSum`,
  `PaperLib.UnitCommitment.colSum_hadamard_le_colSum`,
  `PaperLib.UnitCommitment.grandSum_hadamard_le_grandSum`.
- **Entrywise ratios**: `PaperLib.UnitCommitment.entrywiseVecDiv_apply`,
  `PaperLib.UnitCommitment.entrywiseDiv_apply`, `PaperLib.UnitCommitment.entrywiseVecDiv_nonneg`,
  `PaperLib.UnitCommitment.entrywiseVecDiv_le_one`,
  `PaperLib.UnitCommitment.entrywiseVecDiv_mono_left`,
  `PaperLib.UnitCommitment.entrywiseVecDiv_mul_cancel`,
  `PaperLib.UnitCommitment.entrywiseDiv_nonneg`, `PaperLib.UnitCommitment.entrywiseDiv_le_one`,
  `PaperLib.UnitCommitment.entrywiseDiv_mono_left`,
  `PaperLib.UnitCommitment.entrywiseDiv_mul_cancel`.
- **Binary `{0, 1}` and unit-box `[0, 1]` sets**: `PaperLib.UnitCommitment.isBinaryVec_def`,
  `PaperLib.UnitCommitment.isBinaryVec_iff`, `PaperLib.UnitCommitment.isBinaryVec_comp`,
  `PaperLib.UnitCommitment.isBinaryVec_comp_equiv_iff`,
  `PaperLib.UnitCommitment.isUnitBoxVec_def`,
  `PaperLib.UnitCommitment.isUnitBoxVec_iff`, `PaperLib.UnitCommitment.isBinaryMatrix_def`,
  `PaperLib.UnitCommitment.isBinaryMatrix_iff`, `PaperLib.UnitCommitment.isUnitBoxMatrix_def`,
  `PaperLib.UnitCommitment.isUnitBoxMatrix_iff`,
  `PaperLib.UnitCommitment.IsBinaryVec.isUnitBoxVec`,
  `PaperLib.UnitCommitment.IsBinaryMatrix.isUnitBoxMatrix`,
  `PaperLib.UnitCommitment.IsBinaryMatrix.zero`, `PaperLib.UnitCommitment.IsBinaryMatrix.of_one`,
  `PaperLib.UnitCommitment.IsBinaryMatrix.hadamard`,
  `PaperLib.UnitCommitment.IsBinaryMatrix.hadamard_self`,
  `PaperLib.UnitCommitment.IsBinaryMatrix.complement`,
  `PaperLib.UnitCommitment.convex_isUnitBoxVec`, `PaperLib.UnitCommitment.convex_isUnitBoxMatrix`.
- **Finite optimization, LP relaxations, and witnesses**:
  `PaperLib.UnitCommitment.finite_isBinaryVec`, `PaperLib.UnitCommitment.finite_isBinaryMatrix`,
  `PaperLib.UnitCommitment.exists_max_of_finite_binary`,
  `PaperLib.UnitCommitment.lpRelaxation_le_bound`,
  `PaperLib.UnitCommitment.isMaxOn_of_relaxation_max`,
  `PaperLib.UnitCommitment.isBinaryMatrix_of_one_fin_one`,
  `PaperLib.UnitCommitment.grandSum_of_one_fin_one`,
  `PaperLib.UnitCommitment.not_isBinaryMatrix_of_two_fin_one`,
  `PaperLib.UnitCommitment.not_isUnitBoxMatrix_of_two_fin_one`,
  `PaperLib.UnitCommitment.isBinaryMatrix_of_one_fin_two`,
  `PaperLib.UnitCommitment.not_isBinaryMatrix_of_two_fin_two`,
  `PaperLib.UnitCommitment.not_isUnitBoxMatrix_of_two_fin_two`.

## References

- M. Conforti, G. Cornuéjols, and G. Zambelli, *Integer Programming*, Springer, 2014,
  `doi:10.1007/978-3-319-11008-0`.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  `doi:10.1017/cbo9781139020411`.
- A. Frangioni, C. Gentile, and F. Lacalandra, "Tighter Approximated MILP Formulations for Unit
  Commitment Problems," *IEEE Transactions on Power Systems*, 2008,
  `doi:10.1109/tpwrs.2008.2004744`.
- B. Knueven, J. Ostrowski, and J.-P. Watson, "On Mixed-Integer Programming Formulations for the
  Unit Commitment Problem," *INFORMS Journal on Computing*, 2020,
  `doi:10.1287/ijoc.2019.0944`.
-/

public section

open scoped Matrix

namespace PaperLib.UnitCommitment

/-! ### Row, column, and grand sums -/

section AddCommMonoid

variable {m n R : Type*} [AddCommMonoid R]

/-- The vector of row sums of a matrix `A : Matrix m n R`, sending row `i` to `∑ j, A i j`. -/
@[expose]
def rowSum [Fintype n] (A : Matrix m n R) : m → R := fun i ↦ ∑ j, A i j

/-- The vector of column sums of a matrix `A : Matrix m n R`, sending column `j` to
`∑ i, A i j`. -/
@[expose]
def colSum [Fintype m] (A : Matrix m n R) : n → R := fun j ↦ ∑ i, A i j

/-- The grand sum of all entries of a matrix `A : Matrix m n R`, namely `∑ i, ∑ j, A i j`. -/
@[expose]
def grandSum [Fintype m] [Fintype n] (A : Matrix m n R) : R := ∑ i, ∑ j, A i j

@[simp, grind =]
lemma rowSum_apply [Fintype n] (A : Matrix m n R) (i : m) : rowSum A i = ∑ j, A i j := rfl

@[simp, grind =]
lemma colSum_apply [Fintype m] (A : Matrix m n R) (j : n) : colSum A j = ∑ i, A i j := rfl

lemma grandSum_def [Fintype m] [Fintype n] (A : Matrix m n R) :
    grandSum A = ∑ i, ∑ j, A i j := rfl

@[simp]
lemma rowSum_zero [Fintype n] : rowSum (0 : Matrix m n R) = 0 := by ext i; simp [rowSum]

@[simp]
lemma colSum_zero [Fintype m] : colSum (0 : Matrix m n R) = 0 := by ext j; simp [colSum]

@[simp]
lemma grandSum_zero [Fintype m] [Fintype n] : grandSum (0 : Matrix m n R) = 0 := by simp [grandSum]

@[simp]
lemma rowSum_add [Fintype n] (A B : Matrix m n R) : rowSum (A + B) = rowSum A + rowSum B := by
  ext i; simp [rowSum, Finset.sum_add_distrib]

@[simp]
lemma colSum_add [Fintype m] (A B : Matrix m n R) : colSum (A + B) = colSum A + colSum B := by
  ext j; simp [colSum, Finset.sum_add_distrib]

@[simp]
lemma grandSum_add [Fintype m] [Fintype n] (A B : Matrix m n R) :
    grandSum (A + B) = grandSum A + grandSum B := by simp [grandSum, Finset.sum_add_distrib]

@[simp]
lemma rowSum_smul {S : Type*} [DistribSMul S R] [Fintype n] (c : S) (A : Matrix m n R) :
    rowSum (c • A) = c • rowSum A := by ext i; simp [rowSum, Finset.smul_sum]

@[simp]
lemma colSum_smul {S : Type*} [DistribSMul S R] [Fintype m] (c : S) (A : Matrix m n R) :
    colSum (c • A) = c • colSum A := by ext j; simp [colSum, Finset.smul_sum]

@[simp]
lemma grandSum_smul {S : Type*} [DistribSMul S R] [Fintype m] [Fintype n]
    (c : S) (A : Matrix m n R) : grandSum (c • A) = c • grandSum A := by
  simp [grandSum, Finset.smul_sum]

@[simp]
lemma rowSum_transpose [Fintype m] (A : Matrix m n R) : rowSum Aᵀ = colSum A := rfl

@[simp]
lemma colSum_transpose [Fintype n] (A : Matrix m n R) : colSum Aᵀ = rowSum A := rfl

@[simp]
lemma grandSum_transpose [Fintype m] [Fintype n] (A : Matrix m n R) :
    grandSum Aᵀ = grandSum A := by
  simpa [grandSum] using
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j i ↦ A i j)

/-- The grand sum equals the sum of the row sums. -/
theorem grandSum_eq_sum_rowSum [Fintype m] [Fintype n] (A : Matrix m n R) :
    grandSum A = ∑ i, rowSum A i := rfl

/-- The grand sum equals the sum of the column sums. -/
theorem grandSum_eq_sum_colSum [Fintype m] [Fintype n] (A : Matrix m n R) :
    grandSum A = ∑ j, colSum A j := by
  simpa [grandSum, colSum] using
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j ↦ A i j)

/-- `rowSum` bundled as an `S`-linear map `Matrix m n R →ₗ[S] (m → R)`. -/
@[expose]
def rowSumLinearMap (S : Type*) [Semiring S] [Module S R] [Fintype n] :
    Matrix m n R →ₗ[S] (m → R) where
  toFun := rowSum
  map_add' := rowSum_add
  map_smul' := rowSum_smul

/-- `colSum` bundled as an `S`-linear map `Matrix m n R →ₗ[S] (n → R)`. -/
@[expose]
def colSumLinearMap (S : Type*) [Semiring S] [Module S R] [Fintype m] :
    Matrix m n R →ₗ[S] (n → R) where
  toFun := colSum
  map_add' := colSum_add
  map_smul' := colSum_smul

/-- `grandSum` bundled as an `S`-linear functional `Matrix m n R →ₗ[S] R`. -/
@[expose]
def grandSumLinearMap (S : Type*) [Semiring S] [Module S R] [Fintype m] [Fintype n] :
    Matrix m n R →ₗ[S] R where
  toFun := grandSum
  map_add' := grandSum_add
  map_smul' := grandSum_smul

@[simp, grind =]
lemma rowSumLinearMap_apply (S : Type*) [Semiring S] [Module S R] [Fintype n] (A : Matrix m n R) :
    rowSumLinearMap S A = rowSum A := rfl

@[simp, grind =]
lemma colSumLinearMap_apply (S : Type*) [Semiring S] [Module S R] [Fintype m] (A : Matrix m n R) :
    colSumLinearMap S A = colSum A := rfl

@[simp, grind =]
lemma grandSumLinearMap_apply (S : Type*) [Semiring S] [Module S R] [Fintype m] [Fintype n]
    (A : Matrix m n R) : grandSumLinearMap S A = grandSum A := rfl

end AddCommMonoid

section AddCommGroup

variable {m n R : Type*} [AddCommGroup R]

@[simp]
lemma rowSum_neg [Fintype n] (A : Matrix m n R) : rowSum (-A) = -rowSum A := by
  ext i; simp [rowSum, Finset.sum_neg_distrib]

@[simp]
lemma colSum_neg [Fintype m] (A : Matrix m n R) : colSum (-A) = -colSum A := by
  ext j; simp [colSum, Finset.sum_neg_distrib]

@[simp]
lemma grandSum_neg [Fintype m] [Fintype n] (A : Matrix m n R) : grandSum (-A) = -grandSum A := by
  simp [grandSum, Finset.sum_neg_distrib]

@[simp]
lemma rowSum_sub [Fintype n] (A B : Matrix m n R) : rowSum (A - B) = rowSum A - rowSum B := by
  ext i; simp [rowSum, Finset.sum_sub_distrib]

@[simp]
lemma colSum_sub [Fintype m] (A B : Matrix m n R) : colSum (A - B) = colSum A - colSum B := by
  ext j; simp [colSum, Finset.sum_sub_distrib]

@[simp]
lemma grandSum_sub [Fintype m] [Fintype n] (A B : Matrix m n R) :
    grandSum (A - B) = grandSum A - grandSum B := by simp [grandSum, Finset.sum_sub_distrib]

end AddCommGroup

section MatrixBridges

variable {m n R : Type*}

/-- Row sums coincide with right multiplication by the all-ones vector `1 : n → R`. -/
theorem rowSum_eq_mulVec_one [NonAssocSemiring R] [Fintype n] (A : Matrix m n R) :
    rowSum A = A.mulVec 1 := by ext i; simp [rowSum, Matrix.mulVec, dotProduct]

/-- Column sums coincide with left multiplication by the all-ones vector `1 : m → R`. -/
theorem colSum_eq_vecMul_one [NonAssocSemiring R] [Fintype m] (A : Matrix m n R) :
    colSum A = Matrix.vecMul 1 A := by ext j; simp [colSum, Matrix.vecMul, dotProduct]

/-- The grand sum equals the dot product of `1` with the row-sum vector. -/
theorem grandSum_eq_dotProduct_rowSum [MulOneClass R] [AddCommMonoid R] [Fintype m] [Fintype n]
    (A : Matrix m n R) : grandSum A = dotProduct 1 (rowSum A) := by
  simp [grandSum, rowSum, one_dotProduct]

/-- The grand sum equals the dot product of the column-sum vector with `1`. -/
theorem grandSum_eq_dotProduct_colSum [MulOneClass R] [AddCommMonoid R] [Fintype m] [Fintype n]
    (A : Matrix m n R) : grandSum A = dotProduct (colSum A) 1 := by
  rw [dotProduct_one, ← grandSum_eq_sum_colSum]

/-- The grand sum of the Hadamard product `A ⊙ B` equals the trace of `Aᵀ * B`. -/
theorem grandSum_hadamard_eq_trace [NonUnitalSemiring R] [Fintype m] [Fintype n]
    (A B : Matrix m n R) : grandSum (A ⊙ B) = (Aᵀ * B).trace := by
  calc
    grandSum (A ⊙ B) = ∑ i, ∑ j, A i j * B i j := rfl
    _ = ∑ j, ∑ i, A i j * B i j := Finset.sum_comm
    _ = (Aᵀ * B).trace := by simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]

/-- The grand sum of the all-ones matrix equals `|m| * |n|` cast into `R`. -/
theorem grandSum_of_one [NonAssocSemiring R] [Fintype m] [Fintype n] :
    grandSum (Matrix.of (1 : m → n → R)) = (Fintype.card m : R) * (Fintype.card n : R) := by
  simp [grandSum]

/-- Weighting each row `i` of `A` by `w i` via Hadamard product multiplies the `i`-th row sum
by `w i` in the grand sum. -/
theorem grandSum_hadamard_rowWeight [NonUnitalNonAssocSemiring R] [Fintype m] [Fintype n]
    (w : m → R) (A : Matrix m n R) :
    grandSum (Matrix.of (fun i _ ↦ w i) ⊙ A) = ∑ i, w i * rowSum A i := by
  simp [grandSum, rowSum, Finset.mul_sum]

end MatrixBridges

/-! ### Monotonicity, nonnegativity, and Hadamard order bounds -/

section OrderBounds

variable {m n R : Type*}

/-- Entrywise inequality `A ≤ B` is preserved by `rowSum`. -/
theorem rowSum_mono [AddCommMonoid R] [Preorder R] [AddLeftMono R] [Fintype n]
    {A B : Matrix m n R} (hAB : ∀ i j, A i j ≤ B i j) (i : m) :
    rowSum A i ≤ rowSum B i :=
  Finset.sum_le_sum fun j _ ↦ hAB i j

/-- Entrywise inequality `A ≤ B` is preserved by `colSum`. -/
theorem colSum_mono [AddCommMonoid R] [Preorder R] [AddLeftMono R] [Fintype m]
    {A B : Matrix m n R} (hAB : ∀ i j, A i j ≤ B i j) (j : n) :
    colSum A j ≤ colSum B j :=
  Finset.sum_le_sum fun i _ ↦ hAB i j

/-- Entrywise inequality `A ≤ B` is preserved by `grandSum`. -/
theorem grandSum_mono [AddCommMonoid R] [Preorder R] [AddLeftMono R] [Fintype m] [Fintype n]
    {A B : Matrix m n R} (hAB : ∀ i j, A i j ≤ B i j) :
    grandSum A ≤ grandSum B :=
  Finset.sum_le_sum fun i _ ↦ rowSum_mono hAB i

/-- Every row sum of an entrywise nonnegative matrix is nonnegative. -/
theorem rowSum_nonneg [AddCommMonoid R] [Preorder R] [AddLeftMono R] [Fintype n]
    {A : Matrix m n R} (hA : ∀ i j, 0 ≤ A i j) (i : m) :
    0 ≤ rowSum A i :=
  Finset.sum_nonneg fun j _ ↦ hA i j

/-- Every column sum of an entrywise nonnegative matrix is nonnegative. -/
theorem colSum_nonneg [AddCommMonoid R] [Preorder R] [AddLeftMono R] [Fintype m]
    {A : Matrix m n R} (hA : ∀ i j, 0 ≤ A i j) (j : n) :
    0 ≤ colSum A j :=
  Finset.sum_nonneg fun i _ ↦ hA i j

/-- The grand sum of an entrywise nonnegative matrix is nonnegative. -/
theorem grandSum_nonneg [AddCommMonoid R] [Preorder R] [AddLeftMono R] [Fintype m] [Fintype n]
    {A : Matrix m n R} (hA : ∀ i j, 0 ≤ A i j) :
    0 ≤ grandSum A :=
  Finset.sum_nonneg fun i _ ↦ rowSum_nonneg hA i

/-- The Hadamard product of two entrywise nonnegative matrices is entrywise nonnegative. -/
theorem hadamard_nonneg [MulZeroClass R] [Preorder R] [PosMulMono R]
    {A B : Matrix m n R} (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) (i : m) (j : n) :
    0 ≤ (A ⊙ B) i j :=
  mul_nonneg (hA i j) (hB i j)

/-- Multiplying a nonnegative entry `B i j` by a factor `A i j ≤ 1` does not increase it. -/
theorem hadamard_le_of_nonneg_of_le_one [MulZeroOneClass R] [Preorder R] [MulPosMono R]
    {A B : Matrix m n R} (hA1 : ∀ i j, A i j ≤ 1) (hB : ∀ i j, 0 ≤ B i j) (i : m) (j : n) :
    (A ⊙ B) i j ≤ B i j := by
  simpa [Matrix.hadamard_apply] using mul_le_of_le_one_left (hB i j) (hA1 i j)

/-- Row sums decrease under Hadamard multiplication by a matrix bounded above by `1` on a
nonnegative matrix `B`. -/
theorem rowSum_hadamard_le_rowSum [Semiring R] [PartialOrder R] [IsOrderedRing R] [Fintype n]
    {A B : Matrix m n R} (hA1 : ∀ i j, A i j ≤ 1) (hB : ∀ i j, 0 ≤ B i j) (i : m) :
    rowSum (A ⊙ B) i ≤ rowSum B i :=
  rowSum_mono (fun r c ↦ hadamard_le_of_nonneg_of_le_one hA1 hB r c) i

/-- Column sums decrease under Hadamard multiplication by a matrix bounded above by `1` on a
nonnegative matrix `B`. -/
theorem colSum_hadamard_le_colSum [Semiring R] [PartialOrder R] [IsOrderedRing R] [Fintype m]
    {A B : Matrix m n R} (hA1 : ∀ i j, A i j ≤ 1) (hB : ∀ i j, 0 ≤ B i j) (j : n) :
    colSum (A ⊙ B) j ≤ colSum B j :=
  colSum_mono (fun r c ↦ hadamard_le_of_nonneg_of_le_one hA1 hB r c) j

/-- The grand sum decreases under Hadamard multiplication by a matrix bounded above by `1` on a
nonnegative matrix `B`. -/
theorem grandSum_hadamard_le_grandSum [Semiring R] [PartialOrder R] [IsOrderedRing R]
    [Fintype m] [Fintype n] {A B : Matrix m n R}
    (hA1 : ∀ i j, A i j ≤ 1) (hB : ∀ i j, 0 ≤ B i j) :
    grandSum (A ⊙ B) ≤ grandSum B :=
  grandSum_mono fun r c ↦ hadamard_le_of_nonneg_of_le_one hA1 hB r c

end OrderBounds

/-! ### Entrywise vector and matrix division -/

section EntrywiseDiv

variable {m n R : Type*}

/-- Entrywise division of vectors `u, v : m → R`, sending `i` to `u i / v i`. -/
@[expose]
def entrywiseVecDiv [Div R] (u v : m → R) : m → R := fun i ↦ u i / v i

/-- Entrywise division of matrices `A, B : Matrix m n R`, with `(i, j)`-entry `A i j / B i j`. -/
@[expose]
def entrywiseDiv [Div R] (A B : Matrix m n R) : Matrix m n R := Matrix.of fun i j ↦ A i j / B i j

@[simp, grind =]
lemma entrywiseVecDiv_apply [Div R] (u v : m → R) (i : m) :
    entrywiseVecDiv u v i = u i / v i := rfl

@[simp, grind =]
lemma entrywiseDiv_apply [Div R] (A B : Matrix m n R) (i : m) (j : n) :
    entrywiseDiv A B i j = A i j / B i j := rfl

/-- Entrywise vector ratios of nonnegative vectors are nonnegative. -/
theorem entrywiseVecDiv_nonneg [Semifield R] [LinearOrder R] [IsStrictOrderedRing R]
    {u v : m → R} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (i : m) :
    0 ≤ entrywiseVecDiv u v i :=
  div_nonneg (hu i) (hv i)

/-- Under strictly positive denominators `0 < v i`, `u i ≤ v i` implies
`entrywiseVecDiv u v i ≤ 1`. -/
theorem entrywiseVecDiv_le_one [Semifield R] [LinearOrder R] [IsStrictOrderedRing R]
    {u v : m → R} (hv : ∀ i, 0 < v i) (huv : ∀ i, u i ≤ v i) (i : m) :
    entrywiseVecDiv u v i ≤ 1 :=
  (div_le_one₀ (hv i)).mpr (huv i)

/-- Entrywise vector division is monotone in the numerator when denominators are nonnegative. -/
theorem entrywiseVecDiv_mono_left [Semifield R] [LinearOrder R] [IsStrictOrderedRing R]
    {u₁ u₂ v : m → R} (hu : ∀ i, u₁ i ≤ u₂ i) (hv : ∀ i, 0 ≤ v i) (i : m) :
    entrywiseVecDiv u₁ v i ≤ entrywiseVecDiv u₂ v i :=
  div_le_div_of_nonneg_right (hu i) (hv i)

/-- Entrywise vector division cancels right multiplication by nonvanishing denominators. -/
theorem entrywiseVecDiv_mul_cancel [GroupWithZero R]
    {u v : m → R} (hv : ∀ i, v i ≠ 0) (i : m) :
    entrywiseVecDiv u v i * v i = u i :=
  div_mul_cancel₀ (u i) (hv i)

/-- Entrywise matrix ratios of nonnegative matrices are nonnegative. -/
theorem entrywiseDiv_nonneg [Semifield R] [LinearOrder R] [IsStrictOrderedRing R]
    {A B : Matrix m n R} (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) (i : m) (j : n) :
    0 ≤ entrywiseDiv A B i j :=
  div_nonneg (hA i j) (hB i j)

/-- Under strictly positive denominators `0 < B i j`, `A i j ≤ B i j` implies
`entrywiseDiv A B i j ≤ 1`. -/
theorem entrywiseDiv_le_one [Semifield R] [LinearOrder R] [IsStrictOrderedRing R]
    {A B : Matrix m n R} (hB : ∀ i j, 0 < B i j) (hAB : ∀ i j, A i j ≤ B i j)
    (i : m) (j : n) :
    entrywiseDiv A B i j ≤ 1 :=
  (div_le_one₀ (hB i j)).mpr (hAB i j)

/-- Entrywise matrix division is monotone in the numerator when denominators are nonnegative. -/
theorem entrywiseDiv_mono_left [Semifield R] [LinearOrder R] [IsStrictOrderedRing R]
    {A₁ A₂ B : Matrix m n R} (hA : ∀ i j, A₁ i j ≤ A₂ i j) (hB : ∀ i j, 0 ≤ B i j)
    (i : m) (j : n) :
    entrywiseDiv A₁ B i j ≤ entrywiseDiv A₂ B i j :=
  div_le_div_of_nonneg_right (hA i j) (hB i j)

/-- Entrywise matrix division cancels Hadamard multiplication by nonvanishing denominators. -/
theorem entrywiseDiv_mul_cancel [GroupWithZero R]
    {A B : Matrix m n R} (hB : ∀ i j, B i j ≠ 0) :
    entrywiseDiv A B ⊙ B = A := by
  ext i j; exact div_mul_cancel₀ (A i j) (hB i j)

end EntrywiseDiv

/-! ### Binary `{0, 1}` and unit-box `[0, 1]` predicates -/

section BinaryAndUnitBox

variable {m n R : Type*}

/-- A vector `x : m → R` is binary if every coordinate equals `0` or `1`. -/
@[expose]
def IsBinaryVec [Zero R] [One R] (x : m → R) : Prop := ∀ i, x i = 0 ∨ x i = 1

/-- A vector `x : m → R` lies in the unit box if every coordinate satisfies
`0 ≤ x i ∧ x i ≤ 1`. -/
@[expose]
def IsUnitBoxVec [Zero R] [One R] [LE R] (x : m → R) : Prop := ∀ i, 0 ≤ x i ∧ x i ≤ 1

/-- A matrix `A : Matrix m n R` is binary if every entry equals `0` or `1`. -/
@[expose]
def IsBinaryMatrix [Zero R] [One R] (A : Matrix m n R) : Prop := ∀ i j, A i j = 0 ∨ A i j = 1

/-- A matrix `A : Matrix m n R` lies in the unit box if every entry satisfies
`0 ≤ A i j ∧ A i j ≤ 1`. -/
@[expose]
def IsUnitBoxMatrix [Zero R] [One R] [LE R] (A : Matrix m n R) : Prop :=
  ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1

lemma isBinaryVec_def [Zero R] [One R] (x : m → R) :
    IsBinaryVec x = (∀ i, x i = 0 ∨ x i = 1) := rfl

@[grind =]
lemma isBinaryVec_iff [Zero R] [One R] (x : m → R) :
    IsBinaryVec x ↔ ∀ i, x i = 0 ∨ x i = 1 := Iff.rfl

lemma isUnitBoxVec_def [Zero R] [One R] [LE R] (x : m → R) :
    IsUnitBoxVec x = (∀ i, 0 ≤ x i ∧ x i ≤ 1) := rfl

@[grind =]
lemma isUnitBoxVec_iff [Zero R] [One R] [LE R] (x : m → R) :
    IsUnitBoxVec x ↔ ∀ i, 0 ≤ x i ∧ x i ≤ 1 := Iff.rfl

/-- Reindexing a binary vector preserves binarity. -/
theorem isBinaryVec_comp {α : Type*} [Zero R] [One R] (f : α → m) {x : m → R}
    (hx : IsBinaryVec x) : IsBinaryVec (x ∘ f) := fun a ↦ hx (f a)

/-- Reindexing by an equivalence preserves and reflects binarity. -/
theorem isBinaryVec_comp_equiv_iff {α : Type*} [Zero R] [One R] (e : α ≃ m) {x : m → R} :
    IsBinaryVec (x ∘ e) ↔ IsBinaryVec x :=
  ⟨fun h i ↦ by simpa using h (e.symm i), isBinaryVec_comp e⟩

lemma isBinaryMatrix_def [Zero R] [One R] (A : Matrix m n R) :
    IsBinaryMatrix A = (∀ i j, A i j = 0 ∨ A i j = 1) := rfl

@[grind =]
lemma isBinaryMatrix_iff [Zero R] [One R] (A : Matrix m n R) :
    IsBinaryMatrix A ↔ ∀ i j, A i j = 0 ∨ A i j = 1 := Iff.rfl

lemma isUnitBoxMatrix_def [Zero R] [One R] [LE R] (A : Matrix m n R) :
    IsUnitBoxMatrix A = (∀ i j, 0 ≤ A i j ∧ A i j ≤ 1) := rfl

@[grind =]
lemma isUnitBoxMatrix_iff [Zero R] [One R] [LE R] (A : Matrix m n R) :
    IsUnitBoxMatrix A ↔ ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1 := Iff.rfl

/-- Every binary vector lies in the unit box `[0, 1]^m`. -/
theorem IsBinaryVec.isUnitBoxVec [Zero R] [One R] [Preorder R] [ZeroLEOneClass R]
    {x : m → R} (hx : IsBinaryVec x) : IsUnitBoxVec x := fun i ↦ by
  rcases hx i with h0 | h1
  · rw [h0]; exact ⟨le_rfl, zero_le_one⟩
  · rw [h1]; exact ⟨zero_le_one, le_rfl⟩

/-- Every binary matrix lies in the unit box `[0, 1]^{m × n}`. -/
theorem IsBinaryMatrix.isUnitBoxMatrix [Zero R] [One R] [Preorder R] [ZeroLEOneClass R]
    {A : Matrix m n R} (hA : IsBinaryMatrix A) : IsUnitBoxMatrix A := fun i j ↦ by
  rcases hA i j with h0 | h1
  · rw [h0]; exact ⟨le_rfl, zero_le_one⟩
  · rw [h1]; exact ⟨zero_le_one, le_rfl⟩

/-- The zero matrix is binary. -/
theorem IsBinaryMatrix.zero [Zero R] [One R] : IsBinaryMatrix (0 : Matrix m n R) :=
  fun _ _ ↦ Or.inl rfl

/-- The all-ones matrix is binary. -/
theorem IsBinaryMatrix.of_one [Zero R] [One R] :
    IsBinaryMatrix (Matrix.of (1 : m → n → R)) :=
  fun _ _ ↦ Or.inr rfl

/-- The Hadamard product of two binary matrices is binary. -/
theorem IsBinaryMatrix.hadamard [MulZeroOneClass R]
    {A B : Matrix m n R} (hA : IsBinaryMatrix A) (hB : IsBinaryMatrix B) :
    IsBinaryMatrix (A ⊙ B) := fun i j ↦ by
  rcases hA i j with hA0 | hA1
  · left; simp [Matrix.hadamard_apply, hA0]
  · rcases hB i j with hB0 | hB1
    · left; simp [Matrix.hadamard_apply, hB0]
    · right; simp [Matrix.hadamard_apply, hA1, hB1]

/-- Every binary matrix is idempotent under the Hadamard product. -/
theorem IsBinaryMatrix.hadamard_self [MulZeroOneClass R]
    {A : Matrix m n R} (hA : IsBinaryMatrix A) : A ⊙ A = A := by
  ext i j
  rcases hA i j with h0 | h1
  · simp [Matrix.hadamard_apply, h0]
  · simp [Matrix.hadamard_apply, h1]

/-- The entrywise complement `Matrix.of 1 - A` of a binary matrix `A` is binary. -/
theorem IsBinaryMatrix.complement [AddGroupWithOne R]
    {A : Matrix m n R} (hA : IsBinaryMatrix A) :
    IsBinaryMatrix (Matrix.of (1 : m → n → R) - A) := fun i j ↦ by
  rcases hA i j with h0 | h1
  · right; simp [h0]
  · left; simp [h1]

/-- The unit box `{x : m → R | IsUnitBoxVec x}` is convex over any ordered semiring `R`. -/
theorem convex_isUnitBoxVec [Semiring R] [PartialOrder R] [IsOrderedRing R] :
    Convex R {x : m → R | IsUnitBoxVec x} := by
  have hEq : {x : m → R | IsUnitBoxVec x} = Set.pi Set.univ fun _ : m ↦ Set.Icc (0 : R) 1 := by
    ext x; simp [IsUnitBoxVec]
  rw [hEq]
  exact convex_pi fun _ _ ↦ convex_Icc (0 : R) 1

/-- The matrix unit box `{A : Matrix m n R | IsUnitBoxMatrix A}` is convex over any ordered
semiring `R`. -/
theorem convex_isUnitBoxMatrix [Semiring R] [PartialOrder R] [IsOrderedRing R] :
    Convex R {A : Matrix m n R | IsUnitBoxMatrix A} := by
  intro A hA B hB a b ha hb hab i j
  have hmem : a * A i j + b * B i j ∈ Set.Icc (0 : R) 1 :=
    convex_Icc (0 : R) 1 (hA i j) (hB i j) ha hb hab
  simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using hmem

end BinaryAndUnitBox

/-! ### Finite binary optimization attainment and LP relaxation bounds -/

section BinaryOptimization

variable {m n R α : Type*}

/-- The set of binary vectors indexed by a finite type `m` is finite. -/
theorem finite_isBinaryVec [Finite m] [Zero R] [One R] :
    {x : m → R | IsBinaryVec x}.Finite := by
  have hEq : {x : m → R | IsBinaryVec x} = {x : m → R | ∀ i, x i ∈ ({0, 1} : Set R)} := by
    ext x; simp [IsBinaryVec]
  rw [hEq]
  exact Set.Finite.pi' fun _ ↦ (Set.finite_singleton (1 : R)).insert 0

/-- The set of binary matrices indexed by finite types `m` and `n` is finite. -/
theorem finite_isBinaryMatrix [Finite m] [Finite n] [Zero R] [One R] :
    {A : Matrix m n R | IsBinaryMatrix A}.Finite := by
  have hEq : {A : Matrix m n R | IsBinaryMatrix A} =
      {A : Matrix m n R | ∀ i, A i ∈ {x : n → R | IsBinaryVec x}} := by
    ext A; simp [IsBinaryMatrix, IsBinaryVec]
  rw [hEq]
  exact Set.Finite.pi' fun _ ↦ finite_isBinaryVec

/-- Every nonempty feasible region `P` of binary `m × n` matrices attains a global maximum for any
objective `f` valued in a linear order `α`. -/
theorem exists_max_of_finite_binary [Finite m] [Finite n] [Zero R] [One R] [LinearOrder α]
    {P : Matrix m n R → Prop} (hP : ∀ A, P A → IsBinaryMatrix A)
    (hne : ∃ A₀, P A₀) (f : Matrix m n R → α) :
    ∃ AStar, P AStar ∧ ∀ A, P A → f A ≤ f AStar := by
  have hfin : {A : Matrix m n R | P A}.Finite :=
    finite_isBinaryMatrix.subset fun A hA ↦ hP A hA
  obtain ⟨A₀, hA₀⟩ := hne
  obtain ⟨AStar, hAStar, hmax⟩ :=
    Finset.exists_max_image hfin.toFinset f (hfin.toFinset_nonempty.mpr ⟨A₀, hA₀⟩)
  exact ⟨AStar, hfin.mem_toFinset.mp hAStar, fun A hA ↦ hmax A (hfin.mem_toFinset.mpr hA)⟩

/-- Any feasible binary solution achieves objective value at most the maximum value over a
relaxation containing the feasible set. -/
theorem lpRelaxation_le_bound {X : Type*} [Preorder α] {S RSet : Set X} {f : X → α} {xRel : X}
    (hSR : S ⊆ RSet) (hmax : IsMaxOn f RSet xRel) {x : X} (hx : x ∈ S) :
    f x ≤ f xRel :=
  hmax (hSR hx)

/-- If a maximizer `xRel` of a relaxation `RSet ⊇ S` is already feasible in `S`, then `xRel` is
globally optimal for `S` (exactness / integrality certificate). -/
theorem isMaxOn_of_relaxation_max {X : Type*} [Preorder α] {S RSet : Set X} {f : X → α}
    {xRel : X} (hSR : S ⊆ RSet) (hmax : IsMaxOn f RSet xRel) (hxRel : xRel ∈ S) :
    xRel ∈ S ∧ IsMaxOn f S xRel :=
  ⟨hxRel, hmax.of_subset hSR⟩

end BinaryOptimization

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- Positive witness on `Fin 1 × Fin 1`: the `1 × 1` all-ones matrix is binary and lies in
the unit box. -/
theorem isBinaryMatrix_of_one_fin_one (R : Type*) [Zero R] [One R] [Preorder R] [ZeroLEOneClass R] :
    IsBinaryMatrix (Matrix.of (fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : R))) ∧
      IsUnitBoxMatrix (Matrix.of (fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : R))) :=
  ⟨fun _ _ ↦ Or.inr rfl, fun _ _ ↦ ⟨zero_le_one, le_rfl⟩⟩

/-- Positive grand-sum witness on `Fin 1 × Fin 1`: the grand sum of the `1 × 1` all-ones matrix
equals `1`. -/
theorem grandSum_of_one_fin_one (R : Type*) [AddCommMonoid R] [One R] :
    grandSum (Matrix.of (fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : R))) = 1 := by
  simp [grandSum]

/-- Negative witness on `Fin 1 × Fin 1`: the `1 × 1` matrix with entry `2` is not binary over any
strictly ordered ring. -/
theorem not_isBinaryMatrix_of_two_fin_one (R : Type*) [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    ¬ IsBinaryMatrix (Matrix.of (fun (_ : Fin 1) (_ : Fin 1) ↦ (2 : R))) := by
  intro h
  rcases h 0 0 with h0 | h1
  · exact two_ne_zero h0
  · simp at h1

/-- Negative witness on `Fin 1 × Fin 1`: the `1 × 1` matrix with entry `2` does not lie in
the unit box over any strictly ordered ring. -/
theorem not_isUnitBoxMatrix_of_two_fin_one (R : Type*) [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    ¬ IsUnitBoxMatrix (Matrix.of (fun (_ : Fin 1) (_ : Fin 1) ↦ (2 : R))) := fun h ↦
  not_lt_of_ge (h 0 0).2 one_lt_two

/-- Nontrivial positive witness on `Fin 2 × Fin 2`: the `2 × 2` all-ones matrix is binary and lies
in the unit box. -/
theorem isBinaryMatrix_of_one_fin_two (R : Type*) [Zero R] [One R] [Preorder R] [ZeroLEOneClass R] :
    IsBinaryMatrix (Matrix.of (fun (_ : Fin 2) (_ : Fin 2) ↦ (1 : R))) ∧
      IsUnitBoxMatrix (Matrix.of (fun (_ : Fin 2) (_ : Fin 2) ↦ (1 : R))) :=
  ⟨fun _ _ ↦ Or.inr rfl, fun _ _ ↦ ⟨zero_le_one, le_rfl⟩⟩

/-- Nontrivial negative witness on `Fin 2 × Fin 2`: the `2 × 2` matrix with constant entry `2` is
not binary over any strictly ordered ring. -/
theorem not_isBinaryMatrix_of_two_fin_two (R : Type*) [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    ¬ IsBinaryMatrix (Matrix.of (fun (_ : Fin 2) (_ : Fin 2) ↦ (2 : R))) := by
  intro h
  rcases h 0 0 with h0 | h1
  · exact two_ne_zero h0
  · simp at h1

/-- Nontrivial negative witness on `Fin 2 × Fin 2`: the `2 × 2` matrix with constant entry `2`
fails the unit-box condition over any strictly ordered ring. -/
theorem not_isUnitBoxMatrix_of_two_fin_two (R : Type*) [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    ¬ IsUnitBoxMatrix (Matrix.of (fun (_ : Fin 2) (_ : Fin 2) ↦ (2 : R))) := fun h ↦
  not_lt_of_ge (h 0 0).2 one_lt_two

end Witnesses

end PaperLib.UnitCommitment
