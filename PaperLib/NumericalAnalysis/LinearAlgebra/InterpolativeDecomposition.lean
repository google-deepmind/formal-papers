module

public import PaperLib.LinearAlgebra.Matrix.MaximalSubdeterminant
public import PaperLib.NumericalAnalysis.LinearAlgebra.SketchedLeastSquares
public import Mathlib.Algebra.Order.Field.Basic

import PaperLib.LinearAlgebra.Matrix.SubmatrixCramer
import Mathlib.Data.Finset.Max
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Matrix Interpolative Decompositions, Maxvol Cramer Existence, and Transfer Bounds

This module develops the matrix theory of interpolative decompositions (ID) under standard Lean
axioms, unifying algebraic row/column ID factors over general rings and fields with real
normed/singular-value bounds:

1. **Exact row- and column-interpolative decompositions (`Matrix.rowInterpFactor`,
   `Matrix.colInterpFactor`, `Matrix.IsRowID`, `Matrix.IsColID`)**:
   left row-interpolation factor `A.submatrix id T * (A.submatrix S T)⁻¹`, right
   column-interpolation factor `(A.submatrix S T)⁻¹ * A.submatrix S id`, Cramer row-swap and
   column-swap entry formulas, transpose duality, rank/skeleton-cardinality bounds, and exactness
   from any nonsingular `A.rank × A.rank` minor.
2. **Real column-ID approximation operators and predicates (`Matrix.idApprox`, `Matrix.IsExactID`,
   `Matrix.IsInterpRule`, `Matrix.IsInterpolativeDecomp`)**:
   column-subset approximation `A.submatrix id J * C`, bounded-coefficient interpolation rules,
   and equivalence bridges to `Matrix.IsColID`.
3. **Column-injection factorizations and residual multipliers (`Matrix.colBasisMatrix`,
   `Matrix.idErrorFactor`)**:
   low-rank perturbation identity `idApprox A J C - A = (A - A₀) * idErrorFactor J C` and sharp
   Frobenius (`√((|r| + 1)(|n| - |r|))`) and spectral `ℓ₂` (`√(|r|(|n| - |r|) + 1)`) norm bounds
   on `idErrorFactor J C`.
4. **Maximum-volume Cramer existence (`Matrix.exists_rowID_abs_le_one`,
   `Matrix.exists_colID_abs_le_one`, `Matrix.exists_isInterpolativeDecomp_of_rank_eq`,
   `Matrix.exists_isInterpolativeDecomp_of_rank_le`)**:
   unconditional maxvol bounded-entry row-ID and column-ID existence over any strictly linearly
   ordered field `K`, together with rank-`r` and rank-at-most-`r` real ID existence factored
   through the shared maxvol Cramer existence theorem.
5. **Approximate row-ID (`Matrix.IsApproxRowID`) and column-submatrix transfer**:
   Frobenius-norm approximate row-ID predicate, exact algebraic residual splitting for transferring
   a row-ID on a reduced column submatrix `M.submatrix id J` to `M`, Frobenius-norm transfer
   inequality, and exact column-span recovery when `(M.submatrix id J).rank = M.rank`.
6. **Simultaneous singular-value, Eckart–Young tail, and Moore–Penrose least-squares bounds**:
   unconditional existence of bounded interpolation rules attaining the Gu–Eisenstat /
   Martinsson–Rokhlin–Tygert spectral `ℓ₂`, Frobenius, and tail Frobenius singular-value bounds,
   plus Moore–Penrose least-squares dominance.

## Main declarations

- `Matrix.rowInterpFactor`, `Matrix.colInterpFactor`, `Matrix.IsRowID`, `Matrix.IsColID`,
  `Matrix.rowInterpFactor_apply`, `Matrix.colInterpFactor_apply`, `Matrix.isRowID_transpose_iff`,
  `Matrix.IsRowID.rank_le_card`, `Matrix.IsRowID.rank_submatrix_eq`,
  `Matrix.isColID_colInterpFactor`, `Matrix.isRowID_rowInterpFactor`,
  `Matrix.eq_one_submatrix_of_mul_submatrix_eq`.
- `Matrix.idApprox`, `Matrix.IsExactID`, `Matrix.IsInterpRule`, `Matrix.IsInterpolativeDecomp`,
  `Matrix.isInterpolativeDecomp_iff_isColID`, `Matrix.IsInterpolativeDecomp.isColID`,
  `Matrix.IsColID.isExactID`, `Matrix.IsColID.isInterpolativeDecomp`.
- `Matrix.colBasisMatrix`, `Matrix.idErrorFactor`, `Matrix.frobenius_norm_idErrorFactor_le`,
  `Matrix.l2_opNorm_idErrorFactor_le`,
  `Matrix.l2_opNorm_idApprox_sub_le_of_isInterpolativeDecomp`,
  `Matrix.frobenius_idApprox_sub_le_opNorm_of_isInterpolativeDecomp`,
  `Matrix.frobenius_idApprox_sub_le_frobenius_of_isInterpolativeDecomp`.
- `Matrix.exists_rowID_abs_le_one`, `Matrix.exists_colID_abs_le_one`,
  `Matrix.exists_isInterpolativeDecomp_of_rank_eq`,
  `Matrix.exists_isInterpolativeDecomp_of_rank_le`.
- `Matrix.IsApproxRowID`, `Matrix.sub_mul_submatrix_eq_add`,
  `Matrix.frobenius_norm_sub_mul_submatrix_le`, `Matrix.IsRowID.of_rank_submatrix_col_eq`.
- `Matrix.exists_interpRule_spectral_frobenius_and_tail_bounds`,
  `Matrix.exists_interpRule_spectral_and_frobenius_sigma_bounds`,
  `Matrix.frobenius_idApprox_pinv_mul_le`, `Matrix.idApprox_pinv_mul_submatrix_basis_eq`.

## References

- H. Cheng, Z. Gimbutas, P. G. Martinsson, and V. Rokhlin, "On the Compression of Low Rank
  Matrices", *SIAM J. Sci. Comput.* 26(4):1389–1404 (2005), doi:10.1137/030602678.
- S. A. Goreinov, E. E. Tyrtyshnikov, and N. L. Zamarashkin, "A theory of pseudoskeleton
  approximations", *Linear Algebra Appl.* 261(1–3):1–21 (1997), doi:10.1016/s0024-3795(96)00301-1.
- P.-G. Martinsson and J. A. Tropp, "Randomized numerical linear algebra: Foundations and
  algorithms", *Acta Numerica* 29:403–572 (2020), doi:10.1017/s0962492920000021.
- N. Halko, P.-G. Martinsson, and J. A. Tropp, "Finding Structure with Randomness: Probabilistic
  Algorithms for Constructing Approximate Matrix Decompositions", *SIAM Rev.* 53(2):217–288 (2011),
  doi:10.1137/090771806.
- G. H. Golub and C. F. Van Loan, *Matrix Computations* (4th ed.), Johns Hopkins University
  Press (2013), doi:10.56021/9781421407944.
* Murray Cutforth, Tiffany Fan, Tony Zahtila, Alireza Doostan, Eric Darve, *Bi-fidelity
  Interpolative Decomposition for Multimodal Data*, arXiv:2509.12243 (2025) (source licensed
  under CC BY 4.0).
-/

public section

open scoped Matrix Matrix.Norms.Frobenius

namespace Matrix

/-! ### 1. Exact Row and Column Interpolative Decompositions and Factors -/

section ExactID

variable {m n r K : Type*}

/-- Left row-interpolation matrix `A[:, T] * A[S, T]⁻¹` associated with row selector `S` and
column selector `T`. -/
noncomputable def rowInterpFactor [CommRing K] [Fintype r] [DecidableEq r]
    (A : Matrix m n K) (S : r → m) (T : r → n) : Matrix m r K :=
  A.submatrix id T * (A.submatrix S T)⁻¹

/-- Definitional expansion of `Matrix.rowInterpFactor`. -/
theorem rowInterpFactor_def [CommRing K] [Fintype r] [DecidableEq r]
    (A : Matrix m n K) (S : r → m) (T : r → n) :
    rowInterpFactor A S T = A.submatrix id T * (A.submatrix S T)⁻¹ := by
  rw [rowInterpFactor]

/-- The row-interpolation factor of the zero matrix vanishes. -/
@[simp, grind =]
theorem rowInterpFactor_zero_left [CommRing K] [Fintype r] [DecidableEq r]
    (S : r → m) (T : r → n) : rowInterpFactor (0 : Matrix m n K) S T = 0 := by
  simp [rowInterpFactor_def]

/-- Right column-interpolation matrix `A[S, T]⁻¹ * A[S, :]` associated with row selector `S` and
column selector `T`. -/
noncomputable def colInterpFactor [CommRing K] [Fintype r] [DecidableEq r]
    (A : Matrix m n K) (S : r → m) (T : r → n) : Matrix r n K :=
  (A.submatrix S T)⁻¹ * A.submatrix S id

/-- Definitional expansion of `Matrix.colInterpFactor`. -/
theorem colInterpFactor_def [CommRing K] [Fintype r] [DecidableEq r]
    (A : Matrix m n K) (S : r → m) (T : r → n) :
    colInterpFactor A S T = (A.submatrix S T)⁻¹ * A.submatrix S id := by
  rw [colInterpFactor]

/-- The column-interpolation factor of the zero matrix vanishes. -/
@[simp, grind =]
theorem colInterpFactor_zero_left [CommRing K] [Fintype r] [DecidableEq r]
    (S : r → m) (T : r → n) : colInterpFactor (0 : Matrix m n K) S T = 0 := by
  simp [colInterpFactor_def]

/-- Transpose duality between `rowInterpFactor` and `colInterpFactor`. -/
theorem rowInterpFactor_transpose [CommRing K] [Fintype r] [DecidableEq r]
    (A : Matrix m n K) (S : r → m) (T : r → n) :
    (rowInterpFactor A S T)ᵀ = colInterpFactor Aᵀ T S := by
  rw [rowInterpFactor_def, colInterpFactor_def, transpose_mul, transpose_nonsing_inv]
  rfl

/-- Transpose duality from `colInterpFactor` to `rowInterpFactor`. -/
theorem colInterpFactor_transpose [CommRing K] [Fintype r] [DecidableEq r]
    (A : Matrix m n K) (S : r → m) (T : r → n) :
    (colInterpFactor A S T)ᵀ = rowInterpFactor Aᵀ T S := by
  rw [colInterpFactor_def, rowInterpFactor_def, transpose_mul, transpose_nonsing_inv]
  rfl

/-- Cramer's row-swap determinant formula for the entries of `rowInterpFactor`. -/
theorem rowInterpFactor_apply [Field K] [Fintype r] [DecidableEq r]
    {A : Matrix m n K} {S : r → m} {T : r → n}
    (hdet : IsUnit (A.submatrix S T).det) (i : m) (k : r) :
    rowInterpFactor A S T i k =
      (A.submatrix (Function.update S k i) T).det / (A.submatrix S T).det := by
  rw [rowInterpFactor_def]
  exact submatrix_mul_inv_apply hdet i k

/-- Cramer's column-swap determinant formula for the entries of `colInterpFactor`. -/
theorem colInterpFactor_apply [Field K] [Fintype r] [DecidableEq r]
    {A : Matrix m n K} {S : r → m} {T : r → n}
    (hdet : IsUnit (A.submatrix S T).det) (k : r) (j : n) :
    colInterpFactor A S T k j =
      (A.submatrix S (Function.update T k j)).det / (A.submatrix S T).det := by
  rw [colInterpFactor_def]
  exact inv_mul_submatrix_apply hdet k j

/-- On the selected rows `S`, `rowInterpFactor A S T` restricts to the identity matrix whenever
`A.submatrix S T` is nonsingular. -/
@[simp]
theorem submatrix_rowInterpFactor_self [CommRing K] [Fintype r] [DecidableEq r]
    {A : Matrix m n K} {S : r → m} {T : r → n} (hdet : IsUnit (A.submatrix S T).det) :
    (rowInterpFactor A S T).submatrix S id = 1 := by
  rw [rowInterpFactor_def]
  have hmul : (A.submatrix id T * (A.submatrix S T)⁻¹).submatrix S id =
      A.submatrix S T * (A.submatrix S T)⁻¹ := by
    ext i j
    simp [Matrix.mul_apply]
  rw [hmul, (A.submatrix S T).mul_nonsing_inv hdet]

/-- On the selected columns `T`, `colInterpFactor A S T` restricts to the identity matrix whenever
`A.submatrix S T` is nonsingular. -/
@[simp]
theorem submatrix_colInterpFactor_self [CommRing K] [Fintype r] [DecidableEq r]
    {A : Matrix m n K} {S : r → m} {T : r → n} (hdet : IsUnit (A.submatrix S T).det) :
    (colInterpFactor A S T).submatrix id T = 1 := by
  rw [colInterpFactor_def]
  have hmul : ((A.submatrix S T)⁻¹ * A.submatrix S id).submatrix id T =
      (A.submatrix S T)⁻¹ * A.submatrix S T := by
    ext i j
    simp [Matrix.mul_apply]
  rw [hmul, (A.submatrix S T).nonsing_inv_mul hdet]

/-- Exact **row interpolative decomposition** predicate: `U.submatrix S id = 1` and
`U * A.submatrix S id = A`. -/
@[expose] def IsRowID [Semiring K] [Fintype r] [DecidableEq r]
    (A : Matrix m n K) (S : r → m) (U : Matrix m r K) : Prop :=
  U.submatrix S id = 1 ∧ U * A.submatrix S id = A

/-- Definitional unfolding of `Matrix.IsRowID`. -/
theorem isRowID_def [Semiring K] [Fintype r] [DecidableEq r]
    (A : Matrix m n K) (S : r → m) (U : Matrix m r K) :
    A.IsRowID S U ↔ U.submatrix S id = 1 ∧ U * A.submatrix S id = A := Iff.rfl

/-- Simplification characterization of `Matrix.IsRowID`. -/
@[simp, grind =]
theorem isRowID_iff [Semiring K] [Fintype r] [DecidableEq r]
    {A : Matrix m n K} {S : r → m} {U : Matrix m r K} :
    A.IsRowID S U ↔ U.submatrix S id = 1 ∧ U * A.submatrix S id = A := Iff.rfl

/-- Exact **column interpolative decomposition** predicate: `V.submatrix id T = 1` and
`A.submatrix id T * V = A`. -/
@[expose] def IsColID [Semiring K] [Fintype r] [DecidableEq r]
    (A : Matrix m n K) (T : r → n) (V : Matrix r n K) : Prop :=
  V.submatrix id T = 1 ∧ A.submatrix id T * V = A

/-- Definitional unfolding of `Matrix.IsColID`. -/
theorem isColID_def [Semiring K] [Fintype r] [DecidableEq r]
    (A : Matrix m n K) (T : r → n) (V : Matrix r n K) :
    A.IsColID T V ↔ V.submatrix id T = 1 ∧ A.submatrix id T * V = A := Iff.rfl

/-- Simplification characterization of `Matrix.IsColID`. -/
@[simp, grind =]
theorem isColID_iff [Semiring K] [Fintype r] [DecidableEq r]
    {A : Matrix m n K} {T : r → n} {V : Matrix r n K} :
    A.IsColID T V ↔ V.submatrix id T = 1 ∧ A.submatrix id T * V = A := Iff.rfl

/-- Transpose duality between row-ID and column-ID over a commutative semiring. -/
theorem isRowID_transpose_iff [CommSemiring K] [Fintype r] [DecidableEq r]
    {A : Matrix m n K} {S : r → m} {U : Matrix m r K} :
    A.IsRowID S U ↔ Aᵀ.IsColID S Uᵀ := by
  rw [isRowID_iff, isColID_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have ht := congrArg Matrix.transpose h1
      simpa only [← transpose_submatrix, transpose_one] using ht
    · have ht := congrArg Matrix.transpose h2
      simpa only [transpose_mul, ← transpose_submatrix] using ht
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have ht := congrArg Matrix.transpose h1
      simpa only [← transpose_submatrix, transpose_transpose, transpose_one] using ht
    · have ht := congrArg Matrix.transpose h2
      simpa only [transpose_mul, ← transpose_submatrix, transpose_transpose] using ht

/-- Every `IsRowID` bounds the matrix rank by the skeleton size `Fintype.card r`. -/
theorem IsRowID.rank_le_card [CommRing K] [StrongRankCondition K] [Finite n] [Fintype r]
    [DecidableEq r] {A : Matrix m n K} {S : r → m} {U : Matrix m r K}
    (h : A.IsRowID S U) : A.rank ≤ Fintype.card r := by
  rw [← h.2]
  exact (rank_mul_le_left U (A.submatrix S id)).trans U.rank_le_card_width

/-- Every `IsRowID` preserves the matrix rank on the selected row submatrix `A.submatrix S id`. -/
theorem IsRowID.rank_submatrix_eq [Field K] [Finite n] [Fintype r] [DecidableEq r]
    {A : Matrix m n K} {S : r → m} {U : Matrix m r K} (h : A.IsRowID S U) :
    (A.submatrix S id).rank = A.rank := by
  refine le_antisymm (rank_submatrix_le A S id) ?_
  calc A.rank = (U * A.submatrix S id).rank := congrArg Matrix.rank h.2.symm
    _ ≤ (A.submatrix S id).rank := rank_mul_le_right U (A.submatrix S id)

/-- **Exact column-ID from a rank-sized nonsingular minor.** Over any field `K`, if
`Fintype.card r = A.rank` and `A.submatrix S T` has unit determinant, then
`colInterpFactor A S T` is an exact column-ID of `A` with column skeleton `T`. -/
theorem isColID_colInterpFactor [Field K] [Finite n] [Fintype r] [DecidableEq r]
    {A : Matrix m n K} {S : r → m} {T : r → n}
    (hr : Fintype.card r = A.rank) (hdet : IsUnit (A.submatrix S T).det) :
    A.IsColID T (colInterpFactor A S T) :=
  ⟨submatrix_colInterpFactor_self hdet, submatrix_col_mul_inv_mul_submatrix_eq hr hdet⟩

/-- **Exact row-ID from a rank-sized nonsingular minor.** Over any field `K`, if
`Fintype.card r = A.rank` and `A.submatrix S T` has unit determinant, then
`rowInterpFactor A S T` is an exact row-ID of `A` with row skeleton `S`. -/
theorem isRowID_rowInterpFactor [Field K] [Finite m] [Finite n] [Fintype r] [DecidableEq r]
    {A : Matrix m n K} {S : r → m} {T : r → n}
    (hr : Fintype.card r = A.rank) (hdet : IsUnit (A.submatrix S T).det) :
    A.IsRowID S (rowInterpFactor A S T) := by
  rw [isRowID_transpose_iff, rowInterpFactor_transpose]
  have hr' : Fintype.card r = Aᵀ.rank := by simpa only [rank_transpose] using hr
  have hdet' : IsUnit (Aᵀ.submatrix T S).det := by
    simpa only [← transpose_submatrix, det_transpose] using hdet
  exact isColID_colInterpFactor hr' hdet'

/-- When `U * A.submatrix S id = A`, the row-ID interpolation matrix satisfies
`U.submatrix S id = 1` automatically if `A.submatrix S id` has full row rank `Fintype.card r`
(for instance when `Fintype.card r = A.rank` and `(A.submatrix S id).rank = A.rank`). -/
theorem eq_one_submatrix_of_mul_submatrix_eq [Field K] [Finite n] [Fintype r] [DecidableEq r]
    {A : Matrix m n K} {S : r → m} {U : Matrix m r K}
    (hS : (A.submatrix S id).rank = Fintype.card r) (hU : U * A.submatrix S id = A) :
    U.submatrix S id = 1 := by
  have hSU : U.submatrix S id * A.submatrix S id = (1 : Matrix r r K) * A.submatrix S id := by
    calc U.submatrix S id * A.submatrix S id
        = (U * A.submatrix S id).submatrix S id := by
            ext i j; simp [Matrix.mul_apply]
      _ = A.submatrix S id := by rw [hU]
      _ = (1 : Matrix r r K) * A.submatrix S id := (Matrix.one_mul _).symm
  have hvec : Function.Injective (A.submatrix S id).vecMul :=
    (Matrix.rank_eq_card_iff_vecMul_injective (A.submatrix S id)).mp hS
  ext i j
  have hrow : (U.submatrix S id).row i = (1 : Matrix r r K).row i := hvec <| funext fun c ↦ by
    have hc := congr_fun (congr_fun hSU i) c
    simpa only [Matrix.mul_apply, vecMul, dotProduct, row_apply] using hc
  exact congr_fun hrow j

end ExactID

/-! ### 2. Real Column-ID Approximation Operators, Predicates, and Bridges -/

section Definitions

/-- Interpolative decomposition approximation `A.submatrix id J * C` formed from the selected
columns `J : r → n` of `A` and the interpolation coefficient matrix `C : Matrix r n ℝ`. -/
@[expose] def idApprox {m n r : Type*} [Fintype r] (A : Matrix m n ℝ) (J : r → n)
    (C : Matrix r n ℝ) : Matrix m n ℝ :=
  A.submatrix id J * C

/-- Definitional formula for `Matrix.idApprox`. -/
theorem idApprox_def {m n r : Type*} [Fintype r] (A : Matrix m n ℝ) (J : r → n)
    (C : Matrix r n ℝ) : idApprox A J C = A.submatrix id J * C := rfl

/-- Entrywise expansion of `Matrix.idApprox`. -/
@[simp, grind =]
theorem idApprox_apply {m n r : Type*} [Fintype r] (A : Matrix m n ℝ) (J : r → n)
    (C : Matrix r n ℝ) (i : m) (j : n) :
    idApprox A J C i j = ∑ l : r, A i (J l) * C l j := rfl

/-- Column `j` of `idApprox A J C` is the linear combination `∑ l, C l j • A.col (J l)` of the
selected skeleton columns. -/
theorem col_idApprox_eq_sum {m n r : Type*} [Fintype r] (A : Matrix m n ℝ) (J : r → n)
    (C : Matrix r n ℝ) (j : n) :
    (idApprox A J C).col j = ∑ l : r, C l j • A.col (J l) := by
  ext i
  simp [Finset.sum_apply, mul_comm]

/-- Predicate asserting that `(J, C)` reconstructs `A` without error: `idApprox A J C = A`. -/
@[expose] def IsExactID {m n r : Type*} [Fintype r] (A : Matrix m n ℝ) (J : r → n)
    (C : Matrix r n ℝ) : Prop :=
  idApprox A J C = A

/-- Definitional characterization of `Matrix.IsExactID`. -/
theorem isExactID_def {m n r : Type*} [Fintype r] (A : Matrix m n ℝ) (J : r → n)
    (C : Matrix r n ℝ) : IsExactID A J C ↔ idApprox A J C = A := Iff.rfl

/-- Simplification characterization of `Matrix.IsExactID`. -/
@[simp, grind =]
theorem isExactID_iff {m n r : Type*} [Fintype r] {A : Matrix m n ℝ} {J : r → n}
    {C : Matrix r n ℝ} : IsExactID A J C ↔ A.submatrix id J * C = A := Iff.rfl

/-- Predicate on a column map `J : r → n` and coefficient matrix `C : Matrix r n ℝ` asserting
distinct basis indices, the identity submatrix `C.submatrix id J = 1`, and entrywise boundedness
`∀ i j, |C i j| ≤ 1`. -/
@[expose] def IsInterpRule {n r : Type*} [DecidableEq r] (J : r → n) (C : Matrix r n ℝ) :
    Prop :=
  Function.Injective J ∧ C.submatrix id J = 1 ∧ ∀ i j, |C i j| ≤ 1

/-- Definitional characterization of `Matrix.IsInterpRule`. -/
theorem isInterpRule_def {n r : Type*} [DecidableEq r] (J : r → n) (C : Matrix r n ℝ) :
    IsInterpRule J C ↔
      Function.Injective J ∧ C.submatrix id J = 1 ∧ ∀ i j, |C i j| ≤ 1 := Iff.rfl

/-- Simplification characterization of `Matrix.IsInterpRule`. -/
@[simp, grind =]
theorem isInterpRule_iff {n r : Type*} [DecidableEq r] {J : r → n} {C : Matrix r n ℝ} :
    IsInterpRule J C ↔
      Function.Injective J ∧ C.submatrix id J = 1 ∧ ∀ i j, |C i j| ≤ 1 := Iff.rfl

/-- Predicate asserting that `(J, C)` is an exact interpolative decomposition of `A` with distinct
basis columns, identity restriction `C.submatrix id J = 1`, and entrywise bound `|C i j| ≤ 1`. -/
@[expose] def IsInterpolativeDecomp {m n r : Type*} [Fintype r] [DecidableEq r]
    (A : Matrix m n ℝ) (J : r → n) (C : Matrix r n ℝ) : Prop :=
  idApprox A J C = A ∧ Function.Injective J ∧ C.submatrix id J = 1 ∧ ∀ i j, |C i j| ≤ 1

/-- Definitional characterization of `Matrix.IsInterpolativeDecomp`. -/
theorem isInterpolativeDecomp_def {m n r : Type*} [Fintype r] [DecidableEq r]
    (A : Matrix m n ℝ) (J : r → n) (C : Matrix r n ℝ) :
    IsInterpolativeDecomp A J C ↔
      idApprox A J C = A ∧ Function.Injective J ∧ C.submatrix id J = 1 ∧ ∀ i j, |C i j| ≤ 1 :=
  Iff.rfl

/-- Simplification characterization of `Matrix.IsInterpolativeDecomp`. -/
@[simp, grind =]
theorem isInterpolativeDecomp_iff {m n r : Type*} [Fintype r] [DecidableEq r]
    {A : Matrix m n ℝ} {J : r → n} {C : Matrix r n ℝ} :
    IsInterpolativeDecomp A J C ↔
      A.submatrix id J * C = A ∧ Function.Injective J ∧ C.submatrix id J = 1 ∧
        ∀ i j, |C i j| ≤ 1 := Iff.rfl

/-- Decomposition of `IsInterpolativeDecomp A J C` into `IsExactID A J C` and `IsInterpRule J C`. -/
theorem isInterpolativeDecomp_iff_exact_and_rule {m n r : Type*} [Fintype r] [DecidableEq r]
    {A : Matrix m n ℝ} {J : r → n} {C : Matrix r n ℝ} :
    IsInterpolativeDecomp A J C ↔ IsExactID A J C ∧ IsInterpRule J C := Iff.rfl

/-- Whenever `C` restricts to the identity matrix on `J`, `idApprox A J C` reproduces the exact
selected columns of `A` on `J`. -/
theorem idApprox_submatrix_basis_eq {m n r : Type*} [Fintype r] [DecidableEq r]
    (A : Matrix m n ℝ) (J : r → n) {C : Matrix r n ℝ} (hC : C.submatrix id J = 1) :
    (idApprox A J C).submatrix id J = A.submatrix id J := by
  change A.submatrix id J * C.submatrix id J = A.submatrix id J
  rw [hC, Matrix.mul_one]

/-- Equivalence between `IsInterpolativeDecomp` and `IsColID` paired with column injectivity and
unit entrywise coefficient bounds. -/
theorem isInterpolativeDecomp_iff_isColID {m n r : Type*} [Fintype r] [DecidableEq r]
    {A : Matrix m n ℝ} {J : r → n} {C : Matrix r n ℝ} :
    IsInterpolativeDecomp A J C ↔
      A.IsColID J C ∧ Function.Injective J ∧ ∀ i j, |C i j| ≤ 1 := by
  rw [isInterpolativeDecomp_iff, isColID_iff]
  tauto

/-- Any `IsInterpolativeDecomp` yields an exact column interpolative decomposition `IsColID`. -/
theorem IsInterpolativeDecomp.isColID {m n r : Type*} [Fintype r] [DecidableEq r]
    {A : Matrix m n ℝ} {J : r → n} {C : Matrix r n ℝ}
    (h : IsInterpolativeDecomp A J C) : A.IsColID J C :=
  (isInterpolativeDecomp_iff_isColID.mp h).1

/-- Any exact column interpolative decomposition `IsColID` over `ℝ` satisfies `IsExactID`. -/
theorem IsColID.isExactID {m n r : Type*} [Fintype r] [DecidableEq r]
    {A : Matrix m n ℝ} {J : r → n} {C : Matrix r n ℝ} (h : A.IsColID J C) :
    IsExactID A J C :=
  h.2

/-- An exact column interpolative decomposition with injective skeleton and entries bounded by `1`
satisfies `IsInterpolativeDecomp`. -/
theorem IsColID.isInterpolativeDecomp {m n r : Type*} [Fintype r] [DecidableEq r]
    {A : Matrix m n ℝ} {J : r → n} {C : Matrix r n ℝ}
    (h : A.IsColID J C) (hJ : Function.Injective J) (hC : ∀ i j, |C i j| ≤ 1) :
    IsInterpolativeDecomp A J C :=
  isInterpolativeDecomp_iff_isColID.mpr ⟨h, hJ, hC⟩

end Definitions

/-! ### 3. Column-Injection Factorizations and Interpolation Residual Multipliers -/

section ResidualMultipliers

/-- Right-hand column-extraction matrix `P_J : Matrix n r ℝ` associated with `J : r → n`, with
entry `(i, l)` equal to `1` when `i = J l` and `0` otherwise, so `A * colBasisMatrix J` extracts
`A.submatrix id J`. -/
@[expose] def colBasisMatrix {n r : Type*} [DecidableEq n] (J : r → n) : Matrix n r ℝ :=
  Matrix.of fun i l ↦ if i = J l then 1 else 0

/-- Definitional formula for `Matrix.colBasisMatrix`. -/
theorem colBasisMatrix_def {n r : Type*} [DecidableEq n] (J : r → n) :
    colBasisMatrix J = Matrix.of fun i l ↦ if i = J l then 1 else 0 := rfl

/-- Entrywise evaluation of `Matrix.colBasisMatrix`. -/
@[simp, grind =]
theorem colBasisMatrix_apply {n r : Type*} [DecidableEq n] (J : r → n) (i : n) (l : r) :
    colBasisMatrix J i l = if i = J l then 1 else 0 := rfl

/-- Right multiplication by `colBasisMatrix J` extracts `A.submatrix id J`. -/
theorem mul_colBasisMatrix {m n r : Type*} [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    (J : r → n) :
    A * colBasisMatrix J = A.submatrix id J := by
  ext i l
  simp [Matrix.mul_apply]

/-- Right-operator representation `idApprox A J C = A * (colBasisMatrix J * C)`. -/
theorem idApprox_eq_mul_colBasisMatrix_mul {m n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] (A : Matrix m n ℝ) (J : r → n) (C : Matrix r n ℝ) :
    idApprox A J C = A * (colBasisMatrix J * C) := by
  rw [idApprox_def, ← mul_colBasisMatrix, Matrix.mul_assoc]

/-- Right-hand interpolation residual multiplier `colBasisMatrix J * C - 1 : Matrix n n ℝ`, which
maps any matrix `A` to its ID residual `idApprox A J C - A`. -/
@[expose] def idErrorFactor {n r : Type*} [Fintype r] [DecidableEq n] (J : r → n)
    (C : Matrix r n ℝ) : Matrix n n ℝ :=
  colBasisMatrix J * C - 1

/-- Definitional formula for `Matrix.idErrorFactor`. -/
theorem idErrorFactor_def {n r : Type*} [Fintype r] [DecidableEq n] (J : r → n)
    (C : Matrix r n ℝ) :
    idErrorFactor J C = colBasisMatrix J * C - 1 := rfl

/-- Entrywise expansion of `Matrix.idErrorFactor`. -/
@[simp, grind =]
theorem idErrorFactor_apply {n r : Type*} [Fintype r] [DecidableEq n] (J : r → n)
    (C : Matrix r n ℝ) (i j : n) :
    idErrorFactor J C i j =
      (∑ l : r, if i = J l then C l j else 0) - (1 : Matrix n n ℝ) i j := by
  simp [idErrorFactor_def, Matrix.mul_apply]

/-- Universal right-multiplier identity `idApprox A J C - A = A * idErrorFactor J C`. -/
theorem idApprox_sub_eq_mul_idErrorFactor {m n r : Type*} [Fintype n] [DecidableEq n] [Fintype r]
    (A : Matrix m n ℝ) (J : r → n) (C : Matrix r n ℝ) :
    idApprox A J C - A = A * idErrorFactor J C := by
  rw [idApprox_eq_mul_colBasisMatrix_mul, idErrorFactor_def, Matrix.mul_sub, Matrix.mul_one]

/-- Any matrix `A₀` reconstructed without error by `(J, C)` is annihilated on the right by
`idErrorFactor J C`. -/
theorem mul_idErrorFactor_eq_zero_of_isExactID {m n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] {A₀ : Matrix m n ℝ} {J : r → n} {C : Matrix r n ℝ} (hExact : IsExactID A₀ J C) :
    A₀ * idErrorFactor J C = 0 := by
  rw [← idApprox_sub_eq_mul_idErrorFactor, sub_eq_zero]
  exact (isExactID_def A₀ J C).mp hExact

/-- Perturbation identity for ID residuals: if `IsExactID A₀ J C`, then
`idApprox A J C - A = (A - A₀) * idErrorFactor J C`. -/
theorem idApprox_sub_eq_sub_mul_idErrorFactor {m n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] (A : Matrix m n ℝ) {A₀ : Matrix m n ℝ} {J : r → n} {C : Matrix r n ℝ}
    (hExact : IsExactID A₀ J C) :
    idApprox A J C - A = (A - A₀) * idErrorFactor J C := by
  rw [Matrix.sub_mul, mul_idErrorFactor_eq_zero_of_isExactID hExact, sub_zero,
    idApprox_sub_eq_mul_idErrorFactor]

private lemma mul_colBasisMatrix_row_basis {n r : Type*} [Fintype r] [DecidableEq n]
    {J : r → n} (hJ : Function.Injective J) (C : Matrix r n ℝ) (l : r) (j : n) :
    (colBasisMatrix J * C) (J l) j = C l j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single l]
  · simp
  · intro l' _ hl'
    have hne : J l ≠ J l' := fun h ↦ hl' (hJ h).symm
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ l) h

private lemma mul_colBasisMatrix_row_nonbasis {n r : Type*} [Fintype r] [DecidableEq n]
    (J : r → n) (C : Matrix r n ℝ) {i : n} (hi : ∀ l : r, i ≠ J l) (j : n) :
    (colBasisMatrix J * C) i j = 0 := by
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun l _ ↦ by simp [hi l]

private lemma mem_compl_image_iff {n r : Type*} [Fintype n] [Fintype r] [DecidableEq n]
    (J : r → n) (j : n) :
    j ∈ (Finset.univ.image J)ᶜ ↔ ∀ l : r, j ≠ J l := by
  simp [eq_comm]

/-- Whenever `J` is injective and `C.submatrix id J = 1`, every selected basis column `J l₀` of
`idErrorFactor J C` vanishes identically. -/
theorem idErrorFactor_apply_basis_col {n r : Type*} [Fintype r] [DecidableEq r] [DecidableEq n]
    {J : r → n} (hJ : Function.Injective J) {C : Matrix r n ℝ} (hC : C.submatrix id J = 1)
    (i : n) (l₀ : r) :
    idErrorFactor J C i (J l₀) = 0 := by
  rw [idErrorFactor_def, Matrix.sub_apply]
  by_cases hi : ∃ l : r, i = J l
  · rcases hi with ⟨l, rfl⟩
    rw [mul_colBasisMatrix_row_basis hJ]
    have hsub := congrFun (congrFun hC l) l₀
    simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply] at hsub
    rw [hsub, Matrix.one_apply]
    simp [hJ.eq_iff]
  · push Not at hi
    rw [mul_colBasisMatrix_row_nonbasis J C hi, Matrix.one_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h (hi l₀), sub_zero]

/-- On any non-basis column `j` (`∀ l, j ≠ J l`) and basis row `J l`, `idErrorFactor J C (J l) j`
equals `C l j` whenever `J` is injective. -/
theorem idErrorFactor_apply_basis_row_nonbasis_col {n r : Type*} [Fintype r] [DecidableEq n]
    {J : r → n} (hJ : Function.Injective J) (C : Matrix r n ℝ) (l : r) {j : n}
    (hj : ∀ l' : r, j ≠ J l') :
    idErrorFactor J C (J l) j = C l j := by
  rw [idErrorFactor_def, Matrix.sub_apply, mul_colBasisMatrix_row_basis hJ, Matrix.one_apply,
    ite_eq_right_iff.mpr fun h ↦ absurd h.symm (hj l), sub_zero]

/-- On any non-basis row `i` (`∀ l, i ≠ J l`), `idErrorFactor J C i j` equals `-1` if `i = j` and
`0` otherwise. -/
theorem idErrorFactor_apply_nonbasis_row {n r : Type*} [Fintype r] [DecidableEq n]
    (J : r → n) (C : Matrix r n ℝ) {i : n} (hi : ∀ l : r, i ≠ J l) (j : n) :
    idErrorFactor J C i j = if i = j then -1 else 0 := by
  rw [idErrorFactor_def, Matrix.sub_apply, mul_colBasisMatrix_row_nonbasis J C hi,
    Matrix.one_apply]
  split_ifs <;> ring

private lemma frobenius_norm_sq_eq_sum_sq_real {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) :
    ‖M‖ ^ 2 = ∑ i : m, ∑ j : n, M i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp_rw [sq]

/-- Squared Frobenius norm bound on `idErrorFactor J C` for any bounded interpolation rule
`IsInterpRule J C`: `‖idErrorFactor J C‖_F² ≤ (card r + 1) * (card n - card r)`. -/
theorem frobenius_norm_idErrorFactor_sq_le {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] {J : r → n} {C : Matrix r n ℝ} (hRule : IsInterpRule J C) :
    ‖idErrorFactor J C‖ ^ 2 ≤
      (((Fintype.card r + 1) * (Fintype.card n - Fintype.card r) : ℕ) : ℝ) := by
  rcases isInterpRule_iff.mp hRule with ⟨hJ, hC_sub, hC_le⟩
  let S : Finset n := Finset.univ.image J
  have hSc_card : Sᶜ.card = Fintype.card n - Fintype.card r := by
    rw [Finset.card_compl, Finset.card_image_of_injective _ hJ, Finset.card_univ]
  rw [frobenius_norm_sq_eq_sum_sq_real, Finset.sum_comm, ← Finset.sum_add_sum_compl S]
  have hS_zero : ∑ j ∈ S, ∑ i : n, idErrorFactor J C i j ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rcases Finset.mem_image.mp hj with ⟨l₀, -, rfl⟩
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [idErrorFactor_apply_basis_col hJ hC_sub, zero_pow two_ne_zero]
  rw [hS_zero, zero_add]
  have hcol_le : ∀ j ∈ Sᶜ,
      ∑ i : n, idErrorFactor J C i j ^ 2 ≤ ((Fintype.card r + 1 : ℕ) : ℝ) := by
    intro j hj
    have hj_not : ∀ l : r, j ≠ J l := (mem_compl_image_iff J j).mp hj
    rw [← Finset.sum_add_sum_compl S]
    have hrow_S : ∑ i ∈ S, idErrorFactor J C i j ^ 2 ≤ (Fintype.card r : ℝ) := by
      rw [Finset.sum_image fun _ _ _ _ h ↦ hJ h]
      calc ∑ l : r, idErrorFactor J C (J l) j ^ 2
          = ∑ l : r, C l j ^ 2 := Finset.sum_congr rfl fun l _ ↦ by
            rw [idErrorFactor_apply_basis_row_nonbasis_col hJ C l hj_not]
        _ ≤ ∑ _l : r, (1 : ℝ) := Finset.sum_le_sum fun l _ ↦ by
            have habs := hC_le l j
            rw [← sq_abs]
            nlinarith [abs_nonneg (C l j)]
        _ = (Fintype.card r : ℝ) := by simp
    have hrow_Sc : ∑ i ∈ Sᶜ, idErrorFactor J C i j ^ 2 = 1 := by
      rw [Finset.sum_eq_single j]
      · rw [idErrorFactor_apply_nonbasis_row J C hj_not j]; norm_num
      · intro i hi hij
        rw [idErrorFactor_apply_nonbasis_row J C ((mem_compl_image_iff J i).mp hi) j,
          ite_eq_right_iff.mpr fun h ↦ absurd h hij]
        norm_num
      · exact fun hj_abs ↦ absurd hj hj_abs
    push_cast
    linarith
  calc ∑ j ∈ Sᶜ, ∑ i : n, idErrorFactor J C i j ^ 2
      ≤ ∑ _j ∈ Sᶜ, ((Fintype.card r + 1 : ℕ) : ℝ) := Finset.sum_le_sum hcol_le
    _ = (((Fintype.card r + 1) * (Fintype.card n - Fintype.card r) : ℕ) : ℝ) := by
      simp only [Finset.sum_const, nsmul_eq_mul, hSc_card, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring

/-- Frobenius norm bound on `idErrorFactor J C` for any bounded interpolation rule
`IsInterpRule J C`: `‖idErrorFactor J C‖_F ≤ √((card r + 1) * (card n - card r))`. -/
theorem frobenius_norm_idErrorFactor_le {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] {J : r → n} {C : Matrix r n ℝ} (hRule : IsInterpRule J C) :
    ‖idErrorFactor J C‖ ≤
      Real.sqrt (((Fintype.card r + 1) * (Fintype.card n - Fintype.card r) : ℕ) : ℝ) := by
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt (frobenius_norm_idErrorFactor_sq_le hRule)

/-- Spectral `ℓ₂` operator-norm bound on `idErrorFactor J C` for any bounded interpolation rule
`IsInterpRule J C`: `‖idErrorFactor J C‖_{2 → 2} ≤ √(card r * (card n - card r) + 1)`. -/
theorem l2_opNorm_idErrorFactor_le {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] {J : r → n} {C : Matrix r n ℝ} (hRule : IsInterpRule J C) :
    ‖(idErrorFactor J C).toEuclideanLin.toContinuousLinearMap‖ ≤
      Real.sqrt ((Fintype.card r * (Fintype.card n - Fintype.card r) + 1 : ℕ) : ℝ) := by
  rcases isInterpRule_iff.mp hRule with ⟨hJ, hC_sub, hC_le⟩
  let S : Finset n := Finset.univ.image J
  have hSc_card : Sᶜ.card = Fintype.card n - Fintype.card r := by
    rw [Finset.card_compl, Finset.card_image_of_injective _ hJ, Finset.card_univ]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  have hmulVec_split : ∀ i : n,
      ((idErrorFactor J C).toEuclideanLin.toContinuousLinearMap v).ofLp i =
        ∑ j ∈ Sᶜ, idErrorFactor J C i j * v.ofLp j := by
    intro i
    change ∑ j : n, idErrorFactor J C i j * v.ofLp j = ∑ j ∈ Sᶜ, idErrorFactor J C i j * v.ofLp j
    rw [← Finset.sum_add_sum_compl S]
    have hzero : ∑ j ∈ S, idErrorFactor J C i j * v.ofLp j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rcases Finset.mem_image.mp hj with ⟨l₀, -, rfl⟩
      rw [idErrorFactor_apply_basis_col hJ hC_sub, zero_mul]
    rw [hzero, zero_add]
  simp_rw [hmulVec_split]
  rw [← Finset.sum_add_sum_compl S]
  have hS_bound :
      ∑ i ∈ S, (∑ j ∈ Sᶜ, idErrorFactor J C i j * v.ofLp j) ^ 2 ≤
        ((Fintype.card r * (Fintype.card n - Fintype.card r) : ℕ) : ℝ) *
          ∑ j ∈ Sᶜ, v.ofLp j ^ 2 := by
    rw [Finset.sum_image fun _ _ _ _ h ↦ hJ h]
    have hl_bound : ∀ l : r,
        (∑ j ∈ Sᶜ, idErrorFactor J C (J l) j * v.ofLp j) ^ 2 ≤
          ((Fintype.card n - Fintype.card r : ℕ) : ℝ) * ∑ j ∈ Sᶜ, v.ofLp j ^ 2 := by
      intro l
      have hrewrite : ∑ j ∈ Sᶜ, idErrorFactor J C (J l) j * v.ofLp j =
          ∑ j ∈ Sᶜ, C l j * v.ofLp j := Finset.sum_congr rfl fun j hj ↦ by
        rw [idErrorFactor_apply_basis_row_nonbasis_col hJ C l ((mem_compl_image_iff J j).mp hj)]
      rw [hrewrite]
      calc (∑ j ∈ Sᶜ, C l j * v.ofLp j) ^ 2
          ≤ (∑ j ∈ Sᶜ, C l j ^ 2) * ∑ j ∈ Sᶜ, v.ofLp j ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq Sᶜ (fun j ↦ C l j) (fun j ↦ v.ofLp j)
        _ ≤ ((Fintype.card n - Fintype.card r : ℕ) : ℝ) * ∑ j ∈ Sᶜ, v.ofLp j ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            calc ∑ j ∈ Sᶜ, C l j ^ 2
                ≤ ∑ _j ∈ Sᶜ, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
                  have habs := hC_le l j
                  rw [← sq_abs]
                  nlinarith [abs_nonneg (C l j)]
              _ = ((Fintype.card n - Fintype.card r : ℕ) : ℝ) := by simp [hSc_card]
    calc ∑ l : r, (∑ j ∈ Sᶜ, idErrorFactor J C (J l) j * v.ofLp j) ^ 2
        ≤ ∑ _l : r, (((Fintype.card n - Fintype.card r : ℕ) : ℝ) * ∑ j ∈ Sᶜ, v.ofLp j ^ 2) :=
          Finset.sum_le_sum fun l _ ↦ hl_bound l
      _ = ((Fintype.card r * (Fintype.card n - Fintype.card r) : ℕ) : ℝ) *
            ∑ j ∈ Sᶜ, v.ofLp j ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
  have hSc_eq :
      ∑ i ∈ Sᶜ, (∑ j ∈ Sᶜ, idErrorFactor J C i j * v.ofLp j) ^ 2 = ∑ j ∈ Sᶜ, v.ofLp j ^ 2 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_not : ∀ l : r, i ≠ J l := (mem_compl_image_iff J i).mp hi
    have hinner : ∑ j ∈ Sᶜ, idErrorFactor J C i j * v.ofLp j = -v.ofLp i := by
      rw [Finset.sum_eq_single i]
      · rw [idErrorFactor_apply_nonbasis_row J C hi_not i, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        ring
      · intro j _ hji
        rw [idErrorFactor_apply_nonbasis_row J C hi_not j,
          ite_eq_right_iff.mpr fun h ↦ absurd h.symm hji, zero_mul]
      · exact fun hi_abs ↦ absurd hi hi_abs
    rw [hinner, neg_sq]
  have hv_le : ∑ j ∈ Sᶜ, v.ofLp j ^ 2 ≤ ∑ j : n, v.ofLp j ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Sᶜ) fun _ _ _ ↦ sq_nonneg _
  calc (∑ i ∈ S, (∑ j ∈ Sᶜ, idErrorFactor J C i j * v.ofLp j) ^ 2) +
        ∑ i ∈ Sᶜ, (∑ j ∈ Sᶜ, idErrorFactor J C i j * v.ofLp j) ^ 2
      ≤ (((Fintype.card r * (Fintype.card n - Fintype.card r) : ℕ) : ℝ) + 1) *
          ∑ j ∈ Sᶜ, v.ofLp j ^ 2 := by rw [hSc_eq]; linarith
    _ = ((Fintype.card r * (Fintype.card n - Fintype.card r) + 1 : ℕ) : ℝ) *
          ∑ j ∈ Sᶜ, v.ofLp j ^ 2 := by push_cast; ring
    _ ≤ ((Fintype.card r * (Fintype.card n - Fintype.card r) + 1 : ℕ) : ℝ) *
          ∑ j : n, v.ofLp j ^ 2 :=
        mul_le_mul_of_nonneg_left hv_le (Nat.cast_nonneg _)

/-- Spectral perturbation bound for any exact bounded-entry ID `(J, C)` of a reference matrix `A₀`:
`‖idApprox A J C - A‖_{2 → 2} ≤ √(card r * (card n - card r) + 1) * ‖A - A₀‖_{2 → 2}`. -/
theorem l2_opNorm_idApprox_sub_le_of_isInterpolativeDecomp {m n r : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Fintype r] [DecidableEq r] (A : Matrix m n ℝ) {A₀ : Matrix m n ℝ}
    {J : r → n} {C : Matrix r n ℝ} (hID : IsInterpolativeDecomp A₀ J C) :
    ‖(idApprox A J C - A).toEuclideanLin.toContinuousLinearMap‖ ≤
      Real.sqrt ((Fintype.card r * (Fintype.card n - Fintype.card r) + 1 : ℕ) : ℝ) *
        ‖(A - A₀).toEuclideanLin.toContinuousLinearMap‖ := by
  rcases isInterpolativeDecomp_iff_exact_and_rule.mp hID with ⟨hExact, hRule⟩
  have hcomp : ((A - A₀) * idErrorFactor J C).toEuclideanLin.toContinuousLinearMap =
      (A - A₀).toEuclideanLin.toContinuousLinearMap.comp
        (idErrorFactor J C).toEuclideanLin.toContinuousLinearMap := by
    ext x i
    simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rw [idApprox_sub_eq_sub_mul_idErrorFactor A hExact, hcomp]
  calc ‖(A - A₀).toEuclideanLin.toContinuousLinearMap.comp
          (idErrorFactor J C).toEuclideanLin.toContinuousLinearMap‖
      ≤ ‖(A - A₀).toEuclideanLin.toContinuousLinearMap‖ *
          ‖(idErrorFactor J C).toEuclideanLin.toContinuousLinearMap‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖(A - A₀).toEuclideanLin.toContinuousLinearMap‖ *
          Real.sqrt ((Fintype.card r * (Fintype.card n - Fintype.card r) + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (l2_opNorm_idErrorFactor_le hRule) (norm_nonneg _)
    _ = Real.sqrt ((Fintype.card r * (Fintype.card n - Fintype.card r) + 1 : ℕ) : ℝ) *
          ‖(A - A₀).toEuclideanLin.toContinuousLinearMap‖ := mul_comm _ _

/-- Mixed spectral-to-Frobenius perturbation bound for an exact bounded-entry ID `(J, C)` of `A₀`:
`‖idApprox A J C - A‖_F ≤ √((card r + 1) * (card n - card r)) * ‖A - A₀‖_{2 → 2}`. -/
theorem frobenius_idApprox_sub_le_opNorm_of_isInterpolativeDecomp {m n r : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] (A : Matrix m n ℝ)
    {A₀ : Matrix m n ℝ} {J : r → n} {C : Matrix r n ℝ} (hID : IsInterpolativeDecomp A₀ J C) :
    ‖idApprox A J C - A‖ ≤
      Real.sqrt (((Fintype.card r + 1) * (Fintype.card n - Fintype.card r) : ℕ) : ℝ) *
        ‖(A - A₀).toEuclideanLin.toContinuousLinearMap‖ := by
  rcases isInterpolativeDecomp_iff_exact_and_rule.mp hID with ⟨hExact, hRule⟩
  rw [idApprox_sub_eq_sub_mul_idErrorFactor A hExact]
  calc ‖(A - A₀) * idErrorFactor J C‖
      ≤ ‖(A - A₀).toEuclideanLin.toContinuousLinearMap‖ * ‖idErrorFactor J C‖ :=
        Matrix.frobenius_norm_mul_le_opNorm_mul (A - A₀) (idErrorFactor J C)
    _ ≤ ‖(A - A₀).toEuclideanLin.toContinuousLinearMap‖ *
          Real.sqrt (((Fintype.card r + 1) * (Fintype.card n - Fintype.card r) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (frobenius_norm_idErrorFactor_le hRule) (norm_nonneg _)
    _ = Real.sqrt (((Fintype.card r + 1) * (Fintype.card n - Fintype.card r) : ℕ) : ℝ) *
          ‖(A - A₀).toEuclideanLin.toContinuousLinearMap‖ := mul_comm _ _

/-- Frobenius-to-Frobenius perturbation bound for an exact bounded-entry ID `(J, C)` of `A₀`:
`‖idApprox A J C - A‖_F ≤ √(card r * (card n - card r) + 1) * ‖A - A₀‖_F`. -/
theorem frobenius_idApprox_sub_le_frobenius_of_isInterpolativeDecomp {m n r : Type*} [Fintype m]
    [Fintype n] [Fintype r] [DecidableEq r] (A : Matrix m n ℝ) {A₀ : Matrix m n ℝ}
    {J : r → n} {C : Matrix r n ℝ} (hID : IsInterpolativeDecomp A₀ J C) :
    ‖idApprox A J C - A‖ ≤
      Real.sqrt ((Fintype.card r * (Fintype.card n - Fintype.card r) + 1 : ℕ) : ℝ) * ‖A - A₀‖ := by
  classical
  rcases isInterpolativeDecomp_iff_exact_and_rule.mp hID with ⟨hExact, hRule⟩
  rw [idApprox_sub_eq_sub_mul_idErrorFactor A hExact]
  calc ‖(A - A₀) * idErrorFactor J C‖
      ≤ ‖A - A₀‖ * ‖(idErrorFactor J C).toEuclideanLin.toContinuousLinearMap‖ :=
        Matrix.frobenius_norm_mul_le_mul_opNorm (A - A₀) (idErrorFactor J C)
    _ ≤ ‖A - A₀‖ *
          Real.sqrt ((Fintype.card r * (Fintype.card n - Fintype.card r) + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (l2_opNorm_idErrorFactor_le hRule) (norm_nonneg _)
    _ = Real.sqrt ((Fintype.card r * (Fintype.card n - Fintype.card r) + 1 : ℕ) : ℝ) * ‖A - A₀‖ :=
        mul_comm _ _

end ResidualMultipliers

/-! ### 4. Maximum-Volume Cramer Existence and Rank-At-Most-`r` Extension -/

section Existence

/-- **Maximum-volume bounded-entry row-ID existence (strong rank-revealing ID).** Over any
strictly linearly ordered field `K` (such as `ℚ` or `ℝ`), every finite matrix
`A : Matrix m n K` admits a row skeleton embedding `S : Fin A.rank ↪ m` and an interpolation
matrix `U : Matrix m (Fin A.rank) K` such that `A.IsRowID S U` and every entry of `U` satisfies
`|U i k| ≤ 1`. -/
theorem exists_rowID_abs_le_one {m n K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Finite m] [Finite n] (A : Matrix m n K) :
    ∃ (S : Fin A.rank ↪ m) (U : Matrix m (Fin A.rank) K),
      A.IsRowID S U ∧ ∀ (i : m) (k : Fin A.rank), |U i k| ≤ 1 := by
  classical
  have := Fintype.ofFinite m
  obtain ⟨S₀, T, hdet₀⟩ := exists_row_col_basis_submatrix A
  let f : (Fin A.rank ↪ m) → K := fun S ↦ |(A.submatrix S T).det|
  have hne : (Finset.univ : Finset (Fin A.rank ↪ m)).Nonempty := ⟨S₀, Finset.mem_univ S₀⟩
  obtain ⟨S, -, hSmax⟩ := Finset.exists_max_image Finset.univ f hne
  have hdetPos₀ : 0 < |(A.submatrix S₀ T).det| := abs_pos.mpr hdet₀.ne_zero
  have hdetPos : 0 < |(A.submatrix S T).det| :=
    lt_of_lt_of_le hdetPos₀ (hSmax S₀ (Finset.mem_univ S₀))
  have hdet : IsUnit (A.submatrix S T).det := isUnit_iff_ne_zero.mpr (abs_pos.mp hdetPos)
  let U : Matrix m (Fin A.rank) K := rowInterpFactor A S T
  refine ⟨S, U, isRowID_rowInterpFactor (Fintype.card_fin A.rank) hdet, fun i k ↦ ?_⟩
  rw [show U i k = (A.submatrix (Function.update S k i) T).det / (A.submatrix S T).det
      from rowInterpFactor_apply hdet i k,
    abs_div, div_le_one hdetPos]
  by_cases hinj : Function.Injective (Function.update (S : Fin A.rank → m) k i)
  · exact hSmax ⟨Function.update S k i, hinj⟩ (Finset.mem_univ _)
  · obtain ⟨a, b, hab, hne_ab⟩ := Function.not_injective_iff.mp hinj
    have hzero : (A.submatrix (Function.update S k i) T).det = 0 :=
      det_zero_of_row_eq hne_ab (funext fun c ↦ by simp only [submatrix_apply, hab])
    rw [hzero, abs_zero]
    exact hdetPos.le

/-- **Maximum-volume bounded-entry column-ID existence (strong rank-revealing ID).** Over any
strictly linearly ordered field `K`, every finite matrix `A : Matrix m n K` admits a column
skeleton embedding `T : Fin A.rank ↪ n` and an interpolation matrix
`V : Matrix (Fin A.rank) n K` such that `A.IsColID T V` and every entry of `V` satisfies
`|V k j| ≤ 1`. -/
theorem exists_colID_abs_le_one {m n K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Finite m] [Finite n] (A : Matrix m n K) :
    ∃ (T : Fin A.rank ↪ n) (V : Matrix (Fin A.rank) n K),
      A.IsColID T V ∧ ∀ (k : Fin A.rank) (j : n), |V k j| ≤ 1 := by
  obtain ⟨S, U, hRow, hBound⟩ := exists_rowID_abs_le_one Aᵀ
  let e : Fin A.rank ≃ Fin Aᵀ.rank := finCongr A.rank_transpose.symm
  refine ⟨e.toEmbedding.trans S, Uᵀ.submatrix e id, ?_, fun k j ↦ hBound j (e k)⟩
  have hCol : A.IsColID S Uᵀ := by
    simpa only [transpose_transpose] using isRowID_transpose_iff.mp hRow
  refine ⟨?_, ?_⟩
  · ext i j
    have h := congrFun (congrFun hCol.1 (e i)) (e j)
    simpa [Matrix.one_apply, e.injective.eq_iff] using h
  · have hmul : A.submatrix id (S ∘ e) = (A.submatrix id S).submatrix id e := rfl
    change A.submatrix id (S ∘ e) * Uᵀ.submatrix e id = A
    rw [hmul]
    exact (Matrix.submatrix_mul_equiv (A.submatrix id S) Uᵀ id e id).trans hCol.2

/-- Maximum-volume Cramer existence of an exact rank-`r` interpolative decomposition: every real
matrix `A : Matrix m n ℝ` of rank `r` admits an injective column map `J : Fin r → n` and an
interpolation matrix `C : Matrix (Fin r) n ℝ` such that `IsInterpolativeDecomp A J C` holds
and `(A.submatrix id J).rank = r`. -/
theorem exists_isInterpolativeDecomp_of_rank_eq {m n : Type*} [Finite n] {r : ℕ}
    (A : Matrix m n ℝ) (hRank : A.rank = r) :
    ∃ (J : Fin r → n) (C : Matrix (Fin r) n ℝ),
      IsInterpolativeDecomp A J C ∧ (A.submatrix id J).rank = r := by
  classical
  obtain ⟨L₀, R₀, hLR₀⟩ := A.exists_eq_mul_fin_rank
  let e₀ : Fin r ≃ Fin A.rank := finCongr hRank.symm
  let L : Matrix m (Fin r) ℝ := L₀.submatrix id e₀
  let R : Matrix (Fin r) n ℝ := R₀.submatrix e₀ id
  have hLR : A = L * R := by simpa [L, R, Matrix.submatrix_mul_equiv] using hLR₀
  have hRrank : R.rank = r := by
    refine le_antisymm (R.rank_le_card_height.trans_eq (Fintype.card_fin r)) ?_
    calc r = A.rank := hRank.symm
      _ = (L * R).rank := congrArg Matrix.rank hLR
      _ ≤ R.rank := Matrix.rank_mul_le_right L R
  obtain ⟨J₀, C₀, hColID₀, hC₀_le⟩ := exists_colID_abs_le_one R
  let e : Fin r ≃ Fin R.rank := finCongr hRrank.symm
  let J : Fin r → n := J₀ ∘ e
  let C : Matrix (Fin r) n ℝ := C₀.submatrix e id
  have hJ_inj : Function.Injective J := J₀.injective.comp e.injective
  have hC_sub : C.submatrix id J = 1 := by
    ext i j
    have h := congrFun (congrFun hColID₀.1 (e i)) (e j)
    simpa [C, J, Matrix.one_apply, e.injective.eq_iff] using h
  have hR_exact : R.submatrix id J * C = R := by
    have hs : R.submatrix id J = (R.submatrix id J₀).submatrix id e := rfl
    rw [hs]
    simpa [C] using
      (Matrix.submatrix_mul_equiv (R.submatrix id J₀) C₀ id e id).trans hColID₀.2
  have hExact : idApprox A J C = A := by
    rw [idApprox_def, hLR]
    calc (L * R).submatrix id J * C
        = (L * R.submatrix id J) * C := rfl
      _ = L * (R.submatrix id J * C) := Matrix.mul_assoc _ _ _
      _ = L * R := by rw [hR_exact]
  have hC_le : ∀ i j, |C i j| ≤ 1 := fun i j ↦ hC₀_le (e i) j
  have hSkelRank : (A.submatrix id J).rank = r := by
    have hcard : A.rank = Fintype.card (Fin r) := by rw [hRank, Fintype.card_fin]
    simpa using Matrix.rank_left_factor_eq hcard hExact.symm
  exact ⟨J, C, ⟨hExact, hJ_inj, hC_sub, hC_le⟩, hSkelRank⟩

/-- Every real matrix `A : Matrix m n ℝ` of rank at most `r` with `r ≤ Fintype.card n` admits an
exact `r`-column interpolative decomposition `(J, C)` with distinct basis columns, identity
restriction `C.submatrix id J = 1`, and entrywise bound `|C i j| ≤ 1`. -/
theorem exists_isInterpolativeDecomp_of_rank_le {m n : Type*} [Fintype n] {r : ℕ}
    (A : Matrix m n ℝ) (hRank : A.rank ≤ r) (hr : r ≤ Fintype.card n) :
    ∃ (J : Fin r → n) (C : Matrix (Fin r) n ℝ), IsInterpolativeDecomp A J C := by
  classical
  set k := A.rank
  obtain ⟨J₀, C₀, hID₀, -⟩ := exists_isInterpolativeDecomp_of_rank_eq A (rfl : A.rank = k)
  rcases isInterpolativeDecomp_iff.mp hID₀ with ⟨hExact₀, hJ₀_inj, hC₀_sub, hC₀_le⟩
  let S₀ : Finset n := Finset.univ.image J₀
  let R : Finset n := Finset.univ \ S₀
  have hR_card : R.card = Fintype.card n - k := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Finset.card_image_of_injective _ hJ₀_inj, Finset.card_univ, Fintype.card_fin]
  have hrk : r - k ≤ R.card := by omega
  let eR : Fin R.card ≃ {x // x ∈ R} := R.equivFin.symm
  let J_ext : Fin (r - k) → n := fun t ↦ (eR (Fin.castLE hrk t)).val
  have hJ_ext_inj : Function.Injective J_ext := fun t₁ t₂ h ↦
    Fin.castLE_injective hrk (eR.injective (Subtype.ext h))
  have hdisj : ∀ (i : Fin k) (t : Fin (r - k)), J₀ i ≠ J_ext t := fun i t hEq ↦
    (Finset.mem_sdiff.mp (eR (Fin.castLE hrk t)).property).2
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hEq⟩)
  let S_ext : Finset n := Finset.univ.image J_ext
  let J_sum : Fin k ⊕ Fin (r - k) → n := Sum.elim J₀ J_ext
  have hJ_sum_inj : Function.Injective J_sum := by
    rintro (i₁ | t₁) (i₂ | t₂) h
    · exact congrArg Sum.inl (hJ₀_inj h)
    · exact absurd h (hdisj i₁ t₂)
    · exact absurd h.symm (hdisj i₂ t₁)
    · exact congrArg Sum.inr (hJ_ext_inj h)
  let C_sum : Matrix (Fin k ⊕ Fin (r - k)) n ℝ := Matrix.of fun x j ↦
    match x with
    | Sum.inl i => if j ∈ S_ext then 0 else C₀ i j
    | Sum.inr t => if j = J_ext t then 1 else 0
  have hC_sum_sub : C_sum.submatrix id J_sum = 1 := by
    ext x y
    rcases x with i | t <;> rcases y with i' | t'
    · have hnot : J₀ i' ∉ S_ext := fun hmem ↦ by
        rcases Finset.mem_image.mp hmem with ⟨t, -, ht⟩
        exact hdisj i' t ht.symm
      have hsub := congrFun (congrFun hC₀_sub i) i'
      simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply] at hsub
      simp [C_sum, J_sum, hnot, hsub, Matrix.one_apply]
    · have hmem : J_ext t' ∈ S_ext := Finset.mem_image.mpr ⟨t', Finset.mem_univ t', rfl⟩
      simp [C_sum, J_sum, hmem]
    · simp [C_sum, J_sum, hdisj i' t]
    · simp [C_sum, J_sum, hJ_ext_inj.eq_iff, eq_comm, Matrix.one_apply]
  have hC_sum_le : ∀ x j, |C_sum x j| ≤ 1 := by
    rintro (i | t) j <;> simp only [C_sum, Matrix.of_apply] <;> split_ifs
    · norm_num
    · exact hC₀_le i j
    · norm_num
    · norm_num
  have hExact_sum : A.submatrix id J_sum * C_sum = A := by
    ext row j
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    by_cases hj : j ∈ S_ext
    · rcases Finset.mem_image.mp hj with ⟨t₀, -, rfl⟩
      have hleft : ∑ i : Fin k, (A.submatrix id J_sum) row (Sum.inl i) *
          C_sum (Sum.inl i) (J_ext t₀) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [C_sum, hj]
      have hright : ∑ t : Fin (r - k), (A.submatrix id J_sum) row (Sum.inr t) *
          C_sum (Sum.inr t) (J_ext t₀) = A row (J_ext t₀) := by
        rw [Finset.sum_eq_single t₀]
        · simp [C_sum, J_sum]
        · intro t _ ht
          have hne : J_ext t₀ ≠ J_ext t := fun h ↦ ht (hJ_ext_inj h).symm
          simp [C_sum, hne]
        · exact fun h ↦ absurd (Finset.mem_univ t₀) h
      rw [hleft, zero_add, hright]
    · have hj_ne : ∀ t : Fin (r - k), j ≠ J_ext t := fun t h ↦
        hj (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, h.symm⟩)
      have hleft : ∑ i : Fin k, (A.submatrix id J_sum) row (Sum.inl i) * C_sum (Sum.inl i) j =
          A row j := by
        have hcongr : ∑ i : Fin k, (A.submatrix id J_sum) row (Sum.inl i) * C_sum (Sum.inl i) j =
            (A.submatrix id J₀ * C₀) row j := by
          rw [Matrix.mul_apply]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [C_sum, J_sum, hj]
        rw [hcongr, hExact₀]
      have hright : ∑ t : Fin (r - k), (A.submatrix id J_sum) row (Sum.inr t) *
          C_sum (Sum.inr t) j = 0 :=
        Finset.sum_eq_zero fun t _ ↦ by simp [C_sum, hj_ne t]
      rw [hleft, hright, add_zero]
  let e_kr : Fin k ⊕ Fin (r - k) ≃ Fin r :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hRank))
  let J : Fin r → n := J_sum ∘ e_kr.symm
  let C : Matrix (Fin r) n ℝ := C_sum.submatrix e_kr.symm id
  refine ⟨J, C, isInterpolativeDecomp_iff.mpr ⟨?_, hJ_sum_inj.comp e_kr.symm.injective, ?_,
    fun i j ↦ hC_sum_le (e_kr.symm i) j⟩⟩
  · have hskel : A.submatrix id J = (A.submatrix id J_sum).submatrix id e_kr.symm := rfl
    rw [hskel]
    simpa [C] using
      (Matrix.submatrix_mul_equiv (A.submatrix id J_sum) C_sum id e_kr.symm id).trans hExact_sum
  · ext i i'
    have hsub := congrFun (congrFun hC_sum_sub (e_kr.symm i)) (e_kr.symm i')
    simpa [C, J, Matrix.one_apply, e_kr.symm.injective.eq_iff] using hsub

end Existence

/-! ### 5. Approximate Row-ID and Submatrix Column-Reduction Transfer -/

section ApproxAndTransfer

/-- Approximate row interpolative decomposition: `U.submatrix S id = 1`, every entry of `U` has
norm at most `C`, and the Frobenius approximation error `‖A - U * A.submatrix S id‖` is at most
`ε`. -/
@[expose] def IsApproxRowID {m n r K : Type*} [NormedRing K] [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] (A : Matrix m n K) (S : r → m) (U : Matrix m r K) (C ε : ℝ) : Prop :=
  U.submatrix S id = 1 ∧ (∀ (i : m) (k : r), ‖U i k‖ ≤ C) ∧ ‖A - U * A.submatrix S id‖ ≤ ε

/-- Definitional unfolding of `Matrix.IsApproxRowID`. -/
theorem isApproxRowID_def {m n r K : Type*} [NormedRing K] [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] (A : Matrix m n K) (S : r → m) (U : Matrix m r K) (C ε : ℝ) :
    A.IsApproxRowID S U C ε ↔
      U.submatrix S id = 1 ∧ (∀ (i : m) (k : r), ‖U i k‖ ≤ C) ∧
        ‖A - U * A.submatrix S id‖ ≤ ε :=
  Iff.rfl

/-- Simplification characterization of `Matrix.IsApproxRowID`. -/
@[simp, grind =]
theorem isApproxRowID_iff {m n r K : Type*} [NormedRing K] [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] {A : Matrix m n K} {S : r → m} {U : Matrix m r K} {C ε : ℝ} :
    A.IsApproxRowID S U C ε ↔
      U.submatrix S id = 1 ∧ (∀ (i : m) (k : r), ‖U i k‖ ≤ C) ∧
        ‖A - U * A.submatrix S id‖ ≤ ε :=
  Iff.rfl

/-- Every exact `IsRowID A S U` satisfies `IsApproxRowID A S U C ε` whenever `0 ≤ ε` and `C`
dominates `‖U i k‖`. -/
theorem IsRowID.isApproxRowID {m n r K : Type*} [NormedRing K] [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] {A : Matrix m n K} {S : r → m} {U : Matrix m r K}
    (h : A.IsRowID S U) {C ε : ℝ} (hC : ∀ i k, ‖U i k‖ ≤ C) (hε : 0 ≤ ε) :
    A.IsApproxRowID S U C ε :=
  ⟨h.1, hC, by simpa only [h.2, sub_self, norm_zero] using hε⟩

/-- **Exact algebraic identity for transferring a row-ID across column reductions**: for any
matrix `M : Matrix m n R`, column witness selector `J : p → n`, weight matrix `W : Matrix p n R`,
row selector `S : r → m`, and row-ID matrix `U : Matrix m r R`, writing
`E := M - M.submatrix id J * W`, one has `M - U * M.submatrix S id =`
`E - U * E.submatrix S id + (M.submatrix id J - U * M.submatrix S J) * W`. -/
theorem sub_mul_submatrix_eq_add {m n p r R : Type*} [CommRing R] [Fintype p] [Fintype r]
    (M : Matrix m n R) (S : r → m) (J : p → n) (U : Matrix m r R) (W : Matrix p n R) :
    let E := M - M.submatrix id J * W
    M - U * M.submatrix S id =
      E - U * E.submatrix S id + (M.submatrix id J - U * M.submatrix S J) * W := by
  intro E
  have hsubE : E.submatrix S id = M.submatrix S id - M.submatrix S J * W := by
    ext i j
    simp [E, Matrix.mul_apply]
  rw [hsubE]
  simp only [E, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel

/-- **Frobenius column-submatrix transfer bound**: if a column subset `J : p → n` approximates all
columns of `M` as `M = M.submatrix id J * W + E` with Frobenius error `‖E‖_F ≤ δ`, and `(S, U)` is
a Frobenius approximate row-ID of `M.submatrix id J` with error `≤ ε`, then
`‖M - U * M.submatrix S id‖_F ≤ (1 + ‖U‖_F) * δ + ε * ‖W‖_F`. -/
theorem frobenius_norm_sub_mul_submatrix_le {m n p r 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [Fintype p] [Fintype r]
    (M : Matrix m n 𝕜) (S : r → m) (J : p → n) (U : Matrix m r 𝕜) (W : Matrix p n 𝕜)
    {δ ε : ℝ}
    (hE : ‖M - M.submatrix id J * W‖ ≤ δ)
    (hID : ‖M.submatrix id J - U * M.submatrix S J‖ ≤ ε) (hS : Function.Injective S) :
    ‖M - U * M.submatrix S id‖ ≤ (1 + ‖U‖) * δ + ε * ‖W‖ := by
  classical
  let E := M - M.submatrix id J * W
  have hsplit := sub_mul_submatrix_eq_add M S J U W
  change M - U * M.submatrix S id =
      E - U * E.submatrix S id + (M.submatrix id J - U * M.submatrix S J) * W at hsplit
  have hES_le : ‖E.submatrix S id‖ ≤ ‖E‖ := by
    rw [frobenius_norm_def, frobenius_norm_def, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    simp only [Real.rpow_two]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ k : r, ∑ j : n, ‖E (S k) j‖ ^ 2
        = ∑ x ∈ (Finset.univ.image S), ∑ j : n, ‖E x j‖ ^ 2 := by
            rw [Finset.sum_image]
            intro a _ b _ hab
            exact hS hab
      _ ≤ ∑ x : m, ∑ j : n, ‖E x j‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun x ↦
            Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have h1 : ‖E - U * E.submatrix S id‖ ≤ (1 + ‖U‖) * δ := by
    calc ‖E - U * E.submatrix S id‖
        ≤ ‖E‖ + ‖U * E.submatrix S id‖ := norm_sub_le _ _
      _ ≤ ‖E‖ + ‖U‖ * ‖E.submatrix S id‖ :=
            add_le_add_right (frobenius_norm_mul U (E.submatrix S id)) _
      _ ≤ ‖E‖ + ‖U‖ * ‖E‖ :=
            add_le_add_right (mul_le_mul_of_nonneg_left hES_le (norm_nonneg U)) _
      _ = (1 + ‖U‖) * ‖E‖ := by ring
      _ ≤ (1 + ‖U‖) * δ := mul_le_mul_of_nonneg_left hE (by positivity)
  have h2 : ‖(M.submatrix id J - U * M.submatrix S J) * W‖ ≤ ε * ‖W‖ :=
    (frobenius_norm_mul _ W).trans
      (mul_le_mul_of_nonneg_right hID (norm_nonneg W))
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- **Exact column-span recovery for row-ID**: if `M.submatrix id J` preserves the rank of `M`
(so the columns indexed by `J` span the column space of `M`), then any exact row-ID `(S, U)` of
`M.submatrix id J` is an exact row-ID of the entire matrix `M`. -/
theorem IsRowID.of_rank_submatrix_col_eq {m n p r K : Type*} [Field K]
    [Finite m] [Finite n] [Finite p] [Fintype r] [DecidableEq r]
    {M : Matrix m n K} {J : p → n} {S : r → m} {U : Matrix m r K}
    (hJ : (M.submatrix id J).rank = M.rank)
    (hID : (M.submatrix id J).IsRowID S U) :
    M.IsRowID S U := by
  refine ⟨hID.1, ?_⟩
  obtain ⟨S₀, T₀, hdet₀⟩ := exists_row_col_basis_submatrix (M.submatrix id J)
  let r₀ := (M.submatrix id J).rank
  let T : Fin r₀ → n := J ∘ T₀
  have hsub : (M.submatrix id J).submatrix S₀ T₀ = M.submatrix S₀ T := rfl
  have hdet : IsUnit (M.submatrix S₀ T).det := hsub ▸ hdet₀
  have hr₀ : Fintype.card (Fin r₀) = M.rank := (Fintype.card_fin r₀).trans hJ
  have hfac : M.submatrix id T * ((M.submatrix S₀ T)⁻¹ * M.submatrix S₀ id) = M :=
    submatrix_col_mul_inv_mul_submatrix_eq hr₀ hdet
  have hcol : U * (M.submatrix id T).submatrix S id = M.submatrix id T := by
    have hmul := congrArg (fun X : Matrix m p K ↦ X.submatrix id T₀) hID.2
    have hlhs : (U * (M.submatrix id J).submatrix S id).submatrix id T₀ =
        U * (M.submatrix id T).submatrix S id := by
      ext i k
      simp [Matrix.mul_apply, T]
    have hrhs : (M.submatrix id J).submatrix id T₀ = M.submatrix id T := rfl
    exact hlhs.symm.trans (hmul.trans hrhs)
  calc U * M.submatrix S id
      = U * (M.submatrix id T * ((M.submatrix S₀ T)⁻¹ * M.submatrix S₀ id)).submatrix S id := by
          rw [hfac]
    _ = (U * (M.submatrix id T).submatrix S id) * ((M.submatrix S₀ T)⁻¹ * M.submatrix S₀ id) := by
          have hs : (M.submatrix id T * ((M.submatrix S₀ T)⁻¹ * M.submatrix S₀ id)).submatrix S id =
              (M.submatrix id T).submatrix S id * ((M.submatrix S₀ T)⁻¹ * M.submatrix S₀ id) := by
            ext i j; simp [Matrix.mul_apply]
          rw [hs, Matrix.mul_assoc]
    _ = M.submatrix id T * ((M.submatrix S₀ T)⁻¹ * M.submatrix S₀ id) := by rw [hcol]
    _ = M := hfac

end ApproxAndTransfer

/-! ### 6. Simultaneous Singular-Value and Least-Squares ID Error Bounds -/

section SingularValueBounds

private lemma opNorm_sub_truncatedSVD_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (r : ℕ) :
    ‖(A - A.truncatedSVD r).toEuclideanLin.toContinuousLinearMap‖ =
      (A.toEuclideanLin).singularValues r := by
  open scoped Matrix.Norms.L2Operator in
  simpa only [Matrix.l2_opNorm_def, LinearEquiv.trans_apply] using A.l2_opNorm_sub_truncatedSVD r

private lemma frobenius_sub_truncatedSVD_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (r : ℕ) :
    ‖A - A.truncatedSVD r‖ =
      Real.sqrt (∑ j ∈ Finset.univ.filter
          (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦ r ≤ (j : ℕ)),
        ((A.toEuclideanLin).singularValues j) ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), A.frobenius_norm_sub_truncatedSVD_sq r]

/-- Simultaneous spectral `ℓ₂`, single-singular-value Frobenius, and Eckart–Young tail Frobenius
interpolative decomposition bounds: for any real matrix `A : Matrix m (Fin N) ℝ` and `r ≤ N`,
there exist `J : Fin r → Fin N` and `C : Matrix (Fin r) (Fin N) ℝ` satisfying `IsInterpRule J C`
together with all three singular-value approximation bounds. -/
theorem exists_interpRule_spectral_frobenius_and_tail_bounds {m : Type*} [Fintype m] {r N : ℕ}
    (A : Matrix m (Fin N) ℝ) (hr : r ≤ N) :
    ∃ (J : Fin r → Fin N) (C : Matrix (Fin r) (Fin N) ℝ),
      IsInterpRule J C ∧
        ‖(idApprox A J C - A).toEuclideanLin.toContinuousLinearMap‖ ≤
          Real.sqrt ((r * (N - r) + 1 : ℕ) : ℝ) * (A.toEuclideanLin).singularValues r ∧
        ‖idApprox A J C - A‖ ≤
          Real.sqrt (((r + 1) * (N - r) : ℕ) : ℝ) * (A.toEuclideanLin).singularValues r ∧
        ‖idApprox A J C - A‖ ≤
          Real.sqrt ((r * (N - r) + 1 : ℕ) : ℝ) *
            Real.sqrt (∑ j ∈ Finset.univ.filter
                (fun j : Fin (min N (Fintype.card m)) ↦ r ≤ (j : ℕ)),
              ((A.toEuclideanLin).singularValues j) ^ 2) := by
  let A_r : Matrix m (Fin N) ℝ := A.truncatedSVD r
  have hcardN : r ≤ Fintype.card (Fin N) := by simpa only [Fintype.card_fin] using hr
  obtain ⟨J, C, hID⟩ :=
    exists_isInterpolativeDecomp_of_rank_le A_r (A.rank_truncatedSVD_le r) hcardN
  have hRule : IsInterpRule J C := (isInterpolativeDecomp_iff_exact_and_rule.mp hID).2
  have hspec := l2_opNorm_idApprox_sub_le_of_isInterpolativeDecomp A hID
  have hfrob_sig := frobenius_idApprox_sub_le_opNorm_of_isInterpolativeDecomp A hID
  have hfrob_tail := frobenius_idApprox_sub_le_frobenius_of_isInterpolativeDecomp A hID
  simp only [Fintype.card_fin, A_r, opNorm_sub_truncatedSVD_eq] at hspec hfrob_sig
  have htail_eq : ‖A - A_r‖ =
      Real.sqrt (∑ j ∈ Finset.univ.filter
          (fun j : Fin (min N (Fintype.card m)) ↦ r ≤ (j : ℕ)),
        ((A.toEuclideanLin).singularValues j) ^ 2) := by
    rw [frobenius_sub_truncatedSVD_eq A r]
    congr 1
    let e : Fin (min (Fintype.card (Fin N)) (Fintype.card m)) ≃ Fin (min N (Fintype.card m)) :=
      finCongr (by rw [Fintype.card_fin])
    refine Finset.sum_nbij e ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, e, finCongr_apply, Fin.val_cast]
        at hj ⊢
      exact hj
    · intro _ _ _ _ h
      exact e.injective h
    · intro j hj
      refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, e, finCongr_symm,
        finCongr_apply, Fin.val_cast] at hj ⊢
      exact hj
    · intro j _
      simp [e]
  simp only [Fintype.card_fin, htail_eq] at hfrob_tail
  exact ⟨J, C, hRule, hspec, hfrob_sig, hfrob_tail⟩

/-- Simultaneous spectral `ℓ₂` and sharp single-singular-value Frobenius interpolative
decomposition existence: for every `A : Matrix m (Fin N) ℝ` and `r ≤ N`, there exist
`J : Fin r → Fin N` and `C : Matrix (Fin r) (Fin N) ℝ` satisfying `IsInterpRule J C`,
`‖idApprox A J C - A‖_{2 → 2} ≤ √(r(N - r) + 1) σ_{r + 1}(A)`, and
`‖idApprox A J C - A‖_F ≤ √((r + 1)(N - r)) σ_{r + 1}(A)`. -/
theorem exists_interpRule_spectral_and_frobenius_sigma_bounds {m : Type*} [Fintype m] {r N : ℕ}
    (A : Matrix m (Fin N) ℝ) (hr : r ≤ N) :
    ∃ (J : Fin r → Fin N) (C : Matrix (Fin r) (Fin N) ℝ),
      IsInterpRule J C ∧
        ‖(idApprox A J C - A).toEuclideanLin.toContinuousLinearMap‖ ≤
          Real.sqrt ((r * (N - r) + 1 : ℕ) : ℝ) * (A.toEuclideanLin).singularValues r ∧
        ‖idApprox A J C - A‖ ≤
          Real.sqrt (((r + 1) * (N - r) : ℕ) : ℝ) * (A.toEuclideanLin).singularValues r := by
  obtain ⟨J, C, hRule, hspec, hfrob, -⟩ :=
    exists_interpRule_spectral_frobenius_and_tail_bounds A hr
  exact ⟨J, C, hRule, hspec, hfrob⟩

/-- Moore–Penrose least-squares Frobenius dominance for fixed basis columns `J`: replacing any
interpolation matrix `C` by `(A.submatrix id J).pinv * A` never increases the Frobenius
reconstruction residual `‖idApprox A J · - A‖_F`. -/
theorem frobenius_idApprox_pinv_mul_le {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (A : Matrix m n ℝ) (J : r → n) (C : Matrix r n ℝ) :
    ‖idApprox A J ((A.submatrix id J).pinv * A) - A‖ ≤ ‖idApprox A J C - A‖ := by
  rw [idApprox_def, idApprox_def]
  exact Matrix.isMatrixLeastSquaresSol_pinv_mul (A.submatrix id J) A C

/-- The Moore–Penrose least-squares interpolation matrix `(A.submatrix id J).pinv * A` reproduces
every selected skeleton column of `A` without error on `J`. -/
theorem idApprox_pinv_mul_submatrix_basis_eq {m n r : Type*} [Fintype m] [Fintype r]
    (A : Matrix m n ℝ) (J : r → n) :
    (idApprox A J ((A.submatrix id J).pinv * A)).submatrix id J = A.submatrix id J := by
  classical
  rw [idApprox_def]
  change A.submatrix id J * ((A.submatrix id J).pinv * A.submatrix id J) = A.submatrix id J
  rw [← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]

end SingularValueBounds

end Matrix
