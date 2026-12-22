module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Basic
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.ProjectionBounds
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Trace
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.L2OpNorm

import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Spectral Norm, Leading Singular Vector Pairs, and Max-Norm Row Bounds for Real Matrices

Collision-free spectral and Frobenius norm API on `Matrix m n ℝ`, bridged directly to Mathlib's
scoped `Matrix.Norms.L2Operator` and `Matrix.Norms.Frobenius` instances and to TauCeti's
`LinearMap.singularValues` and `TauCeti.UnitarilyInvariantSeminorm.frobenius`.

## Main declarations

* `PaperLib.Matrix.rowVec`, `PaperLib.Matrix.frobNorm`, `PaperLib.Matrix.maxSingularValue`:
  row vectors, Frobenius norm, and largest singular value (spectral norm) with canonical bridges.
* `PaperLib.Matrix.maxSingularValue_le_frobNorm`,
  `PaperLib.Matrix.frobNorm_le_sqrt_card_mul_maxSingularValue`,
  `PaperLib.Matrix.frobNorm_div_sqrt_card_le_maxSingularValue`: spectral–Frobenius comparison
  inequalities.
* `PaperLib.Matrix.IsMaxSingularVecPair`, `PaperLib.Matrix.exists_isMaxSingularVecPair`,
  `PaperLib.Matrix.IsMaxSingularVecPair.inner_eq_maxSingularValue`,
  `PaperLib.Matrix.IsMaxSingularVecPair.toEuclideanLin_right`,
  `PaperLib.Matrix.IsMaxSingularVecPair.toEuclideanLin_transpose_left`,
  `PaperLib.Matrix.isMaxSingularVecPair_iff_inner_eq`: variational characterization and extremal
  equations.
* `PaperLib.Matrix.IsMaxNormRow`, `PaperLib.Matrix.exists_isMaxNormRow`,
  `PaperLib.Matrix.IsMaxNormRow.frobNorm_div_sqrt_card_le_norm_apply_div`: max-norm row energy
  chain.
* `PaperLib.Matrix.diagTwoWitness`: `2 × 2` diagonal non-vacuity and sharpness witness.
-/

public section

open scoped InnerProductSpace

namespace PaperLib.Matrix

open _root_.Matrix

section RowVec
variable {m n : Type*}

/-- The `i`-th row of a real matrix `A : Matrix m n ℝ` viewed in `EuclideanSpace ℝ n`. -/
@[expose] def rowVec (A : Matrix m n ℝ) (i : m) : EuclideanSpace ℝ n := WithLp.toLp 2 (A i)

/-- Evaluates the `j`-th coordinate of `rowVec A i`. -/
@[simp, grind =]
theorem rowVec_apply (A : Matrix m n ℝ) (i : m) (j : n) : rowVec A i j = A i j := rfl

/-- The squared Euclidean norm of `rowVec A i` equals `∑ j, (A i j) ^ 2`. -/
theorem norm_rowVec_sq [Fintype n] (A : Matrix m n ℝ) (i : m) :
    ‖rowVec A i‖ ^ 2 = ∑ j, (A i j) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [rowVec, Real.norm_eq_abs]

end RowVec

section Norms
variable {m n : Type*} [Fintype m] [Fintype n]

/-- The Frobenius norm `√(∑ i, ∑ j, (A i j) ^ 2)` of a real matrix `A : Matrix m n ℝ`. -/
@[expose] noncomputable def frobNorm (A : Matrix m n ℝ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, (A i j) ^ 2)

/-- Definitional formula for `PaperLib.Matrix.frobNorm`. -/
theorem frobNorm_def (A : Matrix m n ℝ) : frobNorm A = Real.sqrt (∑ i, ∑ j, (A i j) ^ 2) := rfl

/-- The squared Frobenius norm equals the sum of squared matrix entries. -/
theorem frobNorm_sq_eq_sum_sq (A : Matrix m n ℝ) : frobNorm A ^ 2 = ∑ i, ∑ j, (A i j) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The squared Frobenius norm equals the sum of squared Euclidean norms of the rows. -/
theorem frobNorm_sq_eq_sum_row_norm_sq (A : Matrix m n ℝ) :
    frobNorm A ^ 2 = ∑ i, ‖rowVec A i‖ ^ 2 :=
  (frobNorm_sq_eq_sum_sq A).trans (Finset.sum_congr rfl fun i _ ↦ (norm_rowVec_sq A i).symm)

/-- `PaperLib.Matrix.frobNorm` is nonnegative. -/
theorem frobNorm_nonneg (A : Matrix m n ℝ) : 0 ≤ frobNorm A := Real.sqrt_nonneg _

/-- The Frobenius norm of the zero matrix is zero. -/
@[simp] theorem frobNorm_zero : frobNorm (0 : Matrix m n ℝ) = 0 := by simp [frobNorm_def]

open scoped _root_.Matrix.Norms.Frobenius in
/-- `PaperLib.Matrix.frobNorm` coincides with Mathlib's scoped `Matrix.Norms.Frobenius` norm. -/
theorem frobNorm_eq_frobenius_norm (A : Matrix m n ℝ) : frobNorm A = ‖A‖ := by
  rw [frobNorm_def, _root_.Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  exact congrArg Real.sqrt <| Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

/-- `PaperLib.Matrix.frobNorm A` vanishes if and only if `A = 0`. -/
@[simp] theorem frobNorm_eq_zero_iff (A : Matrix m n ℝ) : frobNorm A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ frobNorm_zero⟩
  have hsq : ∑ i, ∑ j, (A i j) ^ 2 = 0 := by rw [← frobNorm_sq_eq_sum_sq, h]; norm_num
  ext i j
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hsq i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hi j
    (Finset.mem_univ j))

/-- `PaperLib.Matrix.frobNorm A` is strictly positive if and only if `A ≠ 0`. -/
theorem frobNorm_pos_iff (A : Matrix m n ℝ) : 0 < frobNorm A ↔ A ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (frobNorm_nonneg A), ne_comm, not_iff_not,
    frobNorm_eq_zero_iff]

/-- The Frobenius norm is invariant under transposition. -/
@[simp] theorem frobNorm_transpose (A : Matrix m n ℝ) : frobNorm Aᵀ = frobNorm A := by
  rw [frobNorm_def, frobNorm_def, Finset.sum_comm]; rfl

/-- The Frobenius norm is homogeneous with respect to real scalar multiplication. -/
@[simp] theorem frobNorm_smul (c : ℝ) (A : Matrix m n ℝ) : frobNorm (c • A) = |c| * frobNorm A := by
  rw [frobNorm_def, frobNorm_def]
  have hsum : ∑ i, ∑ j, ((c • A) i j) ^ 2 = c ^ 2 * ∑ i, ∑ j, (A i j) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by change (c * A i j) ^ 2 = c ^ 2 * (A i j) ^ 2; ring
  rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

open scoped _root_.Matrix.Norms.Frobenius in
/-- `PaperLib.Matrix.frobNorm A` equals TauCeti's unitarily invariant Frobenius seminorm of
`A.toEuclideanLin`. -/
theorem frobNorm_eq_unitarilyInvariant_frobenius [DecidableEq n] (A : Matrix m n ℝ) :
    frobNorm A = TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ
      (EuclideanSpace ℝ n) (EuclideanSpace ℝ m) A.toEuclideanLin := by
  have hmat := LinearMap.frobenius_norm_toMatrix A.toEuclideanLin
    (EuclideanSpace.basisFun n ℝ) (EuclideanSpace.basisFun m ℝ)
  have hto : A.toEuclideanLin.toMatrix
      (EuclideanSpace.basisFun n ℝ).toBasis (EuclideanSpace.basisFun m ℝ).toBasis = A := by
    rw [_root_.Matrix.toEuclideanLin_eq_toLin_orthonormal]; exact LinearMap.toMatrix_toLin _ _ A
  rw [hto] at hmat; exact (frobNorm_eq_frobenius_norm A).trans hmat

/-- The largest singular value (spectral norm) `σ₀(A)` of a real matrix `A : Matrix m n ℝ`. -/
@[expose] noncomputable def maxSingularValue [DecidableEq n] (A : Matrix m n ℝ) : ℝ :=
  A.toEuclideanLin.singularValues 0

/-- Definitional formula for `PaperLib.Matrix.maxSingularValue`. -/
theorem maxSingularValue_def [DecidableEq n] (A : Matrix m n ℝ) :
    maxSingularValue A = A.toEuclideanLin.singularValues 0 := rfl

/-- `PaperLib.Matrix.maxSingularValue A` equals the operator norm of `A.toEuclideanLin`. -/
theorem maxSingularValue_eq_opNorm [DecidableEq n] (A : Matrix m n ℝ) :
    maxSingularValue A = ‖LinearMap.toContinuousLinearMap A.toEuclideanLin‖ :=
  (LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero A.toEuclideanLin).symm

open scoped _root_.Matrix.Norms.L2Operator in
/-- `PaperLib.Matrix.maxSingularValue` coincides with Mathlib's scoped `Matrix.Norms.L2Operator`
norm. -/
theorem maxSingularValue_eq_l2OpNorm [DecidableEq n] (A : Matrix m n ℝ) :
    maxSingularValue A = ‖A‖ := maxSingularValue_eq_opNorm A

/-- `PaperLib.Matrix.maxSingularValue` is nonnegative. -/
theorem maxSingularValue_nonneg [DecidableEq n] (A : Matrix m n ℝ) : 0 ≤ maxSingularValue A :=
  A.toEuclideanLin.singularValues_nonneg 0

/-- The largest singular value of the zero matrix is zero. -/
@[simp] theorem maxSingularValue_zero [DecidableEq n] : maxSingularValue (0 : Matrix m n ℝ) = 0 :=
  by simp [maxSingularValue_def]

/-- `PaperLib.Matrix.maxSingularValue A` vanishes if and only if `A = 0`. -/
@[simp] theorem maxSingularValue_eq_zero_iff [DecidableEq n] (A : Matrix m n ℝ) :
    maxSingularValue A = 0 ↔ A = 0 := by
  rw [maxSingularValue_eq_opNorm, norm_eq_zero]
  refine ⟨fun h ↦ _root_.Matrix.toEuclideanLin.injective ?_, fun h ↦ by subst h; ext x; simp⟩
  ext x i
  simpa using congr_arg (fun v : EuclideanSpace ℝ m ↦ v i) (ContinuousLinearMap.ext_iff.mp h x)

/-- `PaperLib.Matrix.maxSingularValue A` is strictly positive if and only if `A ≠ 0`. -/
theorem maxSingularValue_pos_iff [DecidableEq n] (A : Matrix m n ℝ) :
    0 < maxSingularValue A ↔ A ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (maxSingularValue_nonneg A), ne_comm, not_iff_not,
    maxSingularValue_eq_zero_iff]

/-- The largest singular value is invariant under transposition. -/
@[simp] theorem maxSingularValue_transpose [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) :
    maxSingularValue Aᵀ = maxSingularValue A := by
  have hconj : Aᵀ = Aᴴ := by ext i j; simp [_root_.Matrix.conjTranspose_apply]
  rw [maxSingularValue_def, maxSingularValue_def, hconj,
    _root_.Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]

/-- The largest singular value is homogeneous with respect to real scalar multiplication. -/
@[simp] theorem maxSingularValue_smul [DecidableEq n] (c : ℝ) (A : Matrix m n ℝ) :
    maxSingularValue (c • A) = |c| * maxSingularValue A := by
  rw [maxSingularValue_eq_opNorm, maxSingularValue_eq_opNorm, map_smul, map_smul, norm_smul,
    Real.norm_eq_abs]

/-- Operator-norm bound `‖A.toEuclideanLin v‖ ≤ maxSingularValue A * ‖v‖`. -/
theorem norm_toEuclideanLin_le_maxSingularValue [DecidableEq n] (A : Matrix m n ℝ)
    (v : EuclideanSpace ℝ n) :
    ‖A.toEuclideanLin v‖ ≤ maxSingularValue A * ‖v‖ := by
  rw [maxSingularValue_eq_opNorm]
  exact (LinearMap.toContinuousLinearMap A.toEuclideanLin).le_opNorm v

/-- Transpose operator-norm bound `‖Aᵀ.toEuclideanLin u‖ ≤ maxSingularValue A * ‖u‖`. -/
theorem norm_toEuclideanLin_transpose_le [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ)
    (u : EuclideanSpace ℝ m) : ‖Aᵀ.toEuclideanLin u‖ ≤ maxSingularValue A * ‖u‖ := by
  simpa [maxSingularValue_transpose] using norm_toEuclideanLin_le_maxSingularValue Aᵀ u

/-- Bilinear spectral bound `|⟪u, A.toEuclideanLin v⟫_ℝ| ≤ maxSingularValue A * ‖u‖ * ‖v‖`. -/
theorem abs_inner_toEuclideanLin_le_maxSingularValue [DecidableEq n] (A : Matrix m n ℝ)
    (u : EuclideanSpace ℝ m) (v : EuclideanSpace ℝ n) :
    |⟪u, A.toEuclideanLin v⟫_ℝ| ≤ maxSingularValue A * ‖u‖ * ‖v‖ := by
  calc |⟪u, A.toEuclideanLin v⟫_ℝ|
      ≤ ‖u‖ * ‖A.toEuclideanLin v‖ := abs_real_inner_le_norm u (A.toEuclideanLin v)
    _ ≤ ‖u‖ * (maxSingularValue A * ‖v‖) := by
      gcongr; exact norm_toEuclideanLin_le_maxSingularValue A v
    _ = maxSingularValue A * ‖u‖ * ‖v‖ := by ring

/-- One-sided bilinear spectral bound
`⟪u, A.toEuclideanLin v⟫_ℝ ≤ maxSingularValue A * ‖u‖ * ‖v‖`. -/
theorem inner_toEuclideanLin_le_maxSingularValue [DecidableEq n] (A : Matrix m n ℝ)
    (u : EuclideanSpace ℝ m) (v : EuclideanSpace ℝ n) :
    ⟪u, A.toEuclideanLin v⟫_ℝ ≤ maxSingularValue A * ‖u‖ * ‖v‖ :=
  (le_abs_self _).trans (abs_inner_toEuclideanLin_le_maxSingularValue A u v)

/-- The spectral norm never exceeds the Frobenius norm: `maxSingularValue A ≤ frobNorm A`. -/
theorem maxSingularValue_le_frobNorm [DecidableEq n] (A : Matrix m n ℝ) :
    maxSingularValue A ≤ frobNorm A := by
  by_cases hn : Nonempty n
  · have hpos : 0 < Module.finrank ℝ (EuclideanSpace ℝ n) := by
      rw [finrank_euclideanSpace]; exact Fintype.card_pos
    have hsq : maxSingularValue A ^ 2 ≤ frobNorm A ^ 2 := by
      rw [frobNorm_eq_unitarilyInvariant_frobenius,
        LinearMap.sq_frobenius_apply_eq_sum_sq_singularValues, maxSingularValue_def]
      exact Finset.single_le_sum (f := fun i : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)) ↦
        A.toEuclideanLin.singularValues i ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ⟨0, hpos⟩)
    exact (sq_le_sq₀ (maxSingularValue_nonneg A) (frobNorm_nonneg A)).mp hsq
  · have : IsEmpty n := not_nonempty_iff.mp hn
    have hA : A = 0 := by ext i j; exact isEmptyElim j
    simp [hA]

/-- The Frobenius norm is bounded by `√|n|` times the spectral norm. -/
theorem frobNorm_le_sqrt_card_mul_maxSingularValue [DecidableEq n] (A : Matrix m n ℝ) :
    frobNorm A ≤ Real.sqrt (Fintype.card n : ℝ) * maxSingularValue A := by
  have hsq : frobNorm A ^ 2 ≤ (Fintype.card n : ℝ) * maxSingularValue A ^ 2 := by
    rw [frobNorm_eq_unitarilyInvariant_frobenius,
      LinearMap.sq_frobenius_apply_eq_sum_sq_singularValues, maxSingularValue_def]
    calc ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)), A.toEuclideanLin.singularValues i ^ 2
        ≤ ∑ _i : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)),
            A.toEuclideanLin.singularValues 0 ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (A.toEuclideanLin.singularValues_nonneg _)
            (A.toEuclideanLin.singularValues_antitone (Nat.zero_le _)) 2
      _ = (Fintype.card n : ℝ) * A.toEuclideanLin.singularValues 0 ^ 2 := by
          simp [finrank_euclideanSpace]
  have hsq' : frobNorm A ^ 2 ≤ (Real.sqrt (Fintype.card n : ℝ) * maxSingularValue A) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; exact hsq
  exact (sq_le_sq₀ (frobNorm_nonneg A)
    (mul_nonneg (Real.sqrt_nonneg _) (maxSingularValue_nonneg A))).mp hsq'

/-- For a nonempty column index type, `frobNorm A / √|n| ≤ maxSingularValue A`. -/
theorem frobNorm_div_sqrt_card_le_maxSingularValue [DecidableEq n] [Nonempty n]
    (A : Matrix m n ℝ) : frobNorm A / Real.sqrt (Fintype.card n : ℝ) ≤ maxSingularValue A := by
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)), mul_comm]
  exact frobNorm_le_sqrt_card_mul_maxSingularValue A

/-- Dual row-dimension comparison: `frobNorm A ≤ √|m| * maxSingularValue A`. -/
theorem frobNorm_le_sqrt_card_left_mul_maxSingularValue [DecidableEq n] (A : Matrix m n ℝ) :
    frobNorm A ≤ Real.sqrt (Fintype.card m : ℝ) * maxSingularValue A := by
  classical
  simpa [frobNorm_transpose, maxSingularValue_transpose] using
    frobNorm_le_sqrt_card_mul_maxSingularValue Aᵀ

/-- Dual row-dimension comparison for a nonempty row index type:
`frobNorm A / √|m| ≤ maxSingularValue A`. -/
theorem frobNorm_div_sqrt_card_left_le_maxSingularValue [DecidableEq n] [Nonempty m]
    (A : Matrix m n ℝ) : frobNorm A / Real.sqrt (Fintype.card m : ℝ) ≤ maxSingularValue A := by
  classical
  simpa [frobNorm_transpose, maxSingularValue_transpose] using
    frobNorm_div_sqrt_card_le_maxSingularValue Aᵀ

end Norms

section LeadingSingularPair
variable {m n : Type*} [Fintype m] [Fintype n]

/-- A pair `(x, y)` of unit Euclidean vectors is a **leading singular vector pair** of `A` if it
maximizes `(u, v) ↦ ⟪u, A.toEuclideanLin v⟫_ℝ` over the product of unit spheres. -/
def IsMaxSingularVecPair [DecidableEq n] (A : Matrix m n ℝ)
    (x : EuclideanSpace ℝ m) (y : EuclideanSpace ℝ n) : Prop :=
  ‖x‖ = 1 ∧ ‖y‖ = 1 ∧
    ∀ u : EuclideanSpace ℝ m, ∀ v : EuclideanSpace ℝ n,
      ‖u‖ = 1 → ‖v‖ = 1 → ⟪u, A.toEuclideanLin v⟫_ℝ ≤ ⟪x, A.toEuclideanLin y⟫_ℝ

/-- Definitional unfolding of `PaperLib.Matrix.IsMaxSingularVecPair`. -/
theorem isMaxSingularVecPair_def [DecidableEq n] (A : Matrix m n ℝ)
    (x : EuclideanSpace ℝ m) (y : EuclideanSpace ℝ n) :
    IsMaxSingularVecPair A x y ↔
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧
        ∀ u : EuclideanSpace ℝ m, ∀ v : EuclideanSpace ℝ n,
          ‖u‖ = 1 → ‖v‖ = 1 → ⟪u, A.toEuclideanLin v⟫_ℝ ≤ ⟪x, A.toEuclideanLin y⟫_ℝ := Iff.rfl

private theorem leading_unit_pair_of_ne_zero [DecidableEq n] {A : Matrix m n ℝ} (hA : A ≠ 0) :
    ∃ x : EuclideanSpace ℝ m, ∃ y : EuclideanSpace ℝ n,
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪x, A.toEuclideanLin y⟫_ℝ = maxSingularValue A := by
  have hn : Nonempty n := by
    by_contra hne; have : IsEmpty n := not_nonempty_iff.mp hne
    exact hA (by ext i j; exact isEmptyElim j)
  have hpos : 0 < Module.finrank ℝ (EuclideanSpace ℝ n) := by
    rw [finrank_euclideanSpace]; exact Fintype.card_pos
  let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)) := ⟨0, hpos⟩
  have hσne : A.toEuclideanLin.singularValues idx ≠ 0 := by
    simpa [idx, maxSingularValue_def] using (maxSingularValue_pos_iff A).mpr hA |>.ne'
  have hu := A.toEuclideanLin.orthonormal_leftSingularVector.1 ⟨idx, hσne⟩
  have hv := A.toEuclideanLin.rightSingularBasis.norm_eq_one idx
  refine ⟨A.toEuclideanLin.leftSingularVector idx, A.toEuclideanLin.rightSingularBasis idx,
    hu, hv, ?_⟩
  rw [A.toEuclideanLin.apply_rightSingularBasis idx, inner_smul_right,
    real_inner_self_eq_norm_sq, hu, one_pow, mul_one]; rfl

/-- Every real matrix with nonempty index sets admits a leading singular vector pair `(x, y)`. -/
theorem exists_isMaxSingularVecPair [DecidableEq n] [Nonempty m] [Nonempty n]
    (A : Matrix m n ℝ) :
    ∃ x : EuclideanSpace ℝ m, ∃ y : EuclideanSpace ℝ n, IsMaxSingularVecPair A x y := by
  classical
  by_cases hA : A = 0
  · subst hA; obtain ⟨i₀⟩ := ‹Nonempty m›; obtain ⟨j₀⟩ := ‹Nonempty n›
    exact ⟨EuclideanSpace.single i₀ 1, EuclideanSpace.single j₀ 1, by simp, by simp,
      fun _ _ _ _ ↦ by simp⟩
  · obtain ⟨x, y, hx, hy, hval⟩ := leading_unit_pair_of_ne_zero hA
    exact ⟨x, y, hx, hy, fun u v hu hv ↦ by
      rw [hval]; simpa [hu, hv] using inner_toEuclideanLin_le_maxSingularValue A u v⟩

/-- A leading singular vector pair attains `maxSingularValue A`. -/
theorem IsMaxSingularVecPair.inner_eq_maxSingularValue [DecidableEq n] {A : Matrix m n ℝ}
    {x : EuclideanSpace ℝ m} {y : EuclideanSpace ℝ n} (h : IsMaxSingularVecPair A x y) :
    ⟪x, A.toEuclideanLin y⟫_ℝ = maxSingularValue A := by
  rcases h with ⟨hx, hy, hmax⟩
  refine le_antisymm (by simpa [hx, hy] using inner_toEuclideanLin_le_maxSingularValue A x y) ?_
  by_cases hA : A = 0
  · subst hA; simp
  · obtain ⟨u, v, hu, hv, hval⟩ := leading_unit_pair_of_ne_zero hA
    rw [← hval]; exact hmax u v hu hv

/-- Characterization of leading singular vector pairs via attainment of `maxSingularValue A`. -/
theorem isMaxSingularVecPair_iff_inner_eq [DecidableEq n] (A : Matrix m n ℝ)
    (x : EuclideanSpace ℝ m) (y : EuclideanSpace ℝ n) :
    IsMaxSingularVecPair A x y ↔
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪x, A.toEuclideanLin y⟫_ℝ = maxSingularValue A := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, h.inner_eq_maxSingularValue⟩, fun ⟨hx, hy, heq⟩ ↦ ⟨hx, hy, ?_⟩⟩
  intro u v hu hv; rw [heq]
  simpa [hu, hv] using inner_toEuclideanLin_le_maxSingularValue A u v

/-- A leading singular vector pair satisfies `A.toEuclideanLin y = maxSingularValue A • x`. -/
theorem IsMaxSingularVecPair.toEuclideanLin_right [DecidableEq n] {A : Matrix m n ℝ}
    {x : EuclideanSpace ℝ m} {y : EuclideanSpace ℝ n} (h : IsMaxSingularVecPair A x y) :
    A.toEuclideanLin y = maxSingularValue A • x := by
  have hnorm_le : ‖A.toEuclideanLin y‖ ≤ maxSingularValue A := by
    simpa [h.2.1] using norm_toEuclideanLin_le_maxSingularValue A y
  have hsq : ‖A.toEuclideanLin y - maxSingularValue A • x‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg (maxSingularValue_nonneg A),
      h.1, mul_one, inner_smul_right, real_inner_comm, h.inner_eq_maxSingularValue]
    nlinarith [(sq_le_sq₀ (norm_nonneg (A.toEuclideanLin y))
      (maxSingularValue_nonneg A)).mpr hnorm_le]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))

/-- A leading singular vector pair satisfies `Aᵀ.toEuclideanLin x = maxSingularValue A • y`. -/
theorem IsMaxSingularVecPair.toEuclideanLin_transpose_left [DecidableEq m] [DecidableEq n]
    {A : Matrix m n ℝ} {x : EuclideanSpace ℝ m} {y : EuclideanSpace ℝ n}
    (h : IsMaxSingularVecPair A x y) : Aᵀ.toEuclideanLin x = maxSingularValue A • y := by
  have hconj : Aᵀ = Aᴴ := by ext i j; simp [_root_.Matrix.conjTranspose_apply]
  have hT : IsMaxSingularVecPair Aᵀ y x := by
    rw [isMaxSingularVecPair_iff_inner_eq, maxSingularValue_transpose, real_inner_comm, hconj,
      _root_.Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
    exact ⟨h.2.1, h.1, h.inner_eq_maxSingularValue⟩
  simpa [maxSingularValue_transpose] using hT.toEuclideanLin_right

/-- A leading right singular vector achieves `‖A.toEuclideanLin y‖ = maxSingularValue A`. -/
theorem IsMaxSingularVecPair.norm_toEuclideanLin_right [DecidableEq n] {A : Matrix m n ℝ}
    {x : EuclideanSpace ℝ m} {y : EuclideanSpace ℝ n} (h : IsMaxSingularVecPair A x y) :
    ‖A.toEuclideanLin y‖ = maxSingularValue A := by
  rw [h.toEuclideanLin_right, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (maxSingularValue_nonneg A), h.1, mul_one]

/-- A leading left singular vector achieves `‖Aᵀ.toEuclideanLin x‖ = maxSingularValue A`. -/
theorem IsMaxSingularVecPair.norm_toEuclideanLin_transpose_left [DecidableEq m] [DecidableEq n]
    {A : Matrix m n ℝ} {x : EuclideanSpace ℝ m} {y : EuclideanSpace ℝ n}
    (h : IsMaxSingularVecPair A x y) : ‖Aᵀ.toEuclideanLin x‖ = maxSingularValue A := by
  rw [h.toEuclideanLin_transpose_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (maxSingularValue_nonneg A), h.2.1, mul_one]

end LeadingSingularPair

section MaxNormRow
variable {m n : Type*} [Fintype n]

/-- A row index `k : m` is a **max-norm row** of `A` if `‖rowVec A i‖ ≤ ‖rowVec A k‖` for all
`i : m`. -/
def IsMaxNormRow (A : Matrix m n ℝ) (k : m) : Prop := ∀ i : m, ‖rowVec A i‖ ≤ ‖rowVec A k‖

/-- Definitional unfolding of `PaperLib.Matrix.IsMaxNormRow`. -/
theorem isMaxNormRow_def (A : Matrix m n ℝ) (k : m) :
    IsMaxNormRow A k ↔ ∀ i : m, ‖rowVec A i‖ ≤ ‖rowVec A k‖ := Iff.rfl

/-- Every matrix with a finite nonempty row index set admits a max-norm row. -/
theorem exists_isMaxNormRow [Finite m] [Nonempty m] (A : Matrix m n ℝ) :
    ∃ k : m, IsMaxNormRow A k := by
  have : Fintype m := Fintype.ofFinite m
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (fun i : m ↦ ‖rowVec A i‖)
    Finset.univ_nonempty
  exact ⟨k, fun i ↦ hk i (Finset.mem_univ i)⟩

/-- For a max-norm row `k`, `frobNorm A ^ 2 ≤ |m| * ‖rowVec A k‖ ^ 2`. -/
theorem IsMaxNormRow.frobNorm_sq_le_card_mul_norm_rowVec_sq [Fintype m] {A : Matrix m n ℝ} {k : m}
    (hk : IsMaxNormRow A k) : frobNorm A ^ 2 ≤ (Fintype.card m : ℝ) * ‖rowVec A k‖ ^ 2 := by
  rw [frobNorm_sq_eq_sum_row_norm_sq]
  calc ∑ i : m, ‖rowVec A i‖ ^ 2 ≤ ∑ _i : m, ‖rowVec A k‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hk i) 2
    _ = (Fintype.card m : ℝ) * ‖rowVec A k‖ ^ 2 := by simp

/-- A max-norm row of a nonzero real matrix is nonzero. -/
theorem IsMaxNormRow.rowVec_ne_zero [Finite m] {A : Matrix m n ℝ} {k : m}
    (hk : IsMaxNormRow A k) (hA : A ≠ 0) : rowVec A k ≠ 0 := by
  have : Fintype m := Fintype.ofFinite m
  intro hzero
  have hsq : frobNorm A ^ 2 ≤ 0 := by simpa [hzero] using hk.frobNorm_sq_le_card_mul_norm_rowVec_sq
  exact hA ((frobNorm_eq_zero_iff A).mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))

/-- Evaluating `A.toEuclideanLin` on row `k` satisfies
`‖rowVec A k‖ ^ 2 ≤ ‖A.toEuclideanLin (rowVec A k)‖`. -/
theorem norm_rowVec_sq_le_norm_apply [Fintype m] [DecidableEq n] (A : Matrix m n ℝ) (k : m) :
    ‖rowVec A k‖ ^ 2 ≤ ‖A.toEuclideanLin (rowVec A k)‖ := by
  have hk_coord : (A.toEuclideanLin (rowVec A k)) k = ‖rowVec A k‖ ^ 2 := by
    rw [norm_rowVec_sq]; change (A *ᵥ A k) k = ∑ j, (A k j) ^ 2
    simp [_root_.Matrix.mulVec, dotProduct, sq]
  calc ‖rowVec A k‖ ^ 2 = ‖(A.toEuclideanLin (rowVec A k)) k‖ := by
        rw [hk_coord, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    _ ≤ ‖A.toEuclideanLin (rowVec A k)‖ := PiLp.norm_apply_le (A.toEuclideanLin (rowVec A k)) k

/-- For a nonzero matrix `A` and max-norm row `k`, `A.toEuclideanLin (rowVec A k)` is nonzero. -/
theorem IsMaxNormRow.toEuclideanLin_rowVec_ne_zero [Finite m] [DecidableEq n] {A : Matrix m n ℝ}
    {k : m} (hk : IsMaxNormRow A k) (hA : A ≠ 0) : A.toEuclideanLin (rowVec A k) ≠ 0 := by
  have : Fintype m := Fintype.ofFinite m
  exact norm_pos_iff.mp ((sq_pos_of_pos (norm_pos_iff.mpr (hk.rowVec_ne_zero hA))).trans_le
    (norm_rowVec_sq_le_norm_apply A k))

/-- **Max-norm row energy chain**: for `A ≠ 0` and max-norm row `k`, setting `y = rowVec A k` gives
`frobNorm A / √|m| ≤ ‖y‖ ≤ ‖A.toEuclideanLin y‖ / ‖y‖ ≤ maxSingularValue A`. -/
theorem IsMaxNormRow.frobNorm_div_sqrt_card_le_norm_apply_div [Fintype m] [DecidableEq n]
    {A : Matrix m n ℝ} {k : m} (hk : IsMaxNormRow A k) (hA : A ≠ 0) :
    frobNorm A / Real.sqrt (Fintype.card m : ℝ) ≤ ‖rowVec A k‖ ∧
      ‖rowVec A k‖ ≤ ‖A.toEuclideanLin (rowVec A k)‖ / ‖rowVec A k‖ ∧
      ‖A.toEuclideanLin (rowVec A k)‖ / ‖rowVec A k‖ ≤ maxSingularValue A := by
  have hm : Nonempty m := ⟨k⟩
  have hcard : 0 < Real.sqrt (Fintype.card m : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hy_pos : 0 < ‖rowVec A k‖ := norm_pos_iff.mpr (hk.rowVec_ne_zero hA)
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_iff₀ hcard]
    have hsq : frobNorm A ^ 2 ≤ (‖rowVec A k‖ * Real.sqrt (Fintype.card m : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_comm]
      exact hk.frobNorm_sq_le_card_mul_norm_rowVec_sq
    exact (sq_le_sq₀ (frobNorm_nonneg A) (by positivity)).mp hsq
  · rw [le_div_iff₀ hy_pos, ← sq]; exact norm_rowVec_sq_le_norm_apply A k
  · rw [div_le_iff₀ hy_pos]; exact norm_toEuclideanLin_le_maxSingularValue A (rowVec A k)

end MaxNormRow

section Witnesses

/-- Concrete `2 × 2` diagonal matrix `diag(3, 4)` used as a non-vacuity and sharpness witness. -/
def diagTwoWitness : Matrix (Fin 2) (Fin 2) ℝ := _root_.Matrix.diagonal ![3, 4]

/-- The Frobenius norm of `diag(3, 4)` is `5`. -/
theorem frobNorm_diagTwoWitness : frobNorm diagTwoWitness = 5 := by
  have hsum : ∑ i : Fin 2, ∑ j : Fin 2, (diagTwoWitness i j) ^ 2 = 5 ^ 2 := by
    simp [Fin.sum_univ_two, diagTwoWitness]; norm_num
  rw [frobNorm_def, hsum, Real.sqrt_sq (by norm_num)]

/-- The largest singular value of `diag(3, 4)` is `4`. -/
theorem maxSingularValue_diagTwoWitness : maxSingularValue diagTwoWitness = 4 := by
  open scoped _root_.Matrix.Norms.L2Operator in
  rw [maxSingularValue_eq_l2OpNorm, diagTwoWitness, _root_.Matrix.l2_opNorm_diagonal]
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (by norm_num)]; intro i; fin_cases i <;> norm_num
  · calc (4 : ℝ) = ‖(![3, 4] : Fin 2 → ℝ) 1‖ := by norm_num
      _ ≤ ‖(![3, 4] : Fin 2 → ℝ)‖ := norm_le_pi_norm _ 1

/-- The second standard basis pair `(e₁, e₁)` is a leading singular vector pair of `diag(3, 4)`. -/
theorem isMaxSingularVecPair_diagTwoWitness :
    IsMaxSingularVecPair diagTwoWitness
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
  rw [isMaxSingularVecPair_iff_inner_eq, maxSingularValue_diagTwoWitness]
  exact ⟨by simp, by simp, by simp [diagTwoWitness, PiLp.inner_apply,
    _root_.Matrix.mulVec_diagonal]⟩

/-- The first standard basis pair `(e₀, e₀)` is not a leading singular vector pair of
`diag(3, 4)`. -/
theorem not_isMaxSingularVecPair_diagTwoWitness :
    ¬ IsMaxSingularVecPair diagTwoWitness
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  rw [isMaxSingularVecPair_iff_inner_eq, maxSingularValue_diagTwoWitness]
  intro h
  have hval : ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
      diagTwoWitness.toEuclideanLin (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))⟫_ℝ = 3 := by
    simp [diagTwoWitness, PiLp.inner_apply, _root_.Matrix.mulVec_diagonal]
  linarith [h.2.2]

/-- Row `1` is a max-norm row of `diag(3, 4)`. -/
theorem isMaxNormRow_diagTwoWitness : IsMaxNormRow diagTwoWitness 1 := by
  intro i; rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_rowVec_sq, norm_rowVec_sq]
  fin_cases i
  · simp [diagTwoWitness, Fin.sum_univ_two]; norm_num
  · rfl

/-- Row `0` is not a max-norm row of `diag(3, 4)`. -/
theorem not_isMaxNormRow_diagTwoWitness : ¬ IsMaxNormRow diagTwoWitness 0 := by
  intro h; have h1 := h 1
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_rowVec_sq, norm_rowVec_sq] at h1
  simp [diagTwoWitness, Fin.sum_univ_two] at h1; norm_num at h1

end Witnesses

end PaperLib.Matrix
