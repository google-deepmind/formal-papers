/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Basic
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.ProjectionBounds
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Trace
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Explicit Named Matrix Frobenius Inner Product and Norm API

Mathlib provides both the Frobenius norm (`Matrix.Norms.Frobenius`) and the Euclidean operator
norm (`Matrix.Norms.L2Operator`) as scoped `Norm` instances on `Matrix m n 𝕜`, while TauCeti
provides the compatible scoped Frobenius inner product in `TauCeti.Analysis.Matrix.Frobenius`.
When an argument simultaneously combines spectral norms and Frobenius norms, opening both scoped
instances produces a `Norm` instance collision.

This module provides explicit, always-callable named functions `Matrix.frobInnerProd`,
`Matrix.frobNormSqOf`, and `Matrix.frobNormOf` over any `[RCLike 𝕜]` and arbitrary finite index
types, bridged directly to the scoped Mathlib and TauCeti Frobenius structures and to
`TauCeti.UnitarilyInvariantSeminorm.frobenius`. All results are proved under standard Lean axioms.

## Main declarations

* `Matrix.frobInnerProd`: the Frobenius inner product `(Aᴴ * B).trace`.
* `Matrix.frobNormSqOf`: the squared Frobenius norm `∑ i, ∑ j, ‖A i j‖ ^ 2`.
* `Matrix.frobNormOf`: the Frobenius norm `Real.sqrt (Matrix.frobNormSqOf A)`.
* `Matrix.frobInnerProd_eq_frobenius_inner`, `Matrix.frobNormOf_eq_frobenius_norm`,
  `Matrix.frobNormSqOf_eq_frobenius_norm_sq`: exact bridges to the scoped Frobenius inner product
  and norm.
* `Matrix.trace_transpose_mul_self_eq_frobNormSqOf`,
  `Matrix.trace_mul_transpose_self_eq_frobNormSqOf`: trace formulas for the squared Frobenius norm.
* `Matrix.frobNormOf_add_le`, `Matrix.norm_frobInnerProd_le`, `Matrix.frobNormOf_mul_le`:
  triangle inequality, Cauchy–Schwarz inequality, and rectangular submultiplicativity.
* `Matrix.frobNormOf_mul_le_l2OpNorm_mul`, `Matrix.frobNormOf_mul_le_mul_l2OpNorm`:
  strong operator-Frobenius product bounds.
* `Matrix.frobNormOf_unitary_mul`, `Matrix.frobNormOf_mul_unitary`,
  `Matrix.frobNormOf_unitary_conj`: left, right, and two-sided unitary invariance.
* `Matrix.l2OpNorm_le_frobNormOf`, `Matrix.frobNormOf_le_sqrt_rank_mul_l2OpNorm`:
  rank-sharp equivalence between the Euclidean operator norm and the Frobenius norm.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  Section 5.6.
* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer, 1997, Section IV.2.
* Sifat Munim, Aditya Ramamoorthy, *Communication-Efficient Approximate Gradient Coding*,
  arXiv:2603.22514 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ComplexConjugate InnerProductSpace Matrix

namespace Matrix

variable {𝕜 m n l : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-! ### Explicit named definitions -/

/-- The explicit Frobenius inner product `⟨A, B⟩_F = tr(Aᴴ B)` of matrices `A, B : Matrix m n 𝕜`,
callable without opening a scoped `Norm` instance. -/
def frobInnerProd (A B : Matrix m n 𝕜) : 𝕜 :=
  (Aᴴ * B).trace

/-- Definitional unfolding of `Matrix.frobInnerProd`. -/
theorem frobInnerProd_def (A B : Matrix m n 𝕜) :
    frobInnerProd A B = (Aᴴ * B).trace := by
  rfl

/-- The explicit squared Frobenius norm `‖A‖_F² = ∑ i, ∑ j, ‖A i j‖²` of a matrix
`A : Matrix m n 𝕜`, callable without opening a scoped `Norm` instance. -/
def frobNormSqOf (A : Matrix m n 𝕜) : ℝ :=
  ∑ i, ∑ j, ‖A i j‖ ^ 2

/-- Definitional unfolding of `Matrix.frobNormSqOf`. -/
theorem frobNormSqOf_def (A : Matrix m n 𝕜) :
    frobNormSqOf A = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rfl

/-- The explicit Frobenius norm `‖A‖_F = √(∑ i, ∑ j, ‖A i j‖²)` of a matrix
`A : Matrix m n 𝕜`, callable without opening a scoped `Norm` instance. -/
def frobNormOf (A : Matrix m n 𝕜) : ℝ :=
  Real.sqrt (frobNormSqOf A)

/-- Definitional unfolding of `Matrix.frobNormOf`. -/
theorem frobNormOf_def (A : Matrix m n 𝕜) :
    frobNormOf A = Real.sqrt (frobNormSqOf A) := by
  rfl

/-! ### Bridges to Mathlib and TauCeti Frobenius structures -/

open scoped Matrix.Norms.Frobenius in
/-- `Matrix.frobInnerProd` coincides with the scoped TauCeti Frobenius inner product. -/
theorem frobInnerProd_eq_frobenius_inner (A B : Matrix m n 𝕜) :
    frobInnerProd A B = ⟪A, B⟫_𝕜 :=
  (frobenius_inner_eq_trace_conjTranspose_mul A B).symm

open scoped Matrix.Norms.Frobenius in
/-- `Matrix.frobNormOf` coincides with the scoped Mathlib Frobenius norm. -/
theorem frobNormOf_eq_frobenius_norm (A : Matrix m n 𝕜) :
    frobNormOf A = ‖A‖ := by
  rw [frobNormOf_def, frobNormSqOf_def, frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]

open scoped Matrix.Norms.Frobenius in
/-- `Matrix.frobNormSqOf` coincides with the square of the scoped Mathlib Frobenius norm. -/
theorem frobNormSqOf_eq_frobenius_norm_sq (A : Matrix m n 𝕜) :
    frobNormSqOf A = ‖A‖ ^ 2 := by
  rw [← frobNormOf_eq_frobenius_norm, frobNormOf_def, frobNormSqOf_def,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

/-- `Matrix.frobNormOf` coincides with `TauCeti.UnitarilyInvariantSeminorm.frobenius` applied to
`Matrix.toEuclideanLin A`. -/
theorem frobNormOf_eq_unitarilyInvariantSeminorm [DecidableEq n] (A : Matrix m n 𝕜) :
    frobNormOf A =
      TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 (EuclideanSpace 𝕜 n)
        (EuclideanSpace 𝕜 m) (toEuclideanLin A) := by
  classical
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := n) (α := 𝕜)
  have hmat :
      (toEuclideanLin A).toMatrix (EuclideanSpace.basisFun n 𝕜).toBasis
        (EuclideanSpace.basisFun m 𝕜).toBasis = A := by
    rw [toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
  have hlin := LinearMap.frobenius_norm_toMatrix (toEuclideanLin A)
    (EuclideanSpace.basisFun n 𝕜) (EuclideanSpace.basisFun m 𝕜)
  rw [hmat] at hlin
  exact (frobNormOf_eq_frobenius_norm A).trans hlin

/-! ### Entrywise, algebraic, and trace formulas -/

/-- Entrywise expansion of `Matrix.frobInnerProd`: `⟨A, B⟩_F = ∑ i, ∑ j, conj (A i j) * B i j`. -/
theorem frobInnerProd_eq_sum_conj_mul (A B : Matrix m n 𝕜) :
    frobInnerProd A B = ∑ i, ∑ j, conj (A i j) * B i j := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobInnerProd_eq_frobenius_inner, frobenius_inner_eq_sum_conj_mul]

/-- Entrywise expansion of the real Frobenius inner product:
`⟨A, B⟩_F = ∑ i, ∑ j, A i j * B i j`. -/
theorem frobInnerProd_real_eq_sum_mul (A B : Matrix m n ℝ) :
    frobInnerProd A B = ∑ i, ∑ j, A i j * B i j := by
  simp only [frobInnerProd_eq_sum_conj_mul, conj_trivial]

/-- Alternative trace formula: `⟨A, B⟩_F = tr(B Aᴴ)`. -/
theorem frobInnerProd_eq_trace_mul_conjTranspose (A B : Matrix m n 𝕜) :
    frobInnerProd A B = (B * Aᴴ).trace := by
  rw [frobInnerProd_def, trace_mul_comm]

/-- Self-pairing equals the squared Frobenius norm cast into `𝕜`. -/
@[simp]
theorem frobInnerProd_self (A : Matrix m n 𝕜) :
    frobInnerProd A A = (frobNormSqOf A : 𝕜) := by
  rw [frobInnerProd_eq_sum_conj_mul, frobNormSqOf_def, RCLike.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.conj_mul, RCLike.ofReal_pow]

/-- Trace formula `Re tr(A Aᴴ) = ‖A‖_F²` over any `[RCLike 𝕜]`. -/
theorem re_trace_mul_conjTranspose_self_frobenius_api (A : Matrix m n 𝕜) :
    RCLike.re (A * Aᴴ).trace = frobNormSqOf A := by
  rw [re_trace_mul_conjTranspose_self, frobNormSqOf_def]

/-- Real trace formula `tr(Aᵀ A) = ‖A‖_F²`. -/
theorem trace_transpose_mul_self_eq_frobNormSqOf (A : Matrix m n ℝ) :
    (Aᵀ * A).trace = frobNormSqOf A := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobNormSqOf_eq_frobenius_norm_sq]
  simpa [conjTranspose_eq_transpose_of_trivial] using re_trace_conjTranspose_mul_self A

/-- Real trace formula `tr(A Aᵀ) = ‖A‖_F²`. -/
theorem trace_mul_transpose_self_eq_frobNormSqOf (A : Matrix m n ℝ) :
    (A * Aᵀ).trace = frobNormSqOf A := by
  simpa [conjTranspose_eq_transpose_of_trivial]
    using re_trace_mul_conjTranspose_self_frobenius_api A

/-- Conjugate symmetry of `Matrix.frobInnerProd`. -/
theorem frobInnerProd_conj_symm (A B : Matrix m n 𝕜) :
    conj (frobInnerProd A B) = frobInnerProd B A := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobInnerProd_eq_frobenius_inner, frobInnerProd_eq_frobenius_inner, inner_conj_symm]

@[simp]
theorem frobInnerProd_zero_left (B : Matrix m n 𝕜) :
    frobInnerProd (0 : Matrix m n 𝕜) B = 0 := by
  simp [frobInnerProd_def]

@[simp]
theorem frobInnerProd_zero_right (A : Matrix m n 𝕜) :
    frobInnerProd A (0 : Matrix m n 𝕜) = 0 := by
  simp [frobInnerProd_def]

/-- Left additivity of `Matrix.frobInnerProd`. -/
theorem frobInnerProd_add_left (A₁ A₂ B : Matrix m n 𝕜) :
    frobInnerProd (A₁ + A₂) B = frobInnerProd A₁ B + frobInnerProd A₂ B := by
  simp only [frobInnerProd_def, conjTranspose_add, Matrix.add_mul, trace_add]

/-- Right additivity of `Matrix.frobInnerProd`. -/
theorem frobInnerProd_add_right (A B₁ B₂ : Matrix m n 𝕜) :
    frobInnerProd A (B₁ + B₂) = frobInnerProd A B₁ + frobInnerProd A B₂ := by
  simp only [frobInnerProd_def, Matrix.mul_add, trace_add]

/-- Conjugate-linearity in the first argument of `Matrix.frobInnerProd`. -/
theorem frobInnerProd_smul_left (c : 𝕜) (A B : Matrix m n 𝕜) :
    frobInnerProd (c • A) B = conj c * frobInnerProd A B := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobInnerProd_eq_frobenius_inner, frobInnerProd_eq_frobenius_inner,
    frobenius_inner_smul_left]

/-- Linearity in the second argument of `Matrix.frobInnerProd`. -/
theorem frobInnerProd_smul_right (c : 𝕜) (A B : Matrix m n 𝕜) :
    frobInnerProd A (c • B) = c * frobInnerProd A B := by
  simp [frobInnerProd_def, Matrix.mul_smul, trace_smul]

/-- Left multiplication adjointness: `⟨C A, B⟩_F = ⟨A, Cᴴ B⟩_F`. -/
theorem frobInnerProd_mul_left [Fintype l] (C : Matrix l m 𝕜) (A : Matrix m n 𝕜)
    (B : Matrix l n 𝕜) :
    frobInnerProd (C * A) B = frobInnerProd A (Cᴴ * B) := by
  simp only [frobInnerProd_def, conjTranspose_mul, Matrix.mul_assoc]

/-- Right multiplication adjointness: `⟨A C, B⟩_F = ⟨A, B Cᴴ⟩_F`. -/
theorem frobInnerProd_mul_right [Fintype l] (A : Matrix m n 𝕜) (C : Matrix n l 𝕜)
    (B : Matrix m l 𝕜) :
    frobInnerProd (A * C) B = frobInnerProd A (B * Cᴴ) := by
  rw [frobInnerProd_def, frobInnerProd_def, conjTranspose_mul, Matrix.mul_assoc,
    trace_mul_comm, Matrix.mul_assoc]

/-! ### Basic properties of `frobNormSqOf` and `frobNormOf` -/

@[simp]
theorem frobNormSqOf_zero : frobNormSqOf (0 : Matrix m n 𝕜) = 0 := by
  simp [frobNormSqOf_def]

@[simp]
theorem frobNormOf_zero : frobNormOf (0 : Matrix m n 𝕜) = 0 := by
  simp [frobNormOf_def]

/-- Nonnegativity of `Matrix.frobNormSqOf`. -/
theorem frobNormSqOf_nonneg (A : Matrix m n 𝕜) : 0 ≤ frobNormSqOf A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Nonnegativity of `Matrix.frobNormOf`. -/
theorem frobNormOf_nonneg (A : Matrix m n 𝕜) : 0 ≤ frobNormOf A :=
  Real.sqrt_nonneg _

@[simp]
theorem frobNormOf_sq (A : Matrix m n 𝕜) : frobNormOf A ^ 2 = frobNormSqOf A :=
  Real.sq_sqrt (frobNormSqOf_nonneg A)

@[simp]
theorem frobNormSqOf_eq_zero_iff (A : Matrix m n 𝕜) : frobNormSqOf A = 0 ↔ A = 0 := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobNormSqOf_eq_frobenius_norm_sq, sq_eq_zero_iff, norm_eq_zero]

@[simp]
theorem frobNormOf_eq_zero_iff (A : Matrix m n 𝕜) : frobNormOf A = 0 ↔ A = 0 := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobNormOf_eq_frobenius_norm, norm_eq_zero]

/-- Positivity characterization of `Matrix.frobNormOf`. -/
theorem frobNormOf_pos_iff (A : Matrix m n 𝕜) : 0 < frobNormOf A ↔ A ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (frobNormOf_nonneg A), ne_comm, ne_eq, frobNormOf_eq_zero_iff]

@[simp]
theorem frobNormSqOf_neg (A : Matrix m n 𝕜) : frobNormSqOf (-A) = frobNormSqOf A := by
  simp [frobNormSqOf_def]

@[simp]
theorem frobNormOf_neg (A : Matrix m n 𝕜) : frobNormOf (-A) = frobNormOf A := by
  simp [frobNormOf_def]

@[simp]
theorem frobNormSqOf_smul (c : 𝕜) (A : Matrix m n 𝕜) :
    frobNormSqOf (c • A) = ‖c‖ ^ 2 * frobNormSqOf A := by
  simp [frobNormSqOf_def, mul_pow, Finset.mul_sum]

@[simp]
theorem frobNormOf_smul (c : 𝕜) (A : Matrix m n 𝕜) :
    frobNormOf (c • A) = ‖c‖ * frobNormOf A := by
  rw [frobNormOf_def, frobNormSqOf_smul, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _), frobNormOf_def]

@[simp]
theorem frobNormSqOf_transpose (A : Matrix m n 𝕜) : frobNormSqOf Aᵀ = frobNormSqOf A := by
  rw [frobNormSqOf_def, frobNormSqOf_def, Finset.sum_comm]
  rfl

@[simp]
theorem frobNormOf_transpose (A : Matrix m n 𝕜) : frobNormOf Aᵀ = frobNormOf A := by
  simp [frobNormOf_def]

@[simp]
theorem frobNormSqOf_conjTranspose (A : Matrix m n 𝕜) : frobNormSqOf Aᴴ = frobNormSqOf A := by
  rw [frobNormSqOf_def, frobNormSqOf_def, Finset.sum_comm]
  simp [conjTranspose_apply]

@[simp]
theorem frobNormOf_conjTranspose (A : Matrix m n 𝕜) : frobNormOf Aᴴ = frobNormOf A := by
  simp [frobNormOf_def]

/-- Every matrix entry is bounded in norm by the Frobenius norm. -/
theorem norm_apply_le_frobNormOf (A : Matrix m n 𝕜) (i : m) (j : n) :
    ‖A i j‖ ≤ frobNormOf A := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobNormOf_eq_frobenius_norm]
  exact norm_apply_le_frobenius_norm A i j

/-- Squared Frobenius norm of a diagonal matrix. -/
theorem frobNormSqOf_diagonal [DecidableEq n] (d : n → 𝕜) :
    frobNormSqOf (diagonal d) = ∑ i, ‖d i‖ ^ 2 := by
  rw [frobNormSqOf_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji.symm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Squared Frobenius norm of the identity matrix. -/
theorem frobNormSqOf_one [DecidableEq n] :
    frobNormSqOf (1 : Matrix n n 𝕜) = Fintype.card n := by
  rw [← diagonal_one, frobNormSqOf_diagonal]
  simp

/-- Frobenius norm of the identity matrix. -/
theorem frobNormOf_one [DecidableEq n] :
    frobNormOf (1 : Matrix n n 𝕜) = Real.sqrt (Fintype.card n) := by
  rw [frobNormOf_def, frobNormSqOf_one]

/-- Polarization identity for `Matrix.frobNormSqOf (A + B)`. -/
theorem frobNormSqOf_add (A B : Matrix m n 𝕜) :
    frobNormSqOf (A + B) =
      frobNormSqOf A + 2 * RCLike.re (frobInnerProd A B) + frobNormSqOf B := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobNormSqOf_eq_frobenius_norm_sq, frobNormSqOf_eq_frobenius_norm_sq,
    frobNormSqOf_eq_frobenius_norm_sq, frobInnerProd_eq_frobenius_inner, norm_add_sq (𝕜 := 𝕜)]

/-- Polarization identity for `Matrix.frobNormSqOf (A - B)`. -/
theorem frobNormSqOf_sub (A B : Matrix m n 𝕜) :
    frobNormSqOf (A - B) =
      frobNormSqOf A - 2 * RCLike.re (frobInnerProd A B) + frobNormSqOf B := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobNormSqOf_eq_frobenius_norm_sq, frobNormSqOf_eq_frobenius_norm_sq,
    frobNormSqOf_eq_frobenius_norm_sq, frobInnerProd_eq_frobenius_inner, norm_sub_sq (𝕜 := 𝕜)]

/-! ### Triangle inequality, Cauchy–Schwarz, and submultiplicativity -/

/-- **Triangle inequality** for the explicit Frobenius norm. -/
theorem frobNormOf_add_le (A B : Matrix m n 𝕜) :
    frobNormOf (A + B) ≤ frobNormOf A + frobNormOf B := by
  open scoped Matrix.Norms.Frobenius in
  simpa only [frobNormOf_eq_frobenius_norm] using norm_add_le A B

/-- **Reverse triangle inequality** for the explicit Frobenius norm. -/
theorem abs_frobNormOf_sub_frobNormOf_le (A B : Matrix m n 𝕜) :
    |frobNormOf A - frobNormOf B| ≤ frobNormOf (A - B) := by
  open scoped Matrix.Norms.Frobenius in
  simpa only [frobNormOf_eq_frobenius_norm] using abs_norm_sub_norm_le A B

/-- **Cauchy–Schwarz inequality** for `Matrix.frobInnerProd`. -/
theorem norm_frobInnerProd_le (A B : Matrix m n 𝕜) :
    ‖frobInnerProd A B‖ ≤ frobNormOf A * frobNormOf B := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobInnerProd_eq_frobenius_inner, frobNormOf_eq_frobenius_norm, frobNormOf_eq_frobenius_norm]
  exact norm_inner_le_norm A B

/-- Real-part Cauchy–Schwarz inequality for `Matrix.frobInnerProd`. -/
theorem re_frobInnerProd_le (A B : Matrix m n 𝕜) :
    RCLike.re (frobInnerProd A B) ≤ frobNormOf A * frobNormOf B :=
  (RCLike.re_le_norm _).trans (norm_frobInnerProd_le A B)

/-- **Rectangular submultiplicativity** of the explicit Frobenius norm:
`‖A B‖_F ≤ ‖A‖_F ‖B‖_F` for any `A : Matrix m n 𝕜` and `B : Matrix n l 𝕜`. -/
theorem frobNormOf_mul_le [Fintype l] (A : Matrix m n 𝕜) (B : Matrix n l 𝕜) :
    frobNormOf (A * B) ≤ frobNormOf A * frobNormOf B := by
  rw [frobNormOf_def, frobNormOf_def, frobNormOf_def, ← Real.sqrt_mul (frobNormSqOf_nonneg A)]
  refine Real.sqrt_le_sqrt ?_
  rw [frobNormSqOf_def, frobNormSqOf_def, frobNormSqOf_def]
  have hsum :
      ∑ i : m, ∑ k : l, ‖(A * B) i k‖ ^ 2 ≤
        ∑ i : m, ∑ k : l, (∑ j : n, ‖A i j‖ ^ 2) * (∑ j : n, ‖B j k‖ ^ 2) := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
    have htri : ‖(A * B) i k‖ ≤ ∑ j : n, ‖A i j‖ * ‖B j k‖ := by
      rw [Matrix.mul_apply]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by rw [norm_mul])
    calc
      ‖(A * B) i k‖ ^ 2 ≤ (∑ j : n, ‖A i j‖ * ‖B j k‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (∑ j : n, ‖A i j‖ ^ 2) * (∑ j : n, ‖B j k‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖A i j‖) (fun j ↦ ‖B j k‖)
  refine hsum.trans_eq ?_
  calc
    ∑ i : m, ∑ k : l, (∑ j : n, ‖A i j‖ ^ 2) * (∑ j : n, ‖B j k‖ ^ 2) =
        ∑ i : m, (∑ j : n, ‖A i j‖ ^ 2) * (∑ k : l, ∑ j : n, ‖B j k‖ ^ 2) := by
      refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum ..).symm
    _ = (∑ i : m, ∑ j : n, ‖A i j‖ ^ 2) * (∑ k : l, ∑ j : n, ‖B j k‖ ^ 2) :=
      (Finset.sum_mul ..).symm
    _ = (∑ i : m, ∑ j : n, ‖A i j‖ ^ 2) * (∑ j : n, ∑ k : l, ‖B j k‖ ^ 2) := by
      congr 1
      exact Finset.sum_comm

/-! ### Strong operator-Frobenius bounds -/

/-- Column-norm decomposition of `Matrix.frobNormSqOf`. -/
private theorem frobNormSqOf_eq_sum_col_sq (A : Matrix m n 𝕜) :
    frobNormSqOf A = ∑ j : n, ‖WithLp.toLp 2 (fun i : m ↦ A i j)‖ ^ 2 := by
  rw [frobNormSqOf_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2]

open scoped Matrix.Norms.L2Operator in
/-- **Strong left operator-Frobenius bound**: `‖A B‖_F ≤ ‖A‖_op ‖B‖_F` for any rectangular
matrices `A : Matrix m n 𝕜` and `B : Matrix n l 𝕜`. -/
theorem frobNormOf_mul_le_l2OpNorm_mul [DecidableEq n] [Fintype l]
    (A : Matrix m n 𝕜) (B : Matrix n l 𝕜) :
    frobNormOf (A * B) ≤ ‖A‖ * frobNormOf B := by
  rw [frobNormOf_def, frobNormOf_def, ← Real.sqrt_sq (norm_nonneg A),
    ← Real.sqrt_mul (sq_nonneg ‖A‖)]
  refine Real.sqrt_le_sqrt ?_
  rw [frobNormSqOf_eq_sum_col_sq (A * B), frobNormSqOf_eq_sum_col_sq B, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hcol :
      WithLp.toLp 2 (fun i : m ↦ (A * B) i k) =
        (EuclideanSpace.equiv m 𝕜).symm (A *ᵥ (WithLp.toLp 2 (fun j : n ↦ B j k))) := by
    ext i
    simp [Matrix.mul_apply, mulVec, dotProduct]
  rw [hcol]
  have hbound := A.l2_opNorm_mulVec (WithLp.toLp 2 (fun j : n ↦ B j k))
  calc
    ‖(EuclideanSpace.equiv m 𝕜).symm (A *ᵥ (WithLp.toLp 2 (fun j : n ↦ B j k)))‖ ^ 2
        ≤ (‖A‖ * ‖WithLp.toLp 2 (fun j : n ↦ B j k)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hbound 2
    _ = ‖A‖ ^ 2 * ‖WithLp.toLp 2 (fun j : n ↦ B j k)‖ ^ 2 := mul_pow ..

open scoped Matrix.Norms.L2Operator in
/-- **Strong right operator-Frobenius bound**: `‖A B‖_F ≤ ‖A‖_F ‖B‖_op` for any rectangular
matrices `A : Matrix m n 𝕜` and `B : Matrix n l 𝕜`. -/
theorem frobNormOf_mul_le_mul_l2OpNorm [DecidableEq l] [Fintype l]
    (A : Matrix m n 𝕜) (B : Matrix n l 𝕜) :
    frobNormOf (A * B) ≤ frobNormOf A * ‖B‖ := by
  classical
  calc
    frobNormOf (A * B) = frobNormOf (A * B)ᴴ := (frobNormOf_conjTranspose _).symm
    _ = frobNormOf (Bᴴ * Aᴴ) := by rw [conjTranspose_mul]
    _ ≤ ‖Bᴴ‖ * frobNormOf Aᴴ := frobNormOf_mul_le_l2OpNorm_mul Bᴴ Aᴴ
    _ = frobNormOf A * ‖B‖ := by rw [l2_opNorm_conjTranspose, frobNormOf_conjTranspose, mul_comm]

/-! ### Isometric and unitary invariance -/

/-- Left multiplication by a column-orthonormal matrix preserves `Matrix.frobNormSqOf`. -/
theorem frobNormSqOf_mul_eq_of_conjTranspose_mul_self [Fintype l] [DecidableEq m]
    {U : Matrix l m 𝕜} (hU : Uᴴ * U = 1) (A : Matrix m n 𝕜) :
    frobNormSqOf (U * A) = frobNormSqOf A := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobNormSqOf_eq_frobenius_norm_sq, frobNormSqOf_eq_frobenius_norm_sq,
    ← re_trace_conjTranspose_mul_self, ← re_trace_conjTranspose_mul_self, conjTranspose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U A, hU, Matrix.one_mul]

/-- Right multiplication by a row-orthonormal matrix preserves `Matrix.frobNormSqOf`. -/
theorem frobNormSqOf_mul_eq_of_mul_conjTranspose_self [Fintype l] [DecidableEq n]
    {V : Matrix n l 𝕜} (hV : V * Vᴴ = 1) (A : Matrix m n 𝕜) :
    frobNormSqOf (A * V) = frobNormSqOf A := by
  rw [← frobNormSqOf_conjTranspose (A * V), conjTranspose_mul,
    frobNormSqOf_mul_eq_of_conjTranspose_mul_self (by simpa [conjTranspose_conjTranspose] using hV),
    frobNormSqOf_conjTranspose]

/-- Left unitary invariance of `Matrix.frobNormSqOf`. -/
theorem frobNormSqOf_unitary_mul [DecidableEq m] (U : unitaryGroup m 𝕜) (A : Matrix m n 𝕜) :
    frobNormSqOf ((U : Matrix m m 𝕜) * A) = frobNormSqOf A :=
  frobNormSqOf_mul_eq_of_conjTranspose_mul_self
    (by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U.property) A

/-- **Left unitary invariance** of `Matrix.frobNormOf`. -/
theorem frobNormOf_unitary_mul [DecidableEq m] (U : unitaryGroup m 𝕜) (A : Matrix m n 𝕜) :
    frobNormOf ((U : Matrix m m 𝕜) * A) = frobNormOf A := by
  rw [frobNormOf_def, frobNormSqOf_unitary_mul, frobNormOf_def]

/-- Right unitary invariance of `Matrix.frobNormSqOf`. -/
theorem frobNormSqOf_mul_unitary [DecidableEq n] (A : Matrix m n 𝕜) (V : unitaryGroup n 𝕜) :
    frobNormSqOf (A * (V : Matrix n n 𝕜)) = frobNormSqOf A :=
  frobNormSqOf_mul_eq_of_mul_conjTranspose_self
    (by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp V.property) A

/-- **Right unitary invariance** of `Matrix.frobNormOf`. -/
theorem frobNormOf_mul_unitary [DecidableEq n] (A : Matrix m n 𝕜) (V : unitaryGroup n 𝕜) :
    frobNormOf (A * (V : Matrix n n 𝕜)) = frobNormOf A := by
  rw [frobNormOf_def, frobNormSqOf_mul_unitary, frobNormOf_def]

/-- **Unitary conjugation invariance** of `Matrix.frobNormOf`. -/
theorem frobNormOf_unitary_conj [DecidableEq n] (U : unitaryGroup n 𝕜) (A : Matrix n n 𝕜) :
    frobNormOf ((U : Matrix n n 𝕜) * A * (U : Matrix n n 𝕜)ᴴ) = frobNormOf A := by
  have hstar : (U : Matrix n n 𝕜)ᴴ = ((star U : unitaryGroup n 𝕜) : Matrix n n 𝕜) := rfl
  rw [hstar, frobNormOf_mul_unitary, frobNormOf_unitary_mul]

/-! ### Singular-value, eigenvalue, and operator-norm equivalence -/

/-- The squared Frobenius norm equals the sum of the squared singular values of
`Matrix.toEuclideanLin A`. -/
theorem frobNormSqOf_eq_sum_sq_singularValues [DecidableEq n] (A : Matrix m n 𝕜) :
    frobNormSqOf A =
      ∑ i : Fin (Fintype.card n),
        (toEuclideanLin A).singularValues i ^ 2 := by
  rw [← frobNormOf_sq, frobNormOf_eq_unitarilyInvariantSeminorm,
    LinearMap.sq_frobenius_apply_eq_sum_sq_singularValues]
  refine Finset.sum_equiv (Fin.castOrderIso finrank_euclideanSpace).toEquiv
    (fun _ ↦ by simp) (fun i _ ↦ by simp)

/-- For a Hermitian matrix, the squared Frobenius norm equals the sum of its squared eigenvalues. -/
theorem frobNormSqOf_eq_sum_sq_eigenvalues [DecidableEq n] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) :
    frobNormSqOf A = ∑ i : n, hA.eigenvalues i ^ 2 := by
  have hspec := hA.spectral_theorem
  have hdiag :
      frobNormSqOf A = frobNormSqOf (diagonal (RCLike.ofReal ∘ hA.eigenvalues : n → 𝕜)) := by
    conv_lhs => rw [hspec]
    change frobNormSqOf ((hA.eigenvectorUnitary : Matrix n n 𝕜) *
        diagonal (RCLike.ofReal ∘ hA.eigenvalues : n → 𝕜) *
        ((star hA.eigenvectorUnitary : unitaryGroup n 𝕜) : Matrix n n 𝕜)) = _
    rw [frobNormSqOf_mul_unitary, frobNormSqOf_unitary_mul]
  rw [hdiag, frobNormSqOf_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

open scoped Matrix.Norms.L2Operator in
/-- **Operator-norm lower bound**: the Euclidean operator norm is at most the Frobenius norm,
`‖A‖_op ≤ ‖A‖_F`. -/
theorem l2OpNorm_le_frobNormOf [DecidableEq n] (A : Matrix m n 𝕜) :
    ‖A‖ ≤ frobNormOf A := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (frobNormOf_nonneg A) fun x ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (frobNormOf_nonneg A) (norm_nonneg x)),
    mul_pow, frobNormOf_sq, frobNormSqOf_def]
  change ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2 ≤ _
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have htri : ‖(A *ᵥ x.ofLp) i‖ ≤ ∑ j : n, ‖A i j‖ * ‖x.ofLp j‖ := by
    rw [mulVec, dotProduct]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by rw [norm_mul])
  calc
    ‖(A *ᵥ x.ofLp) i‖ ^ 2 ≤ (∑ j : n, ‖A i j‖ * ‖x.ofLp j‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ ≤ (∑ j : n, ‖A i j‖ ^ 2) * (∑ j : n, ‖x.ofLp j‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖A i j‖) (fun j ↦ ‖x.ofLp j‖)

open scoped Matrix.Norms.L2Operator in
/-- **Rank-sharp Frobenius-to-operator bound**: `‖A‖_F ≤ √(rank A) ‖A‖_op` for any rectangular
matrix `A : Matrix m n 𝕜`. -/
theorem frobNormOf_le_sqrt_rank_mul_l2OpNorm [DecidableEq n] (A : Matrix m n 𝕜) :
    frobNormOf A ≤ Real.sqrt A.rank * ‖A‖ := by
  rw [frobNormOf_eq_unitarilyInvariantSeminorm,
    TauCeti.UnitarilyInvariantSeminorm.frobenius_apply_eq_sqrt_sum_sq_singularValues,
    ← Real.sqrt_sq (norm_nonneg A), ← Real.sqrt_mul (Nat.cast_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [Finsupp.sum, LinearMap.support_singularValues, ← rank_eq_finrank_range_toEuclideanLin]
  have hsing : ∀ i : ℕ, (toEuclideanLin A).singularValues i ≤ ‖A‖ := fun i ↦
    LinearMap.singularValues_le_of_norm_apply_le (A := toEuclideanLin A) (norm_nonneg A)
      (fun x ↦ A.l2_opNorm_mulVec x) i
  calc
    ∑ i ∈ Finset.range A.rank, (toEuclideanLin A).singularValues i ^ 2
        ≤ ∑ _i ∈ Finset.range A.rank, ‖A‖ ^ 2 :=
      Finset.sum_le_sum fun i _ ↦
        pow_le_pow_left₀ (LinearMap.singularValues_nonneg _ _) (hsing i) 2
    _ = (A.rank : ℝ) * ‖A‖ ^ 2 := by simp

end Matrix

end
