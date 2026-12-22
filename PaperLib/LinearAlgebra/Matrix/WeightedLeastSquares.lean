module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Weighted Matrix Least Squares without Rank Assumptions

This module develops the theory of real weighted matrix least squares
`min_G ∑ i, ∑ j, w i * (A j i - (G * B) j i) ^ 2` inside `namespace Matrix`, using the
Moore–Penrose pseudoinverse `Matrix.pinv` from `PaperLib.LinearAlgebra.Matrix.GeneralizedInverse`
so that every normal-equation, optimality, and minimum-norm result holds without any invertibility
or full-rank assumption on the regressor matrix `B` or the weighted Gram matrix.

## Main declarations

* `Matrix.weightedLeastSquaresObj`: weighted least-squares objective
  `∑ i : m, ∑ j : p, w i * (A j i - (G * B) j i) ^ 2`.
* `Matrix.weightedLeastSquaresGram`: weighted Gram matrix `B * Matrix.diagonal w * Bᵀ`.
* `Matrix.weightedLeastSquaresCross`: weighted cross-product matrix `A * Matrix.diagonal w * Bᵀ`.
* `Matrix.weightedLeastSquares`: closed-form pseudoinverse estimator
  `weightedLeastSquaresCross w A B * (weightedLeastSquaresGram w B).pinv`.
* `Matrix.weightedLeastSquaresGram_isHermitian`, `Matrix.weightedLeastSquaresGram_posSemidef`:
  symmetry and positive semidefiniteness of the weighted Gram matrix for nonnegative weights.
* `Matrix.mul_pinv_transpose_mul_self`: unconditional residual-vanishing normal identity
  `M * (Mᵀ * M).pinv * (Mᵀ * M) = M` (for the transposed companion
  `Matrix.transpose_mul_self_mul_pinv_mul_transpose`, see
  `PaperLib.NumericalAnalysis.LinearAlgebra.WeightedMinNorm`).
* `Matrix.weightedLeastSquares_mul_gram`: weighted normal equation
  `weightedLeastSquares w A B * weightedLeastSquaresGram w B = weightedLeastSquaresCross w A B`
  without rank assumptions.
* `Matrix.weightedLeastSquaresObj_eq_add`, `Matrix.isMinOn_weightedLeastSquares`,
  `Matrix.isMinOn_weightedLeastSquaresObj_iff`,
  `Matrix.isMinOn_weightedLeastSquaresObj_iff_entrywise`:
  Pythagorean objective decomposition, global optimality, and normal-equation characterizations.
* `Matrix.weightedLeastSquares_inner_sub_eq_zero`,
  `Matrix.norm_sq_eq_weightedLeastSquares_norm_sq_add`,
  `Matrix.norm_weightedLeastSquares_le_of_isMinOn`,
  `Matrix.norm_weightedLeastSquares_lt_of_isMinOn_of_ne`:
  Frobenius orthogonality and strict minimal Frobenius norm among all minimizers.
* `Matrix.weightedLeastSquares_eq_mul_inv`,
  `Matrix.unique_isMinOn_weightedLeastSquaresObj_of_isUnit`:
  specialization when the weighted Gram matrix is invertible.
* `Matrix.convexOn_weightedLeastSquaresObj`, `Matrix.continuous_weightedLeastSquaresObj`:
  global convexity (for nonnegative weights) and continuity of the objective.
* `Matrix.weightedLeastSquares_rank_deficient_fin_two_witness`,
  `Matrix.weightedLeastSquares_negative_weight_sharpness_witness`:
  concrete `Fin 2` rank-deficient and negative-weight sharpness witnesses.

## References

* Albert Alcalde, Giovanni Fantuzzi, *Data-driven discovery of polynomial ODEs with provably
  bounded solutions*, arXiv:2604.26933 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### 1. Weighted least-squares objective, Gram matrix, cross term, and estimator -/

section Objective

variable {p q m : Type*} [Fintype p] [Fintype q] [Fintype m]

/-- Weighted matrix least-squares objective
`∑ i : m, ∑ j : p, w i * (A j i - (G * B) j i) ^ 2`. -/
def weightedLeastSquaresObj (w : m → ℝ) (A : Matrix p m ℝ) (B : Matrix q m ℝ)
    (G : Matrix p q ℝ) : ℝ :=
  ∑ i : m, ∑ j : p, w i * (A j i - (G * B) j i) ^ 2

/-- Definitional expansion of `Matrix.weightedLeastSquaresObj`. -/
theorem weightedLeastSquaresObj_def (w : m → ℝ) (A : Matrix p m ℝ) (B : Matrix q m ℝ)
    (G : Matrix p q ℝ) :
    weightedLeastSquaresObj w A B G = ∑ i : m, ∑ j : p, w i * (A j i - (G * B) j i) ^ 2 := rfl

/-- With zero weights, the weighted least-squares objective vanishes identically. -/
@[simp, grind =]
theorem weightedLeastSquaresObj_zero (A : Matrix p m ℝ) (B : Matrix q m ℝ) (G : Matrix p q ℝ) :
    weightedLeastSquaresObj (0 : m → ℝ) A B G = 0 := by
  simp [weightedLeastSquaresObj_def]

/-- Evaluating the objective at an exact factorization `A = G * B` gives `0`. -/
@[simp]
theorem weightedLeastSquaresObj_self_mul (w : m → ℝ) (B : Matrix q m ℝ) (G : Matrix p q ℝ) :
    weightedLeastSquaresObj w (G * B) B G = 0 := by
  simp [weightedLeastSquaresObj_def]

/-- When `B = 0`, the weighted least-squares objective reduces to the weighted squared norm
of `A`. -/
@[simp]
theorem weightedLeastSquaresObj_zero_right (w : m → ℝ) (A : Matrix p m ℝ) (G : Matrix p q ℝ) :
    weightedLeastSquaresObj w A (0 : Matrix q m ℝ) G = ∑ i : m, ∑ j : p, w i * (A j i) ^ 2 := by
  simp [weightedLeastSquaresObj_def]

/-- Scaling the weight vector scales the weighted least-squares objective linearly. -/
theorem weightedLeastSquaresObj_smul_weights (c : ℝ) (w : m → ℝ) (A : Matrix p m ℝ)
    (B : Matrix q m ℝ) (G : Matrix p q ℝ) :
    weightedLeastSquaresObj (c • w) A B G = c * weightedLeastSquaresObj w A B G := by
  simp only [weightedLeastSquaresObj_def, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Adding two weight vectors adds their weighted least-squares objectives. -/
theorem weightedLeastSquaresObj_add_weights (w₁ w₂ : m → ℝ) (A : Matrix p m ℝ)
    (B : Matrix q m ℝ) (G : Matrix p q ℝ) :
    weightedLeastSquaresObj (w₁ + w₂) A B G =
      weightedLeastSquaresObj w₁ A B G + weightedLeastSquaresObj w₂ A B G := by
  simp only [weightedLeastSquaresObj_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- For nonnegative weights, the weighted least-squares objective is nonnegative. -/
theorem weightedLeastSquaresObj_nonneg {w : m → ℝ} (hw : ∀ i, 0 ≤ w i) (A : Matrix p m ℝ)
    (B : Matrix q m ℝ) (G : Matrix p q ℝ) :
    0 ≤ weightedLeastSquaresObj w A B G := by
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  exact mul_nonneg (hw i) (sq_nonneg _)

end Objective

section Gram

variable {q m : Type*} [Fintype m] [DecidableEq m]

/-- Weighted Gram matrix `B * Matrix.diagonal w * Bᵀ`. -/
def weightedLeastSquaresGram (w : m → ℝ) (B : Matrix q m ℝ) : Matrix q q ℝ :=
  B * Matrix.diagonal w * Bᵀ

/-- Definitional expansion of `Matrix.weightedLeastSquaresGram`. -/
theorem weightedLeastSquaresGram_def (w : m → ℝ) (B : Matrix q m ℝ) :
    weightedLeastSquaresGram w B = B * Matrix.diagonal w * Bᵀ := rfl

/-- Entry formula for `Matrix.weightedLeastSquaresGram`. -/
@[simp, grind =]
theorem weightedLeastSquaresGram_apply (w : m → ℝ) (B : Matrix q m ℝ) (i j : q) :
    weightedLeastSquaresGram w B i j = ∑ k : m, B i k * w k * B j k := by
  rw [weightedLeastSquaresGram_def, Matrix.mul_apply]
  simp only [mul_diagonal, transpose_apply]

/-- With zero weights, the weighted Gram matrix vanishes. -/
@[simp, grind =]
theorem weightedLeastSquaresGram_zero (B : Matrix q m ℝ) :
    weightedLeastSquaresGram (0 : m → ℝ) B = 0 := by
  simp [weightedLeastSquaresGram_def]

/-- When `B = 0`, the weighted Gram matrix vanishes. -/
@[simp, grind =]
theorem weightedLeastSquaresGram_zero_right (w : m → ℝ) :
    weightedLeastSquaresGram w (0 : Matrix q m ℝ) = 0 := by
  simp [weightedLeastSquaresGram_def]

/-- The weighted Gram matrix is symmetric. -/
@[simp]
theorem weightedLeastSquaresGram_transpose (w : m → ℝ) (B : Matrix q m ℝ) :
    (weightedLeastSquaresGram w B)ᵀ = weightedLeastSquaresGram w B := by
  rw [weightedLeastSquaresGram_def, transpose_mul, transpose_mul, transpose_transpose,
    diagonal_transpose, Matrix.mul_assoc]

/-- The weighted Gram matrix is Hermitian (symmetric over `ℝ`). -/
theorem weightedLeastSquaresGram_isHermitian (w : m → ℝ) (B : Matrix q m ℝ) :
    (weightedLeastSquaresGram w B).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  exact weightedLeastSquaresGram_transpose w B

/-- Scaling the weights scales the weighted Gram matrix linearly. -/
theorem weightedLeastSquaresGram_smul_weights (c : ℝ) (w : m → ℝ) (B : Matrix q m ℝ) :
    weightedLeastSquaresGram (c • w) B = c • weightedLeastSquaresGram w B := by
  ext i j
  simp only [weightedLeastSquaresGram_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Adding weight vectors adds the corresponding weighted Gram matrices. -/
theorem weightedLeastSquaresGram_add_weights (w₁ w₂ : m → ℝ) (B : Matrix q m ℝ) :
    weightedLeastSquaresGram (w₁ + w₂) B =
      weightedLeastSquaresGram w₁ B + weightedLeastSquaresGram w₂ B := by
  ext i j
  simp only [weightedLeastSquaresGram_apply, Pi.add_apply, Matrix.add_apply,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- For nonnegative weights `w`, `weightedLeastSquaresGram w B` is positive semidefinite. -/
@[simp]
theorem weightedLeastSquaresGram_posSemidef {w : m → ℝ} (hw : ∀ i, 0 ≤ w i) (B : Matrix q m ℝ) :
    (weightedLeastSquaresGram w B).PosSemidef := by
  refine ⟨weightedLeastSquaresGram_isHermitian w B, fun x ↦ ?_⟩
  have hsum :
      (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * weightedLeastSquaresGram w B i j * xj) =
        ∑ k : m, w k * (x.sum fun i xi ↦ B i k * xi) ^ 2 := by
    simp only [Finsupp.sum, star_trivial, weightedLeastSquaresGram_apply, Finset.mul_sum,
      Finset.sum_mul]
    have hswap1 :
        (∑ i ∈ x.support, ∑ j ∈ x.support, ∑ k : m, x i * (B i k * w k * B j k) * x j) =
          ∑ i ∈ x.support, ∑ k : m, ∑ j ∈ x.support, x i * (B i k * w k * B j k) * x j :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    rw [hswap1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw k) (sq_nonneg _)

/-- Square-root Gram factorization: for nonnegative weights `w`, writing `d i = Real.sqrt (w i)`
and `D = Matrix.diagonal d`, one has `(D * Bᵀ)ᵀ * (D * Bᵀ) = weightedLeastSquaresGram w B`. -/
theorem transpose_diagonal_sqrt_mul_self {w : m → ℝ} (hw : ∀ i, 0 ≤ w i) (B : Matrix q m ℝ) :
    (Matrix.diagonal (fun i ↦ Real.sqrt (w i)) * Bᵀ)ᵀ *
        (Matrix.diagonal (fun i ↦ Real.sqrt (w i)) * Bᵀ) =
      weightedLeastSquaresGram w B := by
  have hdiag :
      Matrix.diagonal (fun i ↦ Real.sqrt (w i)) * Matrix.diagonal (fun i ↦ Real.sqrt (w i)) =
        Matrix.diagonal w := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (hw i)
  rw [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Matrix.diagonal _), hdiag, ← Matrix.mul_assoc,
    weightedLeastSquaresGram_def]

end Gram

section Cross

variable {p q m : Type*} [Fintype m] [DecidableEq m]

/-- Weighted cross-product matrix `A * Matrix.diagonal w * Bᵀ`. -/
def weightedLeastSquaresCross (w : m → ℝ) (A : Matrix p m ℝ) (B : Matrix q m ℝ) :
    Matrix p q ℝ :=
  A * Matrix.diagonal w * Bᵀ

/-- Definitional expansion of `Matrix.weightedLeastSquaresCross`. -/
theorem weightedLeastSquaresCross_def (w : m → ℝ) (A : Matrix p m ℝ) (B : Matrix q m ℝ) :
    weightedLeastSquaresCross w A B = A * Matrix.diagonal w * Bᵀ := rfl

/-- Entry formula for `Matrix.weightedLeastSquaresCross`. -/
@[simp, grind =]
theorem weightedLeastSquaresCross_apply (w : m → ℝ) (A : Matrix p m ℝ) (B : Matrix q m ℝ)
    (i : p) (j : q) :
    weightedLeastSquaresCross w A B i j = ∑ k : m, A i k * w k * B j k := by
  rw [weightedLeastSquaresCross_def, Matrix.mul_apply]
  simp only [mul_diagonal, transpose_apply]

/-- With zero weights, the weighted cross-product matrix vanishes. -/
@[simp, grind =]
theorem weightedLeastSquaresCross_zero (A : Matrix p m ℝ) (B : Matrix q m ℝ) :
    weightedLeastSquaresCross (0 : m → ℝ) A B = 0 := by
  simp [weightedLeastSquaresCross_def]

/-- When `A = 0`, the weighted cross-product matrix vanishes. -/
@[simp, grind =]
theorem weightedLeastSquaresCross_zero_left (w : m → ℝ) (B : Matrix q m ℝ) :
    weightedLeastSquaresCross w (0 : Matrix p m ℝ) B = 0 := by
  simp [weightedLeastSquaresCross_def]

/-- When `B = 0`, the weighted cross-product matrix vanishes. -/
@[simp, grind =]
theorem weightedLeastSquaresCross_zero_right (w : m → ℝ) (A : Matrix p m ℝ) :
    weightedLeastSquaresCross w A (0 : Matrix q m ℝ) = 0 := by
  simp [weightedLeastSquaresCross_def]

/-- Transposing `weightedLeastSquaresCross w A B` exchanges `A` and `B`. -/
@[simp]
theorem weightedLeastSquaresCross_transpose (w : m → ℝ) (A : Matrix p m ℝ) (B : Matrix q m ℝ) :
    (weightedLeastSquaresCross w A B)ᵀ = weightedLeastSquaresCross w B A := by
  rw [weightedLeastSquaresCross_def, transpose_mul, transpose_mul, transpose_transpose,
    diagonal_transpose, ← Matrix.mul_assoc, weightedLeastSquaresCross_def]

/-- Scaling the weights scales the weighted cross-product matrix linearly. -/
theorem weightedLeastSquaresCross_smul_weights (c : ℝ) (w : m → ℝ) (A : Matrix p m ℝ)
    (B : Matrix q m ℝ) :
    weightedLeastSquaresCross (c • w) A B = c • weightedLeastSquaresCross w A B := by
  ext i j
  simp only [weightedLeastSquaresCross_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Adding weight vectors adds the corresponding weighted cross-product matrices. -/
theorem weightedLeastSquaresCross_add_weights (w₁ w₂ : m → ℝ) (A : Matrix p m ℝ)
    (B : Matrix q m ℝ) :
    weightedLeastSquaresCross (w₁ + w₂) A B =
      weightedLeastSquaresCross w₁ A B + weightedLeastSquaresCross w₂ A B := by
  ext i j
  simp only [weightedLeastSquaresCross_apply, Pi.add_apply, Matrix.add_apply,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

end Cross

section CrossSelf

variable {q m : Type*} [Fintype m] [DecidableEq m]

/-- Taking `A = B` in `weightedLeastSquaresCross` yields `weightedLeastSquaresGram`. -/
theorem weightedLeastSquaresCross_self (w : m → ℝ) (B : Matrix q m ℝ) :
    weightedLeastSquaresCross w B B = weightedLeastSquaresGram w B := rfl

end CrossSelf

section CrossSub

variable {p q m : Type*} [Fintype q] [Fintype m] [DecidableEq m]

/-- Residual cross-product identity:
`(A - G * B) * Matrix.diagonal w * Bᵀ =`
`weightedLeastSquaresCross w A B - G * weightedLeastSquaresGram w B`. -/
theorem sub_mul_diagonal_mul_transpose (w : m → ℝ) (A : Matrix p m ℝ) (B : Matrix q m ℝ)
    (G : Matrix p q ℝ) :
    (A - G * B) * Matrix.diagonal w * Bᵀ =
      weightedLeastSquaresCross w A B - G * weightedLeastSquaresGram w B := by
  rw [Matrix.sub_mul, Matrix.sub_mul, weightedLeastSquaresCross_def, weightedLeastSquaresGram_def,
    Matrix.mul_assoc G B, Matrix.mul_assoc G (B * Matrix.diagonal w) Bᵀ]

end CrossSub

section Estimator

variable {p q m : Type*} [Fintype q] [Fintype m] [DecidableEq m]

/-- Canonical closed-form weighted least-squares estimator
`weightedLeastSquaresCross w A B * (weightedLeastSquaresGram w B).pinv`. -/
noncomputable def weightedLeastSquares (w : m → ℝ) (A : Matrix p m ℝ) (B : Matrix q m ℝ) :
    Matrix p q ℝ :=
  weightedLeastSquaresCross w A B * (weightedLeastSquaresGram w B).pinv

/-- Definitional expansion of `Matrix.weightedLeastSquares`. -/
theorem weightedLeastSquares_def (w : m → ℝ) (A : Matrix p m ℝ) (B : Matrix q m ℝ) :
    weightedLeastSquares w A B =
      weightedLeastSquaresCross w A B * (weightedLeastSquaresGram w B).pinv := rfl

/-- With zero weights, the weighted least-squares estimator is `0`. -/
@[simp, grind =]
theorem weightedLeastSquares_zero (A : Matrix p m ℝ) (B : Matrix q m ℝ) :
    weightedLeastSquares (0 : m → ℝ) A B = 0 := by
  simp [weightedLeastSquares_def]

/-- When `A = 0`, the weighted least-squares estimator is `0`. -/
@[simp, grind =]
theorem weightedLeastSquares_zero_left (w : m → ℝ) (B : Matrix q m ℝ) :
    weightedLeastSquares w (0 : Matrix p m ℝ) B = 0 := by
  simp [weightedLeastSquares_def]

/-- When `B = 0`, the weighted least-squares estimator is `0`. -/
@[simp, grind =]
theorem weightedLeastSquares_zero_right (w : m → ℝ) (A : Matrix p m ℝ) :
    weightedLeastSquares w A (0 : Matrix q m ℝ) = 0 := by
  simp [weightedLeastSquares_def]

end Estimator

/-! ### 2. Weighted normal equations, Pythagorean decomposition, optimality, and minimal norm -/

section NormalIdentities

variable {q m : Type*} [Fintype q] [Fintype m]

/-- Unconditional normal projection identity for any real matrix `M : Matrix m q ℝ`:
`M * (Mᵀ * M).pinv * (Mᵀ * M) = M`. -/
theorem mul_pinv_transpose_mul_self (M : Matrix m q ℝ) :
    M * (Mᵀ * M).pinv * (Mᵀ * M) = M := by
  let S : Matrix q q ℝ := Mᵀ * M
  let R : Matrix m q ℝ := M - M * S.pinv * S
  have hS_pinv_herm : (S.pinv * S).IsHermitian := isHermitian_pinv_mul S
  have hS_pinv_tr : (S.pinv * S)ᵀ = S.pinv * S := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hS_pinv_herm.eq
  have hRt : Rᵀ = Mᵀ - S.pinv * S * Mᵀ := by
    dsimp only [R]
    rw [transpose_sub, Matrix.mul_assoc M S.pinv S, transpose_mul, hS_pinv_tr]
  have hRtR : Rᵀ * R = 0 := by
    dsimp only [R]
    rw [hRt, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    have h1 : Mᵀ * (M * S.pinv * S) = S := by
      calc Mᵀ * (M * S.pinv * S)
          = (Mᵀ * M) * S.pinv * S := by simp only [Matrix.mul_assoc]
        _ = S * S.pinv * S := rfl
        _ = S := mul_pinv_mul_self S
    have h2 : S.pinv * S * Mᵀ * (M * S.pinv * S) = S.pinv * S * S := by
      calc S.pinv * S * Mᵀ * (M * S.pinv * S)
          = S.pinv * S * ((Mᵀ * M) * S.pinv * S) := by simp only [Matrix.mul_assoc]
        _ = S.pinv * S * (S * S.pinv * S) := rfl
        _ = S.pinv * S * S := by rw [mul_pinv_mul_self S]
    have h3 : S.pinv * S * Mᵀ * M = S.pinv * S * S := by
      rw [Matrix.mul_assoc (S.pinv * S) Mᵀ M]
    rw [h1, h2, h3]
    change S - S - (S.pinv * S * S - S.pinv * S * S) = 0
    simp only [sub_self]
  have hRhR : Rᴴ * R = 0 := by
    rwa [conjTranspose_eq_transpose_of_trivial]
  have hR0 : R = 0 := conjTranspose_mul_self_eq_zero.mp hRhR
  exact (sub_eq_zero.mp hR0).symm

end NormalIdentities

section NormalEquation

variable {p q m : Type*} [Fintype q] [Fintype m] [DecidableEq m]

/-- **Weighted normal equation without rank assumptions.** For any nonnegative weights `w`
and arbitrary matrices `A` and `B`,
`weightedLeastSquares w A B * weightedLeastSquaresGram w B = weightedLeastSquaresCross w A B`. -/
theorem weightedLeastSquares_mul_gram {w : m → ℝ} (hw : ∀ i, 0 ≤ w i) (A : Matrix p m ℝ)
    (B : Matrix q m ℝ) :
    weightedLeastSquares w A B * weightedLeastSquaresGram w B =
      weightedLeastSquaresCross w A B := by
  let d : m → ℝ := fun i ↦ Real.sqrt (w i)
  let D : Matrix m m ℝ := Matrix.diagonal d
  let M : Matrix m q ℝ := D * Bᵀ
  have hDD : D * D = Matrix.diagonal w := by
    dsimp only [D, d]
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (hw i)
  have hGram : Mᵀ * M = weightedLeastSquaresGram w B :=
    transpose_diagonal_sqrt_mul_self hw B
  have hCross : A * D * M = weightedLeastSquaresCross w A B := by
    calc A * D * M = A * (D * D) * Bᵀ := by simp only [M, Matrix.mul_assoc]
      _ = weightedLeastSquaresCross w A B := by rw [hDD, weightedLeastSquaresCross_def]
  calc weightedLeastSquares w A B * weightedLeastSquaresGram w B
      = (A * D * M) * (Mᵀ * M).pinv * (Mᵀ * M) := by
          rw [weightedLeastSquares_def, hCross, hGram]
    _ = A * D * (M * (Mᵀ * M).pinv * (Mᵀ * M)) := by simp only [Matrix.mul_assoc]
    _ = A * D * M := by rw [mul_pinv_transpose_mul_self M]
    _ = weightedLeastSquaresCross w A B := hCross

end NormalEquation

section Optimality

variable {p q m : Type*} [Fintype p] [Fintype q] [Fintype m] [DecidableEq m]

/-- General Pythagorean objective identity around any solution `G₀` of the weighted normal
equation `G₀ * weightedLeastSquaresGram w B = weightedLeastSquaresCross w A B`. -/
theorem weightedLeastSquaresObj_eq_add_of_mul_gram {w : m → ℝ} {A : Matrix p m ℝ}
    {B : Matrix q m ℝ} {G₀ : Matrix p q ℝ}
    (hG₀ : G₀ * weightedLeastSquaresGram w B = weightedLeastSquaresCross w A B)
    (G : Matrix p q ℝ) :
    weightedLeastSquaresObj w A B G =
      weightedLeastSquaresObj w A B G₀ + ∑ i : m, ∑ j : p, w i * ((G - G₀) * B) j i ^ 2 := by
  have hcross_mat : (A - G₀ * B) * Matrix.diagonal w * Bᵀ = 0 := by
    rw [sub_mul_diagonal_mul_transpose, hG₀, sub_self]
  have hcross_sum :
      ∑ i : m, ∑ j : p, w i * (A j i - (G₀ * B) j i) * ((G - G₀) * B) j i = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hinner :
        (∑ i : m, w i * (A j i - (G₀ * B) j i) * ((G - G₀) * B) j i) =
          ∑ k : q, (G - G₀) j k * ((A - G₀ * B) * Matrix.diagonal w * Bᵀ) j k := by
      conv_rhs =>
        arg 2
        ext k
        rw [Matrix.mul_apply]
        simp only [mul_diagonal, transpose_apply, Matrix.sub_apply]
      simp only [Matrix.mul_apply, Matrix.sub_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hinner, hcross_mat]
    simp
  have hpoint (i : m) (j : p) :
      w i * (A j i - (G * B) j i) ^ 2 =
        w i * (A j i - (G₀ * B) j i) ^ 2 + w i * ((G - G₀) * B) j i ^ 2 -
          2 * (w i * (A j i - (G₀ * B) j i) * ((G - G₀) * B) j i) := by
    have hdiff : A j i - (G * B) j i = (A j i - (G₀ * B) j i) - ((G - G₀) * B) j i := by
      rw [Matrix.sub_mul, Matrix.sub_apply]
      ring
    rw [hdiff]
    ring
  simp only [weightedLeastSquaresObj_def, hpoint, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hcross_sum, mul_zero, sub_zero]

/-- **Pythagorean objective decomposition.** For nonnegative weights `w` and every `G`,
`weightedLeastSquaresObj w A B G` equals the minimum objective at `weightedLeastSquares w A B`
plus the weighted squared residual norm of `(G - weightedLeastSquares w A B) * B`. -/
theorem weightedLeastSquaresObj_eq_add {w : m → ℝ} (hw : ∀ i, 0 ≤ w i) (A : Matrix p m ℝ)
    (B : Matrix q m ℝ) (G : Matrix p q ℝ) :
    weightedLeastSquaresObj w A B G =
      weightedLeastSquaresObj w A B (weightedLeastSquares w A B) +
        ∑ i : m, ∑ j : p, w i * ((G - weightedLeastSquares w A B) * B) j i ^ 2 :=
  weightedLeastSquaresObj_eq_add_of_mul_gram (weightedLeastSquares_mul_gram hw A B) G

/-- For nonnegative weights `w`, `weightedLeastSquares w A B` attains an objective value at
least as small as any `G : Matrix p q ℝ`. -/
theorem weightedLeastSquaresObj_le {w : m → ℝ} (hw : ∀ i, 0 ≤ w i) (A : Matrix p m ℝ)
    (B : Matrix q m ℝ) (G : Matrix p q ℝ) :
    weightedLeastSquaresObj w A B (weightedLeastSquares w A B) ≤
      weightedLeastSquaresObj w A B G := by
  rw [weightedLeastSquaresObj_eq_add hw A B G]
  refine le_add_of_nonneg_right ?_
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw i) (sq_nonneg _)

/-- **Global optimality.** For nonnegative weights `w`, `weightedLeastSquares w A B` minimizes
`weightedLeastSquaresObj w A B` on all of `Matrix p q ℝ`. -/
theorem isMinOn_weightedLeastSquares {w : m → ℝ} (hw : ∀ i, 0 ≤ w i) (A : Matrix p m ℝ)
    (B : Matrix q m ℝ) :
    IsMinOn (weightedLeastSquaresObj w A B) Set.univ (weightedLeastSquares w A B) := by
  rw [isMinOn_univ_iff]
  exact weightedLeastSquaresObj_le hw A B

end Optimality

section NormalEquiv

variable {p q m : Type*} [Fintype q] [Fintype m] [DecidableEq m]

/-- Equivalence between the weighted normal equation and entrywise vanishing of the weighted
fit difference `w i * ((G - weightedLeastSquares w A B) * B) j i = 0`. -/
theorem mul_weightedLeastSquaresGram_eq_cross_iff {w : m → ℝ} (hw : ∀ i, 0 ≤ w i)
    (A : Matrix p m ℝ) (B : Matrix q m ℝ) (G : Matrix p q ℝ) :
    G * weightedLeastSquaresGram w B = weightedLeastSquaresCross w A B ↔
      ∀ (i : m) (j : p), w i * ((G - weightedLeastSquares w A B) * B) j i = 0 := by
  let G₀ := weightedLeastSquares w A B
  have hnorm : G₀ * weightedLeastSquaresGram w B = weightedLeastSquaresCross w A B :=
    weightedLeastSquares_mul_gram hw A B
  have hsub_eq :
      G * weightedLeastSquaresGram w B = weightedLeastSquaresCross w A B ↔
        (G - G₀) * weightedLeastSquaresGram w B = 0 := by
    rw [Matrix.sub_mul, hnorm, sub_eq_zero]
  rw [hsub_eq]
  refine ⟨fun hΔ i j ↦ ?_, fun hzero ↦ ?_⟩
  · have hquad : ((G - G₀) * B) * Matrix.diagonal w * ((G - G₀) * B)ᵀ = 0 := by
      calc ((G - G₀) * B) * Matrix.diagonal w * ((G - G₀) * B)ᵀ
          = (G - G₀) * (B * Matrix.diagonal w * Bᵀ) * (G - G₀)ᵀ := by
              rw [transpose_mul]
              simp only [Matrix.mul_assoc]
        _ = ((G - G₀) * weightedLeastSquaresGram w B) * (G - G₀)ᵀ := rfl
        _ = 0 := by rw [hΔ, Matrix.zero_mul]
    have hdiag :
        (((G - G₀) * B) * Matrix.diagonal w * ((G - G₀) * B)ᵀ) j j =
          ∑ k : m, w k * ((G - G₀) * B) j k ^ 2 := by
      rw [Matrix.mul_apply]
      simp only [mul_diagonal, transpose_apply]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hsum0 : ∑ k : m, w k * ((G - G₀) * B) j k ^ 2 = 0 := by
      rw [← hdiag, hquad, Matrix.zero_apply]
    have hterm0 : w i * ((G - G₀) * B) j i ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_nonneg (hw k) (sq_nonneg _)).mp hsum0 i
        (Finset.mem_univ i)
    have hsq0 : (w i * ((G - G₀) * B) j i) ^ 2 = 0 := by
      calc (w i * ((G - G₀) * B) j i) ^ 2
          = w i * (w i * ((G - G₀) * B) j i ^ 2) := by ring
        _ = 0 := by rw [hterm0, mul_zero]
    exact sq_eq_zero_iff.mp hsq0
  · ext j k
    have hmul :
        ((G - G₀) * weightedLeastSquaresGram w B) j k =
          ∑ i : m, (w i * ((G - G₀) * B) j i) * B k i := by
      calc ((G - G₀) * weightedLeastSquaresGram w B) j k
          = (((G - G₀) * B) * Matrix.diagonal w * Bᵀ) j k := by
              rw [weightedLeastSquaresGram_def]
              simp only [Matrix.mul_assoc]
        _ = ∑ i : m, (w i * ((G - G₀) * B) j i) * B k i := by
              rw [Matrix.mul_apply]
              simp only [mul_diagonal, transpose_apply]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hmul]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hzero i j, zero_mul]

end NormalEquiv

section OptimalityIff

variable {p q m : Type*} [Fintype p] [Fintype q] [Fintype m] [DecidableEq m]

/-- **Normal-equation characterization of global minimizers.** For nonnegative weights `w`,
`G` minimizes `weightedLeastSquaresObj w A B` on `Set.univ` if and only if `G` solves the
weighted normal equation `G * weightedLeastSquaresGram w B = weightedLeastSquaresCross w A B`. -/
theorem isMinOn_weightedLeastSquaresObj_iff {w : m → ℝ} (hw : ∀ i, 0 ≤ w i)
    (A : Matrix p m ℝ) (B : Matrix q m ℝ) (G : Matrix p q ℝ) :
    IsMinOn (weightedLeastSquaresObj w A B) Set.univ G ↔
      G * weightedLeastSquaresGram w B = weightedLeastSquaresCross w A B := by
  rw [mul_weightedLeastSquaresGram_eq_cross_iff hw A B G, isMinOn_univ_iff]
  refine ⟨fun hmin i j ↦ ?_, fun hzero G' ↦ ?_⟩
  · have hle := hmin (weightedLeastSquares w A B)
    rw [weightedLeastSquaresObj_eq_add hw A B G] at hle
    have hsum_nonneg :
        0 ≤ ∑ k : m, ∑ l : p, w k * ((G - weightedLeastSquares w A B) * B) l k ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦ mul_nonneg (hw k) (sq_nonneg _)
    have hsum0 :
        ∑ k : m, ∑ l : p, w k * ((G - weightedLeastSquares w A B) * B) l k ^ 2 = 0 :=
      le_antisymm (by linarith) hsum_nonneg
    have hrow0 : ∑ l : p, w i * ((G - weightedLeastSquares w A B) * B) l i ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        Finset.sum_nonneg fun l _ ↦ mul_nonneg (hw k) (sq_nonneg _)).mp hsum0 i
        (Finset.mem_univ i)
    have hterm0 : w i * ((G - weightedLeastSquares w A B) * B) j i ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ mul_nonneg (hw i) (sq_nonneg _)).mp hrow0 j
        (Finset.mem_univ j)
    have hsq0 : (w i * ((G - weightedLeastSquares w A B) * B) j i) ^ 2 = 0 := by
      calc (w i * ((G - weightedLeastSquares w A B) * B) j i) ^ 2
          = w i * (w i * ((G - weightedLeastSquares w A B) * B) j i ^ 2) := by ring
        _ = 0 := by rw [hterm0, mul_zero]
    exact sq_eq_zero_iff.mp hsq0
  · have hobjG :
        weightedLeastSquaresObj w A B G =
          weightedLeastSquaresObj w A B (weightedLeastSquares w A B) := by
      rw [weightedLeastSquaresObj_eq_add hw A B G]
      have hsum0 :
          ∑ i : m, ∑ j : p, w i * ((G - weightedLeastSquares w A B) * B) j i ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
          have hsq :
              w i * ((G - weightedLeastSquares w A B) * B) j i ^ 2 =
                (w i * ((G - weightedLeastSquares w A B) * B) j i) *
                  ((G - weightedLeastSquares w A B) * B) j i := by ring
          rw [hsq, hzero i j, zero_mul]
      rw [hsum0, add_zero]
    rw [hobjG]
    exact weightedLeastSquaresObj_le hw A B G'

/-- **Entrywise characterization of global minimizers.** For nonnegative weights `w`, `G`
minimizes `weightedLeastSquaresObj w A B` on `Set.univ` if and only if
`w i * ((G - weightedLeastSquares w A B) * B) j i = 0` for all `i : m` and `j : p`. -/
theorem isMinOn_weightedLeastSquaresObj_iff_entrywise {w : m → ℝ} (hw : ∀ i, 0 ≤ w i)
    (A : Matrix p m ℝ) (B : Matrix q m ℝ) (G : Matrix p q ℝ) :
    IsMinOn (weightedLeastSquaresObj w A B) Set.univ G ↔
      ∀ (i : m) (j : p), w i * ((G - weightedLeastSquares w A B) * B) j i = 0 :=
  (isMinOn_weightedLeastSquaresObj_iff hw A B G).trans
    (mul_weightedLeastSquaresGram_eq_cross_iff hw A B G)

end OptimalityIff

section FrobeniusMinNorm

open scoped Matrix.Norms.Frobenius InnerProductSpace

variable {p q m : Type*} [Fintype p] [Fintype q] [Fintype m] [DecidableEq m]

/-- Frobenius orthogonality of `weightedLeastSquares w A B` to any residual difference `G - G_*`
satisfying `(G - G_*) * weightedLeastSquaresGram w B = 0`. -/
theorem weightedLeastSquares_inner_sub_eq_zero_of_sub_mul_gram {w : m → ℝ} {A : Matrix p m ℝ}
    {B : Matrix q m ℝ} {G : Matrix p q ℝ}
    (hG : (G - weightedLeastSquares w A B) * weightedLeastSquaresGram w B = 0) :
    ⟪weightedLeastSquares w A B, G - weightedLeastSquares w A B⟫_ℝ = 0 := by
  let S := weightedLeastSquaresGram w B
  let X := weightedLeastSquaresCross w A B
  let G₀ := weightedLeastSquares w A B
  have hS_mul_pinv : (S * S.pinv)ᵀ = S * S.pinv := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using (isHermitian_mul_pinv S).eq
  have hpinv_tr : S.pinvᵀ = S * S.pinv * S.pinvᵀ := by
    calc S.pinvᵀ = (S.pinv * (S * S.pinv))ᵀ := by
          rw [← Matrix.mul_assoc, pinv_mul_self_mul_pinv S]
      _ = (S * S.pinv)ᵀ * S.pinvᵀ := transpose_mul S.pinv (S * S.pinv)
      _ = S * S.pinv * S.pinvᵀ := by rw [hS_mul_pinv]
  have horth_mat : (G - G₀) * G₀ᵀ = 0 := by
    calc (G - G₀) * G₀ᵀ
        = (G - G₀) * (X * S.pinv)ᵀ := rfl
      _ = (G - G₀) * (S.pinvᵀ * Xᵀ) := by rw [transpose_mul]
      _ = ((G - G₀) * S) * (S.pinv * S.pinvᵀ * Xᵀ) := by
          conv_lhs => rw [hpinv_tr]
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hG, Matrix.zero_mul]
  rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
    trace_mul_comm]
  change ((G - G₀) * G₀ᵀ).trace = 0
  rw [horth_mat, trace_zero]

/-- Frobenius orthogonality of `weightedLeastSquares w A B` to `G - weightedLeastSquares w A B`
for any global minimizer `G` when weights are nonnegative. -/
theorem weightedLeastSquares_inner_sub_eq_zero {w : m → ℝ} (hw : ∀ i, 0 ≤ w i)
    {A : Matrix p m ℝ} {B : Matrix q m ℝ} {G : Matrix p q ℝ}
    (hG : IsMinOn (weightedLeastSquaresObj w A B) Set.univ G) :
    ⟪weightedLeastSquares w A B, G - weightedLeastSquares w A B⟫_ℝ = 0 := by
  refine weightedLeastSquares_inner_sub_eq_zero_of_sub_mul_gram ?_
  rw [Matrix.sub_mul, (isMinOn_weightedLeastSquaresObj_iff hw A B G).mp hG,
    weightedLeastSquares_mul_gram hw A B, sub_self]

/-- **Pythagorean Frobenius norm identity for minimizers.** For nonnegative weights `w` and any
global minimizer `G`,
`‖G‖ ^ 2 = ‖weightedLeastSquares w A B‖ ^ 2 + ‖G - weightedLeastSquares w A B‖ ^ 2`. -/
theorem norm_sq_eq_weightedLeastSquares_norm_sq_add {w : m → ℝ} (hw : ∀ i, 0 ≤ w i)
    {A : Matrix p m ℝ} {B : Matrix q m ℝ} {G : Matrix p q ℝ}
    (hG : IsMinOn (weightedLeastSquaresObj w A B) Set.univ G) :
    ‖G‖ ^ 2 =
      ‖weightedLeastSquares w A B‖ ^ 2 + ‖G - weightedLeastSquares w A B‖ ^ 2 := by
  have hsum : weightedLeastSquares w A B + (G - weightedLeastSquares w A B) = G :=
    add_sub_cancel _ _
  calc ‖G‖ ^ 2
      = ‖weightedLeastSquares w A B + (G - weightedLeastSquares w A B)‖ ^ 2 := by rw [hsum]
    _ = ‖weightedLeastSquares w A B‖ ^ 2 +
          2 * ⟪weightedLeastSquares w A B, G - weightedLeastSquares w A B⟫_ℝ +
          ‖G - weightedLeastSquares w A B‖ ^ 2 :=
        norm_add_sq_real _ _
    _ = ‖weightedLeastSquares w A B‖ ^ 2 + ‖G - weightedLeastSquares w A B‖ ^ 2 := by
        rw [weightedLeastSquares_inner_sub_eq_zero hw hG, mul_zero, add_zero]

/-- **Minimal Frobenius norm property.** For nonnegative weights `w`, `weightedLeastSquares w A B`
has minimal Frobenius norm among all global minimizers of `weightedLeastSquaresObj w A B`. -/
theorem norm_weightedLeastSquares_le_of_isMinOn {w : m → ℝ} (hw : ∀ i, 0 ≤ w i)
    {A : Matrix p m ℝ} {B : Matrix q m ℝ} {G : Matrix p q ℝ}
    (hG : IsMinOn (weightedLeastSquaresObj w A B) Set.univ G) :
    ‖weightedLeastSquares w A B‖ ≤ ‖G‖ := by
  have hsq : ‖weightedLeastSquares w A B‖ ^ 2 ≤ ‖G‖ ^ 2 := by
    rw [norm_sq_eq_weightedLeastSquares_norm_sq_add hw hG]
    exact le_add_of_nonneg_right (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- **Strict minimal Frobenius norm.** For nonnegative weights `w`, any global minimizer `G`
distinct from `weightedLeastSquares w A B` has strictly larger Frobenius norm. -/
theorem norm_weightedLeastSquares_lt_of_isMinOn_of_ne {w : m → ℝ} (hw : ∀ i, 0 ≤ w i)
    {A : Matrix p m ℝ} {B : Matrix q m ℝ} {G : Matrix p q ℝ}
    (hG : IsMinOn (weightedLeastSquaresObj w A B) Set.univ G)
    (hne : G ≠ weightedLeastSquares w A B) :
    ‖weightedLeastSquares w A B‖ < ‖G‖ := by
  have hpos : 0 < ‖G - weightedLeastSquares w A B‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hsq : ‖weightedLeastSquares w A B‖ ^ 2 < ‖G‖ ^ 2 := by
    rw [norm_sq_eq_weightedLeastSquares_norm_sq_add hw hG]
    exact lt_add_of_pos_right _ hpos
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Uniqueness of the minimum-Frobenius-norm minimizer: if a global minimizer `G` satisfies
`‖G‖ ≤ ‖weightedLeastSquares w A B‖`, then `G = weightedLeastSquares w A B`. -/
theorem eq_weightedLeastSquares_of_isMinOn_of_norm_le {w : m → ℝ} (hw : ∀ i, 0 ≤ w i)
    {A : Matrix p m ℝ} {B : Matrix q m ℝ} {G : Matrix p q ℝ}
    (hG : IsMinOn (weightedLeastSquaresObj w A B) Set.univ G)
    (hle : ‖G‖ ≤ ‖weightedLeastSquares w A B‖) :
    G = weightedLeastSquares w A B := by
  by_contra hne
  exact not_lt_of_ge hle (norm_weightedLeastSquares_lt_of_isMinOn_of_ne hw hG hne)

end FrobeniusMinNorm

section Nonsingular

variable {p q m : Type*} [Fintype q] [Fintype m] [DecidableEq m] [DecidableEq q]

/-- **Nonsingular weighted least-squares formula.** When the weighted Gram matrix
`weightedLeastSquaresGram w B` is invertible, `weightedLeastSquares w A B` equals
`weightedLeastSquaresCross w A B * (weightedLeastSquaresGram w B)⁻¹`. -/
theorem weightedLeastSquares_eq_mul_inv (w : m → ℝ) (A : Matrix p m ℝ) (B : Matrix q m ℝ)
    (hS : IsUnit (weightedLeastSquaresGram w B)) :
    weightedLeastSquares w A B =
      weightedLeastSquaresCross w A B * (weightedLeastSquaresGram w B)⁻¹ := by
  rw [weightedLeastSquares_def, IsUnit.pinv_eq_inv hS]

/-- **Unique minimizer under invertible Gram matrix.** When weights are nonnegative and
`weightedLeastSquaresGram w B` is invertible, `G` minimizes `weightedLeastSquaresObj w A B` on
`Set.univ` if and only if `G = weightedLeastSquares w A B`. -/
theorem unique_isMinOn_weightedLeastSquaresObj_of_isUnit [Fintype p] {w : m → ℝ}
    (hw : ∀ i, 0 ≤ w i) (A : Matrix p m ℝ) (B : Matrix q m ℝ)
    (hS : IsUnit (weightedLeastSquaresGram w B)) (G : Matrix p q ℝ) :
    IsMinOn (weightedLeastSquaresObj w A B) Set.univ G ↔ G = weightedLeastSquares w A B := by
  rw [isMinOn_weightedLeastSquaresObj_iff hw A B G]
  refine ⟨fun hG ↦ ?_, fun hG ↦ ?_⟩
  · have hdet : IsUnit (weightedLeastSquaresGram w B).det := (isUnit_iff_isUnit_det _).mp hS
    calc G = G * 1 := (Matrix.mul_one G).symm
      _ = G * (weightedLeastSquaresGram w B * (weightedLeastSquaresGram w B)⁻¹) := by
            rw [mul_nonsing_inv _ hdet]
      _ = (G * weightedLeastSquaresGram w B) * (weightedLeastSquaresGram w B)⁻¹ := by
            rw [Matrix.mul_assoc]
      _ = weightedLeastSquaresCross w A B * (weightedLeastSquaresGram w B)⁻¹ := by rw [hG]
      _ = weightedLeastSquares w A B := (weightedLeastSquares_eq_mul_inv w A B hS).symm
  · rw [hG, weightedLeastSquares_mul_gram hw A B]

/-- Existence and uniqueness of the global minimizer when weights are nonnegative and the
weighted Gram matrix is invertible. -/
theorem existsUnique_isMinOn_weightedLeastSquaresObj_of_isUnit [Fintype p] {w : m → ℝ}
    (hw : ∀ i, 0 ≤ w i) (A : Matrix p m ℝ) (B : Matrix q m ℝ)
    (hS : IsUnit (weightedLeastSquaresGram w B)) :
    ∃! G : Matrix p q ℝ, IsMinOn (weightedLeastSquaresObj w A B) Set.univ G :=
  ⟨weightedLeastSquares w A B, isMinOn_weightedLeastSquares hw A B,
    fun G hG ↦ (unique_isMinOn_weightedLeastSquaresObj_of_isUnit hw A B hS G).mp hG⟩

end Nonsingular

/-! ### 3. Convexity and continuity of the objective -/

section ConvexityContinuity

variable {p q m : Type*} [Fintype p] [Fintype q] [Fintype m]

/-- **Convexity of the weighted least-squares objective.** For nonnegative weights `w`,
`weightedLeastSquaresObj w A B` is convex on all of `Matrix p q ℝ`. -/
theorem convexOn_weightedLeastSquaresObj {w : m → ℝ} (hw : ∀ i, 0 ≤ w i)
    (A : Matrix p m ℝ) (B : Matrix q m ℝ) :
    ConvexOn ℝ (Set.univ : Set (Matrix p q ℝ)) (weightedLeastSquaresObj w A B) := by
  refine ⟨convex_univ, fun G₁ _ G₂ _ a b ha hb hab ↦ ?_⟩
  simp only [weightedLeastSquaresObj_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  let r₁ : ℝ := A j i - (G₁ * B) j i
  let r₂ : ℝ := A j i - (G₂ * B) j i
  have hlin : A j i - ((a • G₁ + b • G₂) * B) j i = a * r₁ + b * r₂ := by
    have hmul : ((a • G₁ + b • G₂) * B) j i = a * (G₁ * B) j i + b * (G₂ * B) j i := by
      rw [Matrix.add_mul, Matrix.add_apply, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_apply,
        Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    rw [hmul]
    calc A j i - (a * (G₁ * B) j i + b * (G₂ * B) j i)
        = (a + b) * A j i - (a * (G₁ * B) j i + b * (G₂ * B) j i) := by rw [hab, one_mul]
      _ = a * r₁ + b * r₂ := by dsimp only [r₁, r₂]; ring
  rw [hlin]
  have hsq : (a * r₁ + b * r₂) ^ 2 ≤ a * r₁ ^ 2 + b * r₂ ^ 2 := by
    have hdiff :
        a * r₁ ^ 2 + b * r₂ ^ 2 - (a * r₁ + b * r₂) ^ 2 = a * b * (r₁ - r₂) ^ 2 := by
      calc a * r₁ ^ 2 + b * r₂ ^ 2 - (a * r₁ + b * r₂) ^ 2
          = a * (1 - a) * r₁ ^ 2 + b * (1 - b) * r₂ ^ 2 - 2 * a * b * r₁ * r₂ := by ring
        _ = a * b * r₁ ^ 2 + b * a * r₂ ^ 2 - 2 * a * b * r₁ * r₂ := by
            have h1a : 1 - a = b := by linarith
            have h1b : 1 - b = a := by linarith
            rw [h1a, h1b]
        _ = a * b * (r₁ - r₂) ^ 2 := by ring
    have hnonneg : 0 ≤ a * b * (r₁ - r₂) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    linarith
  calc w i * (a * r₁ + b * r₂) ^ 2
      ≤ w i * (a * r₁ ^ 2 + b * r₂ ^ 2) := mul_le_mul_of_nonneg_left hsq (hw i)
    _ = a * (w i * r₁ ^ 2) + b * (w i * r₂ ^ 2) := by ring

/-- **Continuity of the weighted least-squares objective** in `G : Matrix p q ℝ` for arbitrary
weights `w`. -/
@[continuity, fun_prop]
theorem continuous_weightedLeastSquaresObj (w : m → ℝ) (A : Matrix p m ℝ) (B : Matrix q m ℝ) :
    Continuous (weightedLeastSquaresObj w A B) := by
  change Continuous fun G : Matrix p q ℝ ↦ ∑ i : m, ∑ j : p, w i * (A j i - (G * B) j i) ^ 2
  refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
  refine continuous_const.mul (Continuous.pow ?_ 2)
  refine continuous_const.sub ?_
  simp_rw [Matrix.mul_apply]
  exact continuous_finsetSum _ fun k _ ↦ (continuous_id.matrix_elem j k).mul continuous_const

end ConvexityContinuity

/-! ### 4. Concrete `Fin 2` rank-deficient and negative-weight sharpness witnesses -/

section Witnesses

open scoped Matrix.Norms.Frobenius in
/-- **Active rank-deficient `Fin 2` weighted least-squares witness.** With singular regressor
`B = [[1, 1], [0, 0]]`, positive weights `w = ![1, 2]`, and `A = [[0, 3], [3, 0]]`, the weighted
Gram matrix `S = [[3, 0], [0, 0]]` is singular, `weightedLeastSquares w A B = [[2, 0], [1, 0]]`
achieves the strictly positive global minimum objective `12`, the distinct minimizer
`G₁ = [[2, 1], [1, 0]]` also achieves `12`, and `weightedLeastSquares w A B` has strictly smaller
Frobenius norm (`‖G_*‖ < ‖G₁‖`). -/
theorem weightedLeastSquares_rank_deficient_fin_two_witness :
    Nontrivial (Fin 2) ∧ Nontrivial ℝ ∧
      let w : Fin 2 → ℝ := ![1, 2]
      let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 3], ![3, 0]]
      let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 0]]
      let G₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 0]]
      (∀ i, 0 < w i) ∧
        ¬ IsUnit B ∧
        ¬ IsUnit (weightedLeastSquaresGram w B) ∧
        weightedLeastSquaresGram w B = Matrix.of ![![3, 0], ![0, 0]] ∧
        weightedLeastSquares w A B = Matrix.of ![![2, 0], ![1, 0]] ∧
        weightedLeastSquaresObj w A B (weightedLeastSquares w A B) = 12 ∧
        IsMinOn (weightedLeastSquaresObj w A B) Set.univ (weightedLeastSquares w A B) ∧
        G₁ ≠ weightedLeastSquares w A B ∧
        IsMinOn (weightedLeastSquaresObj w A B) Set.univ G₁ ∧
        ‖weightedLeastSquares w A B‖ < ‖G₁‖ ∧
        ∀ G : Matrix (Fin 2) (Fin 2) ℝ,
          IsMinOn (weightedLeastSquaresObj w A B) Set.univ G →
          G ≠ weightedLeastSquares w A B →
          ‖weightedLeastSquares w A B‖ < ‖G‖ := by
  refine ⟨⟨0, 1, by decide⟩, inferInstance, ?_⟩
  intro w A B G₁
  have hw_pos : ∀ i, 0 < w i := by
    intro i
    fin_cases i <;> simp [w]
  have hw_nonneg : ∀ i, 0 ≤ w i := fun i ↦ (hw_pos i).le
  have hB_sing : ¬ IsUnit B := by
    rw [isUnit_iff_isUnit_det]
    have hdet : B.det = 0 := by simp [B, Matrix.det_fin_two]
    rw [hdet]
    exact not_isUnit_zero
  have hGram : weightedLeastSquaresGram w B = Matrix.of ![![(3 : ℝ), 0], ![0, 0]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [weightedLeastSquaresGram_apply, B, w, Fin.sum_univ_two]; norm_num
  have hGram_sing : ¬ IsUnit (weightedLeastSquaresGram w B) := by
    rw [hGram, isUnit_iff_isUnit_det]
    have hdet : (Matrix.of ![![(3 : ℝ), 0], ![0, 0]]).det = 0 := by simp [Matrix.det_fin_two]
    rw [hdet]
    exact not_isUnit_zero
  have hPinvs :
      (weightedLeastSquaresGram w B).pinv = Matrix.of ![![(1 / 3 : ℝ), 0], ![0, 0]] := by
    rw [hGram]
    refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
    rw [isMoorePenroseInverse_iff]
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 : ℝ), 0], ![0, 0]]
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 / 3 : ℝ), 0], ![0, 0]]
    have hSP : S * P = Matrix.of ![![(1 : ℝ), 0], ![0, 0]] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [S, P, Matrix.mul_apply, Fin.sum_univ_two]
    have hPS : P * S = Matrix.of ![![(1 : ℝ), 0], ![0, 0]] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [S, P, Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hSP]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · rw [hPS]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · rw [hSP]
      refine IsHermitian.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp
    · rw [hPS]
      refine IsHermitian.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp
  have hCross : weightedLeastSquaresCross w A B = Matrix.of ![![(6 : ℝ), 0], ![3, 0]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [weightedLeastSquaresCross_apply, A, B, w, Fin.sum_univ_two]; norm_num
  have hEst : weightedLeastSquares w A B = Matrix.of ![![(2 : ℝ), 0], ![1, 0]] := by
    rw [weightedLeastSquares_def, hCross, hPinvs]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hObj : weightedLeastSquaresObj w A B (weightedLeastSquares w A B) = 12 := by
    rw [hEst, weightedLeastSquaresObj_def]
    simp [A, B, w, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hMin : IsMinOn (weightedLeastSquaresObj w A B) Set.univ (weightedLeastSquares w A B) :=
    isMinOn_weightedLeastSquares hw_nonneg A B
  have hNe : G₁ ≠ weightedLeastSquares w A B := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    rw [hEst] at h01
    simp [G₁] at h01
  have hMin₁ : IsMinOn (weightedLeastSquaresObj w A B) Set.univ G₁ := by
    rw [isMinOn_weightedLeastSquaresObj_iff hw_nonneg A B G₁, hGram, hCross]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [G₁, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hNormLt : ‖weightedLeastSquares w A B‖ < ‖G₁‖ :=
    norm_weightedLeastSquares_lt_of_isMinOn_of_ne hw_nonneg hMin₁ hNe
  have hStrictAll : ∀ G : Matrix (Fin 2) (Fin 2) ℝ,
      IsMinOn (weightedLeastSquaresObj w A B) Set.univ G →
      G ≠ weightedLeastSquares w A B →
      ‖weightedLeastSquares w A B‖ < ‖G‖ :=
    fun G hG hne ↦ norm_weightedLeastSquares_lt_of_isMinOn_of_ne hw_nonneg hG hne
  exact ⟨hw_pos, hB_sing, hGram_sing, hGram, hEst, hObj, hMin, hNe, hMin₁, hNormLt, hStrictAll⟩

/-- **Negative-weight sharpness counterexample.** With indefinite weights `w = ![-1, 1]` and
`A = B = 1` on `Fin 2`, `weightedLeastSquares w A B = 1` fails to minimize
`weightedLeastSquaresObj w A B` on `Set.univ`; in fact, the objective has no global minimizer
at all, and `weightedLeastSquaresGram w B` fails to be positive semidefinite. -/
theorem weightedLeastSquares_negative_weight_sharpness_witness :
    Nontrivial (Fin 2) ∧ Nontrivial ℝ ∧
      let w : Fin 2 → ℝ := ![-1, 1]
      let A : Matrix (Fin 2) (Fin 2) ℝ := 1
      let B : Matrix (Fin 2) (Fin 2) ℝ := 1
      w 0 < 0 ∧
        ¬ (weightedLeastSquaresGram w B).PosSemidef ∧
        weightedLeastSquares w A B = 1 ∧
        ¬ IsMinOn (weightedLeastSquaresObj w A B) Set.univ (weightedLeastSquares w A B) ∧
        ∀ G : Matrix (Fin 2) (Fin 2) ℝ, ¬ IsMinOn (weightedLeastSquaresObj w A B) Set.univ G := by
  refine ⟨⟨0, 1, by decide⟩, inferInstance, ?_⟩
  intro w A B
  have hw0 : w 0 < 0 := by simp [w]
  have hGram : weightedLeastSquaresGram w B = Matrix.diagonal w := by
    simp [weightedLeastSquaresGram_def, B]
  have hNotPosSemidef : ¬ (weightedLeastSquaresGram w B).PosSemidef := by
    rw [hGram, posSemidef_diagonal_iff]
    intro h
    linarith [h 0]
  have hGramUnit : IsUnit (weightedLeastSquaresGram w B) := by
    rw [hGram, isUnit_iff_isUnit_det, det_diagonal]
    refine isUnit_iff_ne_zero.mpr ?_
    simp [w, Fin.prod_univ_two]
  have hEst : weightedLeastSquares w A B = 1 := by
    rw [weightedLeastSquares_eq_mul_inv w A B hGramUnit, weightedLeastSquaresCross_def, hGram]
    simp only [A, B, Matrix.one_mul, transpose_one, Matrix.mul_one]
    have hdiag_inv : (Matrix.diagonal w)⁻¹ = Matrix.diagonal w := by
      refine inv_eq_right_inv ?_
      rw [diagonal_mul_diagonal]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [w]
    rw [hdiag_inv, diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [w]
  have hObj_eq (G : Matrix (Fin 2) (Fin 2) ℝ) :
      weightedLeastSquaresObj w A B G =
        -((1 - G 0 0) ^ 2 + (G 1 0) ^ 2) + ((G 0 1) ^ 2 + (1 - G 1 1) ^ 2) := by
    simp [weightedLeastSquaresObj_def, A, B, w, Fin.sum_univ_two]
    ring
  have hNoMin :
      ∀ G : Matrix (Fin 2) (Fin 2) ℝ, ¬ IsMinOn (weightedLeastSquaresObj w A B) Set.univ G := by
    intro G hG
    let G' : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of ![![1 + (|1 - G 0 0| + 1), G 0 1], ![G 1 0, G 1 1]]
    have hle := (isMinOn_univ_iff.mp hG) G'
    rw [hObj_eq G, hObj_eq G'] at hle
    have hG'00 : G' 0 0 = 1 + (|1 - G 0 0| + 1) := rfl
    have hG'01 : G' 0 1 = G 0 1 := rfl
    have hG'10 : G' 1 0 = G 1 0 := rfl
    have hG'11 : G' 1 1 = G 1 1 := rfl
    rw [hG'00, hG'01, hG'10, hG'11] at hle
    have hlt : (1 - G 0 0) ^ 2 < (1 - (1 + (|1 - G 0 0| + 1))) ^ 2 := by
      have habs : (1 - G 0 0) ^ 2 = |1 - G 0 0| ^ 2 := (sq_abs _).symm
      have hsub : (1 - (1 + (|1 - G 0 0| + 1))) ^ 2 = (|1 - G 0 0| + 1) ^ 2 := by ring
      rw [habs, hsub]
      nlinarith [abs_nonneg (1 - G 0 0)]
    linarith
  exact ⟨hw0, hNotPosSemidef, hEst, hNoMin (weightedLeastSquares w A B), hNoMin⟩

end Witnesses

end Matrix
