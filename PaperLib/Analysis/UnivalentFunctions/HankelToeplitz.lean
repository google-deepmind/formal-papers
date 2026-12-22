module

public import PaperLib.Analysis.UnivalentFunctions.LogarithmicHankel
public import PaperLib.Analysis.UnivalentFunctions.SchwarzCoeff
public import PaperLib.Analysis.UnivalentFunctions.Starlike

import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Sequence and Taylor Hankel and Symmetric Toeplitz Determinants

This module defines symmetric Toeplitz matrices and determinants
(`Matrix.seqSymmToeplitzMatrix`, `Matrix.seqSymmToeplitzDet`) and their origin Taylor-coefficient
specializations (`Complex.taylorSymmToeplitzMatrix`, `Complex.taylorSeqSymmToeplitzDet`),
factors the sequence and Taylor Hankel matrices and determinants (`Matrix.seqHankelMatrix`,
`Matrix.seqHankelDet`, `Complex.taylorHankelMatrix`, `Complex.taylorSeqHankelDet`) onto the
canonical carriers `Complex.coeffHankelMatrix`, `Complex.coeffHankelDet`, and
`Complex.taylorHankelDet` from `PaperLib.Analysis.UnivalentFunctions.LogarithmicHankel`,
establishes low-order closed-form determinant identities and rotational scaling equivariance, and
proves sharp classical coefficient, Hankel, and symmetric Toeplitz bounds on the starlike class
`Complex.IsStarlikeOfOrder 0` together with identity and Koebe benchmarks.

## Main declarations

- `Matrix.seqSymmToeplitzMatrix`, `Matrix.seqSymmToeplitzDet`, `Matrix.seqHankelMatrix`,
  `Matrix.seqHankelDet`: sequence symmetric Toeplitz matrices/determinants and canonical-factored
  sequence Hankel matrices/determinants, symmetry properties, and explicit formulas for orders
  `0`, `1`, `2`, and `3`.
- `Complex.taylorSymmToeplitzMatrix`, `Complex.taylorSeqSymmToeplitzDet`,
  `Complex.taylorHankelMatrix`, `Complex.taylorSeqHankelDet`: Taylor-coefficient symmetric
  Toeplitz and canonical-factored Hankel matrices and determinants, unit-disc congruence, and
  normalized low-order closed-form identities.
- `Complex.taylorCoeffZero_inv_mul_comp_mul`, `Complex.taylorSeqHankelDet_inv_mul_comp_mul`,
  `Complex.norm_taylorSeqHankelDet_inv_mul_comp_mul`: rotational scaling equivariance of Taylor
  coefficients and Hankel determinants on `Metric.ball (0 : ℂ) 1`.
- `Complex.IsStarlikeOfOrder.isSchwarzMap_cayleySchwarzMap_logDerivNormalized`,
  `Complex.IsStarlikeOfOrder.taylorCoeffZero_two_eq`,
  `Complex.IsStarlikeOfOrder.taylorCoeffZero_three_eq`,
  `Complex.IsStarlikeOfOrder.norm_taylorCoeffZero_two_le`,
  `Complex.IsStarlikeOfOrder.norm_taylorCoeffZero_three_le`,
  `Complex.IsStarlikeOfOrder.norm_taylorSeqHankelDet_one_two_le`,
  `Complex.IsStarlikeOfOrder.norm_taylorSeqSymmToeplitzDet_one_two_le`,
  `Complex.IsStarlikeOfOrder.norm_taylorSeqSymmToeplitzDet_two_two_le`,
  `Complex.IsStarlikeOfOrder.norm_taylorSeqSymmToeplitzDet_one_three_le`: Cayley–Schwarz
  parameterization and sharp bounds on `Complex.IsStarlikeOfOrder 0`, with evaluations on `id`,
  `Complex.koebeFun`, and `Complex.rotatedKoebeFun`.

## References

* Ming Li, Ao-Li Zhu, *Coefficient estimates for the class of q-starlike functions*,
  arXiv:2508.03223 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open scoped Matrix

/-! ### Sequence Hankel and symmetric Toeplitz matrices and determinants -/

namespace Matrix

section Defs

variable {α : Type*}

/-- The `k × k` Hankel matrix `(a_{n + i + j})_{0 ≤ i, j < k}` associated to a sequence
`a : ℕ → α` starting at index `n`, factored onto `Complex.coeffHankelMatrix`. -/
@[expose]
def seqHankelMatrix (a : ℕ → α) (n k : ℕ) : Matrix (Fin k) (Fin k) α :=
  Complex.coeffHankelMatrix a k n

/-- Identification of `Matrix.seqHankelMatrix` with `Complex.coeffHankelMatrix`. -/
theorem seqHankelMatrix_eq_coeffHankelMatrix (a : ℕ → α) (n k : ℕ) :
    seqHankelMatrix a n k = Complex.coeffHankelMatrix a k n := rfl

/-- Definitional formula for `Matrix.seqHankelMatrix`. -/
theorem seqHankelMatrix_def (a : ℕ → α) (n k : ℕ) :
    seqHankelMatrix a n k = Matrix.of fun i j : Fin k ↦ a (n + (i : ℕ) + (j : ℕ)) :=
  Complex.coeffHankelMatrix_def a k n

@[simp, grind =] theorem seqHankelMatrix_apply (a : ℕ → α) (n k : ℕ) (i j : Fin k) :
    seqHankelMatrix a n k i j = a (n + (i : ℕ) + (j : ℕ)) :=
  Complex.coeffHankelMatrix_apply a k n i j

/-- Every sequence Hankel matrix equals its transpose. -/
@[simp] theorem transpose_seqHankelMatrix (a : ℕ → α) (n k : ℕ) :
    (seqHankelMatrix a n k)ᵀ = seqHankelMatrix a n k :=
  Complex.transpose_coeffHankelMatrix a k n

/-- Every sequence Hankel matrix is symmetric (`Matrix.IsSymm`). -/
theorem isSymm_seqHankelMatrix (a : ℕ → α) (n k : ℕ) : (seqHankelMatrix a n k).IsSymm :=
  Complex.isSymm_coeffHankelMatrix a k n

/-- The `k × k` symmetric Toeplitz matrix `(a_{n + |i - j|})_{0 ≤ i, j < k}` associated to a
sequence `a : ℕ → α` starting at index `n`. -/
def seqSymmToeplitzMatrix (a : ℕ → α) (n k : ℕ) : Matrix (Fin k) (Fin k) α :=
  Matrix.of fun i j ↦ a (n + Int.natAbs ((i : ℤ) - (j : ℤ)))

/-- Definitional formula for `Matrix.seqSymmToeplitzMatrix`. -/
theorem seqSymmToeplitzMatrix_def (a : ℕ → α) (n k : ℕ) :
    seqSymmToeplitzMatrix a n k =
      Matrix.of fun i j : Fin k ↦ a (n + Int.natAbs ((i : ℤ) - (j : ℤ))) := by rfl

@[simp, grind =] theorem seqSymmToeplitzMatrix_apply (a : ℕ → α) (n k : ℕ) (i j : Fin k) :
    seqSymmToeplitzMatrix a n k i j = a (n + Int.natAbs ((i : ℤ) - (j : ℤ))) := by rfl

/-- Every diagonal entry of `Matrix.seqSymmToeplitzMatrix a n k` equals `a n`. -/
theorem seqSymmToeplitzMatrix_diag (a : ℕ → α) (n k : ℕ) (i : Fin k) :
    seqSymmToeplitzMatrix a n k i i = a n := by simp

/-- Superdiagonal evaluation (`i ≤ j`) of `Matrix.seqSymmToeplitzMatrix`. -/
theorem seqSymmToeplitzMatrix_of_le (a : ℕ → α) (n k : ℕ) {i j : Fin k} (h : i ≤ j) :
    seqSymmToeplitzMatrix a n k i j = a (n + ((j : ℕ) - (i : ℕ))) := by
  rw [seqSymmToeplitzMatrix_apply]; congr 1; have : (i : ℕ) ≤ (j : ℕ) := h; omega

/-- Subdiagonal evaluation (`j ≤ i`) of `Matrix.seqSymmToeplitzMatrix`. -/
theorem seqSymmToeplitzMatrix_of_ge (a : ℕ → α) (n k : ℕ) {i j : Fin k} (h : j ≤ i) :
    seqSymmToeplitzMatrix a n k i j = a (n + ((i : ℕ) - (j : ℕ))) := by
  rw [seqSymmToeplitzMatrix_apply]; congr 1; have : (j : ℕ) ≤ (i : ℕ) := h; omega

/-- Every sequence symmetric Toeplitz matrix equals its transpose. -/
@[simp] theorem transpose_seqSymmToeplitzMatrix (a : ℕ → α) (n k : ℕ) :
    (seqSymmToeplitzMatrix a n k)ᵀ = seqSymmToeplitzMatrix a n k := by
  ext i j; simp only [transpose_apply, seqSymmToeplitzMatrix_apply]; congr 1; omega

/-- Every sequence symmetric Toeplitz matrix is symmetric (`Matrix.IsSymm`). -/
theorem isSymm_seqSymmToeplitzMatrix (a : ℕ → α) (n k : ℕ) :
    (seqSymmToeplitzMatrix a n k).IsSymm :=
  transpose_seqSymmToeplitzMatrix a n k

end Defs

section Det

variable {R : Type*} [CommRing R]

/-- The `k`-th Hankel determinant $H_n^{(k)}(a) = \det(a_{n + i + j})_{0 \le i, j < k}$ of a
sequence `a : ℕ → R` starting at index `n`, factored onto `Complex.coeffHankelDet`. -/
@[expose]
def seqHankelDet (a : ℕ → R) (n k : ℕ) : R := Complex.coeffHankelDet a k n

/-- Identification of `Matrix.seqHankelDet` with `Complex.coeffHankelDet`. -/
theorem seqHankelDet_eq_coeffHankelDet (a : ℕ → R) (n k : ℕ) :
    seqHankelDet a n k = Complex.coeffHankelDet a k n := rfl

/-- Definitional formula for `Matrix.seqHankelDet`. -/
theorem seqHankelDet_def (a : ℕ → R) (n k : ℕ) :
    seqHankelDet a n k = (seqHankelMatrix a n k).det :=
  Complex.coeffHankelDet_def a k n

/-- Order-`0` Hankel determinant: `seqHankelDet a n 0 = 1`. -/
@[simp, grind =] theorem seqHankelDet_zero (a : ℕ → R) (n : ℕ) : seqHankelDet a n 0 = 1 :=
  Complex.coeffHankelDet_zero a n

/-- Order-`1` Hankel determinant: `seqHankelDet a n 1 = a n`. -/
@[simp, grind =] theorem seqHankelDet_one (a : ℕ → R) (n : ℕ) : seqHankelDet a n 1 = a n :=
  Complex.coeffHankelDet_one a n

/-- Closed-form formula for the `2 × 2` Hankel determinant `seqHankelDet a n 2`. -/
theorem seqHankelDet_two (a : ℕ → R) (n : ℕ) :
    seqHankelDet a n 2 = a n * a (n + 2) - a (n + 1) ^ 2 :=
  Complex.coeffHankelDet_two a n

/-- Closed-form cofactor expansion for the `3 × 3` Hankel determinant `seqHankelDet a n 3`. -/
theorem seqHankelDet_three (a : ℕ → R) (n : ℕ) :
    seqHankelDet a n 3 =
      a n * (a (n + 2) * a (n + 4) - a (n + 3) ^ 2) -
        a (n + 1) * (a (n + 1) * a (n + 4) - a (n + 2) * a (n + 3)) +
        a (n + 2) * (a (n + 1) * a (n + 3) - a (n + 2) ^ 2) :=
  Complex.coeffHankelDet_three a n

/-- The `k`-th symmetric Toeplitz determinant
$T_n^{(k)}(a) = \det(a_{n + |i - j|})_{0 \le i, j < k}$ of a sequence `a : ℕ → R` starting at
index `n`. -/
def seqSymmToeplitzDet (a : ℕ → R) (n k : ℕ) : R := (seqSymmToeplitzMatrix a n k).det

/-- Definitional formula for `Matrix.seqSymmToeplitzDet`. -/
theorem seqSymmToeplitzDet_def (a : ℕ → R) (n k : ℕ) :
    seqSymmToeplitzDet a n k = (seqSymmToeplitzMatrix a n k).det := by rfl

/-- Order-`0` symmetric Toeplitz determinant: `seqSymmToeplitzDet a n 0 = 1`. -/
@[simp, grind =] theorem seqSymmToeplitzDet_zero (a : ℕ → R) (n : ℕ) :
    seqSymmToeplitzDet a n 0 = 1 := by
  rw [seqSymmToeplitzDet_def, det_fin_zero]

/-- Order-`1` symmetric Toeplitz determinant: `seqSymmToeplitzDet a n 1 = a n`. -/
@[simp, grind =] theorem seqSymmToeplitzDet_one (a : ℕ → R) (n : ℕ) :
    seqSymmToeplitzDet a n 1 = a n := by
  rw [seqSymmToeplitzDet_def, det_fin_one]; simp

/-- Closed-form formula for the `2 × 2` symmetric Toeplitz determinant
`seqSymmToeplitzDet a n 2`. -/
theorem seqSymmToeplitzDet_two (a : ℕ → R) (n : ℕ) :
    seqSymmToeplitzDet a n 2 = a n ^ 2 - a (n + 1) ^ 2 := by
  rw [seqSymmToeplitzDet_def, det_fin_two]
  simp only [seqSymmToeplitzMatrix_apply, Fin.val_zero, Fin.val_one]
  norm_num; ring

/-- Factored closed-form formula for the `3 × 3` symmetric Toeplitz determinant
`seqSymmToeplitzDet a n 3`. -/
theorem seqSymmToeplitzDet_three (a : ℕ → R) (n : ℕ) :
    seqSymmToeplitzDet a n 3 =
      (a n - a (n + 2)) * (a n ^ 2 - 2 * a (n + 1) ^ 2 + a n * a (n + 2)) := by
  rw [seqSymmToeplitzDet_def, det_fin_three]
  simp only [seqSymmToeplitzMatrix_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num; ring

/-- Normalized `3 × 3` symmetric Toeplitz determinant when `a n = 1`. -/
theorem seqSymmToeplitzDet_three_of_one {a : ℕ → R} {n : ℕ} (ha : a n = 1) :
    seqSymmToeplitzDet a n 3 =
      1 - 2 * a (n + 1) ^ 2 + 2 * a (n + 1) ^ 2 * a (n + 2) - a (n + 2) ^ 2 := by
  rw [seqSymmToeplitzDet_three, ha]; ring

end Det

end Matrix

/-! ### Taylor coefficient Hankel and symmetric Toeplitz determinants -/

namespace Complex

section TaylorDefsAndLowOrder

/-- The `k × k` Hankel matrix of origin Taylor coefficients `Complex.taylorCoeffZero f` starting
at index `n`, factored onto `Complex.coeffHankelMatrix`. -/
@[expose]
noncomputable def taylorHankelMatrix (f : ℂ → ℂ) (n k : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  coeffHankelMatrix (taylorCoeffZero f) k n

/-- Identification of `Complex.taylorHankelMatrix` with `Complex.coeffHankelMatrix`. -/
theorem taylorHankelMatrix_eq_coeffHankelMatrix (f : ℂ → ℂ) (n k : ℕ) :
    taylorHankelMatrix f n k = coeffHankelMatrix (taylorCoeffZero f) k n := rfl

/-- Definitional formula for `Complex.taylorHankelMatrix`. -/
theorem taylorHankelMatrix_def (f : ℂ → ℂ) (n k : ℕ) :
    taylorHankelMatrix f n k = Matrix.seqHankelMatrix (taylorCoeffZero f) n k := by rfl

@[simp, grind =] theorem taylorHankelMatrix_apply (f : ℂ → ℂ) (n k : ℕ) (i j : Fin k) :
    taylorHankelMatrix f n k i j = taylorCoeffZero f (n + (i : ℕ) + (j : ℕ)) :=
  coeffHankelMatrix_apply (taylorCoeffZero f) k n i j

/-- Every Taylor Hankel matrix equals its transpose. -/
@[simp] theorem transpose_taylorHankelMatrix (f : ℂ → ℂ) (n k : ℕ) :
    (taylorHankelMatrix f n k)ᵀ = taylorHankelMatrix f n k :=
  transpose_coeffHankelMatrix (taylorCoeffZero f) k n

/-- Every Taylor Hankel matrix is symmetric (`Matrix.IsSymm`). -/
theorem isSymm_taylorHankelMatrix (f : ℂ → ℂ) (n k : ℕ) : (taylorHankelMatrix f n k).IsSymm :=
  isSymm_coeffHankelMatrix (taylorCoeffZero f) k n

/-- The `k`-th Hankel determinant $H_n^{(k)}(f)$ of the origin Taylor coefficients of `f`
starting at index `n`, factored onto `Complex.taylorHankelDet`. -/
@[expose]
noncomputable def taylorSeqHankelDet (f : ℂ → ℂ) (n k : ℕ) : ℂ :=
  taylorHankelDet f k n

/-- Identification of `Complex.taylorSeqHankelDet` with `Complex.taylorHankelDet`. -/
theorem taylorSeqHankelDet_eq_taylorHankelDet (f : ℂ → ℂ) (n k : ℕ) :
    taylorSeqHankelDet f n k = taylorHankelDet f k n := rfl

/-- Definitional formula for `Complex.taylorSeqHankelDet`. -/
theorem taylorSeqHankelDet_def (f : ℂ → ℂ) (n k : ℕ) :
    taylorSeqHankelDet f n k = Matrix.seqHankelDet (taylorCoeffZero f) n k :=
  taylorHankelDet_def f k n

/-- Order-`0` Taylor Hankel determinant: `taylorSeqHankelDet f n 0 = 1`. -/
@[simp, grind =] theorem taylorSeqHankelDet_zero (f : ℂ → ℂ) (n : ℕ) :
    taylorSeqHankelDet f n 0 = 1 :=
  taylorHankelDet_zero f n

/-- Order-`1` Taylor Hankel determinant: `taylorSeqHankelDet f n 1 = taylorCoeffZero f n`. -/
@[simp, grind =] theorem taylorSeqHankelDet_one (f : ℂ → ℂ) (n : ℕ) :
    taylorSeqHankelDet f n 1 = taylorCoeffZero f n :=
  taylorHankelDet_one f n

/-- General `2 × 2` Taylor Hankel determinant formula. -/
theorem taylorSeqHankelDet_two (f : ℂ → ℂ) (n : ℕ) :
    taylorSeqHankelDet f n 2 =
      taylorCoeffZero f n * taylorCoeffZero f (n + 2) - taylorCoeffZero f (n + 1) ^ 2 :=
  taylorHankelDet_two f n

/-- General `3 × 3` Taylor Hankel determinant formula. -/
theorem taylorSeqHankelDet_three (f : ℂ → ℂ) (n : ℕ) :
    taylorSeqHankelDet f n 3 =
      taylorCoeffZero f n *
          (taylorCoeffZero f (n + 2) * taylorCoeffZero f (n + 4) -
            taylorCoeffZero f (n + 3) ^ 2) -
        taylorCoeffZero f (n + 1) *
          (taylorCoeffZero f (n + 1) * taylorCoeffZero f (n + 4) -
            taylorCoeffZero f (n + 2) * taylorCoeffZero f (n + 3)) +
        taylorCoeffZero f (n + 2) *
          (taylorCoeffZero f (n + 1) * taylorCoeffZero f (n + 3) -
            taylorCoeffZero f (n + 2) ^ 2) :=
  taylorHankelDet_three f n

/-- The `k × k` symmetric Toeplitz matrix of origin Taylor coefficients `Complex.taylorCoeffZero f`
starting at index `n`. -/
noncomputable def taylorSymmToeplitzMatrix (f : ℂ → ℂ) (n k : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.seqSymmToeplitzMatrix (taylorCoeffZero f) n k

/-- Definitional formula for `Complex.taylorSymmToeplitzMatrix`. -/
theorem taylorSymmToeplitzMatrix_def (f : ℂ → ℂ) (n k : ℕ) :
    taylorSymmToeplitzMatrix f n k = Matrix.seqSymmToeplitzMatrix (taylorCoeffZero f) n k := by rfl

@[simp, grind =] theorem taylorSymmToeplitzMatrix_apply (f : ℂ → ℂ) (n k : ℕ) (i j : Fin k) :
    taylorSymmToeplitzMatrix f n k i j =
      taylorCoeffZero f (n + Int.natAbs ((i : ℤ) - (j : ℤ))) := by
  rw [taylorSymmToeplitzMatrix_def, Matrix.seqSymmToeplitzMatrix_apply]

/-- Every Taylor symmetric Toeplitz matrix equals its transpose. -/
@[simp] theorem transpose_taylorSymmToeplitzMatrix (f : ℂ → ℂ) (n k : ℕ) :
    (taylorSymmToeplitzMatrix f n k)ᵀ = taylorSymmToeplitzMatrix f n k :=
  Matrix.transpose_seqSymmToeplitzMatrix (taylorCoeffZero f) n k

/-- Every Taylor symmetric Toeplitz matrix is symmetric (`Matrix.IsSymm`). -/
theorem isSymm_taylorSymmToeplitzMatrix (f : ℂ → ℂ) (n k : ℕ) :
    (taylorSymmToeplitzMatrix f n k).IsSymm :=
  Matrix.isSymm_seqSymmToeplitzMatrix (taylorCoeffZero f) n k

/-- The `k`-th symmetric Toeplitz determinant $T_n^{(k)}(f)$ of the origin Taylor coefficients of
`f` starting at index `n`. -/
noncomputable def taylorSeqSymmToeplitzDet (f : ℂ → ℂ) (n k : ℕ) : ℂ :=
  Matrix.seqSymmToeplitzDet (taylorCoeffZero f) n k

/-- Definitional formula for `Complex.taylorSeqSymmToeplitzDet`. -/
theorem taylorSeqSymmToeplitzDet_def (f : ℂ → ℂ) (n k : ℕ) :
    taylorSeqSymmToeplitzDet f n k = Matrix.seqSymmToeplitzDet (taylorCoeffZero f) n k := by rfl

/-- Order-`0` Taylor symmetric Toeplitz determinant: `taylorSeqSymmToeplitzDet f n 0 = 1`. -/
@[simp, grind =] theorem taylorSeqSymmToeplitzDet_zero (f : ℂ → ℂ) (n : ℕ) :
    taylorSeqSymmToeplitzDet f n 0 = 1 :=
  Matrix.seqSymmToeplitzDet_zero (taylorCoeffZero f) n

/-- Order-`1` Taylor symmetric Toeplitz determinant:
`taylorSeqSymmToeplitzDet f n 1 = taylorCoeffZero f n`. -/
@[simp, grind =] theorem taylorSeqSymmToeplitzDet_one (f : ℂ → ℂ) (n : ℕ) :
    taylorSeqSymmToeplitzDet f n 1 = taylorCoeffZero f n :=
  Matrix.seqSymmToeplitzDet_one (taylorCoeffZero f) n

/-- General `2 × 2` Taylor symmetric Toeplitz determinant formula. -/
theorem taylorSeqSymmToeplitzDet_two (f : ℂ → ℂ) (n : ℕ) :
    taylorSeqSymmToeplitzDet f n 2 = taylorCoeffZero f n ^ 2 - taylorCoeffZero f (n + 1) ^ 2 :=
  Matrix.seqSymmToeplitzDet_two (taylorCoeffZero f) n

/-- General `3 × 3` Taylor symmetric Toeplitz determinant formula. -/
theorem taylorSeqSymmToeplitzDet_three (f : ℂ → ℂ) (n : ℕ) :
    taylorSeqSymmToeplitzDet f n 3 =
      (taylorCoeffZero f n - taylorCoeffZero f (n + 2)) *
        (taylorCoeffZero f n ^ 2 - 2 * taylorCoeffZero f (n + 1) ^ 2 +
          taylorCoeffZero f n * taylorCoeffZero f (n + 2)) :=
  Matrix.seqSymmToeplitzDet_three (taylorCoeffZero f) n

/-- Agreement on `Metric.ball (0 : ℂ) 1` preserves all origin Taylor coefficients. -/
theorem taylorCoeffZero_eq_of_eqOn_ball {f g : ℂ → ℂ} (heq : Set.EqOn f g (Metric.ball 0 1))
    (n : ℕ) :
    taylorCoeffZero f n = taylorCoeffZero g n := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def,
    (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))).iteratedDeriv_eq]

/-- Congruence of `Complex.taylorHankelMatrix` under agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem taylorHankelMatrix_congr {f g : ℂ → ℂ} (heq : Set.EqOn f g (Metric.ball 0 1)) (n k : ℕ) :
    taylorHankelMatrix f n k = taylorHankelMatrix g n k :=
  coeffHankelMatrix_congr_ge fun m _ ↦ taylorCoeffZero_eq_of_eqOn_ball heq m

/-- Congruence of `Complex.taylorSeqHankelDet` under agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem taylorSeqHankelDet_congr {f g : ℂ → ℂ} (heq : Set.EqOn f g (Metric.ball 0 1)) (n k : ℕ) :
    taylorSeqHankelDet f n k = taylorSeqHankelDet g n k := by
  rw [taylorSeqHankelDet_eq_taylorHankelDet, taylorSeqHankelDet_eq_taylorHankelDet,
    taylorHankelDet_def, taylorHankelDet_def]
  exact coeffHankelDet_congr_ge fun m _ ↦ taylorCoeffZero_eq_of_eqOn_ball heq m

/-- Congruence of `Complex.taylorSymmToeplitzMatrix` under agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem taylorSymmToeplitzMatrix_congr {f g : ℂ → ℂ} (heq : Set.EqOn f g (Metric.ball 0 1))
    (n k : ℕ) : taylorSymmToeplitzMatrix f n k = taylorSymmToeplitzMatrix g n k := by
  rw [taylorSymmToeplitzMatrix_def, taylorSymmToeplitzMatrix_def,
    funext (taylorCoeffZero_eq_of_eqOn_ball heq)]

/-- Congruence of `Complex.taylorSeqSymmToeplitzDet` under agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem taylorSeqSymmToeplitzDet_congr {f g : ℂ → ℂ} (heq : Set.EqOn f g (Metric.ball 0 1))
    (n k : ℕ) : taylorSeqSymmToeplitzDet f n k = taylorSeqSymmToeplitzDet g n k := by
  rw [taylorSeqSymmToeplitzDet_def, taylorSeqSymmToeplitzDet_def,
    funext (taylorCoeffZero_eq_of_eqOn_ball heq)]

/-- Every `f ∈ Complex.IsNormalizedAnalytic` satisfies `taylorCoeffZero f 0 = 0`. -/
theorem IsNormalizedAnalytic.taylorCoeffZero_zero {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    taylorCoeffZero f 0 = 0 := by rw [Complex.taylorCoeffZero_zero, hf.map_zero]

/-- Every `f ∈ Complex.IsNormalizedAnalytic` satisfies `taylorCoeffZero f 1 = 1`. -/
theorem IsNormalizedAnalytic.taylorCoeffZero_one {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    taylorCoeffZero f 1 = 1 := by rw [Complex.taylorCoeffZero_one, hf.deriv_zero]

/-- First second-order Hankel determinant $H_1^{(2)}(f) = a_3 - a_2^2$ for normalized analytic
`f`. -/
theorem IsNormalizedAnalytic.taylorSeqHankelDet_one_two {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    taylorSeqHankelDet f 1 2 = taylorCoeffZero f 3 - taylorCoeffZero f 2 ^ 2 :=
  hf.taylorHankelDet_two_one

/-- Second second-order Hankel determinant $H_2^{(2)}(f) = a_2 a_4 - a_3^2$. -/
theorem taylorSeqHankelDet_two_two (f : ℂ → ℂ) :
    taylorSeqHankelDet f 2 2 =
      taylorCoeffZero f 2 * taylorCoeffZero f 4 - taylorCoeffZero f 3 ^ 2 :=
  taylorHankelDet_two f 2

/-- First second-order symmetric Toeplitz determinant $T_1^{(2)}(f) = 1 - a_2^2$ for normalized
analytic `f`. -/
theorem IsNormalizedAnalytic.taylorSeqSymmToeplitzDet_one_two {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) :
    taylorSeqSymmToeplitzDet f 1 2 = 1 - taylorCoeffZero f 2 ^ 2 := by
  rw [taylorSeqSymmToeplitzDet_two, hf.taylorCoeffZero_one, one_pow]

/-- Second second-order symmetric Toeplitz determinant $T_2^{(2)}(f) = a_2^2 - a_3^2$. -/
theorem taylorSeqSymmToeplitzDet_two_two (f : ℂ → ℂ) :
    taylorSeqSymmToeplitzDet f 2 2 = taylorCoeffZero f 2 ^ 2 - taylorCoeffZero f 3 ^ 2 :=
  taylorSeqSymmToeplitzDet_two f 2

/-- Third second-order symmetric Toeplitz determinant $T_3^{(2)}(f) = a_3^2 - a_4^2$. -/
theorem taylorSeqSymmToeplitzDet_three_two (f : ℂ → ℂ) :
    taylorSeqSymmToeplitzDet f 3 2 = taylorCoeffZero f 3 ^ 2 - taylorCoeffZero f 4 ^ 2 :=
  taylorSeqSymmToeplitzDet_two f 3

/-- First third-order symmetric Toeplitz determinant
$T_1^{(3)}(f) = 1 - 2 a_2^2 + 2 a_2^2 a_3 - a_3^2$ for normalized analytic `f`. -/
theorem IsNormalizedAnalytic.taylorSeqSymmToeplitzDet_one_three {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) :
    taylorSeqSymmToeplitzDet f 1 3 =
      1 - 2 * taylorCoeffZero f 2 ^ 2 +
        2 * taylorCoeffZero f 2 ^ 2 * taylorCoeffZero f 3 - taylorCoeffZero f 3 ^ 2 :=
  Matrix.seqSymmToeplitzDet_three_of_one hf.taylorCoeffZero_one

/-- Second third-order symmetric Toeplitz determinant
$T_2^{(3)}(f) = (a_2 - a_4)(a_2^2 - 2 a_3^2 + a_2 a_4)$. -/
theorem taylorSeqSymmToeplitzDet_two_three (f : ℂ → ℂ) :
    taylorSeqSymmToeplitzDet f 2 3 =
      (taylorCoeffZero f 2 - taylorCoeffZero f 4) *
        (taylorCoeffZero f 2 ^ 2 - 2 * taylorCoeffZero f 3 ^ 2 +
          taylorCoeffZero f 2 * taylorCoeffZero f 4) :=
  taylorSeqSymmToeplitzDet_three f 2

end TaylorDefsAndLowOrder

/-! ### Rotational scaling equivariance -/

section RotationalEquivariance

private lemma differentiableOn_iteratedDeriv_ball {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (m : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv m f) (Metric.ball 0 1) := by
  induction m with
  | zero => simpa using hf
  | succ m ih => rw [iteratedDeriv_succ]; exact ih.deriv isOpen_ball

private lemma iteratedDeriv_comp_mul_on_preimage {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (u : ℂ) (m : ℕ) :
    ∀ z : ℂ, u * z ∈ Metric.ball (0 : ℂ) 1 →
      iteratedDeriv m (fun w ↦ f (u * w)) z = u ^ m * iteratedDeriv m f (u * z) := by
  induction m with
  | zero => intro z _; simp
  | succ m ih =>
    intro z hz
    have hU : IsOpen {w : ℂ | u * w ∈ Metric.ball (0 : ℂ) 1} :=
      isOpen_ball.preimage (continuous_const.mul continuous_id)
    have heq : Set.EqOn (iteratedDeriv m (fun w ↦ f (u * w)))
        (fun w ↦ u ^ m * iteratedDeriv m f (u * w)) {w : ℂ | u * w ∈ Metric.ball (0 : ℂ) 1} :=
      fun w hw ↦ ih w hw
    have hdm : DifferentiableAt ℂ (iteratedDeriv m f) (u * z) :=
      (differentiableOn_iteratedDeriv_ball hf m).differentiableAt (isOpen_ball.mem_nhds hz)
    have hlin : HasDerivAt (fun w : ℂ ↦ u * w) u z := by simpa using (hasDerivAt_id z).const_mul u
    have hcomp : HasDerivAt (fun w ↦ u ^ m * iteratedDeriv m f (u * w))
        (u ^ m * (deriv (iteratedDeriv m f) (u * z) * u)) z :=
      (hdm.hasDerivAt.comp z hlin).const_mul (u ^ m)
    rw [iteratedDeriv_succ, (heq.eventuallyEq_of_mem (hU.mem_nhds hz)).deriv_eq, hcomp.deriv,
      iteratedDeriv_succ, pow_succ]
    ring

/-- Scaling law for origin Taylor coefficients under `z ↦ f (u * z)` when `f` is complex
differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem taylorCoeffZero_comp_mul_disc {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (u : ℂ) (m : ℕ) :
    taylorCoeffZero (fun z ↦ f (u * z)) m = u ^ m * taylorCoeffZero f m := by
  have h0 : u * (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by simp
  rw [taylorCoeffZero_def, taylorCoeffZero_def, iteratedDeriv_comp_mul_on_preimage hf u m 0 h0,
    mul_zero, mul_div_assoc]

/-- Rotational/radial conjugation equivariance of positive-order origin Taylor coefficients: for
`f` complex differentiable on `Metric.ball (0 : ℂ) 1`, `u ≠ 0`, and `1 ≤ m`,
`taylorCoeffZero (fun z ↦ u⁻¹ * f (u * z)) m = u ^ (m - 1) * taylorCoeffZero f m`. -/
theorem taylorCoeffZero_inv_mul_comp_mul {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {u : ℂ} (hu : u ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    taylorCoeffZero (fun z ↦ u⁻¹ * f (u * z)) m = u ^ (m - 1) * taylorCoeffZero f m := by
  have hpow : u ^ m = u * u ^ (m - 1) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    simp [pow_add]
  rw [taylorCoeffZero_def, iteratedDeriv_const_mul_field u⁻¹ (fun z ↦ f (u * z)), mul_div_assoc,
    ← taylorCoeffZero_def, taylorCoeffZero_comp_mul_disc hf u m, hpow, ← mul_assoc, ← mul_assoc,
    inv_mul_cancel₀ hu, one_mul]

/-- Exact scaling formula for `Complex.taylorSeqHankelDet` under `z ↦ u⁻¹ * f (u * z)` when `u ≠ 0`
and `1 ≤ n`. -/
theorem taylorSeqHankelDet_inv_mul_comp_mul {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {u : ℂ} (hu : u ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (k : ℕ) :
    taylorSeqHankelDet (fun z ↦ u⁻¹ * f (u * z)) n k =
      u ^ (k * (n - 1) + k * (k - 1)) * taylorSeqHankelDet f n k := by
  rw [taylorSeqHankelDet_eq_taylorHankelDet, taylorSeqHankelDet_eq_taylorHankelDet,
    taylorHankelDet_def, taylorHankelDet_def,
    coeffHankelDet_congr_ge fun m hm ↦ taylorCoeffZero_inv_mul_comp_mul hf hu (hn.trans hm),
    coeffHankelDet_pow_mul _ u k hn]

/-- Rotational modulus invariance of `Complex.taylorSeqHankelDet` for `‖u‖ = 1` and `1 ≤ n`. -/
theorem norm_taylorSeqHankelDet_inv_mul_comp_mul {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {u : ℂ} (hu : ‖u‖ = 1) {n : ℕ} (hn : 1 ≤ n)
    (k : ℕ) :
    ‖taylorSeqHankelDet (fun z ↦ u⁻¹ * f (u * z)) n k‖ = ‖taylorSeqHankelDet f n k‖ := by
  have hu0 : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
  rw [taylorSeqHankelDet_inv_mul_comp_mul hf hu0 hn k, norm_mul, norm_pow, hu, one_pow, one_mul]

/-- Rotational conjugation `z ↦ u⁻¹ * f (u * z)` (`‖u‖ = 1`) preserves
`Complex.IsStarlikeOfOrder α`. -/
theorem IsStarlikeOfOrder.inv_mul_comp_mul {α : ℝ} {f : ℂ → ℂ} (hf : IsStarlikeOfOrder α f)
    {u : ℂ} (hu : ‖u‖ = 1) : IsStarlikeOfOrder α (fun z ↦ u⁻¹ * f (u * z)) := by
  have hu0 : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
  have hmaps : MapsTo (fun z : ℂ ↦ u * z) (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_mul, hu, one_mul]; exact mem_ball_zero_iff.mp hz
  obtain ⟨hf_norm, hne, hre⟩ := isStarlikeOfOrder_iff.mp hf
  have hfA : IsNormalizedAnalytic f := isNormalizedHolomorphicOn_ball_iff.mp hf_norm
  let g : ℂ → ℂ := fun z ↦ u⁻¹ * f (u * z)
  have hgA : IsNormalizedAnalytic g := hfA.conj_unit hu
  have hd_eq : ∀ z : ℂ, dslope g 0 z = dslope f 0 (u * z) := fun z ↦ by
    by_cases hz : z = 0
    · subst hz; rw [dslope_same, hgA.deriv_zero, mul_zero, hfA.dslope_zero]
    · rw [dslope_of_ne _ hz, slope_def_field, hgA.map_zero, sub_zero, sub_zero,
        hfA.dslope_eq_div (mul_ne_zero hu0 hz)]
      dsimp only [g]; field_simp [hu0, hz]
  have hlog_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      logDerivNormalized g z = logDerivNormalized f (u * z) := fun z hz ↦ by
    have hd_f : HasDerivAt (dslope f 0) (deriv (dslope f 0) (u * z)) (u * z) :=
      (hfA.differentiableOn_dslope.differentiableAt (isOpen_ball.mem_nhds (hmaps hz))).hasDerivAt
    have hlin : HasDerivAt (fun w : ℂ ↦ u * w) u z := by simpa using (hasDerivAt_id z).const_mul u
    have hd_g : deriv (dslope g 0) z = deriv (dslope f 0) (u * z) * u := by
      rw [funext hd_eq]; exact (hd_f.comp z hlin).deriv
    rw [logDerivNormalized_def, logDerivNormalized_def, hd_eq z, hd_g]; congr 1; ring
  refine isStarlikeOfOrder_iff.mpr ⟨isNormalizedHolomorphicOn_ball_iff.mpr hgA,
    fun z hz ↦ by rw [hd_eq z]; exact hne (u * z) (hmaps hz),
    fun z hz ↦ by rw [hlog_eq z hz]; exact hre (u * z) (hmaps hz)⟩

end RotationalEquivariance

/-! ### Classical starlike (`IsStarlikeOfOrder 0`) coefficient bounds and benchmarks -/

section StarlikeBoundsAndBenchmarks

private lemma taylorCoeffZero_succ_eq_dslope {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 1)) (h0 : F 0 = 0) (m : ℕ) :
    taylorCoeffZero F (m + 1) = taylorCoeffZero (dslope F 0) m := by
  have hd : DifferentiableOn ℂ (dslope F 0) (Metric.ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hF
  have hmul : ∀ z : ℂ, F z = z * dslope F 0 z := fun z ↦ by
    have h := sub_smul_dslope F 0 z; rw [sub_zero, smul_eq_mul, h0, sub_zero] at h; exact h.symm
  let c : ℕ → ℂ := fun k ↦ match k with | 0 => 0 | j + 1 => taylorCoeffZero (dslope F 0) j
  refine taylorCoeffZero_eq_of_hasSum_on_ball (a := c) (fun z hz ↦ ?_) (m + 1)
  have hsum : HasSum (fun j : ℕ ↦ taylorCoeffZero (dslope F 0) j * z ^ (j + 1)) (F z) := by
    rw [hmul z]
    exact ((hasSum_taylorCoeffZero_mul_pow hd hz).mul_left z).congr_fun fun j ↦ by
      rw [pow_succ]; ring
  exact (hasSum_nat_add_iff' (f := fun k ↦ c k * z ^ k) 1).mp (by simpa [c] using hsum)

/-- For every `f ∈ Complex.IsStarlikeOfOrder 0`, the Cayley–Schwarz map
`cayleySchwarzMap (logDerivNormalized f)` belongs to `Complex.IsSchwarzMap`. -/
theorem IsStarlikeOfOrder.isSchwarzMap_cayleySchwarzMap_logDerivNormalized {f : ℂ → ℂ}
    (hf : IsStarlikeOfOrder 0 f) : IsSchwarzMap (cayleySchwarzMap (logDerivNormalized f)) := by
  have hp : IsNormalizedCaratheodory (logDerivNormalized f) := by
    simpa using hf.isNormalizedCaratheodory
  obtain ⟨hdiff, h0, hnorm, _⟩ := hp.cayleySchwarzMap_spec
  exact isSchwarzMap_iff.mpr ⟨hdiff, fun z hz ↦
    mem_ball_zero_iff.mpr ((hnorm z hz).trans_lt (mem_ball_zero_iff.mp hz)), h0⟩

private lemma starlike_zero_cayleySchwarz_coeffs {f : ℂ → ℂ} (hf : IsStarlikeOfOrder 0 f) :
    let ω := cayleySchwarzMap (logDerivNormalized f)
    taylorCoeffZero f 2 = 2 * taylorCoeffZero ω 1 ∧
      taylorCoeffZero f 3 = taylorCoeffZero ω 2 + 3 * taylorCoeffZero ω 1 ^ 2 := by
  intro ω
  have hp : IsNormalizedCaratheodory (logDerivNormalized f) := by
    simpa using hf.isNormalizedCaratheodory
  have hspec : DifferentiableOn ℂ ω (Metric.ball 0 1) ∧ ω 0 = 0 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖ω z‖ ≤ ‖z‖) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, logDerivNormalized f z = (1 + ω z) / (1 - ω z) :=
    hp.cayleySchwarzMap_spec
  obtain ⟨hω_diff, hω0, hω_norm, hp_eq⟩ := hspec
  obtain ⟨hfA, hne, _⟩ := isStarlikeOfOrder_zero_iff.mp hf
  let g : ℂ → ℂ := dslope f 0
  let ψ : ℂ → ℂ := dslope ω 0
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := hfA.differentiableOn_dslope
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0_mem)).mpr hω_diff
  let H : ℂ → ℂ := fun z ↦ deriv g z * (1 - ω z) - 2 * g z * ψ z
  have hH_diff : DifferentiableOn ℂ H (Metric.ball 0 1) :=
    ((hg_diff.deriv isOpen_ball).mul ((differentiableOn_const 1).sub hω_diff)).sub
      (((differentiableOn_const 2).mul hg_diff).mul hψ_diff)
  have hzH : ∀ z ∈ Metric.ball (0 : ℂ) 1, z * H z = 0 := fun z hz ↦ by
    have h1ω : 1 - ω z ≠ 0 := (isUnit_one_sub_of_norm_lt_one
      ((hω_norm z hz).trans_lt (mem_ball_zero_iff.mp hz))).ne_zero
    have hgz : g z ≠ 0 := hne z hz
    have hlog := hp_eq z hz
    rw [logDerivNormalized_def, show dslope f 0 = g from rfl] at hlog
    have hcross : (g z + z * deriv g z) * (1 - ω z) = g z * (1 + ω z) := by
      have h1 : 1 + z * deriv g z / g z = (g z + z * deriv g z) / g z := by field_simp [hgz]
      rw [h1, div_eq_div_iff hgz h1ω] at hlog
      linear_combination hlog
    have hω_mul : ω z = z * ψ z := by
      have h := sub_smul_dslope ω 0 z; rw [sub_zero, smul_eq_mul, hω0, sub_zero] at h; exact h.symm
    dsimp only [H]; linear_combination hcross + 2 * g z * hω_mul
  have hH_zero : ∀ z ∈ Metric.ball (0 : ℂ) 1, H z = 0 := fun z hz ↦ by
    by_cases hz0 : z = 0
    · subst hz0
      have hd1 : HasDerivAt (fun w : ℂ ↦ w * H w) (1 * H 0 + 0 * deriv H 0) 0 :=
        (hasDerivAt_id' 0).fun_mul
          (hH_diff.differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasDerivAt
      have hd2 : HasDerivAt (fun w : ℂ ↦ w * H w) 0 0 :=
        (hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (isOpen_ball.mem_nhds h0_mem) hzH)
      simpa using hd1.unique hd2
    · exact (mul_eq_zero.mp (hzH z hz)).resolve_left hz0
  have ha₂_g : taylorCoeffZero f 2 = deriv g 0 := by
    rw [taylorCoeffZero_succ_eq_dslope hfA.differentiableOn hfA.map_zero 1, taylorCoeffZero_one]
  have ha₃_g : taylorCoeffZero f 3 = iteratedDeriv 2 g 0 / 2 := by
    rw [taylorCoeffZero_succ_eq_dslope hfA.differentiableOn hfA.map_zero 2,
      show dslope f 0 = g from rfl, taylorCoeffZero_def]; norm_num
  have hb₁_ψ : taylorCoeffZero ω 1 = ψ 0 := by
    rw [taylorCoeffZero_succ_eq_dslope hω_diff hω0 0, taylorCoeffZero_zero]
  have hb₂_ψ : taylorCoeffZero ω 2 = deriv ψ 0 := by
    rw [taylorCoeffZero_succ_eq_dslope hω_diff hω0 1, taylorCoeffZero_one]
  have hg0 : g 0 = 1 := hfA.dslope_zero
  have hω_d0 : deriv ω 0 = ψ 0 := (dslope_same ω 0).symm
  have h2_eq : taylorCoeffZero f 2 = 2 * taylorCoeffZero ω 1 := by
    have h0 := hH_zero 0 h0_mem; dsimp only [H] at h0
    rw [hω0, hg0, sub_zero, mul_one, mul_one] at h0; rw [ha₂_g, hb₁_ψ]; linear_combination h0
  have hd_dg : HasDerivAt (deriv g) (iteratedDeriv 2 g 0) 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((hg_diff.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasDerivAt
  have hd_1ω : HasDerivAt (fun z ↦ 1 - ω z) (-deriv ω 0) 0 := by
    have hdω : HasDerivAt ω (deriv ω 0) 0 :=
      (hω_diff.differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasDerivAt
    simpa using hdω.const_sub 1
  have hd_2g : HasDerivAt (fun z ↦ 2 * g z) (2 * deriv g 0) 0 :=
    (hg_diff.differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasDerivAt.const_mul 2
  have hd_ψ : HasDerivAt ψ (deriv ψ 0) 0 :=
    (hψ_diff.differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasDerivAt
  have hdH : HasDerivAt H
      (iteratedDeriv 2 g 0 * (1 - ω 0) + deriv g 0 * (-deriv ω 0) -
        (2 * deriv g 0 * ψ 0 + 2 * g 0 * deriv ψ 0)) 0 :=
    (hd_dg.fun_mul hd_1ω).fun_sub (hd_2g.fun_mul hd_ψ)
  have hdH0 : HasDerivAt H 0 0 :=
    (hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds h0_mem) hH_zero)
  have h1 := hdH.unique hdH0
  rw [hω0, hg0, hω_d0, ← ha₂_g, ← hb₁_ψ, ← hb₂_ψ, h2_eq] at h1
  refine ⟨h2_eq, ?_⟩; rw [ha₃_g]; linear_combination h1 / 2

/-- Second Taylor coefficient of `f ∈ Complex.IsStarlikeOfOrder 0` in terms of its Cayley–Schwarz
map `ω = cayleySchwarzMap (logDerivNormalized f)`: `a₂ = 2 b₁`. -/
theorem IsStarlikeOfOrder.taylorCoeffZero_two_eq {f : ℂ → ℂ} (hf : IsStarlikeOfOrder 0 f) :
    taylorCoeffZero f 2 = 2 * taylorCoeffZero (cayleySchwarzMap (logDerivNormalized f)) 1 :=
  (starlike_zero_cayleySchwarz_coeffs hf).1

/-- Third Taylor coefficient of `f ∈ Complex.IsStarlikeOfOrder 0` in terms of its Cayley–Schwarz
map `ω = cayleySchwarzMap (logDerivNormalized f)`: `a₃ = b₂ + 3 b₁ ^ 2`. -/
theorem IsStarlikeOfOrder.taylorCoeffZero_three_eq {f : ℂ → ℂ} (hf : IsStarlikeOfOrder 0 f) :
    taylorCoeffZero f 3 =
      taylorCoeffZero (cayleySchwarzMap (logDerivNormalized f)) 2 +
        3 * taylorCoeffZero (cayleySchwarzMap (logDerivNormalized f)) 1 ^ 2 :=
  (starlike_zero_cayleySchwarz_coeffs hf).2

/-- Existential Cayley–Schwarz parameterization of `a₂` and `a₃` for
`f ∈ Complex.IsStarlikeOfOrder 0`. -/
theorem IsStarlikeOfOrder.exists_schwarz_taylorCoeffZero_two_three {f : ℂ → ℂ}
    (hf : IsStarlikeOfOrder 0 f) :
    ∃ ω : ℂ → ℂ, IsSchwarzMap ω ∧
      taylorCoeffZero f 2 = 2 * taylorCoeffZero ω 1 ∧
      taylorCoeffZero f 3 = taylorCoeffZero ω 2 + 3 * taylorCoeffZero ω 1 ^ 2 :=
  ⟨cayleySchwarzMap (logDerivNormalized f),
    hf.isSchwarzMap_cayleySchwarzMap_logDerivNormalized,
    hf.taylorCoeffZero_two_eq, hf.taylorCoeffZero_three_eq⟩

private lemma schwarz_taylorCoeffZero_one_two_bounds {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) :
    ‖taylorCoeffZero ω 1‖ ≤ 1 ∧ ‖taylorCoeffZero ω 2‖ ≤ 1 - ‖taylorCoeffZero ω 1‖ ^ 2 := by
  refine ⟨?_, ?_⟩
  · rw [taylorCoeffZero_one, ← dslope_same ω 0]; exact hω.norm_dslope_le_one (mem_ball_self one_pos)
  · rw [taylorCoeffZero_def, taylorCoeffZero_one]; simpa using hω.norm_coeff_two_le

/-- Sharp Nevanlinna second-coefficient bound `‖taylorCoeffZero f 2‖ ≤ 2` for
`f ∈ Complex.IsStarlikeOfOrder 0`. -/
theorem IsStarlikeOfOrder.norm_taylorCoeffZero_two_le {f : ℂ → ℂ} (hf : IsStarlikeOfOrder 0 f) :
    ‖taylorCoeffZero f 2‖ ≤ 2 := by
  obtain ⟨h1, _⟩ :=
    schwarz_taylorCoeffZero_one_two_bounds hf.isSchwarzMap_cayleySchwarzMap_logDerivNormalized
  rw [hf.taylorCoeffZero_two_eq, norm_mul, norm_ofNat]; linarith

/-- Sharp Nevanlinna third-coefficient bound `‖taylorCoeffZero f 3‖ ≤ 3` for
`f ∈ Complex.IsStarlikeOfOrder 0`. -/
theorem IsStarlikeOfOrder.norm_taylorCoeffZero_three_le {f : ℂ → ℂ} (hf : IsStarlikeOfOrder 0 f) :
    ‖taylorCoeffZero f 3‖ ≤ 3 := by
  set ω := cayleySchwarzMap (logDerivNormalized f)
  obtain ⟨h1, h2⟩ :=
    schwarz_taylorCoeffZero_one_two_bounds hf.isSchwarzMap_cayleySchwarzMap_logDerivNormalized
  rw [hf.taylorCoeffZero_three_eq]
  calc
    ‖taylorCoeffZero ω 2 + 3 * taylorCoeffZero ω 1 ^ 2‖
        ≤ ‖taylorCoeffZero ω 2‖ + ‖3 * taylorCoeffZero ω 1 ^ 2‖ := norm_add_le _ _
    _ = ‖taylorCoeffZero ω 2‖ + 3 * ‖taylorCoeffZero ω 1‖ ^ 2 := by
        rw [norm_mul, norm_ofNat, norm_pow]
    _ ≤ (1 - ‖taylorCoeffZero ω 1‖ ^ 2) + 3 * ‖taylorCoeffZero ω 1‖ ^ 2 := by linarith
    _ ≤ 3 := by nlinarith [norm_nonneg (taylorCoeffZero ω 1)]

/-- Sharp Fekete–Szegő / Hankel bound `‖taylorSeqHankelDet f 1 2‖ ≤ 1` (`|a₃ - a₂²| ≤ 1`) for
`f ∈ Complex.IsStarlikeOfOrder 0`. -/
theorem IsStarlikeOfOrder.norm_taylorSeqHankelDet_one_two_le {f : ℂ → ℂ}
    (hf : IsStarlikeOfOrder 0 f) : ‖taylorSeqHankelDet f 1 2‖ ≤ 1 := by
  have hfA : IsNormalizedAnalytic f := (isStarlikeOfOrder_zero_iff.mp hf).1
  set ω := cayleySchwarzMap (logDerivNormalized f)
  obtain ⟨_, h2⟩ :=
    schwarz_taylorCoeffZero_one_two_bounds hf.isSchwarzMap_cayleySchwarzMap_logDerivNormalized
  rw [hfA.taylorSeqHankelDet_one_two, hf.taylorCoeffZero_two_eq, hf.taylorCoeffZero_three_eq,
    show taylorCoeffZero ω 2 + 3 * taylorCoeffZero ω 1 ^ 2 - (2 * taylorCoeffZero ω 1) ^ 2 =
      taylorCoeffZero ω 2 - taylorCoeffZero ω 1 ^ 2 by ring]
  calc
    ‖taylorCoeffZero ω 2 - taylorCoeffZero ω 1 ^ 2‖
        ≤ ‖taylorCoeffZero ω 2‖ + ‖taylorCoeffZero ω 1 ^ 2‖ := norm_sub_le _ _
    _ = ‖taylorCoeffZero ω 2‖ + ‖taylorCoeffZero ω 1‖ ^ 2 := by rw [norm_pow]
    _ ≤ 1 := by linarith

/-- Sharp bound `‖taylorSeqSymmToeplitzDet f 1 2‖ ≤ 5` (`|1 - a₂²| ≤ 5`) for
`f ∈ Complex.IsStarlikeOfOrder 0`. -/
theorem IsStarlikeOfOrder.norm_taylorSeqSymmToeplitzDet_one_two_le {f : ℂ → ℂ}
    (hf : IsStarlikeOfOrder 0 f) : ‖taylorSeqSymmToeplitzDet f 1 2‖ ≤ 5 := by
  have hfA : IsNormalizedAnalytic f := (isStarlikeOfOrder_zero_iff.mp hf).1
  have ha₂ := hf.norm_taylorCoeffZero_two_le
  rw [hfA.taylorSeqSymmToeplitzDet_one_two]
  calc
    ‖1 - taylorCoeffZero f 2 ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖taylorCoeffZero f 2 ^ 2‖ := norm_sub_le _ _
    _ = 1 + ‖taylorCoeffZero f 2‖ ^ 2 := by rw [norm_one, norm_pow]
    _ ≤ 5 := by nlinarith [norm_nonneg (taylorCoeffZero f 2)]

/-- Sharp bound `‖taylorSeqSymmToeplitzDet f 2 2‖ ≤ 13` (`|a₂² - a₃²| ≤ 13`) for
`f ∈ Complex.IsStarlikeOfOrder 0`. -/
theorem IsStarlikeOfOrder.norm_taylorSeqSymmToeplitzDet_two_two_le {f : ℂ → ℂ}
    (hf : IsStarlikeOfOrder 0 f) : ‖taylorSeqSymmToeplitzDet f 2 2‖ ≤ 13 := by
  have ha₂ := hf.norm_taylorCoeffZero_two_le
  have ha₃ := hf.norm_taylorCoeffZero_three_le
  rw [taylorSeqSymmToeplitzDet_two_two]
  calc
    ‖taylorCoeffZero f 2 ^ 2 - taylorCoeffZero f 3 ^ 2‖
        ≤ ‖taylorCoeffZero f 2 ^ 2‖ + ‖taylorCoeffZero f 3 ^ 2‖ := norm_sub_le _ _
    _ = ‖taylorCoeffZero f 2‖ ^ 2 + ‖taylorCoeffZero f 3‖ ^ 2 := by rw [norm_pow, norm_pow]
    _ ≤ 13 := by nlinarith [norm_nonneg (taylorCoeffZero f 2), norm_nonneg (taylorCoeffZero f 3)]

/-- Sharp Ali–Thomas–Vasudevarao bound `‖taylorSeqSymmToeplitzDet f 1 3‖ ≤ 24` for
`f ∈ Complex.IsStarlikeOfOrder 0`. -/
theorem IsStarlikeOfOrder.norm_taylorSeqSymmToeplitzDet_one_three_le {f : ℂ → ℂ}
    (hf : IsStarlikeOfOrder 0 f) : ‖taylorSeqSymmToeplitzDet f 1 3‖ ≤ 24 := by
  have hfA : IsNormalizedAnalytic f := (isStarlikeOfOrder_zero_iff.mp hf).1
  have ha₂ := hf.norm_taylorCoeffZero_two_le
  have ha₃ := hf.norm_taylorCoeffZero_three_le
  set ω := cayleySchwarzMap (logDerivNormalized f)
  obtain ⟨h1, h2⟩ :=
    schwarz_taylorCoeffZero_one_two_bounds hf.isSchwarzMap_cayleySchwarzMap_logDerivNormalized
  have hdiff : ‖taylorCoeffZero f 3 - 2 * taylorCoeffZero f 2 ^ 2‖ ≤ 5 := by
    rw [hf.taylorCoeffZero_two_eq, hf.taylorCoeffZero_three_eq,
      show taylorCoeffZero ω 2 + 3 * taylorCoeffZero ω 1 ^ 2 - 2 * (2 * taylorCoeffZero ω 1) ^ 2 =
        taylorCoeffZero ω 2 - 5 * taylorCoeffZero ω 1 ^ 2 by ring]
    calc
      ‖taylorCoeffZero ω 2 - 5 * taylorCoeffZero ω 1 ^ 2‖
          ≤ ‖taylorCoeffZero ω 2‖ + ‖5 * taylorCoeffZero ω 1 ^ 2‖ := norm_sub_le _ _
      _ = ‖taylorCoeffZero ω 2‖ + 5 * ‖taylorCoeffZero ω 1‖ ^ 2 := by
          rw [norm_mul, norm_ofNat, norm_pow]
      _ ≤ (1 - ‖taylorCoeffZero ω 1‖ ^ 2) + 5 * ‖taylorCoeffZero ω 1‖ ^ 2 := by linarith
      _ ≤ 5 := by nlinarith [norm_nonneg (taylorCoeffZero ω 1)]
  rw [hfA.taylorSeqSymmToeplitzDet_one_three,
    show 1 - 2 * taylorCoeffZero f 2 ^ 2 + 2 * taylorCoeffZero f 2 ^ 2 * taylorCoeffZero f 3 -
        taylorCoeffZero f 3 ^ 2 =
      (1 - 2 * taylorCoeffZero f 2 ^ 2) -
        taylorCoeffZero f 3 * (taylorCoeffZero f 3 - 2 * taylorCoeffZero f 2 ^ 2) by ring]
  calc
    ‖(1 - 2 * taylorCoeffZero f 2 ^ 2) -
        taylorCoeffZero f 3 * (taylorCoeffZero f 3 - 2 * taylorCoeffZero f 2 ^ 2)‖
        ≤ ‖1 - 2 * taylorCoeffZero f 2 ^ 2‖ +
            ‖taylorCoeffZero f 3 * (taylorCoeffZero f 3 - 2 * taylorCoeffZero f 2 ^ 2)‖ :=
          norm_sub_le _ _
    _ ≤ (‖(1 : ℂ)‖ + ‖2 * taylorCoeffZero f 2 ^ 2‖) +
          ‖taylorCoeffZero f 3‖ * ‖taylorCoeffZero f 3 - 2 * taylorCoeffZero f 2 ^ 2‖ :=
        add_le_add (norm_sub_le _ _) (norm_mul _ _).le
    _ = 1 + 2 * ‖taylorCoeffZero f 2‖ ^ 2 +
          ‖taylorCoeffZero f 3‖ * ‖taylorCoeffZero f 3 - 2 * taylorCoeffZero f 2 ^ 2‖ := by
        rw [norm_one, norm_mul, norm_ofNat, norm_pow]
    _ ≤ 1 + 2 * 2 ^ 2 + 3 * 5 := by
        have hsq : ‖taylorCoeffZero f 2‖ ^ 2 ≤ 2 ^ 2 := by
          nlinarith [norm_nonneg (taylorCoeffZero f 2)]
        have hpr : ‖taylorCoeffZero f 3‖ * ‖taylorCoeffZero f 3 - 2 * taylorCoeffZero f 2 ^ 2‖ ≤
            3 * 5 :=
          mul_le_mul ha₃ hdiff (norm_nonneg _) (by norm_num)
        linarith
    _ = 24 := by norm_num

/-- Origin Taylor coefficients of the identity map `id : ℂ → ℂ`. -/
@[simp] theorem taylorCoeffZero_id (n : ℕ) : taylorCoeffZero id n = if n = 1 then 1 else 0 := by
  refine taylorCoeffZero_eq_of_hasSum_on_ball (a := fun k ↦ if k = 1 then 1 else 0)
    (fun z _ ↦ ?_) n
  exact (hasSum_ite_eq (1 : ℕ) z).congr_fun fun k ↦ by split_ifs with hk <;> simp [hk]

/-- Benchmark evaluation: `taylorSeqHankelDet id 1 2 = 0`. -/
@[simp] theorem taylorSeqHankelDet_id_one_two : taylorSeqHankelDet id 1 2 = 0 := by
  rw [isNormalizedAnalytic_id.taylorSeqHankelDet_one_two]; simp

/-- Benchmark evaluation: `taylorSeqHankelDet id 2 2 = 0`. -/
@[simp] theorem taylorSeqHankelDet_id_two_two : taylorSeqHankelDet id 2 2 = 0 := by
  rw [taylorSeqHankelDet_two_two]; simp

/-- Benchmark evaluation: `taylorSeqSymmToeplitzDet id 1 2 = 1`. -/
@[simp] theorem taylorSeqSymmToeplitzDet_id_one_two : taylorSeqSymmToeplitzDet id 1 2 = 1 := by
  rw [isNormalizedAnalytic_id.taylorSeqSymmToeplitzDet_one_two]; simp

/-- Benchmark evaluation: `taylorSeqSymmToeplitzDet id 2 2 = 0`. -/
@[simp] theorem taylorSeqSymmToeplitzDet_id_two_two : taylorSeqSymmToeplitzDet id 2 2 = 0 := by
  rw [taylorSeqSymmToeplitzDet_two_two]; simp

/-- Benchmark evaluation: `taylorSeqSymmToeplitzDet id 1 3 = 1`. -/
@[simp] theorem taylorSeqSymmToeplitzDet_id_one_three : taylorSeqSymmToeplitzDet id 1 3 = 1 := by
  rw [isNormalizedAnalytic_id.taylorSeqSymmToeplitzDet_one_three]; simp

/-- Every `n`-th origin Taylor coefficient of `Complex.koebeFun` equals `(n : ℂ)`. -/
@[simp] theorem taylorCoeffZero_koebeFun (n : ℕ) : taylorCoeffZero koebeFun n = n :=
  taylorCoeffZero_eq_of_hasSum_on_ball
    (fun z hz ↦ by
      rw [koebeFun_apply]
      exact hasSum_coe_mul_geometric_of_norm_lt_one (mem_ball_zero_iff.mp hz)) n

/-- Benchmark evaluation on `Complex.koebeFun`: `taylorSeqHankelDet koebeFun 1 2 = -1`. -/
@[simp] theorem taylorSeqHankelDet_koebeFun_one_two : taylorSeqHankelDet koebeFun 1 2 = -1 := by
  rw [(isStarlikeOfOrder_zero_iff.mp isStarlikeOfOrder_zero_koebeFun).1.taylorSeqHankelDet_one_two]
  norm_num

/-- Benchmark evaluation on `Complex.koebeFun`: `taylorSeqHankelDet koebeFun 2 2 = -1`. -/
@[simp] theorem taylorSeqHankelDet_koebeFun_two_two : taylorSeqHankelDet koebeFun 2 2 = -1 := by
  rw [taylorSeqHankelDet_two_two]; norm_num

/-- Benchmark evaluation on `Complex.koebeFun`: `taylorSeqSymmToeplitzDet koebeFun 1 2 = -3`. -/
@[simp] theorem taylorSeqSymmToeplitzDet_koebeFun_one_two :
    taylorSeqSymmToeplitzDet koebeFun 1 2 = -3 := by
  rw [(isStarlikeOfOrder_zero_iff.mp
    isStarlikeOfOrder_zero_koebeFun).1.taylorSeqSymmToeplitzDet_one_two]; norm_num

/-- Benchmark evaluation on `Complex.koebeFun`: `taylorSeqSymmToeplitzDet koebeFun 2 2 = -5`. -/
@[simp] theorem taylorSeqSymmToeplitzDet_koebeFun_two_two :
    taylorSeqSymmToeplitzDet koebeFun 2 2 = -5 := by
  rw [taylorSeqSymmToeplitzDet_two_two]; norm_num

/-- Benchmark evaluation on `Complex.koebeFun`: `taylorSeqSymmToeplitzDet koebeFun 3 2 = -7`. -/
@[simp] theorem taylorSeqSymmToeplitzDet_koebeFun_three_two :
    taylorSeqSymmToeplitzDet koebeFun 3 2 = -7 := by
  rw [taylorSeqSymmToeplitzDet_three_two]; norm_num

/-- Benchmark evaluation on `Complex.koebeFun`: `taylorSeqSymmToeplitzDet koebeFun 1 3 = 8`. -/
@[simp] theorem taylorSeqSymmToeplitzDet_koebeFun_one_three :
    taylorSeqSymmToeplitzDet koebeFun 1 3 = 8 := by
  rw [(isStarlikeOfOrder_zero_iff.mp
    isStarlikeOfOrder_zero_koebeFun).1.taylorSeqSymmToeplitzDet_one_three]; norm_num

/-- Benchmark evaluation on `Complex.koebeFun`: `taylorSeqSymmToeplitzDet koebeFun 2 3 = 12`. -/
@[simp] theorem taylorSeqSymmToeplitzDet_koebeFun_two_three :
    taylorSeqSymmToeplitzDet koebeFun 2 3 = 12 := by
  rw [taylorSeqSymmToeplitzDet_two_three]; norm_num

private lemma rotatedKoebeFun_eq_inv_mul_comp (θ : ℝ) :
    rotatedKoebeFun θ =
      fun z ↦ (Complex.exp ((θ : ℂ) * I))⁻¹ * koebeFun (Complex.exp ((θ : ℂ) * I) * z) := by
  ext z; rw [rotatedKoebeFun_eq_exp_mul_koebeFun, ← Complex.exp_neg, neg_mul]

/-- Every rotated Koebe function `Complex.rotatedKoebeFun θ` belongs to
`Complex.IsStarlikeOfOrder 0`. -/
theorem isStarlikeOfOrder_zero_rotatedKoebeFun (θ : ℝ) :
    IsStarlikeOfOrder 0 (rotatedKoebeFun θ) := by
  rw [rotatedKoebeFun_eq_inv_mul_comp]
  exact isStarlikeOfOrder_zero_koebeFun.inv_mul_comp_mul (Complex.norm_exp_ofReal_mul_I θ)

/-- Positive-order Taylor coefficients of `Complex.rotatedKoebeFun θ`:
`taylorCoeffZero (rotatedKoebeFun θ) (m + 1) = (m + 1) * exp (θ * I) ^ m`. -/
@[local simp] private theorem taylorCoeffZero_rotatedKoebeFun_succ (θ : ℝ) (m : ℕ) :
    taylorCoeffZero (rotatedKoebeFun θ) (m + 1) =
      ((m + 1 : ℕ) : ℂ) * Complex.exp ((θ : ℂ) * I) ^ m := by
  have hk := (isStarlikeOfOrder_zero_iff.mp isStarlikeOfOrder_zero_koebeFun).1.differentiableOn
  rw [rotatedKoebeFun_eq_inv_mul_comp,
    taylorCoeffZero_inv_mul_comp_mul hk (Complex.exp_ne_zero _) (by omega : 1 ≤ m + 1),
    Nat.add_sub_cancel, taylorCoeffZero_koebeFun]
  ring

/-- Every rotated Koebe function attains `‖taylorSeqHankelDet (rotatedKoebeFun θ) 1 2‖ = 1`. -/
@[simp] theorem norm_taylorSeqHankelDet_rotatedKoebeFun_one_two (θ : ℝ) :
    ‖taylorSeqHankelDet (rotatedKoebeFun θ) 1 2‖ = 1 := by
  have hk := (isStarlikeOfOrder_zero_iff.mp isStarlikeOfOrder_zero_koebeFun).1.differentiableOn
  rw [rotatedKoebeFun_eq_inv_mul_comp,
    norm_taylorSeqHankelDet_inv_mul_comp_mul hk (Complex.norm_exp_ofReal_mul_I θ) le_rfl 2,
    taylorSeqHankelDet_koebeFun_one_two, norm_neg, norm_one]

/-- Every rotated Koebe function attains `‖taylorSeqHankelDet (rotatedKoebeFun θ) 2 2‖ = 1`. -/
@[simp] theorem norm_taylorSeqHankelDet_rotatedKoebeFun_two_two (θ : ℝ) :
    ‖taylorSeqHankelDet (rotatedKoebeFun θ) 2 2‖ = 1 := by
  have hk := (isStarlikeOfOrder_zero_iff.mp isStarlikeOfOrder_zero_koebeFun).1.differentiableOn
  rw [rotatedKoebeFun_eq_inv_mul_comp,
    norm_taylorSeqHankelDet_inv_mul_comp_mul hk (Complex.norm_exp_ofReal_mul_I θ)
      (by omega : 1 ≤ 2) 2,
    taylorSeqHankelDet_koebeFun_two_two, norm_neg, norm_one]

private lemma exp_pi_div_two_mul_I_eq : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * I) = I := by
  rw [ofReal_div, ofReal_ofNat, Complex.exp_pi_div_two_mul_I]

/-- Sharpness attainment on `IsStarlikeOfOrder 0`:
`‖taylorSeqSymmToeplitzDet (rotatedKoebeFun (Real.pi / 2)) 1 2‖ = 5`. -/
theorem norm_taylorSeqSymmToeplitzDet_rotatedKoebeFun_pi_div_two_one_two :
    ‖taylorSeqSymmToeplitzDet (rotatedKoebeFun (Real.pi / 2)) 1 2‖ = 5 := by
  have hA := (isStarlikeOfOrder_zero_iff.mp
    (isStarlikeOfOrder_zero_rotatedKoebeFun (Real.pi / 2))).1
  rw [hA.taylorSeqSymmToeplitzDet_one_two, show (2 : ℕ) = 1 + 1 from rfl,
    taylorCoeffZero_rotatedKoebeFun_succ, exp_pi_div_two_mul_I_eq]
  simp only [Nat.cast_add, Nat.cast_one, pow_one, mul_pow]
  norm_num

/-- Sharpness attainment on `IsStarlikeOfOrder 0`:
`‖taylorSeqSymmToeplitzDet (rotatedKoebeFun (Real.pi / 2)) 2 2‖ = 13`. -/
theorem norm_taylorSeqSymmToeplitzDet_rotatedKoebeFun_pi_div_two_two_two :
    ‖taylorSeqSymmToeplitzDet (rotatedKoebeFun (Real.pi / 2)) 2 2‖ = 13 := by
  rw [taylorSeqSymmToeplitzDet_two_two, show (2 : ℕ) = 1 + 1 from rfl,
    show (3 : ℕ) = 2 + 1 from rfl, taylorCoeffZero_rotatedKoebeFun_succ,
    taylorCoeffZero_rotatedKoebeFun_succ, exp_pi_div_two_mul_I_eq]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, pow_one, mul_pow, I_sq]
  norm_num

/-- Sharpness attainment on `IsStarlikeOfOrder 0`:
`‖taylorSeqSymmToeplitzDet (rotatedKoebeFun (Real.pi / 2)) 1 3‖ = 24`. -/
theorem norm_taylorSeqSymmToeplitzDet_rotatedKoebeFun_pi_div_two_one_three :
    ‖taylorSeqSymmToeplitzDet (rotatedKoebeFun (Real.pi / 2)) 1 3‖ = 24 := by
  have hA := (isStarlikeOfOrder_zero_iff.mp
    (isStarlikeOfOrder_zero_rotatedKoebeFun (Real.pi / 2))).1
  rw [hA.taylorSeqSymmToeplitzDet_one_three, show (2 : ℕ) = 1 + 1 from rfl,
    show (3 : ℕ) = 2 + 1 from rfl, taylorCoeffZero_rotatedKoebeFun_succ,
    taylorCoeffZero_rotatedKoebeFun_succ, exp_pi_div_two_mul_I_eq]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, pow_one, mul_pow, I_sq]
  norm_num

end StarlikeBoundsAndBenchmarks

end Complex
