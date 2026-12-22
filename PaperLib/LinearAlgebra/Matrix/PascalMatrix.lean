module

public import PaperLib.LinearAlgebra.Matrix.RcfMatrix
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Pascal Matrices, Binomial Transforms, and Semi-Infinite Matrix Pairings

Alternating binomial orthogonality over arbitrary rings, involutive sequence and finite-matrix
binomial transforms, Cholesky/LU factorization and signed dual inversion of finite Pascal matrices,
and row-finite/column-finite semi-infinite matrix pairings and finite-bandwidth subalgebras.

## Main declarations

* `Nat.sum_alternating_choose_mul_choose`, `Nat.sum_alternating_add_choose_mul_choose`.
* `Function.binomialTransformSeq`, `Function.binomialTransformSeq_involutive`,
  `Function.binomialTransform`.
* `Matrix.lowerPascal`, `Matrix.upperPascal`, `Matrix.symmPascal`, `Matrix.dualPascal`,
  `Matrix.altSignDiag`, `Matrix.binomialTransformMatrix`, `Matrix.inv_lowerPascal`,
  `Matrix.inv_symmPascal_eq_altSignDiag_mul_dualPascal`, `Matrix.posDef_symmPascal`.
* `Matrix.IsRowFiniteMatrix`, `Matrix.IsColFiniteMatrix`, `Matrix.HasFiniteBandwidth`,
  `Matrix.finiteBandwidthSubalgebra`, `Matrix.semiInfMul`, `Matrix.lowerPascalInf`,
  `Matrix.symmPascalInf`, `Matrix.altSignDiagInf`, `Matrix.binomialTransformInf`.

## References

* W. Riley Casper, Ignacio Zurrián, *The Pascal Matrix, Commuting Tridiagonal Operators and
  Fourier Algebras*, arXiv:2407.21680 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Alternating binomial orthogonality -/

namespace Nat

private lemma sum_alternating_choose_mul_choose_int (x x' : ℕ) :
    ∑ y ∈ Finset.range (x + 1), (-1 : ℤ) ^ y * (Nat.choose x y : ℤ) * (Nat.choose y x' : ℤ) =
      if x = x' then (-1 : ℤ) ^ x else 0 := by
  rcases lt_or_ge x x' with hlt | hle
  · simp only [ne_of_lt hlt, ↓reduceIte]
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    have hyx' : y < x' := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)) hlt
    simp [Nat.choose_eq_zero_of_lt hyx']
  · rw [show x + 1 = x' + (x - x' + 1) by omega, Finset.sum_range_add]
    have hfirst :
        ∑ y ∈ Finset.range x', (-1 : ℤ) ^ y * (Nat.choose x y : ℤ) * (Nat.choose y x' : ℤ) = 0 :=
      Finset.sum_eq_zero fun y hy ↦ by simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hy)]
    rw [hfirst, zero_add]
    have hcongr :
        (∑ m ∈ Finset.range (x - x' + 1),
            (-1 : ℤ) ^ (x' + m) * (Nat.choose x (x' + m) : ℤ) * (Nat.choose (x' + m) x' : ℤ)) =
          ((-1 : ℤ) ^ x' * (Nat.choose x x' : ℤ)) *
            ∑ m ∈ Finset.range (x - x' + 1), (-1 : ℤ) ^ m * (Nat.choose (x - x') m : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hcm := Nat.choose_mul (n := x) (k := x' + m) (s := x') (Nat.le_add_right x' m)
      rw [Nat.add_sub_cancel_left] at hcm
      have hcmZ : (Nat.choose x (x' + m) : ℤ) * (Nat.choose (x' + m) x' : ℤ) =
          (Nat.choose x x' : ℤ) * (Nat.choose (x - x') m : ℤ) := by exact_mod_cast hcm
      rw [pow_add, mul_assoc ((-1 : ℤ) ^ x' * (-1 : ℤ) ^ m), hcmZ]; ring
    rw [hcongr, Int.alternating_sum_range_choose]
    by_cases hxx' : x = x'
    · subst hxx'; simp
    · simp [hxx', show x - x' ≠ 0 by omega]

/-- Alternating binomial orthogonality over any ring `R`:
$\sum_{y=0}^x (-1)^y \binom{x}{y} \binom{y}{x'} = (-1)^x \delta_{x, x'}$. -/
theorem sum_alternating_choose_mul_choose {R : Type*} [Ring R] (x x' : ℕ) :
    ∑ y ∈ Finset.range (x + 1), (-1 : R) ^ y * (Nat.choose x y : R) * (Nat.choose y x' : R) =
      if x = x' then (-1 : R) ^ x else 0 := by
  have h := congr_arg (Int.castRingHom R) (sum_alternating_choose_mul_choose_int x x')
  simpa only [map_sum, map_mul, map_pow, map_neg, map_one, Int.coe_castRingHom, Int.cast_natCast,
    Int.cast_ite, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_zero] using h

/-- Shifted-sign alternating binomial orthogonality over any ring `R`:
$\sum_{y=0}^x (-1)^{y + x'} \binom{x}{y} \binom{y}{x'} = \delta_{x, x'}$. -/
theorem sum_alternating_add_choose_mul_choose {R : Type*} [Ring R] (x x' : ℕ) :
    ∑ y ∈ Finset.range (x + 1),
        (-1 : R) ^ (y + x') * (Nat.choose x y : R) * (Nat.choose y x' : R) =
      if x = x' then 1 else 0 := by
  have hfactor :
      (∑ y ∈ Finset.range (x + 1),
          (-1 : R) ^ (y + x') * (Nat.choose x y : R) * (Nat.choose y x' : R)) =
        (-1 : R) ^ x' * ∑ y ∈ Finset.range (x + 1),
          (-1 : R) ^ y * (Nat.choose x y : R) * (Nat.choose y x' : R) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [add_comm y x', pow_add]; simp only [mul_assoc]
  rw [hfactor, sum_alternating_choose_mul_choose]
  split_ifs with h
  · subst h; rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  · rw [mul_zero]

end Nat

/-! ### 2. Sequence binomial transform -/

namespace Function

section Ring
variable {R : Type*} [Ring R]

/-- The sequence binomial transform sending `a : ℕ → R` to
`n ↦ ∑ k ∈ Finset.range (n + 1), (-1)^k * C(n, k) * a k`. -/
def binomialTransformSeq (a : ℕ → R) (n : ℕ) : R :=
  ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * (Nat.choose n k : R) * a k

theorem binomialTransformSeq_def (a : ℕ → R) :
    binomialTransformSeq a =
      fun n ↦ ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * (Nat.choose n k : R) * a k := rfl

@[simp, grind =] theorem binomialTransformSeq_apply (a : ℕ → R) (n : ℕ) :
    binomialTransformSeq a n =
      ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * (Nat.choose n k : R) * a k := rfl

@[simp] theorem binomialTransformSeq_zero : binomialTransformSeq (0 : ℕ → R) = 0 := by ext n; simp

@[simp] theorem binomialTransformSeq_add (a b : ℕ → R) :
    binomialTransformSeq (a + b) = binomialTransformSeq a + binomialTransformSeq b := by
  ext n; simp only [Pi.add_apply, binomialTransformSeq_apply, mul_add, Finset.sum_add_distrib]

@[simp] theorem binomialTransformSeq_smul (c : R) (a : ℕ → R) :
    binomialTransformSeq (c • a) = c • binomialTransformSeq a := by
  ext n; simp only [Pi.smul_apply, smul_eq_mul, binomialTransformSeq_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let z : ℤ := (-1) ^ k * Nat.choose n k
  have hz : (z : R) = (-1 : R) ^ k * (Nat.choose n k : R) := by simp [z]
  rw [← hz, ← mul_assoc (z : R) c (a k), (Int.cast_commute z c).eq, mul_assoc]

/-- The sequence binomial transform is involutive on `ℕ → R` over any ring `R`. -/
theorem binomialTransformSeq_involutive :
    Function.Involutive (binomialTransformSeq (R := R)) := by
  intro a; ext n; simp only [binomialTransformSeq_apply]
  have hextend :
      (∑ y ∈ Finset.range (n + 1),
          (-1 : R) ^ y * (Nat.choose n y : R) *
            ∑ x' ∈ Finset.range (y + 1), (-1 : R) ^ x' * (Nat.choose y x' : R) * a x') =
        ∑ y ∈ Finset.range (n + 1), ∑ x' ∈ Finset.range (n + 1),
          ((-1 : R) ^ (y + x') * (Nat.choose n y : R) * (Nat.choose y x' : R)) * a x' := by
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hyn : y + 1 ≤ n + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hy))
    have hsub :
        (∑ x' ∈ Finset.range (y + 1), (-1 : R) ^ x' * (Nat.choose y x' : R) * a x') =
          ∑ x' ∈ Finset.range (n + 1), (-1 : R) ^ x' * (Nat.choose y x' : R) * a x' :=
      Finset.sum_subset (Finset.range_mono hyn) fun x' _ hx' ↦ by
        have hyx' : y < x' := Nat.lt_of_succ_le (not_lt.mp (mt Finset.mem_range.mpr hx'))
        simp [Nat.choose_eq_zero_of_lt hyx']
    rw [hsub, Finset.mul_sum]; refine Finset.sum_congr rfl fun x' _ ↦ ?_
    have hcomm := (Nat.cast_commute (Nat.choose n y) ((-1 : R) ^ x')).eq
    rw [← mul_assoc _ _ (a x'), ← mul_assoc _ _ (Nat.choose y x' : R),
      mul_assoc ((-1 : R) ^ y), hcomm, ← mul_assoc, ← pow_add]
  rw [hextend, Finset.sum_comm]
  simp_rw [← Finset.sum_mul, Nat.sum_alternating_add_choose_mul_choose]; simp [Finset.mem_range]

@[simp] theorem binomialTransformSeq_binomialTransformSeq (a : ℕ → R) :
    binomialTransformSeq (binomialTransformSeq a) = a := binomialTransformSeq_involutive a

end Ring

/-- The sequence binomial transform bundled as a self-inverse `R`-linear equivalence on `ℕ → R`. -/
def binomialTransform (R : Type*) [Ring R] : (ℕ → R) ≃ₗ[R] (ℕ → R) where
  toFun := binomialTransformSeq
  map_add' := binomialTransformSeq_add
  map_smul' := binomialTransformSeq_smul
  invFun := binomialTransformSeq
  left_inv := binomialTransformSeq_involutive
  right_inv := binomialTransformSeq_involutive

theorem binomialTransform_def (R : Type*) [Ring R] :
    ⇑(binomialTransform R) = binomialTransformSeq (R := R) := rfl

@[simp, grind =] theorem binomialTransform_apply {R : Type*} [Ring R] (a : ℕ → R) :
    binomialTransform R a = binomialTransformSeq a := rfl

@[simp] theorem binomialTransform_symm (R : Type*) [Ring R] :
    (binomialTransform R).symm = binomialTransform R := rfl

end Function

/-! ### 3. Finite Pascal matrices -/

namespace Matrix

section Semiring
variable (N : ℕ) (R : Type*) [Semiring R]

/-- The `N × N` lower-triangular Pascal matrix $\Psi_N$ with `(j, k)` entry $\binom{j}{k}$. -/
def lowerPascal : Matrix (Fin N) (Fin N) R := Matrix.of fun j k ↦ (Nat.choose j k : R)

theorem lowerPascal_def : lowerPascal N R = Matrix.of fun j k : Fin N ↦ (Nat.choose j k : R) := rfl

@[simp, grind =] theorem lowerPascal_apply (j k : Fin N) :
    lowerPascal N R j k = (Nat.choose j k : R) := rfl

/-- The `N × N` upper-triangular Pascal matrix $\Psi_N^{\mathsf{T}}$ with `(j, k)` entry
$\binom{k}{j}$. -/
def upperPascal : Matrix (Fin N) (Fin N) R := Matrix.of fun j k ↦ (Nat.choose k j : R)

theorem upperPascal_def : upperPascal N R = Matrix.of fun j k : Fin N ↦ (Nat.choose k j : R) := rfl

@[simp, grind =] theorem upperPascal_apply (j k : Fin N) :
    upperPascal N R j k = (Nat.choose k j : R) := rfl

@[simp] theorem transpose_lowerPascal : (lowerPascal N R)ᵀ = upperPascal N R := by ext j k; rfl

@[simp] theorem transpose_upperPascal : (upperPascal N R)ᵀ = lowerPascal N R := by ext j k; rfl

/-- The `N × N` symmetric Pascal matrix $T_N$ with `(j, k)` entry $\binom{j + k}{j}$. -/
def symmPascal : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun j k ↦ (Nat.choose ((j : ℕ) + (k : ℕ)) (j : ℕ) : R)

theorem symmPascal_def :
    symmPascal N R = Matrix.of fun j k : Fin N ↦ (Nat.choose ((j : ℕ) + (k : ℕ)) (j : ℕ) : R) := rfl

@[simp, grind =] theorem symmPascal_apply (j k : Fin N) :
    symmPascal N R j k = (Nat.choose ((j : ℕ) + (k : ℕ)) (j : ℕ) : R) := rfl

/-- The `N × N` dual Pascal matrix $S_N = \Psi_N^{\mathsf{T}} \Psi_N$. -/
def dualPascal : Matrix (Fin N) (Fin N) R := (lowerPascal N R)ᵀ * lowerPascal N R

theorem dualPascal_def : dualPascal N R = (lowerPascal N R)ᵀ * lowerPascal N R := rfl

@[simp, grind =] theorem dualPascal_apply (j k : Fin N) :
    dualPascal N R j k = ∑ l : Fin N, (Nat.choose l j : R) * (Nat.choose l k : R) := by
  simp [dualPascal_def, Matrix.mul_apply]

/-- `Matrix.lowerPascal N R` is lower-triangular. -/
theorem isLowerTriangular_lowerPascal : (lowerPascal N R).IsLowerTriangular := fun j k hjk ↦ by
  change (j : ℕ) < (k : ℕ) at hjk; simp [Nat.choose_eq_zero_of_lt hjk]

/-- `Matrix.upperPascal N R` is upper-triangular. -/
theorem isUpperTriangular_upperPascal : (upperPascal N R).IsUpperTriangular := fun j k hkj ↦ by
  change (k : ℕ) < (j : ℕ) at hkj; simp [Nat.choose_eq_zero_of_lt hkj]

/-- Cholesky/LU factorization $T_N = \Psi_N \Psi_N^{\mathsf{T}}$ over any semiring `R`. -/
theorem symmPascal_eq_lowerPascal_mul_transpose :
    symmPascal N R = lowerPascal N R * (lowerPascal N R)ᵀ := by
  ext j k
  simp only [symmPascal_apply, transpose_lowerPascal, Matrix.mul_apply, lowerPascal_apply,
    upperPascal_apply]
  have hvand : Nat.choose ((j : ℕ) + (k : ℕ)) (j : ℕ) =
      ∑ l : Fin N, Nat.choose (j : ℕ) l * Nat.choose (k : ℕ) l := by
    rw [Nat.add_comm (j : ℕ) (k : ℕ), Nat.add_choose_eq,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun l m ↦ Nat.choose (k : ℕ) l * Nat.choose (j : ℕ) m),
      Fin.sum_univ_eq_sum_range (fun l ↦ Nat.choose (j : ℕ) l * Nat.choose (k : ℕ) l)]
    have hsymm :
        (∑ l ∈ Finset.range ((j : ℕ) + 1),
            Nat.choose (k : ℕ) l * Nat.choose (j : ℕ) ((j : ℕ) - l)) =
          ∑ l ∈ Finset.range ((j : ℕ) + 1), Nat.choose (j : ℕ) l * Nat.choose (k : ℕ) l :=
      Finset.sum_congr rfl fun l hl ↦ by
        rw [Nat.choose_symm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)), Nat.mul_comm]
    rw [hsymm]
    exact Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt j.isLt)) fun l _ hl ↦ by
      simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_succ_le (not_lt.mp (mt Finset.mem_range.mpr hl)))]
  calc
    (Nat.choose ((j : ℕ) + (k : ℕ)) (j : ℕ) : R)
      = ((∑ l : Fin N, Nat.choose (j : ℕ) l * Nat.choose (k : ℕ) l : ℕ) : R) := by rw [hvand]
    _ = ∑ l : Fin N, (Nat.choose (j : ℕ) l : R) * (Nat.choose (k : ℕ) l : R) := by
      simp [Nat.cast_sum]

@[simp] theorem symmPascal_transpose : (symmPascal N R)ᵀ = symmPascal N R := by
  ext j k; simp only [transpose_apply, symmPascal_apply]
  rw [Nat.add_comm (k : ℕ) (j : ℕ), Nat.choose_symm_add]

/-- `Matrix.symmPascal N R` is symmetric over any semiring `R`. -/
theorem symmPascal_isSymm : (symmPascal N R).IsSymm := symmPascal_transpose N R

@[simp] theorem dualPascal_transpose : (dualPascal N R)ᵀ = dualPascal N R := by
  ext j k; simp only [transpose_apply, dualPascal_apply]
  exact Finset.sum_congr rfl fun l _ ↦ (Nat.cast_commute (Nat.choose l k) (Nat.choose l j : R)).eq

/-- `Matrix.dualPascal N R` is symmetric over any semiring `R`. -/
theorem dualPascal_isSymm : (dualPascal N R).IsSymm := dualPascal_transpose N R

end Semiring

/-- Over `ℝ`, the symmetric Pascal matrix `symmPascal N ℝ` is Hermitian. -/
theorem symmPascal_isHermitian (N : ℕ) : (symmPascal N ℝ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact symmPascal_transpose N ℝ

section Ring
variable (N : ℕ) (R : Type*) [Ring R]

/-- The `N × N` alternating sign diagonal matrix $\Lambda_N = \mathrm{diag}(1, -1, \dots,
(-1)^{N - 1})$. -/
def altSignDiag : Matrix (Fin N) (Fin N) R := Matrix.diagonal fun j : Fin N ↦ (-1 : R) ^ (j : ℕ)

theorem altSignDiag_def :
    altSignDiag N R = Matrix.diagonal fun j : Fin N ↦ (-1 : R) ^ (j : ℕ) := rfl

@[simp, grind =] theorem altSignDiag_apply (j k : Fin N) :
    altSignDiag N R j k = if j = k then (-1 : R) ^ (j : ℕ) else 0 :=
  Matrix.diagonal_apply (fun i : Fin N ↦ (-1 : R) ^ (i : ℕ)) j k

/-- The `N × N` finite binomial transform matrix $B_N = \Psi_N \Lambda_N$. -/
def binomialTransformMatrix : Matrix (Fin N) (Fin N) R := lowerPascal N R * altSignDiag N R

theorem binomialTransformMatrix_def :
    binomialTransformMatrix N R = lowerPascal N R * altSignDiag N R := rfl

@[simp, grind =] theorem binomialTransformMatrix_apply (j k : Fin N) :
    binomialTransformMatrix N R j k = (-1 : R) ^ (k : ℕ) * (Nat.choose j k : R) := by
  rw [binomialTransformMatrix_def, altSignDiag_def, Matrix.mul_diagonal]
  exact (Nat.cast_commute (Nat.choose j k) ((-1 : R) ^ (k : ℕ))).eq

/-- Action of `binomialTransformMatrix N R` on the length-`N` prefix of `a : ℕ → R` recovers
`Function.binomialTransformSeq a`. -/
theorem mulVec_binomialTransformMatrix (a : ℕ → R) (j : Fin N) :
    (binomialTransformMatrix N R *ᵥ fun k : Fin N ↦ a k) j =
      Function.binomialTransformSeq a j := by
  simp only [Matrix.mulVec, dotProduct, binomialTransformMatrix_apply,
    Function.binomialTransformSeq_apply]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (-1 : R) ^ k * (Nat.choose (j : ℕ) k : R) * a k)]
  refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt j.isLt)) fun k _ hk ↦ ?_).symm
  simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_succ_le (not_lt.mp (mt Finset.mem_range.mpr hk)))]

@[simp] theorem altSignDiag_transpose : (altSignDiag N R)ᵀ = altSignDiag N R := by
  rw [altSignDiag_def, Matrix.diagonal_transpose]

/-- `Matrix.altSignDiag N R` is an involution: $\Lambda_N^2 = I_N$. -/
@[simp] theorem altSignDiag_mul_self : altSignDiag N R * altSignDiag N R = 1 := by
  rw [altSignDiag_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (n := Fin N) (α := R) with j
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

/-- `Matrix.binomialTransformMatrix N R` is an involution over any ring `R`:
$(\Psi_N \Lambda_N)^2 = I_N$. -/
@[simp] theorem binomialTransformMatrix_mul_self :
    binomialTransformMatrix N R * binomialTransformMatrix N R = 1 := by
  ext j k; rw [Matrix.mul_apply, Matrix.one_apply]; simp only [binomialTransformMatrix_apply]
  rw [Fin.sum_univ_eq_sum_range (fun y ↦
    (-1 : R) ^ y * (Nat.choose (j : ℕ) y : R) * ((-1 : R) ^ (k : ℕ) * (Nat.choose y (k : ℕ) : R)))]
  have hsub :
      (∑ y ∈ Finset.range N,
          (-1 : R) ^ y * (Nat.choose j y : R) * ((-1 : R) ^ (k : ℕ) * (Nat.choose y k : R))) =
        ∑ y ∈ Finset.range ((j : ℕ) + 1),
          (-1 : R) ^ (y + (k : ℕ)) * (Nat.choose j y : R) * (Nat.choose y k : R) := by
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt j.isLt)) fun y _ hy ↦ by
      simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_succ_le (not_lt.mp (mt Finset.mem_range.mpr hy)))]]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hcomm := (Nat.cast_commute (Nat.choose j y) ((-1 : R) ^ (k : ℕ))).eq
    rw [← mul_assoc _ _ (Nat.choose y k : R), mul_assoc ((-1 : R) ^ y), hcomm,
      ← mul_assoc, ← pow_add]
  rw [hsub, Nat.sum_alternating_add_choose_mul_choose]; simp [Fin.ext_iff]

/-- Right inverse identity $\Psi_N (\Lambda_N \Psi_N \Lambda_N) = I_N$ over any ring `R`. -/
theorem lowerPascal_mul_altSignDiag_conj :
    lowerPascal N R * (altSignDiag N R * lowerPascal N R * altSignDiag N R) = 1 := by
  calc
    lowerPascal N R * (altSignDiag N R * lowerPascal N R * altSignDiag N R)
      = binomialTransformMatrix N R * binomialTransformMatrix N R := by
          simp only [binomialTransformMatrix_def, Matrix.mul_assoc]
    _ = 1 := binomialTransformMatrix_mul_self N R

/-- Left inverse identity $(\Lambda_N \Psi_N \Lambda_N) \Psi_N = I_N$ over any ring `R`. -/
theorem altSignDiag_conj_mul_lowerPascal :
    (altSignDiag N R * lowerPascal N R * altSignDiag N R) * lowerPascal N R = 1 := by
  calc
    (altSignDiag N R * lowerPascal N R * altSignDiag N R) * lowerPascal N R
      = altSignDiag N R *
          ((binomialTransformMatrix N R * binomialTransformMatrix N R) * altSignDiag N R) := by
          simp only [binomialTransformMatrix_def, Matrix.mul_assoc, altSignDiag_mul_self,
            Matrix.mul_one]
    _ = 1 := by rw [binomialTransformMatrix_mul_self, Matrix.one_mul, altSignDiag_mul_self]

private lemma sum_range_neg_one_pow (m : ℕ) :
    ∑ j ∈ Finset.range m, (-1 : R) ^ j = if Odd m then 1 else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]; simp only [Nat.odd_add_one]
    by_cases hm : Odd m
    · simp [hm, Odd.neg_one_pow hm]
    · simp [hm, Even.neg_one_pow (Nat.not_odd_iff_even.mp hm)]

/-- Trace of `Matrix.altSignDiag N R`: `1` if `N` is odd and `0` if `N` is even. -/
theorem trace_altSignDiag : Matrix.trace (altSignDiag N R) = if Odd N then 1 else 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, altSignDiag_apply, ↓reduceIte]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (-1 : R) ^ j)]
  exact sum_range_neg_one_pow R N

/-- Trace of `Matrix.binomialTransformMatrix N R`: `1` if `N` is odd and `0` if `N` is even. -/
theorem trace_binomialTransformMatrix :
    Matrix.trace (binomialTransformMatrix N R) = if Odd N then 1 else 0 := by
  have hdiag : Matrix.diag (binomialTransformMatrix N R) = Matrix.diag (altSignDiag N R) := by
    ext j; simp
  rw [Matrix.trace, hdiag, ← Matrix.trace, trace_altSignDiag]

end Ring

private lemma upperPascal_mul_altSignDiag_conj (N : ℕ) (R : Type*) [Ring R] :
    upperPascal N R * (altSignDiag N R * upperPascal N R * altSignDiag N R) = 1 := by
  have hZ : upperPascal N ℤ * (altSignDiag N ℤ * upperPascal N ℤ * altSignDiag N ℤ) = 1 := by
    have ht := congr_arg Matrix.transpose (altSignDiag_conj_mul_lowerPascal N ℤ)
    simpa only [Matrix.transpose_mul, altSignDiag_transpose, transpose_lowerPascal,
      Matrix.transpose_one, Matrix.mul_assoc] using ht
  ext j k
  have hjk := congr_arg (Int.castRingHom R) (congr_fun (congr_fun hZ j) k)
  simpa only [Matrix.mul_apply, upperPascal_apply, altSignDiag_apply, Matrix.one_apply,
    map_sum, map_mul, Int.coe_castRingHom, Int.cast_natCast, Int.cast_ite, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_zero] using hjk

section CommRing
variable (N : ℕ) (R : Type*) [CommRing R]

/-- `Matrix.lowerPascal N R` is unimodular: $\det \Psi_N = 1$. -/
@[simp] theorem det_lowerPascal : (lowerPascal N R).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular (lowerPascal N R) (isLowerTriangular_lowerPascal N R)]; simp

/-- `Matrix.upperPascal N R` is unimodular: $\det \Psi_N^{\mathsf{T}} = 1$. -/
@[simp] theorem det_upperPascal : (upperPascal N R).det = 1 := by
  rw [← transpose_lowerPascal, Matrix.det_transpose, det_lowerPascal]

/-- `Matrix.symmPascal N R` is unimodular: $\det T_N = 1$. -/
@[simp] theorem det_symmPascal : (symmPascal N R).det = 1 := by
  rw [symmPascal_eq_lowerPascal_mul_transpose, Matrix.det_mul, Matrix.det_transpose,
    det_lowerPascal, one_mul]

/-- `Matrix.lowerPascal N R` is a unit in `Matrix (Fin N) (Fin N) R`. -/
theorem isUnit_lowerPascal : IsUnit (lowerPascal N R) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (by simp)

/-- `Matrix.upperPascal N R` is a unit in `Matrix (Fin N) (Fin N) R`. -/
theorem isUnit_upperPascal : IsUnit (upperPascal N R) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (by simp)

/-- `Matrix.symmPascal N R` is a unit in `Matrix (Fin N) (Fin N) R`. -/
theorem isUnit_symmPascal : IsUnit (symmPascal N R) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (by simp)

/-- Explicit inverse $\Psi_N^{-1} = \Lambda_N \Psi_N \Lambda_N$. -/
theorem inv_lowerPascal :
    (lowerPascal N R)⁻¹ = altSignDiag N R * lowerPascal N R * altSignDiag N R :=
  Matrix.inv_eq_right_inv (lowerPascal_mul_altSignDiag_conj N R)

/-- Explicit inverse $T_N^{-1} = \Lambda_N S_N \Lambda_N$ via the dual Pascal matrix. -/
theorem inv_symmPascal_eq_altSignDiag_mul_dualPascal :
    (symmPascal N R)⁻¹ = altSignDiag N R * dualPascal N R * altSignDiag N R := by
  refine Matrix.inv_eq_right_inv ?_
  have hD : dualPascal N R =
      upperPascal N R * altSignDiag N R * altSignDiag N R * lowerPascal N R := by
    rw [dualPascal_def, transpose_lowerPascal, Matrix.mul_assoc (upperPascal N R),
      altSignDiag_mul_self, Matrix.mul_one]
  calc
    symmPascal N R * (altSignDiag N R * dualPascal N R * altSignDiag N R)
      = lowerPascal N R *
          ((upperPascal N R * (altSignDiag N R * upperPascal N R * altSignDiag N R)) *
            (altSignDiag N R * lowerPascal N R * altSignDiag N R)) := by
          rw [symmPascal_eq_lowerPascal_mul_transpose, transpose_lowerPascal, hD]
          simp only [Matrix.mul_assoc]
    _ = 1 := by
          rw [upperPascal_mul_altSignDiag_conj, Matrix.one_mul, lowerPascal_mul_altSignDiag_conj]

/-- Dual Pascal matrix as the signed conjugate $S_N = \Lambda_N T_N^{-1} \Lambda_N$. -/
theorem dualPascal_eq_altSignDiag_mul_inv_symmPascal :
    dualPascal N R = altSignDiag N R * (symmPascal N R)⁻¹ * altSignDiag N R := by
  rw [inv_symmPascal_eq_altSignDiag_mul_dualPascal]
  calc
    dualPascal N R = 1 * dualPascal N R * 1 := by simp
    _ = (altSignDiag N R * altSignDiag N R) * dualPascal N R *
          (altSignDiag N R * altSignDiag N R) := by rw [altSignDiag_mul_self]
    _ = altSignDiag N R * (altSignDiag N R * dualPascal N R * altSignDiag N R) *
          altSignDiag N R := by simp only [Matrix.mul_assoc]

end CommRing

/-- Over `ℝ`, `symmPascal N ℝ` is strictly positive definite for every `N : ℕ`. -/
theorem posDef_symmPascal (N : ℕ) : (symmPascal N ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (symmPascal_isHermitian N) fun x hx ↦ ?_
  let w : Fin N → ℝ := upperPascal N ℝ *ᵥ x
  have hw : w ≠ 0 := fun hw0 ↦ hx <| by
    have hinv : (altSignDiag N ℝ * upperPascal N ℝ * altSignDiag N ℝ) * upperPascal N ℝ = 1 := by
      simpa only [Matrix.transpose_mul, altSignDiag_transpose, transpose_lowerPascal,
        Matrix.transpose_one, Matrix.mul_assoc] using
        congr_arg Matrix.transpose (lowerPascal_mul_altSignDiag_conj N ℝ)
    calc
      x = (1 : Matrix (Fin N) (Fin N) ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
      _ = (altSignDiag N ℝ * upperPascal N ℝ * altSignDiag N ℝ) *ᵥ w := by
            rw [← hinv, Matrix.mulVec_mulVec]
      _ = 0 := by rw [hw0, Matrix.mulVec_zero]
  have hquad : star x ⬝ᵥ (symmPascal N ℝ *ᵥ x) = w ⬝ᵥ w := by
    rw [star_trivial, symmPascal_eq_lowerPascal_mul_transpose, transpose_lowerPascal,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      transpose_lowerPascal]
  rw [hquad]; obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  exact lt_of_lt_of_le (mul_self_pos.mpr hi)
    (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (w j)) (Finset.mem_univ i))

/-! ### 4. Row- and column-finite predicates, finite bandwidth, and semi-infinite pairing -/

section RowColFinite
variable {ι κ R : Type*}

section Zero
variable [Zero R]

/-- A matrix `A : Matrix ι κ R` is row-finite if every row has finite support. -/
def IsRowFiniteMatrix (A : Matrix ι κ R) : Prop := ∀ i : ι, {j : κ | A i j ≠ 0}.Finite

theorem isRowFiniteMatrix_def (A : Matrix ι κ R) :
    A.IsRowFiniteMatrix = ∀ i : ι, {j : κ | A i j ≠ 0}.Finite := rfl

@[grind =] theorem isRowFiniteMatrix_iff {A : Matrix ι κ R} :
    A.IsRowFiniteMatrix ↔ ∀ i : ι, {j : κ | A i j ≠ 0}.Finite := Iff.rfl

/-- A matrix `A : Matrix ι κ R` is column-finite if every column has finite support. -/
def IsColFiniteMatrix (A : Matrix ι κ R) : Prop := ∀ j : κ, {i : ι | A i j ≠ 0}.Finite

theorem isColFiniteMatrix_def (A : Matrix ι κ R) :
    A.IsColFiniteMatrix = ∀ j : κ, {i : ι | A i j ≠ 0}.Finite := rfl

@[grind =] theorem isColFiniteMatrix_iff {A : Matrix ι κ R} :
    A.IsColFiniteMatrix ↔ ∀ j : κ, {i : ι | A i j ≠ 0}.Finite := Iff.rfl

@[simp] theorem isRowFiniteMatrix_transpose_iff {A : Matrix ι κ R} :
    Aᵀ.IsRowFiniteMatrix ↔ A.IsColFiniteMatrix := Iff.rfl

@[simp] theorem isColFiniteMatrix_transpose_iff {A : Matrix ι κ R} :
    Aᵀ.IsColFiniteMatrix ↔ A.IsRowFiniteMatrix := Iff.rfl

@[simp] theorem isRowFiniteMatrix_zero : (0 : Matrix ι κ R).IsRowFiniteMatrix := fun _ ↦ by simp

@[simp] theorem isColFiniteMatrix_zero : (0 : Matrix ι κ R).IsColFiniteMatrix := fun _ ↦ by simp

/-- An `ℕ × ℕ` matrix `A` has finite bandwidth if `∃ b, ∀ i j, |j - i| > b → A i j = 0`. -/
def HasFiniteBandwidth (A : Matrix ℕ ℕ R) : Prop :=
  ∃ b : ℕ, ∀ i j : ℕ, b < Int.natAbs ((j : ℤ) - (i : ℤ)) → A i j = 0

theorem hasFiniteBandwidth_def (A : Matrix ℕ ℕ R) :
    A.HasFiniteBandwidth =
      ∃ b : ℕ, ∀ i j : ℕ, b < Int.natAbs ((j : ℤ) - (i : ℤ)) → A i j = 0 := rfl

@[grind =] theorem hasFiniteBandwidth_iff {A : Matrix ℕ ℕ R} :
    A.HasFiniteBandwidth ↔
      ∃ b : ℕ, ∀ i j : ℕ, b < Int.natAbs ((j : ℤ) - (i : ℤ)) → A i j = 0 := Iff.rfl

/-- Every finite-bandwidth `ℕ × ℕ` matrix is row-finite. -/
theorem HasFiniteBandwidth.isRowFiniteMatrix {A : Matrix ℕ ℕ R} (hA : A.HasFiniteBandwidth) :
    A.IsRowFiniteMatrix := by
  obtain ⟨b, hb⟩ := hA; intro i
  refine (Finset.finite_toSet (Finset.range (i + b + 1))).subset fun j hj ↦ ?_
  rw [Finset.mem_coe, Finset.mem_range]; by_contra hge; exact hj (hb i j (by omega))

/-- Every finite-bandwidth `ℕ × ℕ` matrix is column-finite. -/
theorem HasFiniteBandwidth.isColFiniteMatrix {A : Matrix ℕ ℕ R} (hA : A.HasFiniteBandwidth) :
    A.IsColFiniteMatrix := by
  obtain ⟨b, hb⟩ := hA; intro j
  refine (Finset.finite_toSet (Finset.range (j + b + 1))).subset fun i hi ↦ ?_
  rw [Finset.mem_coe, Finset.mem_range]; by_contra hge; exact hi (hb i j (by omega))

/-- Canonical lift of a finite-bandwidth `ℕ × ℕ` matrix to `Matrix.RcfMatrix ℕ R`. -/
def HasFiniteBandwidth.toRcfMatrix {A : Matrix ℕ ℕ R} (hA : A.HasFiniteBandwidth) :
    Matrix.RcfMatrix ℕ R := ⟨A, hA.isRowFiniteMatrix, hA.isColFiniteMatrix⟩

@[simp, grind =] theorem HasFiniteBandwidth.entry_toRcfMatrix {A : Matrix ℕ ℕ R}
    (hA : A.HasFiniteBandwidth) : hA.toRcfMatrix.entry = A := rfl

@[simp] theorem hasFiniteBandwidth_zero : (0 : Matrix ℕ ℕ R).HasFiniteBandwidth :=
  ⟨0, fun _ _ _ ↦ rfl⟩

/-- Transposition preserves `Matrix.HasFiniteBandwidth`. -/
theorem HasFiniteBandwidth.transpose {A : Matrix ℕ ℕ R} (hA : A.HasFiniteBandwidth) :
    Aᵀ.HasFiniteBandwidth := by obtain ⟨b, hb⟩ := hA; exact ⟨b, fun i j hij ↦ hb j i (by omega)⟩

@[simp] theorem hasFiniteBandwidth_transpose_iff {A : Matrix ℕ ℕ R} :
    Aᵀ.HasFiniteBandwidth ↔ A.HasFiniteBandwidth := ⟨(·.transpose), (·.transpose)⟩

end Zero

/-- Pointwise addition preserves finite bandwidth. -/
theorem HasFiniteBandwidth.add [AddCommMonoid R] {A B : Matrix ℕ ℕ R}
    (hA : A.HasFiniteBandwidth) (hB : B.HasFiniteBandwidth) : (A + B).HasFiniteBandwidth := by
  obtain ⟨b₁, hb₁⟩ := hA; obtain ⟨b₂, hb₂⟩ := hB
  exact ⟨max b₁ b₂, fun i j hij ↦ by
    simp [hb₁ i j (lt_of_le_of_lt (le_max_left _ _) hij),
      hb₂ i j (lt_of_le_of_lt (le_max_right _ _) hij)]⟩

end RowColFinite

section FiniteBandwidthSubalgebra
variable (R : Type*) [CommRing R]

/-- Multiplication in `Matrix.RcfMatrix ℕ R` preserves finite bandwidth. -/
theorem HasFiniteBandwidth.mul_rcfMatrix {M N : Matrix.RcfMatrix ℕ R}
    (hM : HasFiniteBandwidth M.entry) (hN : HasFiniteBandwidth N.entry) :
    HasFiniteBandwidth (M * N).entry := by
  obtain ⟨b₁, hb₁⟩ := hM; obtain ⟨b₂, hb₂⟩ := hN
  refine ⟨b₁ + b₂, fun i k hik ↦ ?_⟩
  rw [RcfMatrix.entry_mul_eq_sum_rowSupport]; refine Finset.sum_eq_zero fun j _ ↦ ?_
  rcases (show b₁ < Int.natAbs ((j : ℤ) - (i : ℤ)) ∨ b₂ < Int.natAbs ((k : ℤ) - (j : ℤ)) by
    omega) with h1 | h2
  · rw [hb₁ i j h1, zero_mul]
  · rw [hb₂ j k h2, mul_zero]

/-- Scalar multiples of the identity in `Matrix.RcfMatrix ℕ R` have finite bandwidth `0`. -/
theorem hasFiniteBandwidth_algebraMap_rcfMatrix (r : R) :
    HasFiniteBandwidth (algebraMap R (Matrix.RcfMatrix ℕ R) r).entry := by
  refine ⟨0, fun i j hij ↦ ?_⟩
  rw [RcfMatrix.entry_algebraMap]
  simp [show i ≠ j by omega]

/-- The `R`-subalgebra of `Matrix.RcfMatrix ℕ R` consisting of matrices with finite bandwidth. -/
noncomputable def finiteBandwidthSubalgebra : Subalgebra R (Matrix.RcfMatrix ℕ R) where
  carrier := {M : Matrix.RcfMatrix ℕ R | HasFiniteBandwidth M.entry}
  mul_mem' hM hN := HasFiniteBandwidth.mul_rcfMatrix R hM hN
  one_mem' := ⟨0, fun _ _ hij ↦ RcfMatrix.entry_one_of_ne (by omega)⟩
  add_mem' hM hN := HasFiniteBandwidth.add hM hN
  zero_mem' := hasFiniteBandwidth_zero
  algebraMap_mem' := hasFiniteBandwidth_algebraMap_rcfMatrix R

@[simp, grind =] theorem mem_finiteBandwidthSubalgebra_iff {M : Matrix.RcfMatrix ℕ R} :
    M ∈ finiteBandwidthSubalgebra R ↔ HasFiniteBandwidth M.entry := Iff.rfl

/-- `Matrix.finiteBandwidthSubalgebra R` is closed under `Matrix.RcfMatrix.transpose`. -/
theorem transpose_mem_finiteBandwidthSubalgebra {M : Matrix.RcfMatrix ℕ R}
    (hM : M ∈ finiteBandwidthSubalgebra R) : M.transpose ∈ finiteBandwidthSubalgebra R :=
  HasFiniteBandwidth.transpose hM

theorem transpose_mem_finiteBandwidthSubalgebra_iff {M : Matrix.RcfMatrix ℕ R} :
    M.transpose ∈ finiteBandwidthSubalgebra R ↔ M ∈ finiteBandwidthSubalgebra R :=
  ⟨transpose_mem_finiteBandwidthSubalgebra R, transpose_mem_finiteBandwidthSubalgebra R⟩

end FiniteBandwidthSubalgebra

section SemiInfMul
variable {ι κ μ ν R : Type*} [Semiring R]

/-- Finitely supported semi-infinite matrix pairing $(A \star B)_{i, k} = \sum^{\mathrm{fin}}_j
A_{i, j} B_{j, k}$. -/
noncomputable def semiInfMul (A : Matrix ι κ R) (B : Matrix κ μ R) : Matrix ι μ R :=
  Matrix.of fun i k ↦ ∑ᶠ j : κ, A i j * B j k

theorem semiInfMul_def (A : Matrix ι κ R) (B : Matrix κ μ R) :
    semiInfMul A B = Matrix.of fun i k ↦ ∑ᶠ j : κ, A i j * B j k := rfl

@[simp, grind =] theorem semiInfMul_apply (A : Matrix ι κ R) (B : Matrix κ μ R) (i : ι) (k : μ) :
    semiInfMul A B i k = ∑ᶠ j : κ, A i j * B j k := rfl

/-- Evaluation of `semiInfMul A B i k` over any `Finset` containing all nonzero summands. -/
theorem semiInfMul_apply_eq_sum_of_subset {A : Matrix ι κ R} {B : Matrix κ μ R} {i : ι} {k : μ}
    {s : Finset κ} (hs : ∀ j : κ, A i j * B j k ≠ 0 → j ∈ s) :
    semiInfMul A B i k = ∑ j ∈ s, A i j * B j k :=
  finsum_eq_sum_of_support_subset _ fun j hj ↦ Finset.mem_coe.mpr (hs j hj)

/-- Finite-sum evaluation of `semiInfMul A B i k` when `A` is row-finite. -/
theorem semiInfMul_apply_of_isRowFiniteMatrix {A : Matrix ι κ R} (hA : A.IsRowFiniteMatrix)
    (B : Matrix κ μ R) (i : ι) (k : μ) :
    semiInfMul A B i k = ∑ j ∈ (hA i).toFinset, A i j * B j k :=
  semiInfMul_apply_eq_sum_of_subset fun _ hj ↦
    (Set.Finite.mem_toFinset (hA i)).mpr fun h0 ↦ hj (by rw [h0, zero_mul])

/-- Finite-sum evaluation of `semiInfMul A B i k` when `B` is column-finite. -/
theorem semiInfMul_apply_of_isColFiniteMatrix (A : Matrix ι κ R) {B : Matrix κ μ R}
    (hB : B.IsColFiniteMatrix) (i : ι) (k : μ) :
    semiInfMul A B i k = ∑ j ∈ (hB k).toFinset, A i j * B j k :=
  semiInfMul_apply_eq_sum_of_subset fun _ hj ↦
    (Set.Finite.mem_toFinset (hB k)).mpr fun h0 ↦ hj (by rw [h0, mul_zero])

/-- `semiInfMul` preserves row-finiteness when both factors are row-finite. -/
theorem IsRowFiniteMatrix.semiInfMul {A : Matrix ι κ R} {B : Matrix κ μ R}
    (hA : A.IsRowFiniteMatrix) (hB : B.IsRowFiniteMatrix) :
    (Matrix.semiInfMul A B).IsRowFiniteMatrix := fun i ↦
  ((hA i).biUnion fun j _ ↦ hB j).subset fun _ hk ↦ by
    rw [Set.mem_ofPred_eq, semiInfMul_apply_of_isRowFiniteMatrix hA] at hk
    obtain ⟨j, hj, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    exact Set.mem_iUnion₂.mpr ⟨j, (Set.Finite.mem_toFinset (hA i)).mp hj,
      fun h0 ↦ hterm (by rw [h0, mul_zero])⟩

/-- `semiInfMul` preserves column-finiteness when both factors are column-finite. -/
theorem IsColFiniteMatrix.semiInfMul {A : Matrix ι κ R} {B : Matrix κ μ R}
    (hA : A.IsColFiniteMatrix) (hB : B.IsColFiniteMatrix) :
    (Matrix.semiInfMul A B).IsColFiniteMatrix := fun k ↦
  ((hB k).biUnion fun j _ ↦ hA j).subset fun _ hi ↦ by
    rw [Set.mem_ofPred_eq, semiInfMul_apply_of_isColFiniteMatrix A hB] at hi
    obtain ⟨j, hj, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    exact Set.mem_iUnion₂.mpr ⟨j, (Set.Finite.mem_toFinset (hB k)).mp hj,
      fun h0 ↦ hterm (by rw [h0, zero_mul])⟩

@[simp] theorem semiInfMul_zero (A : Matrix ι κ R) : semiInfMul A (0 : Matrix κ μ R) = 0 := by
  ext i k; simp

@[simp] theorem zero_semiInfMul (B : Matrix κ μ R) : semiInfMul (0 : Matrix ι κ R) B = 0 := by
  ext i k; simp

@[simp] theorem semiInfMul_one [DecidableEq κ] (A : Matrix ι κ R) :
    semiInfMul A (1 : Matrix κ κ R) = A := by
  ext i k
  rw [semiInfMul_apply_eq_sum_of_subset (s := {k}) fun j hj ↦ by
    rw [Finset.mem_singleton]; by_contra hne; exact hj (by rw [Matrix.one_apply_ne hne, mul_zero])]
  simp

@[simp] theorem one_semiInfMul [DecidableEq ι] (B : Matrix ι μ R) :
    semiInfMul (1 : Matrix ι ι R) B = B := by
  ext i k
  rw [semiInfMul_apply_eq_sum_of_subset (s := {i}) fun j hj ↦ by
    rw [Finset.mem_singleton]; by_contra hne
    exact hj (by rw [Matrix.one_apply_ne (Ne.symm hne), zero_mul])]
  simp

/-- Right distributivity of `semiInfMul` when the left factor is row-finite. -/
theorem semiInfMul_add {A : Matrix ι κ R} (hA : A.IsRowFiniteMatrix) (B₁ B₂ : Matrix κ μ R) :
    semiInfMul A (B₁ + B₂) = semiInfMul A B₁ + semiInfMul A B₂ := by
  ext i k
  simp only [Matrix.add_apply, semiInfMul_apply_of_isRowFiniteMatrix hA, mul_add,
    Finset.sum_add_distrib]

/-- Left distributivity of `semiInfMul` when the right factor is column-finite. -/
theorem add_semiInfMul (A₁ A₂ : Matrix ι κ R) {B : Matrix κ μ R} (hB : B.IsColFiniteMatrix) :
    semiInfMul (A₁ + A₂) B = semiInfMul A₁ B + semiInfMul A₂ B := by
  ext i k
  simp only [Matrix.add_apply, semiInfMul_apply_of_isColFiniteMatrix _ hB, add_mul,
    Finset.sum_add_distrib]

/-- Left scalar compatibility of `semiInfMul` when `A` is row-finite. -/
theorem smul_semiInfMul {S : Type*} [Monoid S] [DistribMulAction S R] [IsScalarTower S R R]
    (c : S) {A : Matrix ι κ R} (hA : A.IsRowFiniteMatrix) (B : Matrix κ μ R) :
    semiInfMul (c • A) B = c • semiInfMul A B := by
  ext i k
  rw [Matrix.smul_apply, semiInfMul_apply_of_isRowFiniteMatrix hA,
    semiInfMul_apply_eq_sum_of_subset (s := (hA i).toFinset) fun j hj ↦
      (Set.Finite.mem_toFinset (hA i)).mpr fun h0 ↦ hj (by simp [Matrix.smul_apply, h0]),
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ smul_mul_assoc c _ _

/-- Right scalar compatibility of `semiInfMul` when `B` is column-finite. -/
theorem semiInfMul_smul {S : Type*} [Monoid S] [DistribMulAction S R] [SMulCommClass S R R]
    (c : S) (A : Matrix ι κ R) {B : Matrix κ μ R} (hB : B.IsColFiniteMatrix) :
    semiInfMul A (c • B) = c • semiInfMul A B := by
  ext i k
  rw [Matrix.smul_apply, semiInfMul_apply_of_isColFiniteMatrix A hB,
    semiInfMul_apply_eq_sum_of_subset (s := (hB k).toFinset) fun j hj ↦
      (Set.Finite.mem_toFinset (hB k)).mpr fun h0 ↦ hj (by simp [Matrix.smul_apply, h0]),
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_smul_comm c _ _

/-- Multiplication in `Matrix.RcfMatrix X R` agrees entrywise with `Matrix.semiInfMul`. -/
theorem RcfMatrix.entry_mul_eq_semiInfMul {X : Type*} (M N : Matrix.RcfMatrix X R) :
    (M * N).entry = semiInfMul M.entry N.entry := by
  funext x y; exact RcfMatrix.entry_mul_eq_finsum M N x y

/-- Principal `Fin N` block-truncation law on the left when `J i j = 0` for `i < N ≤ j`. -/
theorem submatrix_semiInfMul_fin_left {N : ℕ} {J B : Matrix ℕ ℕ R}
    (hJ : ∀ i < N, ∀ j, N ≤ j → J i j = 0) :
    (semiInfMul J B).submatrix (Fin.val : Fin N → ℕ) (Fin.val : Fin N → ℕ) =
      J.submatrix (Fin.val : Fin N → ℕ) (Fin.val : Fin N → ℕ) *
        B.submatrix (Fin.val : Fin N → ℕ) (Fin.val : Fin N → ℕ) := by
  ext i k; simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  rw [semiInfMul_apply_eq_sum_of_subset (s := Finset.range N) fun j hj ↦ by
    rw [Finset.mem_range]; by_contra hge
    exact hj (by rw [hJ i i.isLt j (not_lt.mp hge), zero_mul]),
    Fin.sum_univ_eq_sum_range (fun j ↦ J i j * B j k)]

/-- Principal `Fin N` block-truncation law on the right when `J i j = 0` for `j < N ≤ i`. -/
theorem submatrix_semiInfMul_fin_right {N : ℕ} {A J : Matrix ℕ ℕ R}
    (hJ : ∀ i, N ≤ i → ∀ j < N, J i j = 0) :
    (semiInfMul A J).submatrix (Fin.val : Fin N → ℕ) (Fin.val : Fin N → ℕ) =
      A.submatrix (Fin.val : Fin N → ℕ) (Fin.val : Fin N → ℕ) *
        J.submatrix (Fin.val : Fin N → ℕ) (Fin.val : Fin N → ℕ) := by
  ext i k; simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  rw [semiInfMul_apply_eq_sum_of_subset (s := Finset.range N) fun j hj ↦ by
    rw [Finset.mem_range]; by_contra hge
    exact hj (by rw [hJ j (not_lt.mp hge) k k.isLt, mul_zero]),
    Fin.sum_univ_eq_sum_range (fun j ↦ A i j * J j k)]

/-- Associativity of `semiInfMul` when `A` and `B` are row-finite and `C` is arbitrary. -/
theorem semiInfMul_assoc_of_rowFinite_left {A : Matrix ι κ R} {B : Matrix κ μ R}
    (hA : A.IsRowFiniteMatrix) (hB : B.IsRowFiniteMatrix) (C : Matrix μ ν R) :
    semiInfMul (semiInfMul A B) C = semiInfMul A (semiInfMul B C) := by
  classical
  ext i l; let S₁ := (hA i).toFinset; let S₂ := S₁.biUnion fun j ↦ (hB j).toFinset
  have hLHS : semiInfMul (semiInfMul A B) C i l = ∑ k ∈ S₂, (∑ j ∈ S₁, A i j * B j k) * C k l := by
    rw [semiInfMul_apply_eq_sum_of_subset (s := S₂) fun k hk ↦ by
      by_contra hkS₂
      have hAB0 : semiInfMul A B i k = 0 := by
        rw [semiInfMul_apply_of_isRowFiniteMatrix hA]; refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hB0 : B j k = 0 := not_not.mp fun hne ↦
          hkS₂ (Finset.mem_biUnion.mpr ⟨j, hj, (Set.Finite.mem_toFinset (hB j)).mpr hne⟩)
        rw [hB0, mul_zero]
      exact hk (by rw [hAB0, zero_mul])]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [semiInfMul_apply_of_isRowFiniteMatrix hA]
  rw [hLHS, semiInfMul_apply_of_isRowFiniteMatrix hA]; simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [← Finset.mul_sum]; congr 1
  exact (semiInfMul_apply_eq_sum_of_subset (s := S₂) fun k hk ↦ Finset.mem_biUnion.mpr
    ⟨j, hj, (Set.Finite.mem_toFinset (hB j)).mpr fun h0 ↦ hk (by rw [h0, zero_mul])⟩).symm

/-- Associativity of `semiInfMul` when `A` is arbitrary and `B`, `C` are column-finite. -/
theorem semiInfMul_assoc_of_colFinite_right (A : Matrix ι κ R) {B : Matrix κ μ R}
    {C : Matrix μ ν R} (hB : B.IsColFiniteMatrix) (hC : C.IsColFiniteMatrix) :
    semiInfMul (semiInfMul A B) C = semiInfMul A (semiInfMul B C) := by
  classical
  ext i l; let S₂ := (hC l).toFinset; let S₁ := S₂.biUnion fun k ↦ (hB k).toFinset
  have hRHS : semiInfMul A (semiInfMul B C) i l = ∑ j ∈ S₁, A i j * ∑ k ∈ S₂, B j k * C k l := by
    rw [semiInfMul_apply_eq_sum_of_subset (s := S₁) fun j hj ↦ by
      by_contra hjS₁
      have hBC0 : semiInfMul B C j l = 0 := by
        rw [semiInfMul_apply_of_isColFiniteMatrix B hC]; refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hB0 : B j k = 0 := not_not.mp fun hne ↦
          hjS₁ (Finset.mem_biUnion.mpr ⟨k, hk, (Set.Finite.mem_toFinset (hB k)).mpr hne⟩)
        rw [hB0, zero_mul]
      exact hj (by rw [hBC0, mul_zero])]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [semiInfMul_apply_of_isColFiniteMatrix B hC]
  rw [hRHS, semiInfMul_apply_of_isColFiniteMatrix _ hC]; simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [← Finset.sum_mul]; congr 1
  exact semiInfMul_apply_eq_sum_of_subset (s := S₁) fun j hj ↦ Finset.mem_biUnion.mpr
    ⟨k, hk, (Set.Finite.mem_toFinset (hB k)).mpr fun h0 ↦ hj (by rw [h0, mul_zero])⟩

/-- Associativity of `semiInfMul` when `A` is row-finite, `B` is arbitrary, and `C` is
column-finite. -/
theorem semiInfMul_assoc_of_rowFinite_colFinite {A : Matrix ι κ R} (hA : A.IsRowFiniteMatrix)
    (B : Matrix κ μ R) {C : Matrix μ ν R} (hC : C.IsColFiniteMatrix) :
    semiInfMul (semiInfMul A B) C = semiInfMul A (semiInfMul B C) := by
  ext i l
  rw [semiInfMul_apply_of_isColFiniteMatrix _ hC, semiInfMul_apply_of_isRowFiniteMatrix hA]
  simp_rw [semiInfMul_apply_of_isRowFiniteMatrix hA, semiInfMul_apply_of_isColFiniteMatrix B hC,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

end SemiInfMul

/-- Transpose law `(semiInfMul A B)ᵀ = semiInfMul Bᵀ Aᵀ` over a commutative semiring `R`. -/
theorem transpose_semiInfMul {ι κ μ R : Type*} [CommSemiring R]
    (A : Matrix ι κ R) (B : Matrix κ μ R) : (semiInfMul A B)ᵀ = semiInfMul Bᵀ Aᵀ := by
  ext k i; simp only [transpose_apply, semiInfMul_apply]
  exact finsum_congr fun j ↦ mul_comm (A i j) (B j k)

/-! ### 5. Semi-infinite Pascal matrices and universal cancellation -/

section SemiInfPascal

section Semiring
variable (R : Type*) [Semiring R]

/-- The semi-infinite lower-triangular Pascal matrix $\Psi \in R^{\mathbb{N} \times \mathbb{N}}$. -/
def lowerPascalInf : Matrix ℕ ℕ R := Matrix.of fun j k ↦ (Nat.choose j k : R)

theorem lowerPascalInf_def : lowerPascalInf R = Matrix.of fun j k ↦ (Nat.choose j k : R) := rfl

@[simp, grind =] theorem lowerPascalInf_apply (j k : ℕ) :
    lowerPascalInf R j k = (Nat.choose j k : R) := rfl

/-- The semi-infinite symmetric Pascal matrix $T \in R^{\mathbb{N} \times \mathbb{N}}$. -/
def symmPascalInf : Matrix ℕ ℕ R := Matrix.of fun j k ↦ (Nat.choose (j + k) j : R)

theorem symmPascalInf_def :
    symmPascalInf R = Matrix.of fun j k ↦ (Nat.choose (j + k) j : R) := rfl

@[simp, grind =] theorem symmPascalInf_apply (j k : ℕ) :
    symmPascalInf R j k = (Nat.choose (j + k) j : R) := rfl

@[simp] theorem submatrix_lowerPascalInf_fin (N : ℕ) :
    (lowerPascalInf R).submatrix (Fin.val : Fin N → ℕ) (Fin.val : Fin N → ℕ) = lowerPascal N R := by
  ext j k; rfl

@[simp] theorem submatrix_transpose_lowerPascalInf_fin (N : ℕ) :
    (lowerPascalInf R)ᵀ.submatrix (Fin.val : Fin N → ℕ) (Fin.val : Fin N → ℕ) =
      upperPascal N R := by ext j k; rfl

@[simp] theorem submatrix_symmPascalInf_fin (N : ℕ) :
    (symmPascalInf R).submatrix (Fin.val : Fin N → ℕ) (Fin.val : Fin N → ℕ) = symmPascal N R := by
  ext j k; rfl

/-- `Matrix.lowerPascalInf R` is row-finite over any semiring `R`. -/
theorem isRowFiniteMatrix_lowerPascalInf : (lowerPascalInf R).IsRowFiniteMatrix := fun j ↦
  (Finset.finite_toSet (Finset.range (j + 1))).subset fun _ hk ↦ by
    rw [Finset.mem_coe, Finset.mem_range]; by_contra hge
    exact hk (by simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_succ_le (not_lt.mp hge))])

/-- `(Matrix.lowerPascalInf R)ᵀ` is column-finite over any semiring `R`. -/
theorem isColFiniteMatrix_transpose_lowerPascalInf : (lowerPascalInf R)ᵀ.IsColFiniteMatrix :=
  isColFiniteMatrix_transpose_iff.mpr (isRowFiniteMatrix_lowerPascalInf R)

/-- Semi-infinite LU factorization $T = \Psi \star \Psi^{\mathsf{T}}$ over any semiring `R`. -/
theorem symmPascalInf_eq_semiInfMul :
    symmPascalInf R = semiInfMul (lowerPascalInf R) (lowerPascalInf R)ᵀ := by
  ext j k
  let N := max j k + 1
  have htrunc := congr_fun (congr_fun
    (submatrix_semiInfMul_fin_left (N := N) (J := lowerPascalInf R) (B := (lowerPascalInf R)ᵀ)
      fun a ha b hb ↦ by simp [Nat.choose_eq_zero_of_lt (lt_of_lt_of_le ha hb)])
    ⟨j, Nat.lt_succ_of_le (le_max_left j k)⟩) ⟨k, Nat.lt_succ_of_le (le_max_right j k)⟩
  simpa only [Matrix.submatrix_apply, submatrix_lowerPascalInf_fin,
    submatrix_transpose_lowerPascalInf_fin, ← transpose_lowerPascal,
    ← symmPascal_eq_lowerPascal_mul_transpose, symmPascal_apply, symmPascalInf_apply] using
    htrunc.symm

end Semiring

section Ring
variable (R : Type*) [Ring R]

/-- The semi-infinite alternating sign diagonal matrix $\Lambda \in R^{\mathbb{N} \times
\mathbb{N}}$. -/
def altSignDiagInf : Matrix ℕ ℕ R := Matrix.of fun j k ↦ if j = k then (-1 : R) ^ j else 0

theorem altSignDiagInf_def :
    altSignDiagInf R = Matrix.of fun j k ↦ if j = k then (-1 : R) ^ j else 0 := rfl

@[simp, grind =] theorem altSignDiagInf_apply (j k : ℕ) :
    altSignDiagInf R j k = if j = k then (-1 : R) ^ j else 0 := rfl

/-- The semi-infinite binomial transform matrix $B \in R^{\mathbb{N} \times \mathbb{N}}$. -/
def binomialTransformInf : Matrix ℕ ℕ R := Matrix.of fun j k ↦ (-1 : R) ^ k * (Nat.choose j k : R)

theorem binomialTransformInf_def :
    binomialTransformInf R = Matrix.of fun j k ↦ (-1 : R) ^ k * (Nat.choose j k : R) := rfl

@[simp, grind =] theorem binomialTransformInf_apply (j k : ℕ) :
    binomialTransformInf R j k = (-1 : R) ^ k * (Nat.choose j k : R) := rfl

@[simp] theorem submatrix_binomialTransformInf_fin (N : ℕ) :
    (binomialTransformInf R).submatrix (Fin.val : Fin N → ℕ) (Fin.val : Fin N → ℕ) =
      binomialTransformMatrix N R := by ext j k; simp

/-- Factorization `binomialTransformInf R = semiInfMul (lowerPascalInf R) (altSignDiagInf R)`. -/
theorem binomialTransformInf_eq_semiInfMul :
    binomialTransformInf R = semiInfMul (lowerPascalInf R) (altSignDiagInf R) := by
  ext j k
  rw [semiInfMul_apply_eq_sum_of_subset (s := {k}) fun m hm ↦ by
    rw [Finset.mem_singleton]; by_contra hne; exact hm (by simp [hne])]
  simp [(Nat.cast_commute (Nat.choose j k) ((-1 : R) ^ k)).eq]

/-- `Matrix.altSignDiagInf R` has finite bandwidth `0`. -/
theorem hasFiniteBandwidth_altSignDiagInf : (altSignDiagInf R).HasFiniteBandwidth :=
  ⟨0, fun j k hjk ↦ by simp [show j ≠ k by omega]⟩

/-- `Matrix.binomialTransformInf R` is row-finite. -/
theorem isRowFiniteMatrix_binomialTransformInf : (binomialTransformInf R).IsRowFiniteMatrix := by
  rw [binomialTransformInf_eq_semiInfMul]
  exact (isRowFiniteMatrix_lowerPascalInf R).semiInfMul
    (hasFiniteBandwidth_altSignDiagInf R).isRowFiniteMatrix

/-- `Matrix.altSignDiagInf R` is an involution under `semiInfMul`. -/
@[simp] theorem semiInfMul_altSignDiagInf_self :
    semiInfMul (altSignDiagInf R) (altSignDiagInf R) = 1 := by
  ext j k
  rw [semiInfMul_apply_eq_sum_of_subset (s := {j}) fun m hm ↦ by
    rw [Finset.mem_singleton]; by_contra hne; exact hm (by simp [Ne.symm hne])]
  by_cases hjk : j = k
  · subst hjk; simp [← pow_add, ← two_mul, pow_mul]
  · simp [hjk]

/-- `Matrix.binomialTransformInf R` is an involution under `semiInfMul`:
$(\Psi \star \Lambda) \star (\Psi \star \Lambda) = I_{\mathbb{N}}$. -/
@[simp] theorem semiInfMul_binomialTransformInf_self :
    semiInfMul (binomialTransformInf R) (binomialTransformInf R) = 1 := by
  ext j k; let N := max j k + 1
  have htrunc := congr_fun (congr_fun
    (submatrix_semiInfMul_fin_left (N := N)
      (J := binomialTransformInf R) (B := binomialTransformInf R)
      fun a ha b hb ↦ by simp [Nat.choose_eq_zero_of_lt (lt_of_lt_of_le ha hb)])
    ⟨j, Nat.lt_succ_of_le (le_max_left j k)⟩) ⟨k, Nat.lt_succ_of_le (le_max_right j k)⟩
  simpa only [Matrix.submatrix_apply, submatrix_binomialTransformInf_fin,
    binomialTransformMatrix_mul_self, Matrix.one_apply, Fin.ext_iff] using htrunc

end Ring

/-- Universal left cancellation of `lowerPascalInf R` on *arbitrary* semi-infinite `ℕ × ℕ`
matrices over any ring `R`. -/
theorem semiInfMul_lowerPascalInf_left_inj {R : Type*} [Ring R] {M₁ M₂ : Matrix ℕ ℕ R} :
    semiInfMul (lowerPascalInf R) M₁ = semiInfMul (lowerPascalInf R) M₂ ↔ M₁ = M₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  ext x y; let N := max x y + 1; let fn : Fin N → ℕ := Fin.val
  have hvan : ∀ i < N, ∀ j, N ≤ j → lowerPascalInf R i j = 0 := fun i hi j hj ↦ by
    simp [Nat.choose_eq_zero_of_lt (lt_of_lt_of_le hi hj)]
  have hsub : lowerPascal N R * M₁.submatrix fn fn = lowerPascal N R * M₂.submatrix fn fn := by
    simpa only [fn, submatrix_semiInfMul_fin_left hvan, submatrix_lowerPascalInf_fin] using
      congr_arg (fun M : Matrix ℕ ℕ R ↦ M.submatrix fn fn) h
  have hinv := congr_arg
    (fun A ↦ (altSignDiag N R * lowerPascal N R * altSignDiag N R) * A) hsub
  simp only [← Matrix.mul_assoc, altSignDiag_conj_mul_lowerPascal, Matrix.one_mul] at hinv
  exact congr_fun (congr_fun hinv ⟨x, Nat.lt_succ_of_le (le_max_left x y)⟩)
    ⟨y, Nat.lt_succ_of_le (le_max_right x y)⟩

/-- Universal right cancellation of `(lowerPascalInf R)ᵀ` on *arbitrary* semi-infinite `ℕ × ℕ`
matrices over any ring `R` (in particular over any `CommRing R`). -/
theorem semiInfMul_transpose_lowerPascalInf_right_inj {R : Type*} [Ring R]
    {M₁ M₂ : Matrix ℕ ℕ R} :
    semiInfMul M₁ (lowerPascalInf R)ᵀ = semiInfMul M₂ (lowerPascalInf R)ᵀ ↔ M₁ = M₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  ext x y; let N := max x y + 1; let fn : Fin N → ℕ := Fin.val
  have hvan : ∀ i, N ≤ i → ∀ j < N, (lowerPascalInf R)ᵀ i j = 0 := fun i hi j hj ↦ by
    simp [Nat.choose_eq_zero_of_lt (lt_of_lt_of_le hj hi)]
  have hsub : M₁.submatrix fn fn * upperPascal N R = M₂.submatrix fn fn * upperPascal N R := by
    simpa only [fn, submatrix_semiInfMul_fin_right hvan, submatrix_transpose_lowerPascalInf_fin]
      using congr_arg (fun M : Matrix ℕ ℕ R ↦ M.submatrix fn fn) h
  have hinv := congr_arg
    (fun A ↦ A * (altSignDiag N R * upperPascal N R * altSignDiag N R)) hsub
  have heqM : M₁.submatrix fn fn = M₂.submatrix fn fn := by
    simpa only [Matrix.mul_assoc (M₁.submatrix fn fn), Matrix.mul_assoc (M₂.submatrix fn fn),
      upperPascal_mul_altSignDiag_conj, Matrix.mul_one] using hinv
  exact congr_fun (congr_fun heqM ⟨x, Nat.lt_succ_of_le (le_max_left x y)⟩)
    ⟨y, Nat.lt_succ_of_le (le_max_right x y)⟩

/-! ### 6. Concrete `Fin 3` and semi-infinite sharpness witnesses -/

/-- Explicit `Fin 3` evaluations over `ℤ` for `symmPascal`, `dualPascal`, `(lowerPascal 3 ℤ)⁻¹`,
`(symmPascal 3 ℤ)⁻¹`, and the alternating traces at `N = 3` and `N = 2`. -/
theorem pascal_fin_three_int_witness :
    symmPascal 3 ℤ 2 2 = 6 ∧ dualPascal 3 ℤ 1 1 = 5 ∧ (lowerPascal 3 ℤ)⁻¹ 2 1 = -2 ∧
      (symmPascal 3 ℤ)⁻¹ 0 1 = -3 ∧ (symmPascal 3 ℤ)⁻¹ 1 1 = 5 ∧
      Matrix.trace (binomialTransformMatrix 3 ℤ) = 1 ∧
      Matrix.trace (binomialTransformMatrix 2 ℤ) = 0 := by
  rw [inv_lowerPascal, inv_symmPascal_eq_altSignDiag_mul_dualPascal,
    trace_binomialTransformMatrix, trace_binomialTransformMatrix]
  decide

/-- Concrete `3 × 3` real positive-definiteness witness for `symmPascal 3 ℝ`. -/
theorem posDef_symmPascal_three : (symmPascal 3 ℝ).PosDef := posDef_symmPascal 3

/-- Sharpness witness: `lowerPascalInf ℤ` is row-finite, yet does *not* have finite bandwidth. -/
theorem not_hasFiniteBandwidth_lowerPascalInf_int : ¬ HasFiniteBandwidth (lowerPascalInf ℤ) := by
  rintro ⟨b, hb⟩; have h0 := hb (b + 1) 0 (by omega); simp at h0

/-- Sharpness witness: `symmPascalInf ℤ = semiInfMul (lowerPascalInf ℤ) (lowerPascalInf ℤ)ᵀ` is
not row-finite, separating `semiInfMul` from `Matrix.RcfMatrix ℕ ℤ`. -/
theorem not_isRowFiniteMatrix_symmPascalInf_int : ¬ IsRowFiniteMatrix (symmPascalInf ℤ) :=
  fun h ↦ Set.infinite_univ ((h 0).subset fun _ _ ↦ by simp)

end SemiInfPascal

end Matrix
