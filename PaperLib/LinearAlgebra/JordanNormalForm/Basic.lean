/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.ShiftMatrix.Basic
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# Upper Jordan Blocks, Matrix Similarity, and Flattened Block-Diagonal Matrices

Reusable algebraic infrastructure for Jordan normal forms over arbitrary semirings, rings, and
fields:

1. **Upper Jordan blocks** `Matrix.upperJordanBlock r μ` built directly from `Matrix.scalar`
   (agreeing definitionally with `algebraMap R _ μ` over commutative semirings) and
   `TauCeti.superdiagonalShift r`: entrywise evaluation, upper triangularity, scalar shift
   invertibility, exact binomial power formula, and polynomial evaluation (`Polynomial.aeval`) via
   binomial sums, Hasse derivatives in arbitrary characteristic, and ordinary iterated
   derivatives in characteristic zero.
2. **Matrix similarity** `Matrix.IsSimilar A B` over arbitrary semirings: equivalence relation
   structure, preservation under reindexing, powers, scalar shifts, polynomial evaluation,
   invertibility, determinant, trace, characteristic polynomial, linear-equivalence conjugation of
   `Matrix.mulVecLin`, kernel dimensions, and eigenvalues.
3. **Flattened block-diagonal matrices** `Matrix.sigmaBlockDiag` and
   `Matrix.jordanNormalMatrix` via `finSigmaFinEquiv.trans (finCongr hsum)`: block-entry and
   off-block-entry evaluation, ring/algebra homomorphisms preserving `0`, `1`, `+`, `-`, `•`, `*`,
   `^`, and `Polynomial.aeval`, upper triangularity, blockwise and permutation similarity, and the
   single-block (`p = 1`) identification with `Matrix.upperJordanBlock`.

## Main declarations

* `Matrix.upperJordanBlock`, `Matrix.upperJordanBlock_def`, `Matrix.upperJordanBlock_apply`,
  `Matrix.upperJordanBlock_isUpperTriangular`, `Matrix.upperJordanBlock_sub_algebraMap`,
  `Matrix.isUnit_upperJordanBlock_sub_of_ne`, `Matrix.upperJordanBlock_pow_apply`.
* `Matrix.aeval_upperJordanBlock_isUpperTriangular`, `Matrix.aeval_upperJordanBlock_apply_of_gt`,
  `Matrix.aeval_upperJordanBlock_apply_le`, `Matrix.aeval_upperJordanBlock_apply_hasseDeriv`,
  `Matrix.aeval_upperJordanBlock_diag`, `Matrix.aeval_upperJordanBlock_superdiag`,
  `Matrix.aeval_upperJordanBlock_charZero_apply`.
* `Matrix.IsSimilar`, `Matrix.isSimilar_def`, `Matrix.isSimilar_iff`, `Matrix.IsSimilar.refl`,
  `Matrix.IsSimilar.symm`, `Matrix.IsSimilar.trans`, `Matrix.IsSimilar.add_algebraMap`,
  `Matrix.IsSimilar.sub_algebraMap`, `Matrix.IsSimilar.pow`, `Matrix.IsSimilar.aeval`,
  `Matrix.IsSimilar.mem_range_aeval_iff`, `Matrix.IsSimilar.det_eq`,
  `Matrix.IsSimilar.trace_eq`, `Matrix.IsSimilar.charpoly_eq`, `Matrix.IsSimilar.isUnit_iff`,
  `Matrix.IsSimilar.linearEquiv_conj`, `Matrix.IsSimilar.finrank_ker_eq`,
  `Matrix.IsSimilar.finrank_ker_sub_pow_eq`, `Matrix.IsSimilar.hasEigenvalue_iff`.
* `Matrix.sigmaBlockDiag`, `Matrix.sigmaBlockDiag_def`, `Matrix.sigmaBlockDiag_apply`,
  `Matrix.sigmaBlockDiag_apply_same`, `Matrix.sigmaBlockDiag_apply_ne`,
  `Matrix.sigmaBlockDiag_zero`, `Matrix.sigmaBlockDiag_one`, `Matrix.sigmaBlockDiag_add`,
  `Matrix.sigmaBlockDiag_neg`, `Matrix.sigmaBlockDiag_sub`, `Matrix.sigmaBlockDiag_smul`,
  `Matrix.sigmaBlockDiag_mul`, `Matrix.sigmaBlockDiag_pow`, `Matrix.aeval_sigmaBlockDiag`,
  `Matrix.isUpperTriangular_sigmaBlockDiag`, `Matrix.isSimilar_sigmaBlockDiag`,
  `Matrix.isSimilar_sigmaBlockDiag_equiv`, `Matrix.sigmaBlockDiag_fin_one`.
* `Matrix.jordanNormalMatrix`, `Matrix.jordanNormalMatrix_def`, `Matrix.jordanNormalMatrix_apply`,
  `Matrix.jordanNormalMatrix_apply_same`, `Matrix.jordanNormalMatrix_apply_ne`,
  `Matrix.isUpperTriangular_jordanNormalMatrix`, `Matrix.isSimilar_jordanNormalMatrix_equiv`,
  `Matrix.jordanNormalMatrix_fin_one`, `Matrix.isSimilar_jordanNormalMatrix_fin_one`.

## References

* Shubhodip Mondal, *Surjectivity of maps induced on matrices by polynomials and entire
  functions*, arXiv:1503.04209 (2015) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Polynomial

namespace Matrix

/-! ### 1. Upper Jordan blocks, powers, and polynomial evaluation -/

section UpperJordanBlock

section Semiring

variable {R : Type*} [Semiring R]

/-- The `r × r` upper-triangular Jordan block with diagonal entry `μ` and `1` on the first
superdiagonal, defined as `Matrix.scalar (Fin r) μ + TauCeti.superdiagonalShift r` (which agrees
definitionally with `algebraMap R _ μ + TauCeti.superdiagonalShift r` over commutative
semirings). -/
def upperJordanBlock (r : ℕ) (μ : R) : Matrix (Fin r) (Fin r) R :=
  Matrix.scalar (Fin r) μ + TauCeti.superdiagonalShift r

/-- Definitional expansion of `Matrix.upperJordanBlock`. -/
theorem upperJordanBlock_def (r : ℕ) (μ : R) :
    upperJordanBlock r μ = Matrix.scalar (Fin r) μ + TauCeti.superdiagonalShift r :=
  rfl

/-- Entrywise formula for `Matrix.upperJordanBlock r μ`. -/
@[simp, grind =]
theorem upperJordanBlock_apply (r : ℕ) (μ : R) (i j : Fin r) :
    upperJordanBlock r μ i j =
      if i = j then μ else if (j : ℕ) = (i : ℕ) + 1 then 1 else 0 := by
  rw [upperJordanBlock_def, Matrix.add_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    TauCeti.superdiagonalShift_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-- Diagonal entries of `Matrix.upperJordanBlock r μ` equal `μ`. -/
theorem upperJordanBlock_apply_diag (r : ℕ) (μ : R) (i : Fin r) :
    upperJordanBlock r μ i i = μ := by
  simp

/-- Superdiagonal entries of `Matrix.upperJordanBlock r μ` equal `1`. -/
theorem upperJordanBlock_apply_superdiag (r : ℕ) (μ : R) {i j : Fin r}
    (h : (j : ℕ) = (i : ℕ) + 1) : upperJordanBlock r μ i j = 1 := by
  have hne : i ≠ j := fun heq ↦ by subst heq; omega
  simp [hne, h]

/-- Entries of `Matrix.upperJordanBlock r μ` off the diagonal and first superdiagonal vanish. -/
theorem upperJordanBlock_apply_of_ne (r : ℕ) (μ : R) {i j : Fin r} (h1 : i ≠ j)
    (h2 : (j : ℕ) ≠ (i : ℕ) + 1) : upperJordanBlock r μ i j = 0 := by
  simp [h1, h2]

/-- The upper Jordan block with eigenvalue `0` is `TauCeti.superdiagonalShift r`. -/
@[simp]
theorem upperJordanBlock_zero (r : ℕ) :
    upperJordanBlock r (0 : R) = TauCeti.superdiagonalShift r := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [TauCeti.superdiagonalShift_apply]
  · simp [hij, TauCeti.superdiagonalShift_apply]

/-- A `1 × 1` upper Jordan block is the scalar diagonal matrix `Matrix.diagonal (fun _ ↦ μ)`. -/
@[simp]
theorem upperJordanBlock_one (μ : R) :
    upperJordanBlock 1 μ = Matrix.diagonal (fun _ : Fin 1 ↦ μ) := by
  ext i j
  fin_cases i
  fin_cases j
  simp

/-- Every upper Jordan block `Matrix.upperJordanBlock r μ` is upper triangular. -/
theorem upperJordanBlock_isUpperTriangular (r : ℕ) (μ : R) :
    (upperJordanBlock r μ).IsUpperTriangular := by
  intro i j hij
  have hne : i ≠ j := hij.ne'
  have hsup : (j : ℕ) ≠ (i : ℕ) + 1 := by
    have hij' : (j : ℕ) < (i : ℕ) := hij
    omega
  simp [hne, hsup]

private theorem commute_scalar_superdiagonalShift (r : ℕ) (μ : R) :
    Commute (Matrix.scalar (Fin r) μ) (TauCeti.superdiagonalShift r) := by
  ext i j
  rw [Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    TauCeti.superdiagonalShift_apply]
  split_ifs <;> simp

private theorem scalar_mul_superdiagonalShift_pow (r : ℕ) (a : R) (k : ℕ) :
    Matrix.scalar (Fin r) a *
        (TauCeti.superdiagonalShift r : Matrix (Fin r) (Fin r) R) ^ k =
      a • (TauCeti.superdiagonalShift r : Matrix (Fin r) (Fin r) R) ^ k := by
  ext i j
  simp [Matrix.scalar_apply]

/-- Exact binomial power formula for `(Matrix.upperJordanBlock r μ) ^ m` over any semiring. -/
theorem upperJordanBlock_pow_apply (r m : ℕ) (μ : R) (i j : Fin r) :
    ((upperJordanBlock r μ) ^ m) i j =
      if (i : ℕ) ≤ j then (m.choose ((j : ℕ) - i) : R) * μ ^ (m - ((j : ℕ) - i)) else 0 := by
  let S : Matrix (Fin r) (Fin r) R := Matrix.scalar (Fin r) μ
  let T : Matrix (Fin r) (Fin r) R := TauCeti.superdiagonalShift r
  have hcomm : Commute S T := commute_scalar_superdiagonalShift r μ
  have hpow :
      (upperJordanBlock r μ) ^ m =
        ∑ k ∈ Finset.range (m + 1), ((m.choose k : R) * μ ^ (m - k)) • T ^ k := by
    rw [upperJordanBlock_def, add_comm S T, hcomm.symm.add_pow']
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k l ↦ m.choose k • (T ^ k * S ^ l))]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← (hcomm.pow_pow (m - k) k).eq, show S ^ (m - k) = Matrix.scalar (Fin r) (μ ^ (m - k))
      from (map_pow (Matrix.scalar (Fin r)) μ (m - k)).symm]
    rw [scalar_mul_superdiagonalShift_pow, ← smul_assoc, nsmul_eq_mul,
      Nat.cast_commute]
  rw [hpow, PaperLib.Matrix.sum_range_smul_superdiagonalShift_pow_apply]
  by_cases hij : (i : ℕ) ≤ j
  · by_cases hlt : (j : ℕ) - i < m + 1
    · simp [hij, hlt]
    · have hchoose : m.choose ((j : ℕ) - i) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hij, hlt, hchoose]
  · simp [hij]

end Semiring

section Ring

variable {R : Type*} [Ring R]

/-- Subtracting the scalar matrix `Matrix.scalar (Fin r) μ` from `Matrix.upperJordanBlock r μ`
recovers `TauCeti.superdiagonalShift r`. -/
theorem upperJordanBlock_sub_scalar (r : ℕ) (μ : R) :
    upperJordanBlock r μ - Matrix.scalar (Fin r) μ = TauCeti.superdiagonalShift r := by
  rw [upperJordanBlock_def, add_sub_cancel_left]

end Ring

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Over a commutative semiring, `Matrix.upperJordanBlock r μ` equals
`algebraMap R _ μ + TauCeti.superdiagonalShift r`. -/
theorem upperJordanBlock_eq_algebraMap_add (r : ℕ) (μ : R) :
    upperJordanBlock r μ =
      algebraMap R (Matrix (Fin r) (Fin r) R) μ + TauCeti.superdiagonalShift r :=
  rfl

/-- Polynomial evaluation on an upper Jordan block is upper triangular. -/
theorem aeval_upperJordanBlock_isUpperTriangular (r : ℕ) (μ : R) (p : R[X]) :
    (Polynomial.aeval (upperJordanBlock r μ) p).IsUpperTriangular := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact fun i j hij ↦ by
      simp [((upperJordanBlock_isUpperTriangular r μ).pow n) hij]

/-- Entries strictly below the main diagonal of `Polynomial.aeval (upperJordanBlock r μ) p`
vanish. -/
theorem aeval_upperJordanBlock_apply_of_gt (r : ℕ) (μ : R) (p : R[X]) {i j : Fin r}
    (hij : (j : ℕ) < (i : ℕ)) :
    Polynomial.aeval (upperJordanBlock r μ) p i j = 0 :=
  aeval_upperJordanBlock_isUpperTriangular r μ p hij

/-- Exact binomial sum formula for entries on or above the diagonal of
`Polynomial.aeval (upperJordanBlock r μ) p` for any bound `p.natDegree ≤ N`. -/
theorem aeval_upperJordanBlock_apply_le (r : ℕ) (μ : R) (p : R[X]) {N : ℕ} {i j : Fin r}
    (hij : (i : ℕ) ≤ (j : ℕ)) (hdeg : p.natDegree ≤ N) :
    Polynomial.aeval (upperJordanBlock r μ) p i j =
      ∑ m ∈ Finset.range (N + 1),
        p.coeff m * (m.choose ((j : ℕ) - i) : R) * μ ^ (m - ((j : ℕ) - i)) := by
  rw [Polynomial.aeval_eq_sum_range' (lt_of_le_of_lt hdeg (Nat.lt_succ_self N))]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, upperJordanBlock_pow_apply, hij,
    ↓reduceIte]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- Characteristic-free Hasse-derivative formula for entries on or above the main diagonal of
`Polynomial.aeval (upperJordanBlock r μ) p`. -/
theorem aeval_upperJordanBlock_apply_hasseDeriv (r : ℕ) (μ : R) (p : R[X]) {i j : Fin r}
    (hij : (i : ℕ) ≤ (j : ℕ)) :
    Polynomial.aeval (upperJordanBlock r μ) p i j =
      (Polynomial.hasseDeriv ((j : ℕ) - i) p).eval μ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Matrix.add_apply, Polynomial.eval_add, hp, hq]
  | monomial m a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Matrix.smul_apply, smul_eq_mul, upperJordanBlock_pow_apply,
      ite_eq_left_iff.mpr (fun h ↦ absurd hij h),
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.hasseDeriv_monomial,
      Polynomial.eval_monomial]
    ring

/-- Diagonal entries of `Polynomial.aeval (upperJordanBlock r μ) p` equal `p.eval μ`. -/
@[simp]
theorem aeval_upperJordanBlock_diag (r : ℕ) (μ : R) (p : R[X]) (i : Fin r) :
    Polynomial.aeval (upperJordanBlock r μ) p i i = p.eval μ := by
  rw [aeval_upperJordanBlock_apply_hasseDeriv r μ p le_rfl, Nat.sub_self,
    Polynomial.hasseDeriv_zero, LinearMap.id_apply]

/-- First superdiagonal entries of `Polynomial.aeval (upperJordanBlock r μ) p` equal
`(Polynomial.derivative p).eval μ` in arbitrary characteristic. -/
theorem aeval_upperJordanBlock_superdiag (r : ℕ) (μ : R) (p : R[X]) {i j : Fin r}
    (hij : (j : ℕ) = (i : ℕ) + 1) :
    Polynomial.aeval (upperJordanBlock r μ) p i j = (Polynomial.derivative p).eval μ := by
  rw [aeval_upperJordanBlock_apply_hasseDeriv r μ p (by omega), show (j : ℕ) - i = 1 by omega,
    Polynomial.hasseDeriv_one]

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- Subtracting `algebraMap R _ μ` from `Matrix.upperJordanBlock r μ` recovers
`TauCeti.superdiagonalShift r`. -/
theorem upperJordanBlock_sub_algebraMap (r : ℕ) (μ : R) :
    upperJordanBlock r μ - algebraMap R (Matrix (Fin r) (Fin r) R) μ =
      TauCeti.superdiagonalShift r := by
  rw [upperJordanBlock_eq_algebraMap_add, add_sub_cancel_left]

end CommRing

section Field

variable {K : Type*} [Field K]

/-- Over a field, `upperJordanBlock r μ - algebraMap K _ ν` is invertible whenever `μ ≠ ν`. -/
theorem isUnit_upperJordanBlock_sub_of_ne (r : ℕ) {μ ν : K} (h : μ ≠ ν) :
    IsUnit (upperJordanBlock r μ - algebraMap K (Matrix (Fin r) (Fin r) K) ν) := by
  have hsub : μ - ν ≠ 0 := sub_ne_zero.mpr h
  let u : (Matrix (Fin r) (Fin r) K)ˣ :=
    { val := Matrix.scalar (Fin r) (μ - ν)
      inv := Matrix.scalar (Fin r) (μ - ν)⁻¹
      val_inv := by rw [← map_mul, mul_inv_cancel₀ hsub, map_one]
      inv_val := by rw [← map_mul, inv_mul_cancel₀ hsub, map_one] }
  have hfac :
      upperJordanBlock r μ - algebraMap K (Matrix (Fin r) (Fin r) K) ν =
        u.val * (1 + (μ - ν)⁻¹ • (TauCeti.superdiagonalShift r : Matrix (Fin r) (Fin r) K)) := by
    rw [upperJordanBlock_def]
    change Matrix.scalar (Fin r) μ + TauCeti.superdiagonalShift r -
      Matrix.scalar (Fin r) ν = _
    rw [add_sub_right_comm, ← map_sub, mul_add, mul_one]
    change Matrix.scalar (Fin r) (μ - ν) + TauCeti.superdiagonalShift r =
      Matrix.scalar (Fin r) (μ - ν) +
        Matrix.scalar (Fin r) (μ - ν) *
          ((μ - ν)⁻¹ • (TauCeti.superdiagonalShift r : Matrix (Fin r) (Fin r) K))
    rw [Matrix.mul_smul, ← pow_one (TauCeti.superdiagonalShift r : Matrix (Fin r) (Fin r) K),
      scalar_mul_superdiagonalShift_pow r (μ - ν) 1, pow_one, smul_smul,
      inv_mul_cancel₀ hsub, one_smul]
  rw [hfac]
  exact u.isUnit.mul (PaperLib.Matrix.isUnit_one_add_smul_superdiagonalShift r (μ - ν)⁻¹)

/-- Over a field of characteristic zero, entries on or above the diagonal of
`Polynomial.aeval (upperJordanBlock r μ) p` are given by iterated ordinary derivatives divided by
factorials. -/
theorem aeval_upperJordanBlock_charZero_apply [CharZero K] (r : ℕ) (μ : K) (p : K[X])
    {i j : Fin r} (hij : (i : ℕ) ≤ (j : ℕ)) :
    Polynomial.aeval (upperJordanBlock r μ) p i j =
      (Polynomial.derivative^[((j : ℕ) - i)] p).eval μ / (((j : ℕ) - i).factorial : K) := by
  rw [aeval_upperJordanBlock_apply_hasseDeriv r μ p hij]
  set k := (j : ℕ) - i
  have hfac := congrFun (Polynomial.factorial_smul_hasseDeriv (R := K) k) p
  rw [LinearMap.smul_apply, nsmul_eq_mul] at hfac
  have hval := congrArg (Polynomial.eval μ) hfac
  rw [Polynomial.eval_mul, Polynomial.eval_natCast] at hval
  have hk : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  exact (eq_div_iff hk).mpr (by rw [mul_comm, hval])

end Field

end UpperJordanBlock

/-! ### 2. Matrix similarity and invariants -/

section IsSimilar

section Semiring

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]

/-- Two square matrices `A` and `B` over a semiring `R` are *similar* if there exists an
invertible matrix `P : (Matrix ι ι R)ˣ` with `P.val * A * P.inv = B`. -/
def IsSimilar (A B : Matrix ι ι R) : Prop :=
  ∃ P : (Matrix ι ι R)ˣ, P.val * A * P.inv = B

/-- Definitional expansion of `Matrix.IsSimilar`. -/
theorem isSimilar_def (A B : Matrix ι ι R) :
    IsSimilar A B = ∃ P : (Matrix ι ι R)ˣ, P.val * A * P.inv = B :=
  rfl

/-- Characterization of `Matrix.IsSimilar` in terms of unit conjugation. -/
@[grind =]
theorem isSimilar_iff {A B : Matrix ι ι R} :
    IsSimilar A B ↔ ∃ P : (Matrix ι ι R)ˣ, P.val * A * P.inv = B :=
  Iff.rfl

/-- Matrix similarity is reflexive. -/
@[refl]
theorem IsSimilar.refl (A : Matrix ι ι R) : IsSimilar A A :=
  ⟨1, by simp⟩

/-- Matrix similarity is symmetric. -/
@[symm]
theorem IsSimilar.symm {A B : Matrix ι ι R} (h : IsSimilar A B) : IsSimilar B A := by
  obtain ⟨P, rfl⟩ := h
  refine ⟨P⁻¹, ?_⟩
  simp [mul_assoc]

/-- Matrix similarity is transitive. -/
@[trans]
theorem IsSimilar.trans {A B C : Matrix ι ι R} (hAB : IsSimilar A B) (hBC : IsSimilar B C) :
    IsSimilar A C := by
  obtain ⟨P, rfl⟩ := hAB
  obtain ⟨Q, rfl⟩ := hBC
  refine ⟨Q * P, ?_⟩
  simp [mul_assoc]

/-- A matrix similar to `0` equals `0`. -/
theorem IsSimilar.eq_zero_of_isSimilar_zero {A : Matrix ι ι R} (h : IsSimilar A 0) : A = 0 := by
  obtain ⟨P, hP⟩ := h
  calc
    A = P.inv * (P.val * A * P.inv) * P.val := by simp [mul_assoc]
    _ = P.inv * 0 * P.val := by rw [hP]
    _ = 0 := by simp

/-- Simultaneous row and column reindexing along a permutation `e : ι ≃ ι` preserves similarity
class. -/
theorem IsSimilar.reindex (e : ι ≃ ι) (A : Matrix ι ι R) : IsSimilar A (A.reindex e e) := by
  let Pval : Matrix ι ι R := Matrix.of fun i j ↦ if e j = i then 1 else 0
  let Pinv : Matrix ι ι R := Matrix.of fun i j ↦ if e i = j then 1 else 0
  have hvi : Pval * Pinv = 1 := by
    ext i j
    simp only [Pval, Pinv, Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (e.symm i)]
    · simp
    · intro k _ hk
      have hk' : e k ≠ i := fun h ↦ hk (e.symm_apply_eq.mpr h.symm).symm
      simp [hk']
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  have hiv : Pinv * Pval = 1 := by
    ext i j
    simp only [Pval, Pinv, Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (e i)]
    · simp [e.apply_eq_iff_eq, eq_comm]
    · intro k _ hk
      simp [hk.symm]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  refine ⟨⟨Pval, Pinv, hvi, hiv⟩, ?_⟩
  ext i j
  simp only [Pval, Pinv, Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [Finset.sum_eq_single (e.symm j)]
  · rw [Finset.sum_eq_single (e.symm i)]
    · simp
    · intro k _ hk
      have hk' : e k ≠ i := fun h ↦ hk (e.symm_apply_eq.mpr h.symm).symm
      simp [hk']
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  · intro l _ hl
    have hl' : e l ≠ j := fun h ↦ hl (e.symm_apply_eq.mpr h.symm).symm
    simp [hl']
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- Matrix similarity preserves invertibility (`IsUnit`). -/
theorem IsSimilar.isUnit_iff {A B : Matrix ι ι R} (h : IsSimilar A B) : IsUnit A ↔ IsUnit B := by
  obtain ⟨P, rfl⟩ := h
  refine ⟨fun hA ↦ (P.isUnit.mul hA).mul P⁻¹.isUnit, fun hB ↦ ?_⟩
  have h' : IsUnit (P.inv * (P.val * A * P.inv) * P.val) :=
    (P⁻¹.isUnit.mul hB).mul P.isUnit
  simpa [mul_assoc] using h'

/-- Matrix similarity is preserved under natural matrix powers. -/
theorem IsSimilar.pow {A B : Matrix ι ι R} (h : IsSimilar A B) (m : ℕ) :
    IsSimilar (A ^ m) (B ^ m) := by
  obtain ⟨P, rfl⟩ := h
  refine ⟨P, ?_⟩
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ, ← ih]
    simp only [mul_assoc]
    congr 2
    rw [← mul_assoc P.inv P.val _, P.inv_val, one_mul]

end Semiring

section CommSemiring

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]

private def unitsConjAlgEquiv (P : (Matrix ι ι R)ˣ) : Matrix ι ι R ≃ₐ[R] Matrix ι ι R where
  toFun M := P.val * M * P.inv
  invFun M := P.inv * M * P.val
  left_inv M := by simp [mul_assoc]
  right_inv M := by simp [mul_assoc]
  map_mul' M N := by
    simp only [mul_assoc]
    congr 2
    rw [← mul_assoc P.inv P.val (N * P.inv), P.inv_val, one_mul]
  map_add' M N := by simp [mul_add, add_mul]
  map_smul' r M := by simp

/-- Matrix similarity is preserved by adding a scalar matrix `algebraMap R _ c`. -/
theorem IsSimilar.add_algebraMap {A B : Matrix ι ι R} (h : IsSimilar A B) (c : R) :
    IsSimilar (A + algebraMap R (Matrix ι ι R) c) (B + algebraMap R (Matrix ι ι R) c) := by
  obtain ⟨P, rfl⟩ := h
  refine ⟨P, ?_⟩
  have heq := map_add (unitsConjAlgEquiv P) A (algebraMap R (Matrix ι ι R) c)
  rw [AlgEquiv.commutes] at heq
  exact heq

/-- Matrix similarity is preserved by polynomial evaluation `Polynomial.aeval`. -/
theorem IsSimilar.aeval {A B : Matrix ι ι R} (h : IsSimilar A B) (p : R[X]) :
    IsSimilar (Polynomial.aeval A p) (Polynomial.aeval B p) := by
  obtain ⟨P, rfl⟩ := h
  refine ⟨P, ?_⟩
  change (unitsConjAlgEquiv P) (Polynomial.aeval A p) =
    Polynomial.aeval ((unitsConjAlgEquiv P) A) p
  exact (Polynomial.aeval_algHom_apply (unitsConjAlgEquiv P).toAlgHom A p).symm

/-- Conjugation by `P` preserves membership in the polynomial algebra generated by a matrix. -/
theorem IsSimilar.mem_range_aeval_iff {A B : Matrix ι ι R} {P : (Matrix ι ι R)ˣ}
    (h : P.val * A * P.inv = B) (M : Matrix ι ι R) :
    P.val * M * P.inv ∈ Set.range (fun p : R[X] ↦ Polynomial.aeval B p) ↔
      M ∈ Set.range (fun p : R[X] ↦ Polynomial.aeval A p) := by
  subst h
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨p, ?_⟩
    have hconj :
        Polynomial.aeval ((unitsConjAlgEquiv P) A) p =
          (unitsConjAlgEquiv P) (Polynomial.aeval A p) :=
      Polynomial.aeval_algHom_apply (unitsConjAlgEquiv P).toAlgHom A p
    change Polynomial.aeval ((unitsConjAlgEquiv P) A) p = (unitsConjAlgEquiv P) M at hp
    rw [hconj] at hp
    exact (unitsConjAlgEquiv P).injective hp
  · rintro ⟨p, rfl⟩
    refine ⟨p, ?_⟩
    exact Polynomial.aeval_algHom_apply (unitsConjAlgEquiv P).toAlgHom A p

/-- Similar matrices have the same matrices (up to similarity) in the range of
`Polynomial.aeval`. -/
theorem IsSimilar.exists_mem_range_aeval_iff {A B : Matrix ι ι R} (h : IsSimilar A B)
    (M : Matrix ι ι R) :
    (∃ C ∈ Set.range (fun p : R[X] ↦ Polynomial.aeval A p), IsSimilar M C) ↔
      ∃ C ∈ Set.range (fun p : R[X] ↦ Polynomial.aeval B p), IsSimilar M C := by
  constructor
  · rintro ⟨C, ⟨p, rfl⟩, hMC⟩
    exact ⟨Polynomial.aeval B p, ⟨p, rfl⟩, hMC.trans (h.aeval p)⟩
  · rintro ⟨C, ⟨p, rfl⟩, hMC⟩
    exact ⟨Polynomial.aeval A p, ⟨p, rfl⟩, hMC.trans (h.symm.aeval p)⟩

/-- Similar matrices over a commutative semiring have equal traces. -/
theorem IsSimilar.trace_eq {A B : Matrix ι ι R} (h : IsSimilar A B) : A.trace = B.trace := by
  obtain ⟨P, rfl⟩ := h
  exact (Matrix.trace_units_conj P A).symm

/-- Similarity of matrices over a commutative semiring is equivalent to conjugacy of their
`Matrix.mulVecLin` endomorphisms by a linear equivalence of `ι → R`. -/
theorem IsSimilar.linearEquiv_conj {A B : Matrix ι ι R} :
    IsSimilar A B ↔ ∃ e : (ι → R) ≃ₗ[R] (ι → R), e.conj A.mulVecLin = B.mulVecLin := by
  constructor
  · rintro ⟨P, rfl⟩
    let e : (ι → R) ≃ₗ[R] (ι → R) :=
      { toFun := fun v ↦ P.val *ᵥ v
        invFun := fun v ↦ P.inv *ᵥ v
        left_inv := fun v ↦ by simp [Matrix.mulVec_mulVec]
        right_inv := fun v ↦ by simp [Matrix.mulVec_mulVec]
        map_add' := fun u v ↦ Matrix.mulVec_add _ u v
        map_smul' := fun c v ↦ Matrix.mulVec_smul _ c v }
    refine ⟨e, ?_⟩
    ext v i
    simp [e, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  · rintro ⟨e, he⟩
    let Pval : Matrix ι ι R := LinearMap.toMatrixAlgEquiv' (e : (ι → R) →ₗ[R] ι → R)
    let Pinv : Matrix ι ι R := LinearMap.toMatrixAlgEquiv' (e.symm : (ι → R) →ₗ[R] ι → R)
    have hvi : Pval * Pinv = 1 := by
      rw [← map_mul, show (e : (ι → R) →ₗ[R] ι → R) * (e.symm : (ι → R) →ₗ[R] ι → R) = 1
        from LinearMap.ext fun v ↦ e.apply_symm_apply v, map_one]
    have hiv : Pinv * Pval = 1 := by
      rw [← map_mul, show (e.symm : (ι → R) →ₗ[R] ι → R) * (e : (ι → R) →ₗ[R] ι → R) = 1
        from LinearMap.ext fun v ↦ e.symm_apply_apply v, map_one]
    refine ⟨⟨Pval, Pinv, hvi, hiv⟩, ?_⟩
    have hconj : e.conj A.mulVecLin =
        ((e : (ι → R) →ₗ[R] ι → R) * A.mulVecLin) * (e.symm : (ι → R) →ₗ[R] ι → R) :=
      rfl
    rw [hconj] at he
    have hmat := congrArg (LinearMap.toMatrixAlgEquiv' (n := ι) (R := R)) he
    rw [map_mul, map_mul] at hmat
    change Pval * LinearMap.toMatrixAlgEquiv' (Matrix.toLinAlgEquiv' A) * Pinv =
      LinearMap.toMatrixAlgEquiv' (Matrix.toLinAlgEquiv' B) at hmat
    simpa [LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv'] using hmat

/-- Similar matrices over a commutative semiring have equal kernel dimensions. -/
theorem IsSimilar.finrank_ker_eq {A B : Matrix ι ι R} (h : IsSimilar A B) :
    Module.finrank R (LinearMap.ker A.mulVecLin) =
      Module.finrank R (LinearMap.ker B.mulVecLin) := by
  obtain ⟨e, he⟩ := IsSimilar.linearEquiv_conj.mp h
  rw [← he, LinearEquiv.finrank_ker_conj]

end CommSemiring

section CommRing

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Matrix similarity is preserved by subtracting a scalar matrix `algebraMap R _ c`. -/
theorem IsSimilar.sub_algebraMap {A B : Matrix ι ι R} (h : IsSimilar A B) (c : R) :
    IsSimilar (A - algebraMap R (Matrix ι ι R) c) (B - algebraMap R (Matrix ι ι R) c) := by
  simpa only [sub_eq_add_neg, ← map_neg] using h.add_algebraMap (-c)

/-- Similar matrices over a commutative ring have equal determinants. -/
theorem IsSimilar.det_eq {A B : Matrix ι ι R} (h : IsSimilar A B) : A.det = B.det := by
  obtain ⟨P, rfl⟩ := h
  exact (Matrix.det_units_conj P A).symm

/-- Similar matrices over a commutative ring have equal characteristic polynomials. -/
theorem IsSimilar.charpoly_eq {A B : Matrix ι ι R} (h : IsSimilar A B) :
    A.charpoly = B.charpoly := by
  obtain ⟨e, he⟩ := IsSimilar.linearEquiv_conj.mp h
  rw [← Matrix.charpoly_mulVecLin A, ← Matrix.charpoly_mulVecLin B, ← he,
    LinearEquiv.charpoly_conj]

/-- For similar matrices `A` and `B`, `(A - algebraMap R _ μ) ^ m` and
`(B - algebraMap R _ μ) ^ m` have equal kernel dimensions. -/
theorem IsSimilar.finrank_ker_sub_pow_eq {A B : Matrix ι ι R} (h : IsSimilar A B) (μ : R)
    (m : ℕ) :
    Module.finrank R (LinearMap.ker (((A - algebraMap R (Matrix ι ι R) μ) ^ m).mulVecLin)) =
      Module.finrank R (LinearMap.ker (((B - algebraMap R (Matrix ι ι R) μ) ^ m).mulVecLin)) :=
  ((h.sub_algebraMap μ).pow m).finrank_ker_eq

/-- Similar matrices have the same eigenvalues on `ι → R`. -/
theorem IsSimilar.hasEigenvalue_iff {A B : Matrix ι ι R} (h : IsSimilar A B) (μ : R) :
    Module.End.HasEigenvalue A.mulVecLin μ ↔ Module.End.HasEigenvalue B.mulVecLin μ := by
  obtain ⟨e, he⟩ := IsSimilar.linearEquiv_conj.mp h
  rw [← he]
  simp only [Module.End.hasEigenvalue_iff, Module.End.eigenspace_def]
  have hsub : e.conj A.mulVecLin - μ • 1 = e.conj (A.mulVecLin - μ • 1) := by
    ext v
    simp
  rw [hsub]
  constructor <;> intro hne hbot
  · apply hne
    rw [eq_bot_iff]
    intro x hx
    have hx' : e x ∈ LinearMap.ker (e.conj (A.mulVecLin - μ • 1)) := by
      rw [LinearMap.mem_ker] at hx ⊢
      have h0 := congrArg e hx
      simpa using h0
    rw [hbot, Submodule.mem_bot] at hx'
    exact (Submodule.mem_bot R).mpr (e.injective (hx'.trans (map_zero e).symm))
  · apply hne
    rw [eq_bot_iff]
    intro y hy
    have hy' : e.symm y ∈ LinearMap.ker (A.mulVecLin - μ • 1) := by
      rw [LinearMap.mem_ker] at hy ⊢
      have h0 := congrArg e.symm hy
      simpa using h0
    rw [hbot, Submodule.mem_bot] at hy'
    exact (Submodule.mem_bot R).mpr (e.symm.injective (hy'.trans (map_zero e.symm).symm))

end CommRing

end IsSimilar

/-! ### 3. Flattened block-diagonal matrices and Jordan normal matrices -/

section SigmaBlockDiag

section Zero

variable {p n : ℕ} {R : Type*} [Zero R]

/-- Flattened block-diagonal matrix obtained by placing `B i : Matrix (Fin (r i)) (Fin (r i)) R`
along the diagonal and reindexing along `finSigmaFinEquiv.trans (finCongr hsum)`. -/
def sigmaBlockDiag (r : Fin p → ℕ) (hsum : ∑ i, r i = n)
    (B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R) : Matrix (Fin n) (Fin n) R :=
  let e := finSigmaFinEquiv.trans (finCongr hsum)
  Matrix.reindex e e (Matrix.blockDiagonal' B)

/-- Definitional expansion of `Matrix.sigmaBlockDiag`. -/
theorem sigmaBlockDiag_def (r : Fin p → ℕ) (hsum : ∑ i, r i = n)
    (B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R) :
    sigmaBlockDiag r hsum B =
      Matrix.reindex (finSigmaFinEquiv.trans (finCongr hsum))
        (finSigmaFinEquiv.trans (finCongr hsum)) (Matrix.blockDiagonal' B) :=
  rfl

/-- Entrywise evaluation of `Matrix.sigmaBlockDiag`. -/
theorem sigmaBlockDiag_apply (r : Fin p → ℕ) (hsum : ∑ i, r i = n)
    (B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R) (a b : Fin n) :
    sigmaBlockDiag r hsum B a b =
      let e := finSigmaFinEquiv.trans (finCongr hsum)
      if h : (e.symm a).1 = (e.symm b).1 then
        B (e.symm a).1 (e.symm a).2 (Fin.cast (congrArg r h.symm) (e.symm b).2)
      else 0 := by
  rw [sigmaBlockDiag_def, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.blockDiagonal'_apply]
  dsimp only
  split_ifs with h
  · congr 1
    apply Fin.ext
    have hcast : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (x : Fin m₁),
        ((cast (congrArg Fin hm) x : Fin m₂) : ℕ) = x := by
      rintro m₁ _ rfl x
      rfl
    exact (hcast (congrArg r h.symm) _).trans (Fin.val_cast _ _).symm
  · rfl

/-- Evaluating `Matrix.sigmaBlockDiag` at two indices in the same block `k` recovers `B k i j`. -/
@[simp]
theorem sigmaBlockDiag_apply_same (r : Fin p → ℕ) (hsum : ∑ i, r i = n)
    (B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R) (k : Fin p) (i j : Fin (r k)) :
    sigmaBlockDiag r hsum B (Fin.cast hsum (finSigmaFinEquiv ⟨k, i⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨k, j⟩)) =
      B k i j := by
  rw [sigmaBlockDiag_def, Matrix.reindex_apply, Matrix.submatrix_apply]
  have h1 : (finSigmaFinEquiv.trans (finCongr hsum)).symm
      (Fin.cast hsum (finSigmaFinEquiv ⟨k, i⟩)) = ⟨k, i⟩ :=
    (finSigmaFinEquiv.trans (finCongr hsum)).symm_apply_apply ⟨k, i⟩
  have h2 : (finSigmaFinEquiv.trans (finCongr hsum)).symm
      (Fin.cast hsum (finSigmaFinEquiv ⟨k, j⟩)) = ⟨k, j⟩ :=
    (finSigmaFinEquiv.trans (finCongr hsum)).symm_apply_apply ⟨k, j⟩
  rw [h1, h2, Matrix.blockDiagonal'_apply_eq]

/-- Evaluating `Matrix.sigmaBlockDiag` at indices in distinct blocks `k₁ ≠ k₂` gives `0`. -/
@[simp]
theorem sigmaBlockDiag_apply_ne (r : Fin p → ℕ) (hsum : ∑ i, r i = n)
    (B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R) {k₁ k₂ : Fin p} (hk : k₁ ≠ k₂)
    (i : Fin (r k₁)) (j : Fin (r k₂)) :
    sigmaBlockDiag r hsum B (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, i⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨k₂, j⟩)) =
      0 := by
  rw [sigmaBlockDiag_def, Matrix.reindex_apply, Matrix.submatrix_apply]
  have h1 : (finSigmaFinEquiv.trans (finCongr hsum)).symm
      (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, i⟩)) = ⟨k₁, i⟩ :=
    (finSigmaFinEquiv.trans (finCongr hsum)).symm_apply_apply ⟨k₁, i⟩
  have h2 : (finSigmaFinEquiv.trans (finCongr hsum)).symm
      (Fin.cast hsum (finSigmaFinEquiv ⟨k₂, j⟩)) = ⟨k₂, j⟩ :=
    (finSigmaFinEquiv.trans (finCongr hsum)).symm_apply_apply ⟨k₂, j⟩
  rw [h1, h2, Matrix.blockDiagonal'_apply_ne _ _ _ hk]

/-- The flattened block-diagonal matrix of zero blocks is `0`. -/
@[simp]
theorem sigmaBlockDiag_zero (r : Fin p → ℕ) (hsum : ∑ i, r i = n) :
    sigmaBlockDiag r hsum (0 : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R) = 0 := by
  ext a b
  simp [sigmaBlockDiag_def]

/-- If every diagonal block is upper triangular, so is `Matrix.sigmaBlockDiag r hsum B`. -/
theorem isUpperTriangular_sigmaBlockDiag (r : Fin p → ℕ) (hsum : ∑ i, r i = n)
    {B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R} (hB : ∀ i, (B i).IsUpperTriangular) :
    (sigmaBlockDiag r hsum B).IsUpperTriangular := by
  intro a b hba
  let e := finSigmaFinEquiv.trans (finCongr hsum)
  obtain ⟨⟨k₁, i₁⟩, rfl⟩ := e.surjective a
  obtain ⟨⟨k₂, i₂⟩, rfl⟩ := e.surjective b
  by_cases hk : k₁ = k₂
  · subst hk
    have hlt : i₂ < i₁ := by
      change ((finCongr hsum (finSigmaFinEquiv ⟨k₁, i₂⟩) : Fin n) : ℕ) <
        ((finCongr hsum (finSigmaFinEquiv ⟨k₁, i₁⟩) : Fin n) : ℕ) at hba
      simp only [finCongr_apply_coe, finSigmaFinEquiv_apply] at hba
      exact Fin.lt_def.mpr (by omega)
    change sigmaBlockDiag r hsum B (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, i₁⟩))
      (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, i₂⟩)) = 0
    rw [sigmaBlockDiag_apply_same]
    exact hB k₁ hlt
  · exact sigmaBlockDiag_apply_ne r hsum B hk i₁ i₂

/-- Single-block (`p = 1`) reduction of `Matrix.sigmaBlockDiag` to a reindex of `B 0`. -/
theorem sigmaBlockDiag_fin_one (r : Fin 1 → ℕ) (hsum : ∑ i, r i = n)
    (B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R) :
    let h0 : r 0 = n := by simpa using hsum
    sigmaBlockDiag r hsum B = (B 0).reindex (finCongr h0) (finCongr h0) := by
  intro h0
  ext a b
  have ha : Fin.cast hsum (finSigmaFinEquiv ⟨0, finCongr h0.symm a⟩) = a := by
    apply Fin.ext
    simp
  have hb : Fin.cast hsum (finSigmaFinEquiv ⟨0, finCongr h0.symm b⟩) = b := by
    apply Fin.ext
    simp
  conv_lhs => rw [← ha, ← hb]
  rw [sigmaBlockDiag_apply_same, Matrix.reindex_apply, Matrix.submatrix_apply]
  rfl

end Zero

section AddZeroClass

variable {p n : ℕ} {R : Type*} [AddZeroClass R]

/-- `Matrix.sigmaBlockDiag` preserves addition of block families. -/
@[simp]
theorem sigmaBlockDiag_add (r : Fin p → ℕ) (hsum : ∑ i, r i = n)
    (A B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R) :
    sigmaBlockDiag r hsum (A + B) = sigmaBlockDiag r hsum A + sigmaBlockDiag r hsum B := by
  rw [sigmaBlockDiag_def, sigmaBlockDiag_def, sigmaBlockDiag_def, Matrix.blockDiagonal'_add]
  rfl

end AddZeroClass

section AddGroup

variable {p n : ℕ} {R : Type*} [AddGroup R]

/-- `Matrix.sigmaBlockDiag` preserves negation of block families. -/
@[simp]
theorem sigmaBlockDiag_neg (r : Fin p → ℕ) (hsum : ∑ i, r i = n)
    (A : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R) :
    sigmaBlockDiag r hsum (-A) = -sigmaBlockDiag r hsum A := by
  rw [sigmaBlockDiag_def, sigmaBlockDiag_def, Matrix.blockDiagonal'_neg]
  rfl

/-- `Matrix.sigmaBlockDiag` preserves subtraction of block families. -/
@[simp]
theorem sigmaBlockDiag_sub (r : Fin p → ℕ) (hsum : ∑ i, r i = n)
    (A B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R) :
    sigmaBlockDiag r hsum (A - B) = sigmaBlockDiag r hsum A - sigmaBlockDiag r hsum B := by
  rw [sigmaBlockDiag_def, sigmaBlockDiag_def, sigmaBlockDiag_def, Matrix.blockDiagonal'_sub]
  rfl

end AddGroup

section SMulZeroClass

variable {p n : ℕ} {S R : Type*} [Zero R] [SMulZeroClass S R]

/-- `Matrix.sigmaBlockDiag` preserves scalar multiplication. -/
@[simp]
theorem sigmaBlockDiag_smul (r : Fin p → ℕ) (hsum : ∑ i, r i = n) (c : S)
    (A : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R) :
    sigmaBlockDiag r hsum (c • A) = c • sigmaBlockDiag r hsum A := by
  rw [sigmaBlockDiag_def, sigmaBlockDiag_def, Matrix.blockDiagonal'_smul]
  rfl

end SMulZeroClass

section Semiring

variable {p n : ℕ} {R : Type*} [Semiring R]

/-- The flattened block-diagonal matrix of identity blocks is `1`. -/
@[simp]
theorem sigmaBlockDiag_one (r : Fin p → ℕ) (hsum : ∑ i, r i = n) :
    sigmaBlockDiag r hsum (1 : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R) = 1 := by
  rw [sigmaBlockDiag_def, Matrix.blockDiagonal'_one, Matrix.reindex_apply,
    Matrix.submatrix_one _ (finSigmaFinEquiv.trans (finCongr hsum)).symm.injective]

/-- `Matrix.sigmaBlockDiag` preserves matrix multiplication. -/
@[simp]
theorem sigmaBlockDiag_mul (r : Fin p → ℕ) (hsum : ∑ i, r i = n)
    (A B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R) :
    sigmaBlockDiag r hsum (fun i ↦ A i * B i) =
      sigmaBlockDiag r hsum A * sigmaBlockDiag r hsum B := by
  rw [sigmaBlockDiag_def, sigmaBlockDiag_def, sigmaBlockDiag_def, Matrix.blockDiagonal'_mul]
  exact (Matrix.reindexRingEquiv R
    (finSigmaFinEquiv.trans (finCongr hsum))).map_mul _ _

/-- `Matrix.sigmaBlockDiag` as a unital ring homomorphism. -/
@[simps]
def sigmaBlockDiagRingHom (r : Fin p → ℕ) (hsum : ∑ i, r i = n) :
    (∀ i, Matrix (Fin (r i)) (Fin (r i)) R) →+* Matrix (Fin n) (Fin n) R where
  toFun := sigmaBlockDiag r hsum
  map_zero' := sigmaBlockDiag_zero r hsum
  map_one' := sigmaBlockDiag_one r hsum
  map_add' := sigmaBlockDiag_add r hsum
  map_mul' := sigmaBlockDiag_mul r hsum

/-- `Matrix.sigmaBlockDiag` preserves natural powers. -/
@[simp]
theorem sigmaBlockDiag_pow (r : Fin p → ℕ) (hsum : ∑ i, r i = n)
    (A : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R) (m : ℕ) :
    sigmaBlockDiag r hsum (fun i ↦ A i ^ m) = (sigmaBlockDiag r hsum A) ^ m :=
  map_pow (sigmaBlockDiagRingHom r hsum) A m

/-- Similarity on every block implies similarity of `Matrix.sigmaBlockDiag`. -/
theorem isSimilar_sigmaBlockDiag (r : Fin p → ℕ) (hsum : ∑ i, r i = n)
    {A B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R} (h : ∀ i, IsSimilar (A i) (B i)) :
    IsSimilar (sigmaBlockDiag r hsum A) (sigmaBlockDiag r hsum B) := by
  let P : ∀ i, (Matrix (Fin (r i)) (Fin (r i)) R)ˣ := fun i ↦ (isSimilar_iff.mp (h i)).choose
  have hP (i : Fin p) : (P i).val * A i * (P i).inv = B i :=
    (isSimilar_iff.mp (h i)).choose_spec
  let Qval : Matrix (Fin n) (Fin n) R := sigmaBlockDiag r hsum (fun i ↦ (P i).val)
  let Qinv : Matrix (Fin n) (Fin n) R := sigmaBlockDiag r hsum (fun i ↦ (P i).inv)
  have hvi : Qval * Qinv = 1 := by
    dsimp only [Qval, Qinv]
    rw [← sigmaBlockDiag_mul]
    have h1 : (fun i ↦ (P i).val * (P i).inv) = 1 := funext fun i ↦ (P i).val_inv
    rw [h1, sigmaBlockDiag_one]
  have hiv : Qinv * Qval = 1 := by
    dsimp only [Qval, Qinv]
    rw [← sigmaBlockDiag_mul]
    have h1 : (fun i ↦ (P i).inv * (P i).val) = 1 := funext fun i ↦ (P i).inv_val
    rw [h1, sigmaBlockDiag_one]
  refine ⟨⟨Qval, Qinv, hvi, hiv⟩, ?_⟩
  change Qval * sigmaBlockDiag r hsum A * Qinv = sigmaBlockDiag r hsum B
  dsimp only [Qval, Qinv]
  rw [← sigmaBlockDiag_mul, ← sigmaBlockDiag_mul]
  exact congrArg (sigmaBlockDiag r hsum) (funext hP)

/-- Permuting the diagonal blocks of `Matrix.sigmaBlockDiag` along an equivalence
`e : Fin p₁ ≃ Fin p₂` with matching block sizes produces a similar matrix. -/
theorem isSimilar_sigmaBlockDiag_equiv {p₁ p₂ : ℕ} {r₁ : Fin p₁ → ℕ} {r₂ : Fin p₂ → ℕ}
    (hsum₁ : ∑ i, r₁ i = n) (hsum₂ : ∑ j, r₂ j = n)
    (A : ∀ i, Matrix (Fin (r₁ i)) (Fin (r₁ i)) R)
    (B : ∀ j, Matrix (Fin (r₂ j)) (Fin (r₂ j)) R)
    (e : Fin p₁ ≃ Fin p₂) (hr : ∀ i, r₂ (e i) = r₁ i)
    (hAB : ∀ i, (A i).reindex (finCongr (hr i).symm) (finCongr (hr i).symm) = B (e i)) :
    IsSimilar (sigmaBlockDiag r₁ hsum₁ A) (sigmaBlockDiag r₂ hsum₂ B) := by
  let σ₁ : (Σ i : Fin p₁, Fin (r₁ i)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr hsum₁)
  let σ₂ : (Σ j : Fin p₂, Fin (r₂ j)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr hsum₂)
  let τ : (Σ i : Fin p₁, Fin (r₁ i)) ≃ (Σ j : Fin p₂, Fin (r₂ j)) :=
    Equiv.sigmaCongr e (fun i ↦ finCongr (hr i).symm)
  let π : Fin n ≃ Fin n := σ₁.symm.trans (τ.trans σ₂)
  have hre : (sigmaBlockDiag r₁ hsum₁ A).reindex π π = sigmaBlockDiag r₂ hsum₂ B := by
    ext x y
    obtain ⟨⟨j₁, a₁⟩, rfl⟩ := σ₂.surjective x
    obtain ⟨⟨j₂, a₂⟩, rfl⟩ := σ₂.surjective y
    obtain ⟨i₁, rfl⟩ := e.surjective j₁
    obtain ⟨i₂, rfl⟩ := e.surjective j₂
    obtain ⟨b₁, rfl⟩ := (finCongr (hr i₁).symm).surjective a₁
    obtain ⟨b₂, rfl⟩ := (finCongr (hr i₂).symm).surjective a₂
    have hτ₁ : τ ⟨i₁, b₁⟩ = ⟨e i₁, finCongr (hr i₁).symm b₁⟩ := rfl
    have hτ₂ : τ ⟨i₂, b₂⟩ = ⟨e i₂, finCongr (hr i₂).symm b₂⟩ := rfl
    have hπ₁ : π.symm (σ₂ ⟨e i₁, finCongr (hr i₁).symm b₁⟩) = σ₁ ⟨i₁, b₁⟩ := by
      rw [← hτ₁]
      simp [π]
    have hπ₂ : π.symm (σ₂ ⟨e i₂, finCongr (hr i₂).symm b₂⟩) = σ₁ ⟨i₂, b₂⟩ := by
      rw [← hτ₂]
      simp [π]
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, hπ₁, hπ₂]
    by_cases hi : i₁ = i₂
    · subst hi
      change sigmaBlockDiag r₁ hsum₁ A (Fin.cast hsum₁ (finSigmaFinEquiv ⟨i₁, b₁⟩))
          (Fin.cast hsum₁ (finSigmaFinEquiv ⟨i₁, b₂⟩)) =
        sigmaBlockDiag r₂ hsum₂ B
          (Fin.cast hsum₂ (finSigmaFinEquiv ⟨e i₁, finCongr (hr i₁).symm b₁⟩))
          (Fin.cast hsum₂ (finSigmaFinEquiv ⟨e i₁, finCongr (hr i₁).symm b₂⟩))
      rw [sigmaBlockDiag_apply_same, sigmaBlockDiag_apply_same, ← hAB i₁,
        Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply]
    · have hei : e i₁ ≠ e i₂ := fun h ↦ hi (e.injective h)
      change sigmaBlockDiag r₁ hsum₁ A (Fin.cast hsum₁ (finSigmaFinEquiv ⟨i₁, b₁⟩))
          (Fin.cast hsum₁ (finSigmaFinEquiv ⟨i₂, b₂⟩)) =
        sigmaBlockDiag r₂ hsum₂ B
          (Fin.cast hsum₂ (finSigmaFinEquiv ⟨e i₁, finCongr (hr i₁).symm b₁⟩))
          (Fin.cast hsum₂ (finSigmaFinEquiv ⟨e i₂, finCongr (hr i₂).symm b₂⟩))
      rw [sigmaBlockDiag_apply_ne r₁ hsum₁ A hi, sigmaBlockDiag_apply_ne r₂ hsum₂ B hei]
  rw [← hre]
  exact IsSimilar.reindex π (sigmaBlockDiag r₁ hsum₁ A)

end Semiring

section CommSemiring

variable {p n : ℕ} {R : Type*} [CommSemiring R]

/-- `Matrix.sigmaBlockDiag` maps constant scalar blocks to `algebraMap R _ c`. -/
@[simp]
theorem sigmaBlockDiag_algebraMap (r : Fin p → ℕ) (hsum : ∑ i, r i = n) (c : R) :
    sigmaBlockDiag r hsum (fun i ↦ algebraMap R (Matrix (Fin (r i)) (Fin (r i)) R) c) =
      algebraMap R (Matrix (Fin n) (Fin n) R) c := by
  ext a b
  let e := finSigmaFinEquiv.trans (finCongr hsum)
  obtain ⟨⟨k₁, i₁⟩, rfl⟩ := e.surjective a
  obtain ⟨⟨k₂, i₂⟩, rfl⟩ := e.surjective b
  by_cases hk : k₁ = k₂
  · subst hk
    change sigmaBlockDiag r hsum _ (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, i₁⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, i₂⟩)) =
      algebraMap R (Matrix (Fin n) (Fin n) R) c
        (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, i₁⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, i₂⟩))
    rw [sigmaBlockDiag_apply_same, Matrix.algebraMap_matrix_apply,
      Matrix.algebraMap_matrix_apply]
    simp
  · change sigmaBlockDiag r hsum _ (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, i₁⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨k₂, i₂⟩)) =
      algebraMap R (Matrix (Fin n) (Fin n) R) c
        (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, i₁⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨k₂, i₂⟩))
    rw [sigmaBlockDiag_apply_ne r hsum _ hk, Matrix.algebraMap_matrix_apply]
    have hne : Fin.cast hsum (finSigmaFinEquiv ⟨k₁, i₁⟩) ≠
        Fin.cast hsum (finSigmaFinEquiv ⟨k₂, i₂⟩) := by
      intro h
      have h' := (finSigmaFinEquiv.trans (finCongr hsum)).injective h
      exact hk (congrArg Sigma.fst h')
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]

/-- `Matrix.sigmaBlockDiag` as a unital `R`-algebra homomorphism. -/
@[simps!]
def sigmaBlockDiagAlgHom (r : Fin p → ℕ) (hsum : ∑ i, r i = n) :
    (∀ i, Matrix (Fin (r i)) (Fin (r i)) R) →ₐ[R] Matrix (Fin n) (Fin n) R where
  __ := sigmaBlockDiagRingHom r hsum
  commutes' c := sigmaBlockDiag_algebraMap r hsum c

/-- Polynomial evaluation commutes with `Matrix.sigmaBlockDiag`. -/
theorem aeval_sigmaBlockDiag (r : Fin p → ℕ) (hsum : ∑ i, r i = n)
    (B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R) (q : R[X]) :
    Polynomial.aeval (sigmaBlockDiag r hsum B) q =
      sigmaBlockDiag r hsum (fun i ↦ Polynomial.aeval (B i) q) := by
  have heq := Polynomial.aeval_algHom_apply (sigmaBlockDiagAlgHom r hsum) B q
  change Polynomial.aeval (sigmaBlockDiag r hsum B) q = sigmaBlockDiag r hsum (Polynomial.aeval B q)
    at heq
  rw [heq]
  refine congrArg (sigmaBlockDiag r hsum) (funext fun i ↦ ?_)
  exact (Polynomial.aeval_algHom_apply
    (Pi.evalAlgHom R (fun j ↦ Matrix (Fin (r j)) (Fin (r j)) R) i) B q).symm

end CommSemiring

section JordanNormalMatrix

section Semiring

variable {p n : ℕ} {R : Type*} [Semiring R]

/-- The flattened Jordan normal matrix with block sizes `r i` and eigenvalues `μ i`, assembled via
`Matrix.sigmaBlockDiag` from `Matrix.upperJordanBlock (r i) (μ i)`. -/
def jordanNormalMatrix (r : Fin p → ℕ) (μ : Fin p → R) (hsum : ∑ i, r i = n) :
    Matrix (Fin n) (Fin n) R :=
  sigmaBlockDiag r hsum (fun i ↦ upperJordanBlock (r i) (μ i))

/-- Definitional expansion of `Matrix.jordanNormalMatrix`. -/
theorem jordanNormalMatrix_def (r : Fin p → ℕ) (μ : Fin p → R) (hsum : ∑ i, r i = n) :
    jordanNormalMatrix r μ hsum =
      sigmaBlockDiag r hsum (fun i ↦ upperJordanBlock (r i) (μ i)) :=
  rfl

/-- Entrywise evaluation of `Matrix.jordanNormalMatrix`. -/
theorem jordanNormalMatrix_apply (r : Fin p → ℕ) (μ : Fin p → R) (hsum : ∑ i, r i = n)
    (a b : Fin n) :
    jordanNormalMatrix r μ hsum a b =
      let e := finSigmaFinEquiv.trans (finCongr hsum)
      if h : (e.symm a).1 = (e.symm b).1 then
        upperJordanBlock (r (e.symm a).1) (μ (e.symm a).1)
          (e.symm a).2 (Fin.cast (congrArg r h.symm) (e.symm b).2)
      else 0 :=
  sigmaBlockDiag_apply r hsum (fun i ↦ upperJordanBlock (r i) (μ i)) a b

/-- Evaluating `Matrix.jordanNormalMatrix` within block `k` recovers
`Matrix.upperJordanBlock (r k) (μ k) i j`. -/
@[simp]
theorem jordanNormalMatrix_apply_same (r : Fin p → ℕ) (μ : Fin p → R) (hsum : ∑ i, r i = n)
    (k : Fin p) (i j : Fin (r k)) :
    jordanNormalMatrix r μ hsum (Fin.cast hsum (finSigmaFinEquiv ⟨k, i⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨k, j⟩)) =
      upperJordanBlock (r k) (μ k) i j :=
  sigmaBlockDiag_apply_same r hsum (fun i ↦ upperJordanBlock (r i) (μ i)) k i j

/-- Evaluating `Matrix.jordanNormalMatrix` across distinct blocks `k₁ ≠ k₂` yields `0`. -/
@[simp]
theorem jordanNormalMatrix_apply_ne (r : Fin p → ℕ) (μ : Fin p → R) (hsum : ∑ i, r i = n)
    {k₁ k₂ : Fin p} (hk : k₁ ≠ k₂) (i : Fin (r k₁)) (j : Fin (r k₂)) :
    jordanNormalMatrix r μ hsum (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, i⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨k₂, j⟩)) =
      0 :=
  sigmaBlockDiag_apply_ne r hsum (fun i ↦ upperJordanBlock (r i) (μ i)) hk i j

/-- Every `Matrix.jordanNormalMatrix` is upper triangular. -/
theorem isUpperTriangular_jordanNormalMatrix (r : Fin p → ℕ) (μ : Fin p → R)
    (hsum : ∑ i, r i = n) : (jordanNormalMatrix r μ hsum).IsUpperTriangular :=
  isUpperTriangular_sigmaBlockDiag r hsum fun i ↦ upperJordanBlock_isUpperTriangular (r i) (μ i)

/-- Permuting the blocks of a `Matrix.jordanNormalMatrix` yields a similar matrix. -/
theorem isSimilar_jordanNormalMatrix_equiv {p₁ p₂ : ℕ} {r₁ : Fin p₁ → ℕ} {r₂ : Fin p₂ → ℕ}
    {μ₁ : Fin p₁ → R} {μ₂ : Fin p₂ → R} (hsum₁ : ∑ i, r₁ i = n) (hsum₂ : ∑ j, r₂ j = n)
    (e : Fin p₁ ≃ Fin p₂) (hr : ∀ i, r₂ (e i) = r₁ i) (hμ : ∀ i, μ₂ (e i) = μ₁ i) :
    IsSimilar (jordanNormalMatrix r₁ μ₁ hsum₁) (jordanNormalMatrix r₂ μ₂ hsum₂) := by
  refine isSimilar_sigmaBlockDiag_equiv hsum₁ hsum₂ _ _ e hr fun i ↦ ?_
  ext a b
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  simp only [upperJordanBlock_apply, hμ i, finCongr_symm]
  have ha : (finCongr (hr i) a : ℕ) = a := finCongr_apply_coe _ _
  have hb : (finCongr (hr i) b : ℕ) = b := finCongr_apply_coe _ _
  have heq : finCongr (hr i) a = finCongr (hr i) b ↔ a = b := (finCongr (hr i)).apply_eq_iff_eq
  simp only [heq, ha, hb]

/-- A single-block (`p = 1`) `Matrix.jordanNormalMatrix` equals
`Matrix.upperJordanBlock n (μ 0)`. -/
@[simp]
theorem jordanNormalMatrix_fin_one (r : Fin 1 → ℕ) (μ : Fin 1 → R) (hsum : ∑ i, r i = n) :
    jordanNormalMatrix r μ hsum = upperJordanBlock n (μ 0) := by
  rw [jordanNormalMatrix_def, sigmaBlockDiag_fin_one r hsum]
  ext a b
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  simp [Fin.ext_iff]

/-- A single-block (`p = 1`) `Matrix.jordanNormalMatrix` is similar to
`Matrix.upperJordanBlock n (μ 0)`. -/
theorem isSimilar_jordanNormalMatrix_fin_one (r : Fin 1 → ℕ) (μ : Fin 1 → R)
    (hsum : ∑ i, r i = n) :
    IsSimilar (jordanNormalMatrix r μ hsum) (upperJordanBlock n (μ 0)) := by
  rw [jordanNormalMatrix_fin_one]

end Semiring

section CommSemiring

variable {p n : ℕ} {R : Type*} [CommSemiring R]

/-- Polynomial evaluation on `Matrix.jordanNormalMatrix` distributes blockwise. -/
theorem aeval_jordanNormalMatrix (r : Fin p → ℕ) (μ : Fin p → R) (hsum : ∑ i, r i = n)
    (q : R[X]) :
    Polynomial.aeval (jordanNormalMatrix r μ hsum) q =
      sigmaBlockDiag r hsum (fun i ↦ Polynomial.aeval (upperJordanBlock (r i) (μ i)) q) :=
  aeval_sigmaBlockDiag r hsum _ q

end CommSemiring

end JordanNormalMatrix

end SigmaBlockDiag

end Matrix
