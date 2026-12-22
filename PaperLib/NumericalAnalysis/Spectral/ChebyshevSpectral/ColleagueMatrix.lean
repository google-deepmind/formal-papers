module

public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevBasis
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import TauCeti.LinearAlgebra.Eigenspace.Matrix

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Chebyshev Change-of-Basis Nilpotent Inverse and Colleague Matrices

Develops the triangular Chebyshev change-of-basis matrix algebra and the spectral companion
(colleague) matrix associated with finite Chebyshev expansions of the first kind under standard
Lean axioms:

1. **Chebyshev change-of-basis matrix and parity-induced nilpotency**: the lower-triangular
   matrix `chebyshevChangeMatrix R n` with entries `(T R i).coeff j`, diagonal normalization
   `chebyshevNormMatrix K n`, unit lower-triangular factor `chebyshevUnitLower K n = 1 + N`,
   strictly lower part `chebyshevStrictlyLower K n` vanishing on `i < j + 2` by Chebyshev parity,
   nilpotency `N ^ (n / 2 + 1) = 0` (and hence `N ^ n = 0` for `n ≥ 1`), finite Neumann-series
   inverses `(chebyshevUnitLower K n)⁻¹ = 1 + ∑ k ∈ Ico 1 (n / 2 + 1), (-1) ^ k • N ^ k` and
   `(chebyshevUnitLower K n)⁻¹ = 1 + ∑ k ∈ Ico 1 n, (-1) ^ k • N ^ k` (for `n ≥ 1`), and
   monomial-to-Chebyshev coordinate conversion `monomialToChebyshevCoeff`.
2. **Chebyshev colleague matrix and eigenvalue-root equivalence**: the `n × n` tridiagonal plus
   rank-one matrix `colleagueMatrix K n s c` (`s ^ 2 = 2`, `c n ≠ 0`) and its real specialization
   `colleagueMatrixReal n c`, exact characteristic polynomial identity
   `charpoly_colleagueMatrix` for `n ≥ 2`, spectrum and eigenvector characterization of roots
   (`mem_spectrum_colleagueMatrix_iff_isRoot`,
   `isRoot_sum_chebyshevT_iff_isEigenvalue_colleagueMatrix`), and `n = 0, 1` sharpness bounds.

## Main definitions

* `PaperLib.SpectralChebyshev.chebyshevChangeMatrix`,
  `PaperLib.SpectralChebyshev.chebyshevNormMatrix`,
  `PaperLib.SpectralChebyshev.chebyshevUnitLower`,
  `PaperLib.SpectralChebyshev.chebyshevStrictlyLower`,
  `PaperLib.SpectralChebyshev.monomialToChebyshevCoeff`: triangular Chebyshev-to-monomial
  change-of-basis matrix, diagonal normalization, unit lower-triangular factor, nilpotent
  strictly lower part, and monomial-to-Chebyshev coordinate conversion.
* `PaperLib.SpectralChebyshev.colleagueTridiag`,
  `PaperLib.SpectralChebyshev.colleagueRankOne`,
  `PaperLib.SpectralChebyshev.colleagueMatrix`,
  `PaperLib.SpectralChebyshev.colleagueMatrixReal`: symmetric tridiagonal shift matrix, rank-one
  first-row update, and Chebyshev colleague matrix over a field `K` and over `ℝ`.

## Main results

* `PaperLib.SpectralChebyshev.chebyshevStrictlyLower_pow_eq_zero`,
  `PaperLib.SpectralChebyshev.chebyshevUnitLower_inv_eq`,
  `PaperLib.SpectralChebyshev.sum_monomialToChebyshevCoeff_mul_chebyshevT`,
  `PaperLib.SpectralChebyshev.monomialToChebyshevCoeff_eq_chebyshevReprCoeff`: parity-induced
  nilpotency, finite Neumann-series inverse, polynomial reconstruction, and agreement with
  `Polynomial.Chebyshev.chebyshevReprCoeff`.
* `PaperLib.SpectralChebyshev.charpoly_colleagueMatrix`,
  `PaperLib.SpectralChebyshev.eval_charpoly_colleagueMatrix`,
  `PaperLib.SpectralChebyshev.mem_spectrum_colleagueMatrix_iff_isRoot`,
  `PaperLib.SpectralChebyshev.isRoot_sum_chebyshevT_iff_isEigenvalue_colleagueMatrix`,
  `PaperLib.SpectralChebyshev.charpoly_colleagueMatrixReal`,
  `PaperLib.SpectralChebyshev.isRoot_sum_chebyshevT_iff_isEigenvalue_colleagueMatrixReal`:
  characteristic polynomial factorization and root-eigenvalue equivalence for `n ≥ 2`.
* `PaperLib.SpectralChebyshev.chebyshevStrictlyLower_zero_pow_ne_zero`,
  `PaperLib.SpectralChebyshev.charpoly_colleagueMatrix_one_ne`: sharpness bounds at `n = 0`
  and `n = 1`.

## References

* I. J. Good, "The colleague matrix, a Chebyshev analogue of the companion matrix", *The Quarterly
  Journal of Mathematics* **12** (1961), 61–68, doi:10.1093/qmath/12.1.61.
* L. N. Trefethen, *Approximation Theory and Approximation Practice*, Society for Industrial and
  Applied Mathematics (SIAM), Philadelphia, PA, 2013, ISBN 978-1-61197-239-9; Extended Edition,
  SIAM, 2019, doi:10.1137/1.9781611975949.
* J. C. Mason and D. C. Handscomb, *Chebyshev Polynomials*, Chapman & Hall/CRC, Boca Raton, FL,
  2003, ISBN 978-0-8493-0355-5, doi:10.1201/9781420036114.
* Giovanni F. Gronchi, Giulio Baù, Clara Grassi, *Revisiting the computation of the critical
  points of the Keplerian distance*, arXiv:2305.13900 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped Matrix Polynomial

namespace PaperLib.SpectralChebyshev

/-! ### Section 1: Chebyshev Change-of-Basis Matrix and Nilpotent Inverse -/

section ChangeOfBasis

/-- Lower-triangular `(n + 1) × (n + 1)` change-of-basis matrix whose `(i, j)` entry is the
`X ^ j` monomial coefficient of the `i`-th Chebyshev polynomial of the first kind `T R i`. -/
def chebyshevChangeMatrix (R : Type*) [CommRing R] (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun (i j : Fin (n + 1)) ↦ (Polynomial.Chebyshev.T R (i : ℕ)).coeff (j : ℕ)

theorem chebyshevChangeMatrix_def (R : Type*) [CommRing R] (n : ℕ) :
    chebyshevChangeMatrix R n =
      Matrix.of fun (i j : Fin (n + 1)) ↦ (Polynomial.Chebyshev.T R (i : ℕ)).coeff (j : ℕ) := by
  rfl

@[simp]
theorem chebyshevChangeMatrix_apply {R : Type*} [CommRing R] (n : ℕ) (i j : Fin (n + 1)) :
    chebyshevChangeMatrix R n i j = (Polynomial.Chebyshev.T R (i : ℕ)).coeff (j : ℕ) := by
  rfl

private lemma coeff_T_eq_zero_of_lt {R : Type*} [CommRing R] {i j : ℕ} (hij : i < j) :
    (Polynomial.Chebyshev.T R i).coeff j = 0 := by
  refine Polynomial.coeff_eq_zero_of_degree_lt ?_
  exact lt_of_le_of_lt (Polynomial.Chebyshev.degree_T_le i) (WithBot.coe_lt_coe.mpr hij)

private lemma coeff_T_self {R : Type*} [CommRing R] (i : ℕ) :
    (Polynomial.Chebyshev.T R i).coeff i = if i = 0 then 1 else (2 : R) ^ (i - 1) := by
  induction i using Nat.strongRecOn with
  | ind k ih =>
    rcases k with _ | _ | k
    · simp [Polynomial.Chebyshev.T_zero]
    · simp [Polynomial.Chebyshev.T_one]
    · have hrec := Polynomial.Chebyshev.T_add_two R (k : ℤ)
      have hcast : ((k : ℤ) + 2) = ((k + 2 : ℕ) : ℤ) := by push_cast; ring
      have hcast1 : ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hcast, hcast1] at hrec
      have hsub : (Polynomial.Chebyshev.T R (k : ℕ)).coeff (k + 2) = 0 :=
        coeff_T_eq_zero_of_lt (by omega)
      have hih := ih (k + 1) (by omega)
      rw [ite_eq_right (by omega), Nat.add_sub_cancel] at hih
      have hcoeff : (Polynomial.Chebyshev.T R (k + 2 : ℕ)).coeff (k + 2) =
          2 * (Polynomial.Chebyshev.T R (k + 1 : ℕ)).coeff (k + 1) -
            (Polynomial.Chebyshev.T R (k : ℕ)).coeff (k + 2) := by
        rw [hrec]
        simp [mul_assoc, Polynomial.coeff_X_mul]
      rw [hcoeff, hih, hsub, sub_zero]
      simp [pow_succ']

private lemma coeff_T_parity_zero {R : Type*} [CommRing R] :
    ∀ i j : ℕ, (i + j) % 2 = 1 → (Polynomial.Chebyshev.T R i).coeff j = 0 := by
  intro i
  induction i using Nat.strongRecOn with
  | ind k ih =>
    intro j hpar
    rcases k with _ | _ | k
    · have hj : j ≠ 0 := by omega
      simp [Polynomial.Chebyshev.T_zero, Polynomial.coeff_one, hj]
    · have hj : j ≠ 1 := by omega
      simp [Polynomial.Chebyshev.T_one, Polynomial.coeff_X, hj]
    · have hrec := Polynomial.Chebyshev.T_add_two R (k : ℤ)
      have hcast : ((k : ℤ) + 2) = ((k + 2 : ℕ) : ℤ) := by push_cast; ring
      have hcast1 : ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hcast, hcast1] at hrec
      have hk : (Polynomial.Chebyshev.T R (k : ℕ)).coeff j = 0 :=
        ih k (by omega) j (by omega)
      have h2X : (2 : R[X]) * Polynomial.X * Polynomial.Chebyshev.T R ((k + 1 : ℕ) : ℤ) =
          Polynomial.C 2 * (Polynomial.X * Polynomial.Chebyshev.T R ((k + 1 : ℕ) : ℤ)) := by
        rw [map_ofNat, mul_assoc]
      rcases j with _ | j
      · rw [hrec, h2X]
        simp [hk]
      · have hk1 : (Polynomial.Chebyshev.T R ((k + 1 : ℕ) : ℤ)).coeff j = 0 :=
          ih (k + 1) (by omega) j (by omega)
        rw [hrec, h2X, Polynomial.coeff_sub, hk, sub_zero, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_mul, hk1, mul_zero]

/-- The change-of-basis matrix `chebyshevChangeMatrix R n` is lower triangular. -/
theorem chebyshevChangeMatrix_isLowerTriangular (R : Type*) [CommRing R] (n : ℕ) :
    (chebyshevChangeMatrix R n).IsLowerTriangular := by
  intro i j hij
  rw [chebyshevChangeMatrix_apply]
  exact coeff_T_eq_zero_of_lt hij

/-- Diagonal entries of `chebyshevChangeMatrix R n`: `1` at `(0, 0)` and `2 ^ (i - 1)` for
`i ≥ 1`. -/
theorem chebyshevChangeMatrix_diag (R : Type*) [CommRing R] (n : ℕ) (i : Fin (n + 1)) :
    chebyshevChangeMatrix R n i i = if (i : ℕ) = 0 then 1 else (2 : R) ^ ((i : ℕ) - 1) := by
  rw [chebyshevChangeMatrix_apply]
  exact coeff_T_self (i : ℕ)

/-- Chebyshev parity vanishing: `chebyshevChangeMatrix R n i j = 0` whenever `(i + j) % 2 = 1`. -/
theorem chebyshevChangeMatrix_parity_zero (R : Type*) [CommRing R] (n : ℕ)
    {i j : Fin (n + 1)} (hpar : ((i : ℕ) + (j : ℕ)) % 2 = 1) :
    chebyshevChangeMatrix R n i j = 0 := by
  rw [chebyshevChangeMatrix_apply]
  exact coeff_T_parity_zero (i : ℕ) (j : ℕ) hpar

/-- Diagonal normalization matrix `D = diag (a_{0,0}⁻¹, ..., a_{n,n}⁻¹)` of the Chebyshev
change-of-basis matrix. -/
def chebyshevNormMatrix (K : Type*) [Field K] (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.diagonal fun i ↦ (chebyshevChangeMatrix K n i i)⁻¹

theorem chebyshevNormMatrix_def (K : Type*) [Field K] (n : ℕ) :
    chebyshevNormMatrix K n = Matrix.diagonal fun i ↦ (chebyshevChangeMatrix K n i i)⁻¹ := by
  rfl

@[simp]
theorem chebyshevNormMatrix_apply_eq {K : Type*} [Field K] (n : ℕ) (i : Fin (n + 1)) :
    chebyshevNormMatrix K n i i = (chebyshevChangeMatrix K n i i)⁻¹ := by
  rw [chebyshevNormMatrix_def, Matrix.diagonal_apply_eq]

@[simp]
theorem chebyshevNormMatrix_apply_ne {K : Type*} [Field K] (n : ℕ) {i j : Fin (n + 1)}
    (hij : i ≠ j) : chebyshevNormMatrix K n i j = 0 := by
  rw [chebyshevNormMatrix_def, Matrix.diagonal_apply_ne _ hij]

/-- Unit lower-triangular normalized Chebyshev change-of-basis matrix
`chebyshevUnitLower K n = chebyshevNormMatrix K n * chebyshevChangeMatrix K n`. -/
def chebyshevUnitLower (K : Type*) [Field K] (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  chebyshevNormMatrix K n * chebyshevChangeMatrix K n

theorem chebyshevUnitLower_def (K : Type*) [Field K] (n : ℕ) :
    chebyshevUnitLower K n = chebyshevNormMatrix K n * chebyshevChangeMatrix K n := by
  rfl

@[simp]
theorem chebyshevUnitLower_apply {K : Type*} [Field K] (n : ℕ) (i j : Fin (n + 1)) :
    chebyshevUnitLower K n i j =
      (chebyshevChangeMatrix K n i i)⁻¹ * chebyshevChangeMatrix K n i j := by
  rw [chebyshevUnitLower_def, chebyshevNormMatrix_def, Matrix.diagonal_mul]

/-- Every diagonal entry of `chebyshevUnitLower K n` is `1` when `2 ≠ 0` in `K`. -/
theorem chebyshevUnitLower_diag {K : Type*} [Field K] [NeZero (2 : K)] (n : ℕ)
    (i : Fin (n + 1)) : chebyshevUnitLower K n i i = 1 := by
  rw [chebyshevUnitLower_apply, inv_mul_cancel₀]
  rw [chebyshevChangeMatrix_diag]
  split_ifs
  · exact one_ne_zero
  · exact pow_ne_zero _ (NeZero.ne (2 : K))

/-- `chebyshevUnitLower K n` is lower triangular. -/
theorem chebyshevUnitLower_isLowerTriangular {K : Type*} [Field K] (n : ℕ) :
    (chebyshevUnitLower K n).IsLowerTriangular := by
  intro i j hij
  rw [chebyshevUnitLower_apply, chebyshevChangeMatrix_isLowerTriangular K n hij, mul_zero]

/-- Determinant of `chebyshevUnitLower K n` is `1` when `2 ≠ 0` in `K`. -/
@[simp]
theorem det_chebyshevUnitLower {K : Type*} [Field K] [NeZero (2 : K)] (n : ℕ) :
    (chebyshevUnitLower K n).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (chebyshevUnitLower_isLowerTriangular n)]
  exact Finset.prod_eq_one fun i _ ↦ chebyshevUnitLower_diag n i

/-- Strictly lower-triangular part `N = chebyshevUnitLower K n - 1`. -/
def chebyshevStrictlyLower (K : Type*) [Field K] (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  chebyshevUnitLower K n - 1

theorem chebyshevStrictlyLower_def (K : Type*) [Field K] (n : ℕ) :
    chebyshevStrictlyLower K n = chebyshevUnitLower K n - 1 := by
  rfl

@[simp]
theorem chebyshevStrictlyLower_apply {K : Type*} [Field K] (n : ℕ) (i j : Fin (n + 1)) :
    chebyshevStrictlyLower K n i j = chebyshevUnitLower K n i j - (1 : Matrix _ _ K) i j := by
  rfl

/-- Additive decomposition `chebyshevUnitLower K n = 1 + chebyshevStrictlyLower K n`. -/
theorem chebyshevUnitLower_eq_one_add (K : Type*) [Field K] (n : ℕ) :
    chebyshevUnitLower K n = 1 + chebyshevStrictlyLower K n := by
  rw [chebyshevStrictlyLower_def, add_sub_cancel]

/-- Parity sparsity of `N = chebyshevStrictlyLower K n`: `N i j = 0` whenever `(i : ℕ) < j + 2`. -/
theorem chebyshevStrictlyLower_apply_eq_zero_of_lt_add_two {K : Type*} [Field K]
    [NeZero (2 : K)] (n : ℕ) {i j : Fin (n + 1)} (hij : (i : ℕ) < (j : ℕ) + 2) :
    chebyshevStrictlyLower K n i j = 0 := by
  rw [chebyshevStrictlyLower_apply]
  rcases Nat.lt_trichotomy (i : ℕ) (j : ℕ) with hlt | heq | hgt
  · have hne : i ≠ j := fun h ↦ by omega
    rw [chebyshevUnitLower_apply, chebyshevChangeMatrix_isLowerTriangular K n hlt, mul_zero,
      Matrix.one_apply_ne hne, sub_zero]
  · have heq' : i = j := Fin.ext heq
    subst heq'
    rw [chebyshevUnitLower_diag, Matrix.one_apply_eq, sub_self]
  · have hsucc : (i : ℕ) = (j : ℕ) + 1 := by omega
    have hne : i ≠ j := fun h ↦ by omega
    have hpar : ((i : ℕ) + (j : ℕ)) % 2 = 1 := by omega
    rw [chebyshevUnitLower_apply, chebyshevChangeMatrix_parity_zero K n hpar, mul_zero,
      Matrix.one_apply_ne hne, sub_zero]

private lemma chebyshevStrictlyLower_pow_apply_eq_zero_of_lt {K : Type*} [Field K]
    [NeZero (2 : K)] (n k : ℕ) :
    ∀ i j : Fin (n + 1), (i : ℕ) < (j : ℕ) + 2 * k →
      (chebyshevStrictlyLower K n ^ k) i j = 0 := by
  induction k with
  | zero =>
    intro i j hij
    have hne : i ≠ j := fun h ↦ by omega
    simp [Matrix.one_apply_ne hne]
  | succ k ih =>
    intro i j hij
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases him : (i : ℕ) < (m : ℕ) + 2 * k
    · rw [ih i m him, zero_mul]
    · have hmj : (m : ℕ) < (j : ℕ) + 2 := by omega
      rw [chebyshevStrictlyLower_apply_eq_zero_of_lt_add_two n hmj, mul_zero]

/-- For every `n ≥ 1`, `chebyshevStrictlyLower K n` is nilpotent of index at most `n`:
`chebyshevStrictlyLower K n ^ n = 0`. -/
theorem chebyshevStrictlyLower_pow_eq_zero {K : Type*} [Field K] [NeZero (2 : K)]
    {n : ℕ} (hn : 1 ≤ n) :
    chebyshevStrictlyLower K n ^ n = 0 := by
  ext i j
  apply chebyshevStrictlyLower_pow_apply_eq_zero_of_lt n n i j
  have hi : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.isLt
  omega

/-- Algebraic Neumann-series factorization for `chebyshevUnitLower K n` (`n ≥ 1`):
`chebyshevUnitLower K n * ∑ k ∈ Finset.range n, (-1) ^ k • N ^ k = 1`. -/
theorem chebyshevUnitLower_mul_altSum_pow {K : Type*} [Field K] [NeZero (2 : K)]
    {n : ℕ} (hn : 1 ≤ n) :
    chebyshevUnitLower K n *
        ∑ k ∈ Finset.range n, (-1 : K) ^ k • chebyshevStrictlyLower K n ^ k = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let N := chebyshevStrictlyLower K (m + 1)
  have hnil : N ^ (m + 1) = 0 := chebyshevStrictlyLower_pow_eq_zero hn
  let S := ∑ k ∈ Finset.range (m + 1), (-1 : K) ^ k • N ^ k
  have h1 : chebyshevUnitLower K (m + 1) = 1 + N := chebyshevUnitLower_eq_one_add K (m + 1)
  rw [h1, add_mul, one_mul]
  have hN : N * S = -∑ k ∈ Finset.range (m + 1), (-1 : K) ^ (k + 1) • N ^ (k + 1) := by
    rw [← Finset.sum_neg_distrib]
    simp only [S, Matrix.mul_sum, Matrix.mul_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ', pow_succ, neg_one_mul, neg_smul, neg_neg, ← pow_succ' N k,
      ← pow_succ N k]
  have hS_split : S = 1 + ∑ k ∈ Finset.range m, (-1 : K) ^ (k + 1) • N ^ (k + 1) := by
    dsimp only [S]
    rw [Finset.sum_range_succ']
    simp [add_comm]
  have hNS_split : ∑ k ∈ Finset.range (m + 1), (-1 : K) ^ (k + 1) • N ^ (k + 1) =
      ∑ k ∈ Finset.range m, (-1 : K) ^ (k + 1) • N ^ (k + 1) := by
    rw [Finset.sum_range_succ, hnil, smul_zero, add_zero]
  change S + N * S = 1
  rw [hN, hNS_split, hS_split]
  abel

private lemma sum_range_succ_eq_one_add_Ico {K : Type*} [Field K] {m : ℕ}
    (f : ℕ → Matrix (Fin (m + 2)) (Fin (m + 2)) K) (hf0 : f 0 = 1) :
    ∑ k ∈ Finset.range (m + 1), f k = 1 + ∑ k ∈ Finset.Ico 1 (m + 1), f k := by
  rw [Finset.sum_range_succ', hf0, add_comm _ 1]
  congr 1
  refine Finset.sum_bij (fun k _ ↦ k + 1)
    (fun k hk ↦ Finset.mem_Ico.mpr
      ⟨by omega, Nat.add_lt_add_right (Finset.mem_range.mp hk) 1⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk; omega),
      by have := Finset.mem_Ico.mp hk; omega⟩)
    (fun _ _ ↦ rfl)

/-- Explicit finite Neumann-series inverse of `chebyshevUnitLower K n` for `n ≥ 1`:
`(chebyshevUnitLower K n)⁻¹ = 1 + ∑ k ∈ Finset.Ico 1 n, (-1) ^ k • chebyshevStrictlyLower K n ^ k`.
-/
theorem chebyshevUnitLower_inv_eq {K : Type*} [Field K] [NeZero (2 : K)]
    {n : ℕ} (hn : 1 ≤ n) :
    (chebyshevUnitLower K n)⁻¹ =
      1 + ∑ k ∈ Finset.Ico 1 n, (-1 : K) ^ k • chebyshevStrictlyLower K n ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hmul := chebyshevUnitLower_mul_altSum_pow (K := K) hn
  have hS := sum_range_succ_eq_one_add_Ico
    (fun k ↦ (-1 : K) ^ k • chebyshevStrictlyLower K (m + 1) ^ k) (by simp)
  rw [hS] at hmul
  exact Matrix.inv_eq_right_inv hmul

/-- Invertibility of `chebyshevUnitLower K n` when `2 ≠ 0` in `K`. -/
theorem isUnit_chebyshevUnitLower {K : Type*} [Field K] [NeZero (2 : K)] (n : ℕ) :
    IsUnit (chebyshevUnitLower K n) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_chebyshevUnitLower]
  exact isUnit_one

/-- Invertibility of `chebyshevChangeMatrix K n` when `2 ≠ 0` in `K`. -/
theorem isUnit_chebyshevChangeMatrix {K : Type*} [Field K] [NeZero (2 : K)] (n : ℕ) :
    IsUnit (chebyshevChangeMatrix K n) := by
  rw [Matrix.isUnit_iff_isUnit_det,
    Matrix.det_of_isLowerTriangular _ (chebyshevChangeMatrix_isLowerTriangular K n)]
  refine isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
  rw [chebyshevChangeMatrix_diag]
  split_ifs
  · exact one_ne_zero
  · exact pow_ne_zero _ (NeZero.ne (2 : K))

/-- Monomial-to-Chebyshev coefficient conversion `C = (D * \tilde{A}⁻ᵀ) *ᵥ P`. -/
def monomialToChebyshevCoeff (K : Type*) [Field K] (n : ℕ) (P : Fin (n + 1) → K) :
    Fin (n + 1) → K :=
  (chebyshevNormMatrix K n * ((chebyshevUnitLower K n)⁻¹)ᵀ).mulVec P

theorem monomialToChebyshevCoeff_def (K : Type*) [Field K] (n : ℕ) (P : Fin (n + 1) → K) :
    monomialToChebyshevCoeff K n P =
      (chebyshevNormMatrix K n * ((chebyshevUnitLower K n)⁻¹)ᵀ).mulVec P := by
  rfl

/-- Equivalent explicit formula `C = (D * (1 + ∑_{k=1}^{n-1} (-1)^k N^k)ᵀ) *ᵥ P` for `n ≥ 1`. -/
theorem monomialToChebyshevCoeff_eq_altSum {K : Type*} [Field K] [NeZero (2 : K)]
    {n : ℕ} (hn : 1 ≤ n) (P : Fin (n + 1) → K) :
    monomialToChebyshevCoeff K n P =
      (chebyshevNormMatrix K n *
        (1 + ∑ k ∈ Finset.Ico 1 n, (-1 : K) ^ k • chebyshevStrictlyLower K n ^ k)ᵀ).mulVec P := by
  rw [monomialToChebyshevCoeff_def, chebyshevUnitLower_inv_eq hn]

/-- Left-inverse matrix identity `(chebyshevChangeMatrix K n)ᵀ * (D * \tilde{A}⁻ᵀ) = 1`. -/
theorem transpose_chebyshevChangeMatrix_mul {K : Type*} [Field K] [NeZero (2 : K)] (n : ℕ) :
    (chebyshevChangeMatrix K n)ᵀ *
        (chebyshevNormMatrix K n * ((chebyshevUnitLower K n)⁻¹)ᵀ) = 1 := by
  have hD_det : IsUnit (chebyshevNormMatrix K n).det := by
    rw [chebyshevNormMatrix_def, Matrix.det_diagonal]
    refine isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
    rw [chebyshevChangeMatrix_diag]
    split_ifs
    · simp
    · exact inv_ne_zero (pow_ne_zero _ (NeZero.ne (2 : K)))
  have hU_det : IsUnit (chebyshevUnitLower K n).det := by
    rw [det_chebyshevUnitLower]
    exact isUnit_one
  have hD_inv : chebyshevNormMatrix K n * (chebyshevNormMatrix K n)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hD_det
  have hD_inv' : (chebyshevNormMatrix K n)⁻¹ * chebyshevNormMatrix K n = 1 :=
    Matrix.nonsing_inv_mul _ hD_det
  have hU_inv : (chebyshevUnitLower K n)⁻¹ * chebyshevUnitLower K n = 1 :=
    Matrix.nonsing_inv_mul _ hU_det
  have hA_eq : chebyshevChangeMatrix K n =
      (chebyshevNormMatrix K n)⁻¹ * chebyshevUnitLower K n := by
    rw [chebyshevUnitLower_def, ← Matrix.mul_assoc, hD_inv', Matrix.one_mul]
  have hD_symm : (chebyshevNormMatrix K n)ᵀ = chebyshevNormMatrix K n := by
    simp [chebyshevNormMatrix_def]
  have hDinv_symm : ((chebyshevNormMatrix K n)⁻¹)ᵀ = (chebyshevNormMatrix K n)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hD_symm]
  rw [hA_eq, Matrix.transpose_mul, hDinv_symm]
  calc ((chebyshevUnitLower K n)ᵀ * (chebyshevNormMatrix K n)⁻¹) *
        (chebyshevNormMatrix K n * ((chebyshevUnitLower K n)⁻¹)ᵀ)
      = (chebyshevUnitLower K n)ᵀ *
          (((chebyshevNormMatrix K n)⁻¹ * chebyshevNormMatrix K n) *
            ((chebyshevUnitLower K n)⁻¹)ᵀ) := by simp only [Matrix.mul_assoc]
    _ = (chebyshevUnitLower K n)ᵀ * ((chebyshevUnitLower K n)⁻¹)ᵀ := by
          rw [hD_inv', Matrix.one_mul]
    _ = ((chebyshevUnitLower K n)⁻¹ * chebyshevUnitLower K n)ᵀ := by
          rw [← Matrix.transpose_mul]
    _ = 1 := by rw [hU_inv, Matrix.transpose_one]

/-- Converting `P` via `monomialToChebyshevCoeff` recovers `P` under `(chebyshevChangeMatrix K n)ᵀ`.
-/
theorem transpose_chebyshevChangeMatrix_mulVec_monomialToChebyshevCoeff
    {K : Type*} [Field K] [NeZero (2 : K)] (n : ℕ) (P : Fin (n + 1) → K) :
    (chebyshevChangeMatrix K n)ᵀ.mulVec (monomialToChebyshevCoeff K n P) = P := by
  rw [monomialToChebyshevCoeff_def, Matrix.mulVec_mulVec,
    transpose_chebyshevChangeMatrix_mul, Matrix.one_mulVec]

/-- Reconstruction identity in `K[X]`:
`∑ i, C (monomialToChebyshevCoeff K n P i) * T K i = ∑ j, C (P j) * X ^ j`. -/
theorem sum_monomialToChebyshevCoeff_mul_chebyshevT {K : Type*} [Field K] [NeZero (2 : K)]
    (n : ℕ) (P : Fin (n + 1) → K) :
    (∑ i : Fin (n + 1),
        Polynomial.C (monomialToChebyshevCoeff K n P i) * Polynomial.Chebyshev.T K (i : ℕ)) =
      ∑ j : Fin (n + 1), Polynomial.C (P j) * Polynomial.X ^ (j : ℕ) := by
  let C := monomialToChebyshevCoeff K n P
  have hT_eq : ∀ i : Fin (n + 1),
      Polynomial.Chebyshev.T K (i : ℕ) =
        ∑ j : Fin (n + 1),
          Polynomial.C (chebyshevChangeMatrix K n i j) * Polynomial.X ^ (j : ℕ) := by
    intro i
    refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hk : k ≤ n
    · rw [Finset.sum_eq_single ⟨k, Nat.lt_succ_of_le hk⟩]
      · simp [chebyshevChangeMatrix_apply]
      · intro j _ hj
        have hval : k ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
        simp [hval]
      · simp
    · have hzero : (Polynomial.Chebyshev.T K (i : ℕ)).coeff k = 0 :=
        coeff_T_eq_zero_of_lt (by omega)
      rw [hzero, Finset.sum_eq_zero]
      intro j _
      have hj : k ≠ (j : ℕ) := by omega
      simp [hj]
  calc ∑ i : Fin (n + 1), Polynomial.C (C i) * Polynomial.Chebyshev.T K (i : ℕ)
      = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          Polynomial.C (C i * chebyshevChangeMatrix K n i j) * Polynomial.X ^ (j : ℕ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hT_eq i, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← mul_assoc, ← map_mul]
    _ = ∑ j : Fin (n + 1),
          Polynomial.C (∑ i : Fin (n + 1), chebyshevChangeMatrix K n i j * C i) *
            Polynomial.X ^ (j : ℕ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_mul, ← map_sum]
        congr 1
        refine congrArg Polynomial.C (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)
    _ = ∑ j : Fin (n + 1), Polynomial.C (P j) * Polynomial.X ^ (j : ℕ) := by
        have hmv := transpose_chebyshevChangeMatrix_mulVec_monomialToChebyshevCoeff n P
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hmvj := congr_fun hmv j
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hmvj
        rw [show (∑ i : Fin (n + 1), chebyshevChangeMatrix K n i j * C i) = P j from hmvj]

/-- Compatibility with `Polynomial.Chebyshev.chebyshevReprCoeff`: for any
`p ∈ Polynomial.degreeLE K n`, `monomialToChebyshevCoeff K n (fun j ↦ p.coeff j)` equals
`Polynomial.Chebyshev.chebyshevReprCoeff n p hp`. -/
theorem monomialToChebyshevCoeff_eq_chebyshevReprCoeff {K : Type*} [Field K] [NeZero (2 : K)]
    {n : ℕ} {p : K[X]} (hp : p ∈ Polynomial.degreeLE K n) (i : Fin (n + 1)) :
    monomialToChebyshevCoeff K n (fun j ↦ p.coeff j) i =
      Polynomial.Chebyshev.chebyshevReprCoeff n p hp i := by
  have hp_deg : p.natDegree ≤ n :=
    Polynomial.natDegree_le_of_degree_le ((Polynomial.mem_degreeLE).mp hp)
  have hsub : Finset.range (p.natDegree + 1) ⊆ Finset.range (n + 1) :=
    Finset.range_mono (Nat.succ_le_succ hp_deg)
  have hsum_range : p =
      ∑ j ∈ Finset.range (n + 1), Polynomial.C (p.coeff j) * Polynomial.X ^ j := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p]
    refine Finset.sum_subset hsub fun k _ hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, zero_mul]
  have hsum_p : p = ∑ j : Fin (n + 1), Polynomial.C (p.coeff j) * Polynomial.X ^ (j : ℕ) := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ Polynomial.C (p.coeff j) * Polynomial.X ^ j)]
    exact hsum_range
  have hrec : p = ∑ j : Fin (n + 1),
      Polynomial.C (monomialToChebyshevCoeff K n (fun k ↦ p.coeff k) j) *
        Polynomial.Chebyshev.T K (j : ℕ) :=
    hsum_p.trans (sum_monomialToChebyshevCoeff_mul_chebyshevT n _).symm
  exact (Polynomial.Chebyshev.chebyshevReprCoeff_eq_of_eq_sum hp _ hrec i).symm

end ChangeOfBasis

/-! ### Section 2: Colleague Matrix and Root-Eigenvalue Equivalence -/

section ColleagueMatrix

/-- Scaled symmetric tridiagonal Chebyshev shift matrix `(1 / 2) J_n(s)` with subdiagonal
and superdiagonal entries `1 / 2`, except `(n - 2, n - 1)` and `(n - 1, n - 2)` which equal `s / 2`.
-/
def colleagueTridiag (K : Type*) [Field K] (n : ℕ) (s : K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun (i j : Fin n) ↦
    if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then
      if ((i : ℕ) = n - 2 ∧ (j : ℕ) = n - 1) ∨ ((i : ℕ) = n - 1 ∧ (j : ℕ) = n - 2) then
        s / 2
      else
        (2 : K)⁻¹
    else
      0

theorem colleagueTridiag_def (K : Type*) [Field K] (n : ℕ) (s : K) :
    colleagueTridiag K n s = Matrix.of fun (i j : Fin n) ↦
      if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then
        if ((i : ℕ) = n - 2 ∧ (j : ℕ) = n - 1) ∨ ((i : ℕ) = n - 1 ∧ (j : ℕ) = n - 2) then
          s / 2
        else
          (2 : K)⁻¹
      else
        0 := by
  rfl

@[simp]
theorem colleagueTridiag_apply {K : Type*} [Field K] (n : ℕ) (s : K) (i j : Fin n) :
    colleagueTridiag K n s i j =
      if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then
        if ((i : ℕ) = n - 2 ∧ (j : ℕ) = n - 1) ∨ ((i : ℕ) = n - 1 ∧ (j : ℕ) = n - 2) then
          s / 2
        else
          (2 : K)⁻¹
      else
        0 := by
  rfl

/-- Rank-one first-row update matrix for the Chebyshev colleague matrix associated with
coefficients `c : Fin (n + 1) → K`. -/
def colleagueRankOne (K : Type*) [Field K] (n : ℕ) (s : K) (c : Fin (n + 1) → K) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun (i j : Fin n) ↦
    if (i : ℕ) = 0 then
      if (j : ℕ) = n - 1 then s * c 0 / (2 * c ⟨n, Nat.lt_succ_self n⟩)
      else c ⟨n - 1 - (j : ℕ), by omega⟩ / (2 * c ⟨n, Nat.lt_succ_self n⟩)
    else
      0

theorem colleagueRankOne_def (K : Type*) [Field K] (n : ℕ) (s : K) (c : Fin (n + 1) → K) :
    colleagueRankOne K n s c = Matrix.of fun (i j : Fin n) ↦
      if (i : ℕ) = 0 then
        if (j : ℕ) = n - 1 then s * c 0 / (2 * c ⟨n, Nat.lt_succ_self n⟩)
        else c ⟨n - 1 - (j : ℕ), by omega⟩ / (2 * c ⟨n, Nat.lt_succ_self n⟩)
      else
        0 := by
  rfl

@[simp]
theorem colleagueRankOne_apply_zero {K : Type*} [Field K] (n : ℕ) (s : K)
    (c : Fin (n + 1) → K) {i : Fin n} (hi : (i : ℕ) = 0) (j : Fin n) :
    colleagueRankOne K n s c i j =
      if (j : ℕ) = n - 1 then s * c 0 / (2 * c ⟨n, Nat.lt_succ_self n⟩)
      else c ⟨n - 1 - (j : ℕ), by omega⟩ / (2 * c ⟨n, Nat.lt_succ_self n⟩) := by
  rw [colleagueRankOne_def, Matrix.of_apply, ite_eq_left hi]

@[simp]
theorem colleagueRankOne_apply_ne_zero {K : Type*} [Field K] (n : ℕ) (s : K)
    (c : Fin (n + 1) → K) {i : Fin n} (hi : (i : ℕ) ≠ 0) (j : Fin n) :
    colleagueRankOne K n s c i j = 0 := by
  rw [colleagueRankOne_def, Matrix.of_apply, ite_eq_right hi]

/-- The `n × n` Chebyshev colleague matrix `C = colleagueTridiag K n s - colleagueRankOne K n s c`
whose eigenvalues (for `n ≥ 2`, `s ^ 2 = 2`, `c n ≠ 0`) are the roots of `∑ j, c j * T_j(x)`. -/
def colleagueMatrix (K : Type*) [Field K] (n : ℕ) (s : K) (c : Fin (n + 1) → K) :
    Matrix (Fin n) (Fin n) K :=
  colleagueTridiag K n s - colleagueRankOne K n s c

theorem colleagueMatrix_def (K : Type*) [Field K] (n : ℕ) (s : K) (c : Fin (n + 1) → K) :
    colleagueMatrix K n s c = colleagueTridiag K n s - colleagueRankOne K n s c := by
  rfl

@[simp]
theorem colleagueMatrix_apply {K : Type*} [Field K] (n : ℕ) (s : K) (c : Fin (n + 1) → K)
    (i j : Fin n) :
    colleagueMatrix K n s c i j = colleagueTridiag K n s i j - colleagueRankOne K n s c i j := by
  rfl

/-- Real Chebyshev colleague matrix using `s = √2`. -/
def colleagueMatrixReal (n : ℕ) (c : Fin (n + 1) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  colleagueMatrix ℝ n (Real.sqrt 2) c

theorem colleagueMatrixReal_def (n : ℕ) (c : Fin (n + 1) → ℝ) :
    colleagueMatrixReal n c = colleagueMatrix ℝ n (Real.sqrt 2) c := by
  rfl

@[simp]
theorem colleagueMatrixReal_apply (n : ℕ) (c : Fin (n + 1) → ℝ) (i j : Fin n) :
    colleagueMatrixReal n c i j = colleagueMatrix ℝ n (Real.sqrt 2) c i j := by
  rfl

private def conjColleague (K : Type*) [Field K] (n : ℕ) (c : Fin (n + 1) → K) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun (i j : Fin n) ↦
    if (i : ℕ) = 0 then
      (if (j : ℕ) = 1 then (2 : K)⁻¹ else 0) -
        c ⟨n - 1 - (j : ℕ), by omega⟩ / (2 * c ⟨n, Nat.lt_succ_self n⟩)
    else if (i : ℕ) = n - 1 then
      if (j : ℕ) = n - 2 then 1 else 0
    else
      if (j : ℕ) + 1 = (i : ℕ) ∨ (i : ℕ) + 1 = (j : ℕ) then (2 : K)⁻¹ else 0

private lemma conj_eq_conjColleague {K : Type*} [Field K] [NeZero (2 : K)]
    {n : ℕ} (hn : 2 ≤ n) {s : K} (hs : s ^ 2 = 2) (c : Fin (n + 1) → K) :
    let hs0 : s ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow two_ne_zero] at hs
      exact (NeZero.ne (2 : K)) hs.symm
    let u : Fin n → Kˣ := fun i ↦ if (i : ℕ) = n - 1 then Units.mk0 s hs0 else 1
    let U : (Matrix (Fin n) (Fin n) K)ˣ :=
      ⟨Matrix.diagonal fun i ↦ (u i : K), Matrix.diagonal fun i ↦ ((u i)⁻¹ : K),
        by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i; simp,
        by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i; simp⟩
    U.val * colleagueMatrix K n s c * U.val⁻¹ = conjColleague K n c := by
  intro hs0 u U
  have hUinv : U.val⁻¹ = Matrix.diagonal fun i ↦ ((u i)⁻¹ : K) :=
    Matrix.inv_eq_right_inv
      (by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i; simp)
  ext i j
  rw [hUinv, Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [colleagueMatrix_apply, colleagueTridiag_def, Matrix.of_apply, conjColleague, Matrix.of_apply]
  have h_inv_s : s * s⁻¹ = 1 := mul_inv_cancel₀ hs0
  have h_s_sq : s * (s / 2) = 1 := by
    calc s * (s / 2) = s ^ 2 / 2 := by ring
      _ = 2 / 2 := by rw [hs]
      _ = 1 := div_self (NeZero.ne (2 : K))
  have h_div_s : s / 2 * s⁻¹ = (2 : K)⁻¹ := by
    calc s / 2 * s⁻¹ = (2 : K)⁻¹ * (s * s⁻¹) := by ring
      _ = (2 : K)⁻¹ := by rw [h_inv_s, mul_one]
  by_cases hi0 : (i : ℕ) = 0
  · have hin : (i : ℕ) ≠ n - 1 := by omega
    have hui : (u i : K) = 1 := by simp [u, hin]
    rw [hui, one_mul, ite_eq_left hi0, colleagueRankOne_apply_zero n s c hi0 j]
    by_cases hj : (j : ℕ) = n - 1
    · have huj : ((u j)⁻¹ : K) = s⁻¹ := by simp [u, hj]
      rw [huj, ite_eq_left hj]
      by_cases hn2 : n = 2
      · subst hn2
        have hj1 : (j : ℕ) = 1 := hj
        rw [ite_eq_left (Or.inl (by omega)),
          ite_eq_left (Or.inl ⟨by omega, by omega⟩),
          ite_eq_left hj1]
        have hc0 : (⟨2 - 1 - (j : ℕ), by omega⟩ : Fin 3) = 0 := Fin.ext (by dsimp; omega)
        rw [hc0]
        calc (s / 2 - s * c 0 / (2 * c ⟨2, Nat.lt_succ_self 2⟩)) * s⁻¹
            = s / 2 * s⁻¹ - c 0 / (2 * c ⟨2, Nat.lt_succ_self 2⟩) * (s * s⁻¹) := by ring
          _ = 2⁻¹ - c 0 / (2 * c ⟨2, Nat.lt_succ_self 2⟩) := by rw [h_div_s, h_inv_s, mul_one]
      · have hj1 : (j : ℕ) ≠ 1 := by omega
        have hnotadj : ¬((i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)) := by omega
        rw [ite_eq_right hnotadj, ite_eq_right hj1, zero_sub, zero_sub]
        have hidx : (⟨n - 1 - (j : ℕ), by omega⟩ : Fin (n + 1)) = 0 := Fin.ext (by dsimp; omega)
        rw [hidx]
        calc (-(s * c 0 / (2 * c ⟨n, Nat.lt_succ_self n⟩))) * s⁻¹
            = -(c 0 / (2 * c ⟨n, Nat.lt_succ_self n⟩) * (s * s⁻¹)) := by ring
          _ = -(c 0 / (2 * c ⟨n, Nat.lt_succ_self n⟩)) := by rw [h_inv_s, mul_one]
    · have huj : ((u j)⁻¹ : K) = 1 := by simp [u, hj]
      rw [huj, mul_one, ite_eq_right hj]
      by_cases hj1 : (j : ℕ) = 1
      · have hadj : (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) := Or.inl (by omega)
        have hnotend : ¬(((i : ℕ) = n - 2 ∧ (j : ℕ) = n - 1) ∨
            ((i : ℕ) = n - 1 ∧ (j : ℕ) = n - 2)) := by omega
        rw [ite_eq_left hadj, ite_eq_right hnotend, ite_eq_left hj1]
      · have hnotadj : ¬((i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)) := by omega
        rw [ite_eq_right hnotadj, ite_eq_right hj1]
  · rw [ite_eq_right hi0, colleagueRankOne_apply_ne_zero n s c hi0 j, sub_zero]
    by_cases hin : (i : ℕ) = n - 1
    · have hui : (u i : K) = s := by simp [u, hin]
      rw [hui, ite_eq_left hin]
      by_cases hj : (j : ℕ) = n - 1
      · have hnotadj : ¬((i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)) := by omega
        have hj2 : (j : ℕ) ≠ n - 2 := by omega
        rw [ite_eq_right hnotadj, ite_eq_right hj2, zero_mul, mul_zero]
      · have huj : ((u j)⁻¹ : K) = 1 := by simp [u, hj]
        rw [huj, mul_one]
        by_cases hj2 : (j : ℕ) = n - 2
        · have hadj : (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) := Or.inr (by omega)
          have hend : ((i : ℕ) = n - 2 ∧ (j : ℕ) = n - 1) ∨
              ((i : ℕ) = n - 1 ∧ (j : ℕ) = n - 2) := Or.inr ⟨hin, hj2⟩
          rw [ite_eq_left hadj, ite_eq_left hend, ite_eq_left hj2, h_s_sq]
        · have hnotadj : ¬((i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)) := by omega
          rw [ite_eq_right hnotadj, ite_eq_right hj2, mul_zero]
    · have hui : (u i : K) = 1 := by simp [u, hin]
      rw [hui, one_mul, ite_eq_right hin]
      by_cases hj : (j : ℕ) = n - 1
      · have huj : ((u j)⁻¹ : K) = s⁻¹ := by simp [u, hj]
        rw [huj]
        by_cases hi2 : (i : ℕ) = n - 2
        · have hadj : (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) := Or.inl (by omega)
          have hadj' : (j : ℕ) + 1 = (i : ℕ) ∨ (i : ℕ) + 1 = (j : ℕ) := hadj.symm
          have hend : ((i : ℕ) = n - 2 ∧ (j : ℕ) = n - 1) ∨
              ((i : ℕ) = n - 1 ∧ (j : ℕ) = n - 2) := Or.inl ⟨hi2, hj⟩
          rw [ite_eq_left hadj, ite_eq_left hend, ite_eq_left hadj', h_div_s]
        · have hnotadj : ¬((i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)) := by omega
          have hnotadj' : ¬((j : ℕ) + 1 = (i : ℕ) ∨ (i : ℕ) + 1 = (j : ℕ)) := fun h ↦ hnotadj h.symm
          rw [ite_eq_right hnotadj, ite_eq_right hnotadj', zero_mul]
      · have huj : ((u j)⁻¹ : K) = 1 := by simp [u, hj]
        rw [huj, mul_one]
        have hnotend : ¬(((i : ℕ) = n - 2 ∧ (j : ℕ) = n - 1) ∨
            ((i : ℕ) = n - 1 ∧ (j : ℕ) = n - 2)) := by omega
        by_cases hadj : (j : ℕ) + 1 = (i : ℕ) ∨ (i : ℕ) + 1 = (j : ℕ)
        · rw [ite_eq_left hadj.symm, ite_eq_right hnotend, ite_eq_left hadj]
        · have hnotadj : ¬((i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)) := fun h ↦ hadj h.symm
          rw [ite_eq_right hnotadj, ite_eq_right hadj]

private lemma conjColleague_zero {K : Type*} [Field K] {m : ℕ} (c : Fin (m + 2) → K)
    (j : Fin (m + 1)) :
    conjColleague K (m + 1) c 0 j =
      (if (j : ℕ) = 1 then (2 : K)⁻¹ else 0) -
        c ⟨m - (j : ℕ), by omega⟩ / (2 * c (Fin.last (m + 1))) := by
  rw [conjColleague, Matrix.of_apply, ite_eq_left (Fin.val_zero (m + 1))]
  simp [Fin.last]

private lemma conjColleague_last {K : Type*} [Field K] {m : ℕ} (hm : 1 ≤ m) (c : Fin (m + 2) → K)
    (j : Fin (m + 1)) :
    conjColleague K (m + 1) c (Fin.last m) j =
      if (j : ℕ) = m - 1 then 1 else 0 := by
  rw [conjColleague, Matrix.of_apply]
  have h1 : ((Fin.last m : Fin (m + 1)) : ℕ) ≠ 0 := by simp; omega
  have h2 : ((Fin.last m : Fin (m + 1)) : ℕ) = (m + 1) - 1 := by simp
  rw [ite_eq_right h1, ite_eq_left h2]
  simp

private lemma conjColleague_mid {K : Type*} [Field K] {m : ℕ} (c : Fin (m + 2) → K)
    {i : Fin (m + 1)} (hi0 : (i : ℕ) ≠ 0) (him : (i : ℕ) ≠ m) (j : Fin (m + 1)) :
    conjColleague K (m + 1) c i j =
      if (j : ℕ) + 1 = (i : ℕ) ∨ (i : ℕ) + 1 = (j : ℕ) then (2 : K)⁻¹ else 0 := by
  rw [conjColleague, Matrix.of_apply]
  have h2 : (i : ℕ) ≠ (m + 1) - 1 := by simpa [Nat.add_sub_cancel] using him
  rw [ite_eq_right hi0, ite_eq_right h2]

private lemma charmatrix_conjColleague_updateCol_eq {K : Type*} [Field K] [NeZero (2 : K)]
    {m : ℕ} (hm : 1 ≤ m) (c : Fin (m + 2) → K) (hc : c (Fin.last (m + 1)) ≠ 0) :
    let M : Matrix (Fin (m + 1)) (Fin (m + 1)) K[X] := (conjColleague K (m + 1) c).charmatrix
    let w : Fin (m + 1) → K[X] := fun j ↦ Polynomial.Chebyshev.T K (m - (j : ℕ) : ℕ)
    let M' : Matrix (Fin (m + 1)) (Fin (m + 1)) K[X] :=
      M.updateCol (Fin.last m) fun i ↦ ∑ j : Fin (m + 1), w j • M i j
    (∀ i : Fin (m + 1), i ≠ 0 → M' i (Fin.last m) = 0) ∧
      M' 0 (Fin.last m) =
        Polynomial.C (2 * c (Fin.last (m + 1)))⁻¹ *
          ∑ k : Fin (m + 2), Polynomial.C (c k) * Polynomial.Chebyshev.T K (k : ℕ) := by
  intro M w M'
  have h2ne : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h2C : Polynomial.C (2 : K) = (2 : K[X]) := by rw [map_ofNat]
  have hhalf : Polynomial.C (2 : K)⁻¹ * (2 : K[X]) = 1 := by
    rw [← h2C, ← map_mul, inv_mul_cancel₀ h2ne, map_one]
  have hM_eq : ∀ i : Fin (m + 1),
      M i i = Polynomial.X - Polynomial.C (conjColleague K (m + 1) c i i) := fun i ↦ by
    simp [M, Matrix.charmatrix_apply_eq]
  have hM_ne : ∀ {i j : Fin (m + 1)}, i ≠ j →
      M i j = -Polynomial.C (conjColleague K (m + 1) c i j) := fun hij ↦
    Matrix.charmatrix_apply_ne (conjColleague K (m + 1) c) _ _ hij
  have hcol_rows : ∀ i : Fin (m + 1), i ≠ 0 → M' i (Fin.last m) = 0 := by
    intro i hi0
    have hi_pos : 0 < (i : ℕ) := Nat.pos_of_ne_zero (fun h ↦ hi0 (Fin.ext h))
    have hupdate : M' i (Fin.last m) = ∑ j : Fin (m + 1), w j * M i j := by
      simp [M', Matrix.updateCol_self, smul_eq_mul]
    rw [hupdate]
    by_cases him : i = Fin.last m
    · subst him
      let jm1 : Fin (m + 1) := ⟨m - 1, by omega⟩
      have hjm1_ne : jm1 ≠ Fin.last m := fun h ↦ by
        have := congrArg Fin.val h; simp [jm1] at this; omega
      have hsum : (∑ j : Fin (m + 1), w j * M (Fin.last m) j) =
          w jm1 * M (Fin.last m) jm1 + w (Fin.last m) * M (Fin.last m) (Fin.last m) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last m))]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjm1_ne, Finset.mem_univ jm1⟩)]
        have hrest : ∑ j ∈ (Finset.univ.erase (Fin.last m)).erase jm1,
            w j * M (Fin.last m) j = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [Finset.mem_erase, Finset.mem_erase] at hj
          have hij_ne : Fin.last m ≠ j := hj.2.1.symm
          have hjn2 : (j : ℕ) ≠ m - 1 := fun h ↦ hj.1 (Fin.ext h)
          rw [hM_ne hij_ne, conjColleague_last hm, ite_eq_right hjn2,
            map_zero, neg_zero, mul_zero]
        rw [hrest, add_zero, add_comm]
      rw [hsum]
      have hw1 : w jm1 = Polynomial.X := by
        simp [w, jm1, show m - (m - 1) = 1 by omega, Polynomial.Chebyshev.T_one]
      have hw0 : w (Fin.last m) = 1 := by
        simp [w, Polynomial.Chebyshev.T_zero]
      have hM1 : M (Fin.last m) jm1 = -1 := by
        rw [hM_ne hjm1_ne.symm, conjColleague_last hm, ite_eq_left (by simp [jm1]), map_one]
      have hM0 : M (Fin.last m) (Fin.last m) = Polynomial.X := by
        rw [hM_eq (Fin.last m), conjColleague_last hm,
          ite_eq_right (by simp; omega), map_zero, sub_zero]
      rw [hw1, hw0, hM1, hM0]
      ring
    · have him_val : (i : ℕ) ≠ m := fun h ↦ him (Fin.ext h)
      have hi_lt : (i : ℕ) < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) him_val
      let jp : Fin (m + 1) := ⟨(i : ℕ) + 1, by omega⟩
      let jm : Fin (m + 1) := ⟨(i : ℕ) - 1, by omega⟩
      have hjm_ne_i : jm ≠ i := fun h ↦ by have := congrArg Fin.val h; simp [jm] at this; omega
      have hjp_ne_i : jp ≠ i := fun h ↦ by have := congrArg Fin.val h; simp [jp] at this
      have hjm_ne_jp : jm ≠ jp := fun h ↦ by
        have := congrArg Fin.val h; simp [jm, jp] at this
      have hsum : (∑ j : Fin (m + 1), w j * M i j) =
          w jm * M i jm + w i * M i i + w jp * M i jp := by
        have h1 : ∀ j : Fin (m + 1), j ≠ jm → j ≠ i → j ≠ jp → w j * M i j = 0 := by
          intro j h1 h2 h3
          have h1v : (j : ℕ) ≠ (i : ℕ) - 1 := fun h ↦ h1 (Fin.ext h)
          have h2v : (j : ℕ) ≠ (i : ℕ) := fun h ↦ h2 (Fin.ext h)
          have h3v : (j : ℕ) ≠ (i : ℕ) + 1 := fun h ↦ h3 (Fin.ext h)
          rw [hM_ne (Ne.symm h2), conjColleague_mid c hi_pos.ne' him_val,
            ite_eq_right (by omega), map_zero, neg_zero, mul_zero]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jm)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjm_ne_i.symm, Finset.mem_univ i⟩)]
        rw [← Finset.add_sum_erase _ _
          (Finset.mem_erase.mpr
            ⟨hjp_ne_i, Finset.mem_erase.mpr ⟨hjm_ne_jp.symm, Finset.mem_univ jp⟩⟩)]
        have hrest : ∑ j ∈ ((Finset.univ.erase jm).erase i).erase jp, w j * M i j = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hj
          exact h1 j hj.2.2.1 hj.2.1 hj.1
        rw [hrest, add_zero, add_assoc]
      rw [hsum]
      have hMi : M i i = Polynomial.X := by
        rw [hM_eq i, conjColleague_mid c hi_pos.ne' him_val,
          ite_eq_right (by omega), map_zero, sub_zero]
      have hMm : M i jm = -Polynomial.C (2 : K)⁻¹ := by
        rw [hM_ne hjm_ne_i.symm, conjColleague_mid c hi_pos.ne' him_val,
          ite_eq_left (Or.inl (by simp [jm]; omega))]
      have hMp : M i jp = -Polynomial.C (2 : K)⁻¹ := by
        rw [hM_ne hjp_ne_i.symm, conjColleague_mid c hi_pos.ne' him_val,
          ite_eq_left (Or.inr (by simp [jp]))]
      rw [hMm, hMi, hMp]
      let k : ℕ := m - ((i : ℕ) + 1)
      have hwm : w jm = Polynomial.Chebyshev.T K ((k : ℤ) + 2) := by
        simp [w, jm, k, show ((m - ((i : ℕ) - 1) : ℕ) : ℤ) = (k : ℤ) + 2 by omega]
      have hwi : w i = Polynomial.Chebyshev.T K ((k : ℤ) + 1) := by
        simp [w, k, show ((m - (i : ℕ) : ℕ) : ℤ) = (k : ℤ) + 1 by omega]
      have hwp : w jp = Polynomial.Chebyshev.T K (k : ℤ) := by
        simp [w, jp, k]
      rw [hwm, hwi, hwp, Polynomial.Chebyshev.T_add_two]
      linear_combination -(Polynomial.X * Polynomial.Chebyshev.T K ((k : ℤ) + 1)) * hhalf
  refine ⟨hcol_rows, ?_⟩
  have hrow0 : M' 0 (Fin.last m) = ∑ j : Fin (m + 1), w j * M 0 j := by
    simp [M', Matrix.updateCol_self, smul_eq_mul]
  rw [hrow0]
  let j1 : Fin (m + 1) := ⟨1, by omega⟩
  have hj1_ne_0 : j1 ≠ 0 := fun h ↦ by have := congrArg Fin.val h; simp [j1] at this
  have hM0_decomp : ∀ j : Fin (m + 1),
      M 0 j =
        ((if j = 0 then Polynomial.X else 0) -
          if j = j1 then Polynomial.C (2 : K)⁻¹ else 0) +
          Polynomial.C (c ⟨m - (j : ℕ), by omega⟩ / (2 * c (Fin.last (m + 1)))) := by
    intro j
    by_cases hj0 : j = 0
    · subst hj0
      rw [hM_eq 0, conjColleague_zero, ite_eq_left rfl,
        ite_eq_right (by simp), ite_eq_right hj1_ne_0.symm,
        zero_sub, map_neg, sub_neg_eq_add, sub_zero]
    · rw [hM_ne (Ne.symm hj0), conjColleague_zero, ite_eq_right hj0]
      by_cases hj1 : j = j1
      · have hjv : (j : ℕ) = 1 := by subst hj1; rfl
        rw [ite_eq_left hj1, ite_eq_left hjv, zero_sub, map_sub]
        ring
      · have hjv : (j : ℕ) ≠ 1 := fun h ↦ hj1 (Fin.ext h)
        rw [ite_eq_right hj1, ite_eq_right hjv, zero_sub, zero_sub,
          map_neg, neg_neg]
        simp
  have hsum_split :
      (∑ j : Fin (m + 1), w j * M 0 j) =
        (w 0 * Polynomial.X - w j1 * Polynomial.C (2 : K)⁻¹) +
          ∑ j : Fin (m + 1), w j *
            Polynomial.C (c ⟨m - (j : ℕ), by omega⟩ / (2 * c (Fin.last (m + 1)))) := by
    calc (∑ j : Fin (m + 1), w j * M 0 j)
        = ∑ j : Fin (m + 1),
            (w j * ((if j = 0 then Polynomial.X else 0) -
              if j = j1 then Polynomial.C (2 : K)⁻¹ else 0) +
             w j * Polynomial.C (c ⟨m - (j : ℕ), by omega⟩ / (2 * c (Fin.last (m + 1))))) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hM0_decomp j, mul_add]
      _ = (∑ j : Fin (m + 1), w j * ((if j = 0 then Polynomial.X else 0) -
              if j = j1 then Polynomial.C (2 : K)⁻¹ else 0)) +
            ∑ j : Fin (m + 1), w j *
              Polynomial.C (c ⟨m - (j : ℕ), by omega⟩ / (2 * c (Fin.last (m + 1)))) :=
          Finset.sum_add_distrib
      _ = (w 0 * Polynomial.X - w j1 * Polynomial.C (2 : K)⁻¹) + _ := by
          congr 1
          simp [mul_sub, Finset.sum_sub_distrib]
  rw [hsum_split]
  have hT_top : w 0 * Polynomial.X - w j1 * Polynomial.C (2 : K)⁻¹ =
      Polynomial.C (2 : K)⁻¹ * Polynomial.Chebyshev.T K (m + 1 : ℕ) := by
    have hw0 : w 0 = Polynomial.Chebyshev.T K (m : ℤ) := by simp [w]
    have hw1 : w j1 = Polynomial.Chebyshev.T K ((m - 1 : ℕ) : ℤ) := by simp [w, j1]
    rw [hw0, hw1]
    have hrec := Polynomial.Chebyshev.T_add_two K ((m - 1 : ℕ) : ℤ)
    have h1 : ((m - 1 : ℕ) : ℤ) + 2 = ((m + 1 : ℕ) : ℤ) := by omega
    have h2 : ((m - 1 : ℕ) : ℤ) + 1 = (m : ℤ) := by omega
    rw [h1, h2] at hrec
    rw [hrec]
    linear_combination -(Polynomial.X * Polynomial.Chebyshev.T K (m : ℤ)) * hhalf
  have hsum_low :
      (∑ j : Fin (m + 1), w j *
          Polynomial.C (c ⟨m - (j : ℕ), by omega⟩ / (2 * c (Fin.last (m + 1))))) =
        Polynomial.C (2 * c (Fin.last (m + 1)))⁻¹ *
          ∑ k : Fin (m + 1),
            Polynomial.C (c k.castSucc) * Polynomial.Chebyshev.T K (k : ℕ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ ↦ ⟨m - (j : ℕ), by omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun j₁ j₂ _ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
      (fun k _ ↦ ⟨⟨m - (k : ℕ), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
      fun j _ ↦ ?_
    simp only [w, Fin.castSucc_mk]
    rw [div_eq_mul_inv, map_mul]
    ring
  have htop_coeff : Polynomial.C (2 : K)⁻¹ * Polynomial.Chebyshev.T K (m + 1 : ℕ) =
      Polynomial.C (2 * c (Fin.last (m + 1)))⁻¹ *
        (Polynomial.C (c (Fin.last (m + 1))) * Polynomial.Chebyshev.T K (m + 1 : ℕ)) := by
    rw [← mul_assoc, ← map_mul, show (2 * c (Fin.last (m + 1)))⁻¹ * c (Fin.last (m + 1)) = (2 : K)⁻¹
      from by field_simp [hc, h2ne]]
  rw [hT_top, hsum_low, htop_coeff, ← mul_add]
  congr 1
  symm
  rw [Fin.sum_univ_castSucc, add_comm]
  rfl

private lemma charpoly_colleagueMatrix_succ {K : Type*} [Field K] [NeZero (2 : K)]
    {m : ℕ} (hm : 1 ≤ m) {s : K} (hs : s ^ 2 = 2)
    (c : Fin (m + 2) → K) (hc : c (Fin.last (m + 1)) ≠ 0) :
    (colleagueMatrix K (m + 1) s c).charpoly =
      Polynomial.C ((2 : K) ^ m * c (Fin.last (m + 1)))⁻¹ *
        ∑ k : Fin (m + 2), Polynomial.C (c k) * Polynomial.Chebyshev.T K (k : ℕ) := by
  have hs0 : s ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hs
    exact (NeZero.ne (2 : K)) hs.symm
  let u : Fin (m + 1) → Kˣ := fun i ↦ if (i : ℕ) = m then Units.mk0 s hs0 else 1
  let U : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ :=
    ⟨Matrix.diagonal fun i ↦ (u i : K), Matrix.diagonal fun i ↦ ((u i)⁻¹ : K),
      by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i; simp,
      by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i; simp⟩
  have hconj := conj_eq_conjColleague (n := m + 1) (by omega) hs c
  have hcp_conj : (colleagueMatrix K (m + 1) s c).charpoly =
      (conjColleague K (m + 1) c).charpoly := by
    rw [← Matrix.charpoly_units_conj U (colleagueMatrix K (m + 1) s c)]
    exact congrArg Matrix.charpoly (by simpa [U, u, Nat.add_sub_cancel] using hconj)
  rw [hcp_conj]
  change (conjColleague K (m + 1) c).charmatrix.det = _
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) K[X] := (conjColleague K (m + 1) c).charmatrix
  let w : Fin (m + 1) → K[X] := fun j ↦ Polynomial.Chebyshev.T K (m - (j : ℕ) : ℕ)
  let M' : Matrix (Fin (m + 1)) (Fin (m + 1)) K[X] :=
    M.updateCol (Fin.last m) fun i ↦ ∑ j : Fin (m + 1), w j • M i j
  have hdet_eq : M'.det = M.det := by
    have h := Matrix.det_updateCol_sum M (Fin.last m) w
    have hw_last : w (Fin.last m) = 1 := by simp [w, Polynomial.Chebyshev.T_zero]
    simpa [M', hw_last] using h
  rw [← hdet_eq]
  obtain ⟨hcol, hrow0⟩ := charmatrix_conjColleague_updateCol_eq hm c hc
  rw [Matrix.det_succ_column M' (Fin.last m), Finset.sum_eq_single 0]
  · simp only [Fin.val_zero, Fin.val_last, zero_add, mul_assoc]
    rw [show M' 0 (Fin.last m) =
        Polynomial.C (2 * c (Fin.last (m + 1)))⁻¹ *
          ∑ k : Fin (m + 2), Polynomial.C (c k) * Polynomial.Chebyshev.T K (k : ℕ) from hrow0]
    let N_sub : Matrix (Fin m) (Fin m) K[X] :=
      M'.submatrix (0 : Fin (m + 1)).succAbove (Fin.last m).succAbove
    have hN_entry : ∀ a b : Fin m, N_sub a b = M a.succ b.castSucc := by
      intro a b
      simp only [N_sub, Matrix.submatrix_apply, Fin.succAbove_zero, Fin.succAbove_last]
      exact Matrix.updateCol_ne (Fin.castSucc_lt_last b).ne
    have hN_upper : N_sub.IsUpperTriangular := by
      intro a b hba
      have hba_lt : (b : ℕ) < (a : ℕ) := hba
      rw [hN_entry a b, show M a.succ b.castSucc =
        -Polynomial.C (conjColleague K (m + 1) c a.succ b.castSucc) from
          Matrix.charmatrix_apply_ne (conjColleague K (m + 1) c) a.succ b.castSucc (fun h ↦ by
            have hv := congrArg Fin.val h; simp at hv; omega)]
      have hasucc_ne0 : (a.succ : ℕ) ≠ 0 := by simp
      by_cases ham : (a : ℕ) = m - 1
      · have h_end : (a.succ : ℕ) = (m + 1) - 1 := by simp [Fin.val_succ, ham]; omega
        have h_notsub : (b.castSucc : ℕ) ≠ (m + 1) - 2 := by
          simp only [Fin.val_castSucc]; omega
        rw [conjColleague, Matrix.of_apply, ite_eq_right hasucc_ne0,
          ite_eq_left h_end, ite_eq_right h_notsub, map_zero, neg_zero]
      · have hasucc_nem : (a.succ : ℕ) ≠ (m + 1) - 1 := by simp [Fin.val_succ]; omega
        have h_notadj : ¬((b.castSucc : ℕ) + 1 = (a.succ : ℕ) ∨
            (a.succ : ℕ) + 1 = (b.castSucc : ℕ)) := by
          simp only [Fin.val_succ, Fin.val_castSucc]; omega
        rw [conjColleague, Matrix.of_apply, ite_eq_right hasucc_ne0,
          ite_eq_right hasucc_nem, ite_eq_right h_notadj, map_zero, neg_zero]
    have hN_diag : ∀ a : Fin m,
        N_sub a a = if (a : ℕ) = m - 1 then -1 else -Polynomial.C (2 : K)⁻¹ := by
      intro a
      rw [hN_entry a a, show M a.succ a.castSucc =
        -Polynomial.C (conjColleague K (m + 1) c a.succ a.castSucc) from
          Matrix.charmatrix_apply_ne (conjColleague K (m + 1) c) a.succ a.castSucc (fun h ↦ by
            have hv := congrArg Fin.val h; simp at hv)]
      have hasucc_ne0 : (a.succ : ℕ) ≠ 0 := by simp
      by_cases ham : (a : ℕ) = m - 1
      · have h_end : (a.succ : ℕ) = (m + 1) - 1 := by simp [Fin.val_succ, ham]; omega
        have h_sub : (a.castSucc : ℕ) = (m + 1) - 2 := by
          simp only [Fin.val_castSucc, ham]; omega
        rw [ite_eq_left ham, conjColleague, Matrix.of_apply, ite_eq_right hasucc_ne0,
          ite_eq_left h_end, ite_eq_left h_sub, map_one]
      · have hasucc_nem : (a.succ : ℕ) ≠ (m + 1) - 1 := by simp [Fin.val_succ]; omega
        have h_adj : (a.castSucc : ℕ) + 1 = (a.succ : ℕ) ∨
            (a.succ : ℕ) + 1 = (a.castSucc : ℕ) := Or.inl (by simp)
        rw [ite_eq_right ham, conjColleague, Matrix.of_apply, ite_eq_right hasucc_ne0,
          ite_eq_right hasucc_nem, ite_eq_left h_adj]
    have hN_det : N_sub.det = (-1 : K[X]) ^ m * Polynomial.C ((2 : K) ^ (m - 1))⁻¹ := by
      rw [Matrix.det_of_isUpperTriangular hN_upper]
      let jTop : Fin m := ⟨m - 1, by omega⟩
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ jTop)]
      have htop : N_sub jTop jTop = -1 := by rw [hN_diag, ite_eq_left rfl]
      have hrest : ∏ a ∈ Finset.univ.erase jTop, N_sub a a =
          (-Polynomial.C (2 : K)⁻¹) ^ (m - 1) := by
        have hcongr : ∏ a ∈ Finset.univ.erase jTop, N_sub a a =
            ∏ _a ∈ Finset.univ.erase jTop, (-Polynomial.C (2 : K)⁻¹) := by
          refine Finset.prod_congr rfl fun a ha ↦ ?_
          have hne : (a : ℕ) ≠ m - 1 := fun h ↦ Finset.mem_erase.mp ha |>.1 (Fin.ext h)
          rw [hN_diag, ite_eq_right hne]
        rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ jTop),
          Finset.card_fin]
      rw [htop, hrest, neg_eq_neg_one_mul (Polynomial.C (2 : K)⁻¹), mul_pow, ← map_pow, inv_pow]
      have hm_eq : 1 + (m - 1) = m := by omega
      calc (-1 : K[X]) * ((-1 : K[X]) ^ (m - 1) * Polynomial.C ((2 : K) ^ (m - 1))⁻¹)
          = ((-1 : K[X]) ^ 1 * (-1 : K[X]) ^ (m - 1)) *
              Polynomial.C ((2 : K) ^ (m - 1))⁻¹ := by ring
        _ = (-1 : K[X]) ^ (1 + (m - 1)) * Polynomial.C ((2 : K) ^ (m - 1))⁻¹ := by rw [pow_add]
        _ = (-1 : K[X]) ^ m * Polynomial.C ((2 : K) ^ (m - 1))⁻¹ := by rw [hm_eq]
    rw [show M'.submatrix (0 : Fin (m + 1)).succAbove (Fin.last m).succAbove = N_sub from rfl,
      hN_det]
    have hpow_m : (-1 : K[X]) ^ m * (-1 : K[X]) ^ m = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have hpow_two : ((2 : K) ^ (m - 1))⁻¹ * (2 * c (Fin.last (m + 1)))⁻¹ =
        ((2 : K) ^ m * c (Fin.last (m + 1)))⁻¹ := by
      rw [← mul_inv, ← mul_assoc, ← pow_succ, show (m - 1) + 1 = m by omega]
    calc (-1 : K[X]) ^ m *
          ((Polynomial.C (2 * c (Fin.last (m + 1)))⁻¹ *
            ∑ k : Fin (m + 2), Polynomial.C (c k) * Polynomial.Chebyshev.T K (k : ℕ)) *
            ((-1 : K[X]) ^ m * Polynomial.C ((2 : K) ^ (m - 1))⁻¹))
        = ((-1 : K[X]) ^ m * (-1 : K[X]) ^ m) *
            ((Polynomial.C ((2 : K) ^ (m - 1))⁻¹ * Polynomial.C (2 * c (Fin.last (m + 1)))⁻¹) *
              ∑ k : Fin (m + 2), Polynomial.C (c k) * Polynomial.Chebyshev.T K (k : ℕ)) := by ring
      _ = Polynomial.C ((2 : K) ^ m * c (Fin.last (m + 1)))⁻¹ *
            ∑ k : Fin (m + 2), Polynomial.C (c k) * Polynomial.Chebyshev.T K (k : ℕ) := by
          rw [hpow_m, one_mul, ← map_mul, hpow_two]
  · intro i _ hi0
    rw [show M' i (Fin.last m) = 0 from hcol i hi0, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ 0) h

/-- Exact characteristic polynomial of the `n × n` Chebyshev colleague matrix for `n ≥ 2`:
`(colleagueMatrix K n s c).charpoly = C ((2 ^ (n - 1) * c n)⁻¹) * ∑ j, C (c j) * T K j`. -/
theorem charpoly_colleagueMatrix {K : Type*} [Field K] [NeZero (2 : K)]
    {n : ℕ} (hn : 2 ≤ n) {s : K} (hs : s ^ 2 = 2)
    (c : Fin (n + 1) → K) (hc : c ⟨n, Nat.lt_succ_self n⟩ ≠ 0) :
    (colleagueMatrix K n s c).charpoly =
      Polynomial.C ((2 : K) ^ (n - 1) * c ⟨n, Nat.lt_succ_self n⟩)⁻¹ *
        ∑ j : Fin (n + 1), Polynomial.C (c j) * Polynomial.Chebyshev.T K (j : ℕ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  rw [charpoly_colleagueMatrix_succ hm hs c hc]
  simp [Fin.last]

/-- Pointwise evaluation of `(colleagueMatrix K n s c).charpoly` for `n ≥ 2`. -/
theorem eval_charpoly_colleagueMatrix {K : Type*} [Field K] [NeZero (2 : K)]
    {n : ℕ} (hn : 2 ≤ n) {s : K} (hs : s ^ 2 = 2)
    (c : Fin (n + 1) → K) (hc : c ⟨n, Nat.lt_succ_self n⟩ ≠ 0) (x : K) :
    (colleagueMatrix K n s c).charpoly.eval x =
      ((2 : K) ^ (n - 1) * c ⟨n, Nat.lt_succ_self n⟩)⁻¹ *
        ∑ j : Fin (n + 1), c j * (Polynomial.Chebyshev.T K (j : ℕ)).eval x := by
  rw [charpoly_colleagueMatrix hn hs c hc, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_finsetSum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C]

/-- A field element `r : K` lies in `spectrum K (colleagueMatrix K n s c)` iff `r` is a root
of `∑ j, C (c j) * T K j`. -/
theorem mem_spectrum_colleagueMatrix_iff_isRoot {K : Type*} [Field K] [NeZero (2 : K)]
    {n : ℕ} (hn : 2 ≤ n) {s : K} (hs : s ^ 2 = 2)
    (c : Fin (n + 1) → K) (hc : c ⟨n, Nat.lt_succ_self n⟩ ≠ 0) (r : K) :
    r ∈ spectrum K (colleagueMatrix K n s c) ↔
      (∑ j : Fin (n + 1), Polynomial.C (c j) * Polynomial.Chebyshev.T K (j : ℕ)).IsRoot r := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Polynomial.IsRoot,
    eval_charpoly_colleagueMatrix hn hs c hc r]
  have hpref : ((2 : K) ^ (n - 1) * c ⟨n, Nat.lt_succ_self n⟩)⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (pow_ne_zero _ (NeZero.ne (2 : K))) hc)
  rw [mul_eq_zero, or_iff_right hpref, Polynomial.eval_finsetSum]
  simp [Polynomial.eval_mul, Polynomial.eval_C]

/-- Root-eigenvalue equivalence: for `n ≥ 2`, `s ^ 2 = 2`, and `c n ≠ 0`, `r : K` is a root of
`∑ j, C (c j) * T K j` iff `r` is an eigenvalue of `colleagueMatrix K n s c`. -/
theorem isRoot_sum_chebyshevT_iff_isEigenvalue_colleagueMatrix
    {K : Type*} [Field K] [NeZero (2 : K)] {n : ℕ} (hn : 2 ≤ n) {s : K} (hs : s ^ 2 = 2)
    (c : Fin (n + 1) → K) (hc : c ⟨n, Nat.lt_succ_self n⟩ ≠ 0) (r : K) :
    (∑ j : Fin (n + 1), Polynomial.C (c j) * Polynomial.Chebyshev.T K (j : ℕ)).IsRoot r ↔
      ∃ v : Fin n → K, v ≠ 0 ∧ colleagueMatrix K n s c *ᵥ v = r • v := by
  rw [← mem_spectrum_colleagueMatrix_iff_isRoot hn hs c hc r,
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]

/-- Characteristic polynomial formula for the real colleague matrix `colleagueMatrixReal n c`
(`n ≥ 2`, `c n ≠ 0`). -/
theorem charpoly_colleagueMatrixReal {n : ℕ} (hn : 2 ≤ n)
    (c : Fin (n + 1) → ℝ) (hc : c ⟨n, Nat.lt_succ_self n⟩ ≠ 0) :
    (colleagueMatrixReal n c).charpoly =
      Polynomial.C ((2 : ℝ) ^ (n - 1) * c ⟨n, Nat.lt_succ_self n⟩)⁻¹ *
        ∑ j : Fin (n + 1), Polynomial.C (c j) * Polynomial.Chebyshev.T ℝ (j : ℕ) :=
  charpoly_colleagueMatrix hn (Real.sq_sqrt (by norm_num)) c hc

/-- Real root-eigenvalue equivalence for `colleagueMatrixReal n c` (`n ≥ 2`, `c n ≠ 0`). -/
theorem isRoot_sum_chebyshevT_iff_isEigenvalue_colleagueMatrixReal {n : ℕ} (hn : 2 ≤ n)
    (c : Fin (n + 1) → ℝ) (hc : c ⟨n, Nat.lt_succ_self n⟩ ≠ 0) (r : ℝ) :
    (∑ j : Fin (n + 1), Polynomial.C (c j) * Polynomial.Chebyshev.T ℝ (j : ℕ)).IsRoot r ↔
      ∃ v : Fin n → ℝ, v ≠ 0 ∧ colleagueMatrixReal n c *ᵥ v = r • v :=
  isRoot_sum_chebyshevT_iff_isEigenvalue_colleagueMatrix hn (Real.sq_sqrt (by norm_num)) c hc r

/-! ### Section 3: Non-Vacuity Witness and Low-Degree Sharpness -/

/-- Non-vacuity quadratic witness: converting `P = ![0, 0, 1]` via `monomialToChebyshevCoeff`
gives `[1 / 2, 0, 1 / 2]`, reconstructing `X ^ 2 = (1 / 2) * T_0 + (1 / 2) * T_2`. -/
private theorem monomialToChebyshevCoeff_quadratic_witness :
    let P : Fin 3 → ℝ := ![0, 0, 1]
    monomialToChebyshevCoeff ℝ 2 P 0 = 1 / 2 ∧
      monomialToChebyshevCoeff ℝ 2 P 1 = 0 ∧
      monomialToChebyshevCoeff ℝ 2 P 2 = 1 / 2 := by
  intro P
  have hmem : (Polynomial.X ^ 2 : ℝ[X]) ∈ Polynomial.degreeLE ℝ 2 := by
    rw [Polynomial.mem_degreeLE]
    simp
  have hP : (fun j : Fin 3 ↦ (Polynomial.X ^ 2 : ℝ[X]).coeff (j : ℕ)) = P := by
    ext j
    fin_cases j <;> simp [P, Polynomial.coeff_X_pow]
  have h0 := monomialToChebyshevCoeff_eq_chebyshevReprCoeff (K := ℝ) (n := 2) hmem 0
  have h1 := monomialToChebyshevCoeff_eq_chebyshevReprCoeff (K := ℝ) (n := 2) hmem 1
  have h2 := monomialToChebyshevCoeff_eq_chebyshevReprCoeff (K := ℝ) (n := 2) hmem 2
  obtain ⟨hc0, hc1, hc2⟩ := Polynomial.Chebyshev.chebyshevReprCoeff_X_sq hmem
  rw [hP] at h0 h1 h2
  exact ⟨h0.trans hc0, h1.trans hc1, h2.trans hc2⟩

/-- Sharpness witness for `n ≥ 1` in `chebyshevStrictlyLower_pow_eq_zero`: at `n = 0`, the
zeroth power is the `1 × 1` identity matrix, which is nonzero. -/
theorem chebyshevStrictlyLower_zero_pow_ne_zero :
    chebyshevStrictlyLower ℝ 0 ^ 0 ≠ 0 := by
  intro h
  have h0 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) h
  simp at h0

/-- Sharpness witness for `n ≥ 2` in `charpoly_colleagueMatrix`: at `n = 1` with `c = ![1, 1]`,
`colleagueMatrixReal 1 c` has `charpoly.eval 0 = √2 / 2 ≠ 1`, differing from
`c 0 * T_0 + c 1 * T_1`. -/
theorem charpoly_colleagueMatrix_one_ne :
    let c : Fin 2 → ℝ := ![1, 1]
    (colleagueMatrixReal 1 c).charpoly ≠
      Polynomial.C ((2 : ℝ) ^ (1 - 1) * c ⟨1, by omega⟩)⁻¹ *
        ∑ j : Fin 2, Polynomial.C (c j) * Polynomial.Chebyshev.T ℝ (j : ℕ) := by
  intro c h
  have hev := congrArg (Polynomial.eval 0) h
  rw [Matrix.eval_charpoly] at hev
  have hdet : (Matrix.scalar (Fin 1) (0 : ℝ) - colleagueMatrixReal 1 c).det =
      Real.sqrt 2 / 2 := by
    rw [Matrix.det_fin_one]
    simp [colleagueMatrixReal_apply, colleagueMatrix_apply, c]
  rw [hdet] at hev
  have hrhs : (Polynomial.C ((2 : ℝ) ^ (1 - 1) * c ⟨1, by omega⟩)⁻¹ *
      ∑ j : Fin 2, Polynomial.C (c j) * Polynomial.Chebyshev.T ℝ (j : ℕ)).eval 0 = 1 := by
    simp [c, Fin.sum_univ_two, Polynomial.Chebyshev.T_zero, Polynomial.Chebyshev.T_one]
  rw [hrhs] at hev
  have hsq := congrArg (· ^ 2) hev
  rw [div_pow, Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

end ColleagueMatrix

end PaperLib.SpectralChebyshev
