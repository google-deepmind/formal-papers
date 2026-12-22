/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.PerronSensitivity

/-!
# Column-Substochastic Matrices, Spectral Bounds, and Damped Resolvent Neumann Series

Dual column-substochastic matrix theory over `ℝ`, spectral-radius contraction under damping,
damped resolvent Neumann series, PageRank dangling-node linear-system and Google-matrix bridges,
and concrete `Fin 2` witnesses, building on `Mathlib.LinearAlgebra.Matrix.Stochastic`,
`PaperLib.LinearAlgebra.Matrix.Substochastic`, and
`PaperLib.LinearAlgebra.Matrix.PerronSensitivity`:

1. **Column-substochastic and strictly column-substochastic matrices**:
   `Matrix.IsColSubstochastic`, `Matrix.IsStrictlyColSubstochastic`, transpose dualities with
   `Matrix.IsRowSubstochastic` and `Matrix.IsStrictlyRowSubstochastic`, closure under
   multiplication, powers, damping scalar multiplication, principal submatrices, column-sum
   antitonicity along powers, `ℓ¹` vector nonexpansiveness, and `l1OpNorm` evaluation/bounds.
2. **Spectral radius and damped resolvent Neumann series**:
   `perronRoot A ≤ 1` for column-substochastic `A`, `perronRoot (c • A) < 1` for `c ∈ [0, 1)`,
   invertibility of `1 - c • A`, matrix/entrywise/matrix-vector Neumann series
   `HasSum (fun r ↦ (c • A) ^ r) (1 - c • A)⁻¹` and nonnegativity, Seneta's column-sum
   criterion, and exact solution bridges for `(1 - c • P) *ᵥ x = b` and the dangling-node
   damped Google-matrix PageRank equation `Matrix.IsDampedPageRankEigen`.
3. **Concrete `Fin 2` witnesses and sharpness**:
   a strictly column-substochastic `2 × 2` dangling-node matrix with explicit resolvent inverse
   and PageRank eigenvector, an asymmetric strictly column-substochastic `2 × 2` matrix that is
   not row-substochastic with `perronRoot = 1`, and sharpness of `c < 1` at `c = 1`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `Matrix.IsColSubstochastic`: predicate asserting entrywise nonnegativity and column sums at
  most `1`.
* `Matrix.IsStrictlyColSubstochastic`: column-substochastic matrix with at least one column sum
  strictly less than `1`.
* `Matrix.dampedGoogleMatrix`: damped PageRank Google matrix with dangling-node stochastic
  completion `c • P + vecMulVec v (1 - c • (1 ᵥ* P))`.
* `Matrix.IsDampedPageRankEigen`: probability-vector fixed-point predicate for
  `Matrix.dampedGoogleMatrix c v P`.
* `Matrix.finTwoDanglingColSubstochastic`, `Matrix.finTwoAsymmColSubstochastic`: concrete `2 × 2`
  strictly column-substochastic witness matrices.

## Main results

* `Matrix.isColSubstochastic_transpose_iff`, `Matrix.isRowSubstochastic_transpose_iff`,
  `Matrix.isStrictlyColSubstochastic_transpose_iff`,
  `Matrix.isStrictlyRowSubstochastic_transpose_iff`: transpose dualities with row-substochastic
  matrices.
* `Matrix.IsColSubstochastic.mul`, `Matrix.IsColSubstochastic.pow`,
  `Matrix.IsColSubstochastic.smul`, `Matrix.IsColSubstochastic.submatrixClass`,
  `Matrix.IsColSubstochastic.colSum_pow_antitone`, `Matrix.IsColSubstochastic.sum_mulVec_le`,
  `Matrix.IsColSubstochastic.l1VecNorm_mulVec_le`, `Matrix.IsColSubstochastic.l1OpNorm_le_one`,
  `Matrix.l1OpNorm_eq_one_of_mem_colStochastic`: algebraic closure, norm contraction, and
  column-sum antitonicity.
* `Matrix.l1OpNorm_smul`, `Matrix.perronRoot_le_one_of_isColSubstochastic`,
  `Matrix.perronRoot_eq_one_of_mem_colStochastic`, `Matrix.diag_le_perronRoot`,
  `Matrix.perronRoot_smul_lt_one_of_isColSubstochastic`,
  `Matrix.perronRoot_lt_one_of_forall_exists_pow_colSum_lt_one`: spectral-radius bounds and
  Seneta's column-sum contraction theorem.
* `Matrix.isUnit_one_sub_smul_of_isColSubstochastic`,
  `Matrix.hasSum_pow_smul_inv_one_sub_smul_of_isColSubstochastic`,
  `Matrix.inv_one_sub_smul_nonneg_of_isColSubstochastic`,
  `Matrix.one_sub_smul_mulVec_eq_iff_of_isColSubstochastic`,
  `Matrix.existsUnique_one_sub_smul_mulVec_eq_of_isColSubstochastic`,
  `Matrix.not_isUnit_one_sub_of_mem_colStochastic`: damped resolvent Neumann series and `c = 1`
  endpoint sharpness.
* `Matrix.dampedGoogleMatrix_mem_colStochastic`,
  `Matrix.isDampedPageRankEigen_iff_eq_normalized_resolvent`,
  `Matrix.existsUnique_isDampedPageRankEigen`,
  `Matrix.isDampedPageRankEigen_iff_eq_smul_resolvent_of_mem_colStochastic`: dangling-node
  PageRank uniqueness and resolvent characterization.
* `Matrix.finTwoDanglingColSubstochastic_properties`,
  `Matrix.finTwoAsymmColSubstochastic_properties`: concrete `Fin 2` evaluations and sharpness.

## References

* A. Berman and R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, SIAM, 1994,
  `doi:10.1137/1.9781611971262`.
* E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer, New York, 1981,
  `doi:10.1007/0-387-32792-4`.
* A. N. Langville and C. D. Meyer, *Deeper Inside PageRank*, Internet Math. **1** (2004), no. 3,
  335–380, `doi:10.1080/15427951.2004.10129091`.
* Qi Zhang, Rongxia Tang, Zhengan Yao, Jun Liang, *Two Parallel PageRank Algorithms via
  Improving Forward Push*, arXiv:2302.03245 (2023) (source licensed under CC BY 4.0).

## Tags

column-substochastic matrix, Perron root, Neumann series, resolvent, PageRank, Google matrix
-/

public section

open Filter
open scoped Matrix Topology

namespace Matrix

/-! ### 1. Column-substochastic and strictly column-substochastic matrices -/

section ColSubstochastic

variable {ι : Type*} [Fintype ι]

/-- A square real matrix `A` is column-substochastic if all entries are nonnegative and every
column sum is at most `1`. -/
def IsColSubstochastic (A : Matrix ι ι ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ ∀ j, ∑ i, A i j ≤ 1

/-- Definitional characterization of `Matrix.IsColSubstochastic`. -/
theorem isColSubstochastic_def (A : Matrix ι ι ℝ) :
    A.IsColSubstochastic ↔ (∀ i j, 0 ≤ A i j) ∧ ∀ j, ∑ i, A i j ≤ 1 := Iff.rfl

/-- Characterization of `Matrix.IsColSubstochastic`. -/
theorem isColSubstochastic_iff {A : Matrix ι ι ℝ} :
    A.IsColSubstochastic ↔ (∀ i j, 0 ≤ A i j) ∧ ∀ j, ∑ i, A i j ≤ 1 := Iff.rfl

/-- Every entry of a column-substochastic matrix is nonnegative. -/
theorem IsColSubstochastic.nonneg {A : Matrix ι ι ℝ} (hA : A.IsColSubstochastic) (i j : ι) :
    0 ≤ A i j := hA.1 i j

/-- Every column sum of a column-substochastic matrix is at most `1`. -/
theorem IsColSubstochastic.colSum_le_one {A : Matrix ι ι ℝ} (hA : A.IsColSubstochastic) (j : ι) :
    ∑ i, A i j ≤ 1 := hA.2 j

/-- Every entry of a column-substochastic matrix is at most `1`. -/
theorem IsColSubstochastic.le_one {A : Matrix ι ι ℝ} (hA : A.IsColSubstochastic) (i j : ι) :
    A i j ≤ 1 :=
  (Finset.single_le_sum (fun k _ ↦ hA.nonneg k j) (Finset.mem_univ i)).trans (hA.colSum_le_one j)

/-- The zero matrix is column-substochastic. -/
theorem isColSubstochastic_zero : (0 : Matrix ι ι ℝ).IsColSubstochastic :=
  ⟨fun _ _ ↦ le_rfl, fun _ ↦ by simp⟩

/-- The identity matrix is column-substochastic. -/
theorem isColSubstochastic_one [DecidableEq ι] : (1 : Matrix ι ι ℝ).IsColSubstochastic :=
  ⟨fun i j ↦ by by_cases h : i = j <;> simp [Matrix.one_apply, h],
    fun j ↦ by simp [Matrix.one_apply]⟩

/-- Every column-stochastic matrix is column-substochastic. -/
theorem IsColSubstochastic.of_mem_colStochastic [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A ∈ colStochastic ℝ ι) : A.IsColSubstochastic :=
  ⟨fun _ _ ↦ nonneg_of_mem_colStochastic hA, fun j ↦ (sum_col_of_mem_colStochastic hA j).le⟩

/-- Transpose duality: `Aᵀ` is column-substochastic iff `A` is row-substochastic. -/
@[grind =]
theorem isColSubstochastic_transpose_iff {A : Matrix ι ι ℝ} :
    Aᵀ.IsColSubstochastic ↔ A.IsRowSubstochastic := by
  simp only [isColSubstochastic_iff, isRowSubstochastic_iff, transpose_apply]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i j ↦ h1 j i, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun j i ↦ h1 i j, h2⟩⟩

/-- Transpose duality: `Aᵀ` is row-substochastic iff `A` is column-substochastic. -/
@[grind =]
theorem isRowSubstochastic_transpose_iff {A : Matrix ι ι ℝ} :
    Aᵀ.IsRowSubstochastic ↔ A.IsColSubstochastic := by
  simpa only [transpose_transpose] using (isColSubstochastic_transpose_iff (A := Aᵀ)).symm

/-- The transpose of a column-substochastic matrix is row-substochastic. -/
theorem IsColSubstochastic.transpose {A : Matrix ι ι ℝ} (hA : A.IsColSubstochastic) :
    Aᵀ.IsRowSubstochastic := isRowSubstochastic_transpose_iff.mpr hA

/-- The transpose of a row-substochastic matrix is column-substochastic. -/
theorem IsRowSubstochastic.transpose {A : Matrix ι ι ℝ} (hA : A.IsRowSubstochastic) :
    Aᵀ.IsColSubstochastic := isColSubstochastic_transpose_iff.mpr hA

/-- Left multiplication by a column-substochastic matrix does not increase column sums of a
nonnegative matrix. -/
theorem IsColSubstochastic.colSum_mul_le {A B : Matrix ι ι ℝ} (hA : A.IsColSubstochastic)
    (hB : ∀ i j, 0 ≤ B i j) (j : ι) : ∑ i, (A * B) i j ≤ ∑ k, B k j := by
  have h := hA.transpose.rowSum_mul_le (B := Bᵀ) (fun a b ↦ hB b a) j
  simpa only [← transpose_mul, transpose_apply] using h

/-- The product of two column-substochastic matrices is column-substochastic. -/
theorem IsColSubstochastic.mul {A B : Matrix ι ι ℝ} (hA : A.IsColSubstochastic)
    (hB : B.IsColSubstochastic) : (A * B).IsColSubstochastic :=
  isRowSubstochastic_transpose_iff.mp <| by
    rw [transpose_mul]
    exact hB.transpose.mul hA.transpose

/-- Natural-number powers of a column-substochastic matrix are column-substochastic. -/
theorem IsColSubstochastic.pow [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsColSubstochastic) :
    ∀ k : ℕ, (A ^ k).IsColSubstochastic
  | 0 => by simpa only [pow_zero] using isColSubstochastic_one
  | k + 1 => by rw [pow_succ]; exact (hA.pow k).mul hA

/-- Scaling a column-substochastic matrix by `c ∈ [0, 1]` yields a column-substochastic matrix. -/
theorem IsColSubstochastic.smul {A : Matrix ι ι ℝ} (hA : A.IsColSubstochastic) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : (c • A).IsColSubstochastic := by
  refine ⟨fun i j ↦ mul_nonneg hc0 (hA.nonneg i j), fun j ↦ ?_⟩
  simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  calc
    c * ∑ i, A i j ≤ c * 1 := mul_le_mul_of_nonneg_left (hA.colSum_le_one j) hc0
    _ = c := mul_one c
    _ ≤ 1 := hc1

/-- Any principal submatrix of a column-substochastic matrix is column-substochastic. -/
theorem IsColSubstochastic.submatrixClass {A : Matrix ι ι ℝ} (hA : A.IsColSubstochastic)
    (S : Set ι) [Fintype S] : (Matrix.submatrixClass A S).IsColSubstochastic := by
  have hsub : Matrix.submatrixClass Aᵀ S = (Matrix.submatrixClass A S)ᵀ := rfl
  rw [← isRowSubstochastic_transpose_iff, ← hsub]
  exact hA.transpose.submatrixClass S

/-- Column sums of consecutive powers of a column-substochastic matrix are nonincreasing. -/
theorem IsColSubstochastic.colSum_pow_succ_le [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsColSubstochastic) (j : ι) (k : ℕ) :
    ∑ i, (A ^ (k + 1)) i j ≤ ∑ i, (A ^ k) i j := by
  rw [pow_succ']
  exact hA.colSum_mul_le (hA.pow k).nonneg j

/-- For a column-substochastic matrix, each column sum of `A ^ k` is antitone in `k`. -/
theorem IsColSubstochastic.colSum_pow_antitone [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsColSubstochastic) (j : ι) : Antitone (fun k : ℕ ↦ ∑ i, (A ^ k) i j) :=
  antitone_nat_of_succ_le (hA.colSum_pow_succ_le j)

/-- Right multiplication of a column-substochastic matrix by a nonnegative vector yields a
nonnegative vector. -/
theorem IsColSubstochastic.mulVec_nonneg {A : Matrix ι ι ℝ} (hA : A.IsColSubstochastic)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (i : ι) : 0 ≤ (A *ᵥ x) i :=
  Matrix.mulVec_nonneg hA.nonneg hx i

/-- Applying a column-substochastic matrix to a nonnegative vector does not increase its
coordinate sum. -/
theorem IsColSubstochastic.sum_mulVec_le {A : Matrix ι ι ℝ} (hA : A.IsColSubstochastic)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) : ∑ i, (A *ᵥ x) i ≤ ∑ j, x j := by
  calc
    ∑ i, (A *ᵥ x) i = ∑ j, (∑ i, A i j) * x j := by
      simp only [mulVec, dotProduct]
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_mul]
    _ ≤ ∑ j, 1 * x j :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hA.colSum_le_one j) (hx j)
    _ = ∑ j, x j := by simp

/-- Column-substochastic matrices are nonexpansive in `Matrix.l1VecNorm`. -/
theorem IsColSubstochastic.l1VecNorm_mulVec_le {A : Matrix ι ι ℝ} (hA : A.IsColSubstochastic)
    (x : ι → ℝ) : l1VecNorm (A *ᵥ x) ≤ l1VecNorm x := by
  calc
    l1VecNorm (A *ᵥ x) = ∑ i, |∑ j, A i j * x j| := by simp [l1VecNorm_def, mulVec, dotProduct]
    _ ≤ ∑ i, ∑ j, |A i j * x j| := Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, ∑ j, A i j * |x j| := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (hA.nonneg i j)]
    _ = ∑ j, (∑ i, A i j) * |x j| := by
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_mul]
    _ ≤ ∑ j, 1 * |x j| :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hA.colSum_le_one j) (abs_nonneg _)
    _ = l1VecNorm x := by simp [l1VecNorm_def]

/-- Every column-substochastic matrix satisfies `l1OpNorm A ≤ 1`. -/
theorem IsColSubstochastic.l1OpNorm_le_one {A : Matrix ι ι ℝ} (hA : A.IsColSubstochastic) :
    l1OpNorm A ≤ 1 := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [l1OpNorm_def, linftyOpNorm_def]
  · rw [l1OpNorm_eq_sup'_colSum]
    refine Finset.sup'_le _ _ fun j _ ↦ ?_
    calc
      ∑ i, |A i j| = ∑ i, A i j := Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hA.nonneg i j)
      _ ≤ 1 := hA.colSum_le_one j

private lemma l1OpNorm_eq_one_of_isColSubstochastic {A : Matrix ι ι ℝ}
    (hA : A.IsColSubstochastic) (j₀ : ι) (hj₀ : ∑ i, A i j₀ = 1) : l1OpNorm A = 1 := by
  have : Nonempty ι := ⟨j₀⟩
  refine le_antisymm hA.l1OpNorm_le_one ?_
  rw [l1OpNorm_eq_sup'_colSum]
  have hcol : ∑ i, |A i j₀| = 1 := by
    calc
      ∑ i, |A i j₀| = ∑ i, A i j₀ :=
        Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hA.nonneg i j₀)
      _ = 1 := hj₀
  exact hcol.ge.trans (Finset.le_sup' (fun j : ι ↦ ∑ i : ι, |A i j|) (Finset.mem_univ j₀))

/-- Every column-stochastic matrix on a nonempty finite index type satisfies `l1OpNorm A = 1`. -/
theorem l1OpNorm_eq_one_of_mem_colStochastic [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A ∈ colStochastic ℝ ι) : l1OpNorm A = 1 := by
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  exact l1OpNorm_eq_one_of_isColSubstochastic
    (IsColSubstochastic.of_mem_colStochastic hA) j₀ (sum_col_of_mem_colStochastic hA j₀)

/-- A square real matrix `A` is strictly column-substochastic if it is column-substochastic and
at least one column sum is strictly less than `1`. -/
def IsStrictlyColSubstochastic (A : Matrix ι ι ℝ) : Prop :=
  A.IsColSubstochastic ∧ ∃ j, ∑ i, A i j < 1

/-- Definitional characterization of `Matrix.IsStrictlyColSubstochastic`. -/
theorem isStrictlyColSubstochastic_def (A : Matrix ι ι ℝ) :
    A.IsStrictlyColSubstochastic ↔ A.IsColSubstochastic ∧ ∃ j, ∑ i, A i j < 1 := Iff.rfl

/-- Characterization of `Matrix.IsStrictlyColSubstochastic`. -/
theorem isStrictlyColSubstochastic_iff {A : Matrix ι ι ℝ} :
    A.IsStrictlyColSubstochastic ↔ A.IsColSubstochastic ∧ ∃ j, ∑ i, A i j < 1 := Iff.rfl

/-- A strictly column-substochastic matrix is column-substochastic. -/
theorem IsStrictlyColSubstochastic.isColSubstochastic {A : Matrix ι ι ℝ}
    (hA : A.IsStrictlyColSubstochastic) : A.IsColSubstochastic := hA.1

/-- A strictly column-substochastic matrix has at least one column sum strictly less than `1`. -/
theorem IsStrictlyColSubstochastic.exists_colSum_lt_one {A : Matrix ι ι ℝ}
    (hA : A.IsStrictlyColSubstochastic) : ∃ j, ∑ i, A i j < 1 := hA.2

/-- A strictly column-substochastic matrix is not column-stochastic. -/
theorem IsStrictlyColSubstochastic.not_mem_colStochastic [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsStrictlyColSubstochastic) : A ∉ colStochastic ℝ ι := fun hsto ↦
  let ⟨j, hj⟩ := hA.exists_colSum_lt_one
  hj.ne (sum_col_of_mem_colStochastic hsto j)

/-- Transpose duality: `Aᵀ` is strictly column-substochastic iff `A` is strictly
row-substochastic. -/
@[grind =]
theorem isStrictlyColSubstochastic_transpose_iff {A : Matrix ι ι ℝ} :
    Aᵀ.IsStrictlyColSubstochastic ↔ A.IsStrictlyRowSubstochastic := by
  simp only [isStrictlyColSubstochastic_iff, isStrictlyRowSubstochastic_iff,
    isColSubstochastic_transpose_iff, transpose_apply]

/-- Transpose duality: `Aᵀ` is strictly row-substochastic iff `A` is strictly
column-substochastic. -/
@[grind =]
theorem isStrictlyRowSubstochastic_transpose_iff {A : Matrix ι ι ℝ} :
    Aᵀ.IsStrictlyRowSubstochastic ↔ A.IsStrictlyColSubstochastic := by
  simpa only [transpose_transpose] using (isStrictlyColSubstochastic_transpose_iff (A := Aᵀ)).symm

/-- The transpose of a strictly column-substochastic matrix is strictly row-substochastic. -/
theorem IsStrictlyColSubstochastic.transpose {A : Matrix ι ι ℝ}
    (hA : A.IsStrictlyColSubstochastic) : Aᵀ.IsStrictlyRowSubstochastic :=
  isStrictlyRowSubstochastic_transpose_iff.mpr hA

/-- The transpose of a strictly row-substochastic matrix is strictly column-substochastic. -/
theorem IsStrictlyRowSubstochastic.transpose {A : Matrix ι ι ℝ}
    (hA : A.IsStrictlyRowSubstochastic) : Aᵀ.IsStrictlyColSubstochastic :=
  isStrictlyColSubstochastic_transpose_iff.mpr hA

end ColSubstochastic

/-! ### 2. Spectral radius, Seneta's theorem, and damped resolvent Neumann series -/

section SpectralAndResolvent

variable {ι : Type*} [Fintype ι]

/-- Scalar-multiplication homogeneity of the induced `ℓ¹` matrix operator norm:
`l1OpNorm (c • A) = |c| * l1OpNorm A`. -/
theorem l1OpNorm_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℝ) (A : Matrix m n ℝ) :
    l1OpNorm (c • A) = |c| * l1OpNorm A := by
  rcases isEmpty_or_nonempty n with _ | _
  · simp [l1OpNorm_def, linftyOpNorm_def]
  · rw [l1OpNorm_eq_sup'_colSum, l1OpNorm_eq_sup'_colSum]
    have hcol : ∀ j : n, ∑ i : m, |(c • A) i j| = |c| * ∑ i : m, |A i j| := fun j ↦ by
      simp [Matrix.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun j _ ↦ ?_
      rw [hcol j]
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun k : n ↦ ∑ i : m, |A i k|) (Finset.mem_univ j)) (abs_nonneg c)
    · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun j : n ↦ ∑ i : m, |A i j|)
      rw [hj₀, ← hcol j₀]
      exact Finset.le_sup' (fun k : n ↦ ∑ i : m, |(c • A) i k|) (Finset.mem_univ j₀)

/-- Every column-substochastic matrix has Perron root at most `1`. -/
theorem perronRoot_le_one_of_isColSubstochastic {A : Matrix ι ι ℝ} (hA : A.IsColSubstochastic) :
    perronRoot A ≤ 1 :=
  (perronRoot_le_l1OpNorm A).trans hA.l1OpNorm_le_one

/-- Every column-stochastic matrix on a nonempty finite index type has Perron root `1`. -/
theorem perronRoot_eq_one_of_mem_colStochastic [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A ∈ colStochastic ℝ ι) : perronRoot A = 1 := by
  rw [← perronRoot_transpose]
  exact perronRoot_eq_one_of_mem_rowStochastic
    (transpose_mem_rowStochastic_iff_mem_colStochastic.mpr hA)

/-- Every diagonal entry of a nonnegative matrix bounds its Perron root from below:
`A i i ≤ perronRoot A`. -/
theorem diag_le_perronRoot {A : Matrix ι ι ℝ} (hA : ∀ a b, 0 ≤ A a b) (i : ι) :
    A i i ≤ perronRoot A := by
  classical
  have : Nonempty ({i} : Set ι) := ⟨⟨i, rfl⟩⟩
  have huniv : (Finset.univ : Finset ({i} : Set ι)) = {⟨i, rfl⟩} := by
    ext b
    simp [Subtype.ext_iff]
  have hnnJ : ∀ a b : ({i} : Set ι), 0 ≤ submatrixClass A ({i} : Set ι) a b :=
    fun a b ↦ hA a.val b.val
  have hle : A i i ≤ perronRoot (submatrixClass A ({i} : Set ι)) := by
    refine le_perronRoot_of_le_rowSum hnnJ (hA i i) fun a ↦ ?_
    simp only [huniv, Finset.sum_singleton, submatrixClass_apply]
    rw [a.property]
  exact hle.trans (perronRoot_submatrixClass_le hA ({i} : Set ι))

/-- For a column-substochastic matrix `A` and `0 ≤ c`, `l1OpNorm (c • A) ≤ c`. -/
theorem l1OpNorm_smul_le_of_isColSubstochastic {A : Matrix ι ι ℝ} (hA : A.IsColSubstochastic)
    {c : ℝ} (hc0 : 0 ≤ c) : l1OpNorm (c • A) ≤ c := by
  rw [l1OpNorm_smul, abs_of_nonneg hc0]
  calc
    c * l1OpNorm A ≤ c * 1 := mul_le_mul_of_nonneg_left hA.l1OpNorm_le_one hc0
    _ = c := mul_one c

/-- For any column-substochastic matrix `A` and damping factor `c ∈ [0, 1)`,
`perronRoot (c • A) < 1`. -/
theorem perronRoot_smul_lt_one_of_isColSubstochastic {A : Matrix ι ι ℝ}
    (hA : A.IsColSubstochastic) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    perronRoot (c • A) < 1 :=
  (perronRoot_le_l1OpNorm (c • A)).trans_lt
    ((l1OpNorm_smul_le_of_isColSubstochastic hA hc0).trans_lt hc1)

/-- For any column-stochastic matrix `P` and damping factor `c ∈ [0, 1)`,
`perronRoot (c • P) < 1`. -/
theorem perronRoot_lt_one_of_mem_colStochastic_smul [DecidableEq ι] {P : Matrix ι ι ℝ}
    (hP : P ∈ colStochastic ℝ ι) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    perronRoot (c • P) < 1 :=
  perronRoot_smul_lt_one_of_isColSubstochastic
    (IsColSubstochastic.of_mem_colStochastic hP) hc0 hc1

/-- **Column-Seneta theorem**: if `A` is column-substochastic and every column has some positive
power with column sum strictly less than `1`, then `perronRoot A < 1`. -/
theorem perronRoot_lt_one_of_forall_exists_pow_colSum_lt_one [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsColSubstochastic) (h : ∀ j : ι, ∃ p : ℕ, 0 < p ∧ ∑ i, (A ^ p) i j < 1) :
    perronRoot A < 1 := by
  rw [← perronRoot_transpose]
  refine perronRoot_lt_one_of_forall_exists_pow_rowSum_lt_one hA.transpose fun j ↦ ?_
  obtain ⟨p, hp_pos, hp_lt⟩ := h j
  refine ⟨p, hp_pos, ?_⟩
  simpa only [← transpose_pow, transpose_apply] using hp_lt

section DampedResolvent

variable [DecidableEq ι]

/-- For a column-substochastic matrix `A` and `c ∈ [0, 1)`, `(c • A) ^ r → 0` as `r → ∞`. -/
theorem tendsto_pow_smul_atTop_zero_of_isColSubstochastic {A : Matrix ι ι ℝ}
    (hA : A.IsColSubstochastic) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    Tendsto (fun r : ℕ ↦ (c • A) ^ r) atTop (𝓝 0) :=
  tendsto_pow_atTop_zero_of_perronRoot_lt_one
    (perronRoot_smul_lt_one_of_isColSubstochastic hA hc0 hc1)

/-- For a column-substochastic matrix `A` and `c ∈ [0, 1)`, `1 - c • A` is a unit. -/
theorem isUnit_one_sub_smul_of_isColSubstochastic {A : Matrix ι ι ℝ}
    (hA : A.IsColSubstochastic) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    IsUnit ((1 : Matrix ι ι ℝ) - c • A) :=
  isUnit_one_sub_of_perronRoot_lt_one (perronRoot_smul_lt_one_of_isColSubstochastic hA hc0 hc1)

/-- **Damped Neumann series**: for a column-substochastic matrix `A` and `c ∈ [0, 1)`, the
geometric matrix series `∑' r, (c • A) ^ r` converges to `(1 - c • A)⁻¹`. -/
theorem hasSum_pow_smul_inv_one_sub_smul_of_isColSubstochastic {A : Matrix ι ι ℝ}
    (hA : A.IsColSubstochastic) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    HasSum (fun r : ℕ ↦ (c • A) ^ r) ((1 : Matrix ι ι ℝ) - c • A)⁻¹ :=
  hasSum_pow_inv_one_sub_of_perronRoot_lt_one
    (perronRoot_smul_lt_one_of_isColSubstochastic hA hc0 hc1)

/-- Explicit `tsum` formula `((1 : Matrix ι ι ℝ) - c • A)⁻¹ = ∑' r : ℕ, (c • A) ^ r`. -/
theorem inv_one_sub_smul_eq_tsum_of_isColSubstochastic {A : Matrix ι ι ℝ}
    (hA : A.IsColSubstochastic) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ((1 : Matrix ι ι ℝ) - c • A)⁻¹ = ∑' r : ℕ, (c • A) ^ r :=
  (hasSum_pow_smul_inv_one_sub_smul_of_isColSubstochastic hA hc0 hc1).tsum_eq.symm

/-- For a column-substochastic matrix `A` and `c ∈ [0, 1)`, `(1 - c • A)⁻¹` is entrywise
nonnegative. -/
theorem inv_one_sub_smul_nonneg_of_isColSubstochastic {A : Matrix ι ι ℝ}
    (hA : A.IsColSubstochastic) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (i j : ι) :
    0 ≤ ((1 : Matrix ι ι ℝ) - c • A)⁻¹ i j :=
  inv_one_sub_nonneg_of_perronRoot_lt_one
    (fun a b ↦ mul_nonneg hc0 (hA.nonneg a b))
    (perronRoot_smul_lt_one_of_isColSubstochastic hA hc0 hc1) i j

/-- Entrywise Neumann series expansion of `((1 : Matrix ι ι ℝ) - c • A)⁻¹ i j`. -/
theorem hasSum_pow_smul_inv_one_sub_smul_apply {A : Matrix ι ι ℝ}
    (hA : A.IsColSubstochastic) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (i j : ι) :
    HasSum (fun r : ℕ ↦ ((c • A) ^ r) i j) (((1 : Matrix ι ι ℝ) - c • A)⁻¹ i j) :=
  Pi.hasSum.mp (Pi.hasSum.mp
    (hasSum_pow_smul_inv_one_sub_smul_of_isColSubstochastic hA hc0 hc1) i) j

/-- Scalar-factored entrywise Neumann series expansion `HasSum (fun r ↦ c ^ r * (A ^ r) i j)`
for `((1 : Matrix ι ι ℝ) - c • A)⁻¹ i j`. -/
theorem hasSum_smul_pow_inv_one_sub_smul_apply {A : Matrix ι ι ℝ}
    (hA : A.IsColSubstochastic) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (i j : ι) :
    HasSum (fun r : ℕ ↦ c ^ r * (A ^ r) i j) (((1 : Matrix ι ι ℝ) - c • A)⁻¹ i j) := by
  simpa only [smul_pow, Matrix.smul_apply, smul_eq_mul] using
    hasSum_pow_smul_inv_one_sub_smul_apply hA hc0 hc1 i j

/-- Matrix-vector Neumann series expansion `HasSum (fun r ↦ (c • A) ^ r *ᵥ p)` for
`((1 : Matrix ι ι ℝ) - c • A)⁻¹ *ᵥ p`. -/
theorem hasSum_pow_smul_inv_one_sub_smul_mulVec {A : Matrix ι ι ℝ}
    (hA : A.IsColSubstochastic) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (p : ι → ℝ) :
    HasSum (fun r : ℕ ↦ (c • A) ^ r *ᵥ p) (((1 : Matrix ι ι ℝ) - c • A)⁻¹ *ᵥ p) := by
  refine Pi.hasSum.mpr fun i ↦ ?_
  simp only [mulVec, dotProduct]
  exact hasSum_sum fun j _ ↦
    (hasSum_pow_smul_inv_one_sub_smul_apply hA hc0 hc1 i j).mul_right (p j)

/-- Explicit `tsum` formula for `((1 : Matrix ι ι ℝ) - c • A)⁻¹ *ᵥ p`. -/
theorem inv_one_sub_smul_mulVec_eq_tsum_of_isColSubstochastic {A : Matrix ι ι ℝ}
    (hA : A.IsColSubstochastic) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (p : ι → ℝ) :
    ((1 : Matrix ι ι ℝ) - c • A)⁻¹ *ᵥ p = ∑' r : ℕ, (c • A) ^ r *ᵥ p :=
  (hasSum_pow_smul_inv_one_sub_smul_mulVec hA hc0 hc1 p).tsum_eq.symm

/-- Multiplying `(1 - c • A)⁻¹` by a nonnegative vector preserves entrywise nonnegativity. -/
theorem inv_one_sub_smul_mulVec_nonneg_of_isColSubstochastic {A : Matrix ι ι ℝ}
    (hA : A.IsColSubstochastic) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (i : ι) :
    0 ≤ (((1 : Matrix ι ι ℝ) - c • A)⁻¹ *ᵥ p) i :=
  Matrix.mulVec_nonneg (inv_one_sub_smul_nonneg_of_isColSubstochastic hA hc0 hc1) hp i

/-- Exact solution characterization of the damped linear system `(1 - c • P) *ᵥ x = b` for
column-substochastic `P` and `c ∈ [0, 1)`. -/
theorem one_sub_smul_mulVec_eq_iff_of_isColSubstochastic {P : Matrix ι ι ℝ}
    (hP : P.IsColSubstochastic) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (x b : ι → ℝ) :
    ((1 : Matrix ι ι ℝ) - c • P) *ᵥ x = b ↔ x = ((1 : Matrix ι ι ℝ) - c • P)⁻¹ *ᵥ b := by
  set M : Matrix ι ι ℝ := 1 - c • P
  have hdet : IsUnit M.det :=
    M.isUnit_iff_isUnit_det.mp (isUnit_one_sub_smul_of_isColSubstochastic hP hc0 hc1)
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hmul := congr_arg (M⁻¹ *ᵥ ·) hx
    rwa [mulVec_mulVec, nonsing_inv_mul M hdet, one_mulVec] at hmul
  · rw [hx, mulVec_mulVec, mul_nonsing_inv M hdet, one_mulVec]

/-- Any solution to `(1 - c • P) *ᵥ x = b` equals `(1 - c • P)⁻¹ *ᵥ b`. -/
theorem eq_inv_one_sub_smul_mulVec_of_isColSubstochastic {P : Matrix ι ι ℝ}
    (hP : P.IsColSubstochastic) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) {x b : ι → ℝ}
    (hx : ((1 : Matrix ι ι ℝ) - c • P) *ᵥ x = b) :
    x = ((1 : Matrix ι ι ℝ) - c • P)⁻¹ *ᵥ b :=
  (one_sub_smul_mulVec_eq_iff_of_isColSubstochastic hP hc0 hc1 x b).mp hx

/-- Any solution to `(1 - c • P) *ᵥ x = b` equals the Neumann series `∑' r, (c • P) ^ r *ᵥ b`. -/
theorem eq_tsum_pow_smul_mulVec_of_isColSubstochastic {P : Matrix ι ι ℝ}
    (hP : P.IsColSubstochastic) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) {x b : ι → ℝ}
    (hx : ((1 : Matrix ι ι ℝ) - c • P) *ᵥ x = b) :
    x = ∑' r : ℕ, (c • P) ^ r *ᵥ b :=
  (eq_inv_one_sub_smul_mulVec_of_isColSubstochastic hP hc0 hc1 hx).trans
    (inv_one_sub_smul_mulVec_eq_tsum_of_isColSubstochastic hP hc0 hc1 b)

/-- Existence and uniqueness of solutions to `(1 - c • P) *ᵥ x = b` for column-substochastic `P`
and `c ∈ [0, 1)`. -/
theorem existsUnique_one_sub_smul_mulVec_eq_of_isColSubstochastic {P : Matrix ι ι ℝ}
    (hP : P.IsColSubstochastic) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (b : ι → ℝ) :
    ∃! x : ι → ℝ, ((1 : Matrix ι ι ℝ) - c • P) *ᵥ x = b :=
  ⟨((1 : Matrix ι ι ℝ) - c • P)⁻¹ *ᵥ b,
    (one_sub_smul_mulVec_eq_iff_of_isColSubstochastic hP hc0 hc1 _ b).mpr rfl,
    fun _ hx ↦ eq_inv_one_sub_smul_mulVec_of_isColSubstochastic hP hc0 hc1 hx⟩

/-- Fixed-point form of the damped equation: `x = c • (P *ᵥ x) + b` implies
`x = (1 - c • P)⁻¹ *ᵥ b`. -/
theorem eq_inv_one_sub_smul_mulVec_of_eq_smul_mulVec_add {P : Matrix ι ι ℝ}
    (hP : P.IsColSubstochastic) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) {x b : ι → ℝ}
    (hx : x = c • (P *ᵥ x) + b) :
    x = ((1 : Matrix ι ι ℝ) - c • P)⁻¹ *ᵥ b := by
  apply eq_inv_one_sub_smul_mulVec_of_isColSubstochastic hP hc0 hc1
  rw [sub_mulVec, one_mulVec, smul_mulVec]
  exact sub_eq_of_eq_add (hx.trans (add_comm _ _))

/-- Fixed-point Neumann series: `x = c • (P *ᵥ x) + b` implies
`x = ∑' r, (c • P) ^ r *ᵥ b`. -/
theorem eq_tsum_pow_smul_mulVec_of_eq_smul_mulVec_add {P : Matrix ι ι ℝ}
    (hP : P.IsColSubstochastic) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) {x b : ι → ℝ}
    (hx : x = c • (P *ᵥ x) + b) :
    x = ∑' r : ℕ, (c • P) ^ r *ᵥ b :=
  (eq_inv_one_sub_smul_mulVec_of_eq_smul_mulVec_add hP hc0 hc1 hx).trans
    (inv_one_sub_smul_mulVec_eq_tsum_of_isColSubstochastic hP hc0 hc1 b)

/-- Sharpness at `c = 1`: for every nonempty index type `ι` and every `P ∈ colStochastic ℝ ι`,
`1 - P` is never a unit. -/
theorem not_isUnit_one_sub_of_mem_colStochastic [Nonempty ι] {P : Matrix ι ι ℝ}
    (hP : P ∈ colStochastic ℝ ι) : ¬ IsUnit ((1 : Matrix ι ι ℝ) - P) := by
  intro hu
  have hdet : IsUnit ((1 : Matrix ι ι ℝ) - P).det :=
    ((1 : Matrix ι ι ℝ) - P).isUnit_iff_isUnit_det.mp hu
  have hvec : (1 : ι → ℝ) ᵥ* ((1 : Matrix ι ι ℝ) - P) = 0 := by
    rw [vecMul_sub, vecMul_one, one_vecMul_of_mem_colStochastic hP, sub_self]
  have h1 : (1 : ι → ℝ) = 0 := by
    have hmul := congr_arg (· ᵥ* ((1 : Matrix ι ι ℝ) - P)⁻¹) hvec
    rwa [vecMul_vecMul, mul_nonsing_inv _ hdet, vecMul_one, zero_vecMul] at hmul
  exact one_ne_zero (congr_fun h1 (Classical.arbitrary ι))

end DampedResolvent

end SpectralAndResolvent

/-! ### 3. Damped PageRank Google matrix and eigenvector bridge -/

section DampedPageRank

variable {ι : Type*} [Fintype ι]

/-- Damped PageRank Google matrix with dangling-node stochastic completion:
`c • P + vecMulVec v (1 - c • (1 ᵥ* P))`. -/
@[expose] noncomputable def dampedGoogleMatrix (c : ℝ) (v : ι → ℝ) (P : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  c • P + vecMulVec v (1 - c • (1 ᵥ* P))

/-- Definitional formula for `Matrix.dampedGoogleMatrix`. -/
theorem dampedGoogleMatrix_def (c : ℝ) (v : ι → ℝ) (P : Matrix ι ι ℝ) :
    dampedGoogleMatrix c v P = c • P + vecMulVec v (1 - c • (1 ᵥ* P)) := rfl

/-- Entrywise evaluation of `Matrix.dampedGoogleMatrix`. -/
@[simp, grind =]
theorem dampedGoogleMatrix_apply (c : ℝ) (v : ι → ℝ) (P : Matrix ι ι ℝ) (i j : ι) :
    dampedGoogleMatrix c v P i j = c * P i j + v i * (1 - c * ∑ k, P k j) := by
  rw [dampedGoogleMatrix_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    vecMulVec_apply, Pi.sub_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul, vecMul, dotProduct]
  simp only [Pi.one_apply, one_mul]

/-- When `P ∈ colStochastic ℝ ι`, `dampedGoogleMatrix c v P` reduces to
`c • P + (1 - c) • vecMulVec v 1`. -/
theorem dampedGoogleMatrix_eq_of_mem_colStochastic [DecidableEq ι] (c : ℝ) (v : ι → ℝ)
    {P : Matrix ι ι ℝ} (hP : P ∈ colStochastic ℝ ι) :
    dampedGoogleMatrix c v P = c • P + (1 - c) • vecMulVec v 1 := by
  ext i j
  simp only [dampedGoogleMatrix_apply, sum_col_of_mem_colStochastic hP j, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Pi.one_apply, mul_one]
  ring

/-- The damped Google matrix `dampedGoogleMatrix c v P` is column-stochastic whenever `P` is
column-substochastic, `c ∈ [0, 1]`, and `v` is a probability vector (`0 ≤ v` and `∑ i, v i = 1`).
-/
theorem dampedGoogleMatrix_mem_colStochastic [DecidableEq ι] {P : Matrix ι ι ℝ}
    (hP : P.IsColSubstochastic) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {v : ι → ℝ} (hv_nn : ∀ i, 0 ≤ v i) (hv_sum : ∑ i, v i = 1) :
    dampedGoogleMatrix c v P ∈ colStochastic ℝ ι := by
  rw [mem_colStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
  · rw [dampedGoogleMatrix_apply]
    have hcol_le : c * ∑ k, P k j ≤ 1 :=
      (mul_le_mul_of_nonneg_left (hP.colSum_le_one j) hc0).trans (by linarith)
    exact add_nonneg (mul_nonneg hc0 (hP.nonneg i j))
      (mul_nonneg (hv_nn i) (sub_nonneg.mpr hcol_le))
  · simp only [dampedGoogleMatrix_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hv_sum, one_mul]
    ring

/-- Action of `dampedGoogleMatrix c v P` on a column vector `x`. -/
theorem dampedGoogleMatrix_mulVec (c : ℝ) (v : ι → ℝ) (P : Matrix ι ι ℝ) (x : ι → ℝ) :
    dampedGoogleMatrix c v P *ᵥ x =
      c • (P *ᵥ x) + ((1 - c • (1 ᵥ* P)) ⬝ᵥ x) • v := by
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
  calc
    ∑ j, dampedGoogleMatrix c v P i j * x j
        = ∑ j, (c * P i j + v i * (1 - c * ∑ k, P k j)) * x j :=
          Finset.sum_congr rfl fun j _ ↦ by rw [dampedGoogleMatrix_apply]
    _ = ∑ j, (c * (P i j * x j) + (1 - c * ∑ k, P k j) * x j * v i) :=
          Finset.sum_congr rfl fun j _ ↦ by ring
    _ = c * ∑ j, P i j * x j + (∑ j, (1 - c * ∑ k, P k j) * x j) * v i := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    _ = c * ∑ j, P i j * x j + (∑ j, (1 - c • (1 ᵥ* P)) j * x j) * v i :=
          congrArg (fun s ↦ c * ∑ j, P i j * x j + s * v i)
            (Finset.sum_congr rfl fun j _ ↦ by simp [vecMul, dotProduct])

/-- A probability vector `x : ι → ℝ` (`0 ≤ x` and `∑ i, x i = 1`) is a damped PageRank
eigenvector for `(c, v, P)` if it satisfies `dampedGoogleMatrix c v P *ᵥ x = x`. -/
def IsDampedPageRankEigen (c : ℝ) (v : ι → ℝ) (P : Matrix ι ι ℝ) (x : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ dampedGoogleMatrix c v P *ᵥ x = x

/-- Definitional characterization of `Matrix.IsDampedPageRankEigen`. -/
theorem isDampedPageRankEigen_def (c : ℝ) (v : ι → ℝ) (P : Matrix ι ι ℝ) (x : ι → ℝ) :
    IsDampedPageRankEigen c v P x ↔
      (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ dampedGoogleMatrix c v P *ᵥ x = x := Iff.rfl

/-- Characterization of `Matrix.IsDampedPageRankEigen`. -/
theorem isDampedPageRankEigen_iff {c : ℝ} {v : ι → ℝ} {P : Matrix ι ι ℝ} {x : ι → ℝ} :
    IsDampedPageRankEigen c v P x ↔
      (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ dampedGoogleMatrix c v P *ᵥ x = x := Iff.rfl

/-- Every coordinate of a damped PageRank eigenvector is nonnegative. -/
theorem IsDampedPageRankEigen.nonneg {c : ℝ} {v : ι → ℝ} {P : Matrix ι ι ℝ} {x : ι → ℝ}
    (hx : IsDampedPageRankEigen c v P x) (i : ι) : 0 ≤ x i := hx.1 i

/-- The coordinates of a damped PageRank eigenvector sum to `1`. -/
theorem IsDampedPageRankEigen.sum_eq_one {c : ℝ} {v : ι → ℝ} {P : Matrix ι ι ℝ} {x : ι → ℝ}
    (hx : IsDampedPageRankEigen c v P x) : ∑ i, x i = 1 := hx.2.1

/-- A damped PageRank eigenvector is fixed by `dampedGoogleMatrix c v P`. -/
theorem IsDampedPageRankEigen.mulVec_eq {c : ℝ} {v : ι → ℝ} {P : Matrix ι ι ℝ} {x : ι → ℝ}
    (hx : IsDampedPageRankEigen c v P x) : dampedGoogleMatrix c v P *ᵥ x = x := hx.2.2

/-- Exact resolvent characterization of `Matrix.IsDampedPageRankEigen` for column-substochastic
`P`, damping factor `c ∈ [0, 1)`, and probability teleportation vector `v`: `x` is a damped
PageRank eigenvector iff `x` is the `ℓ¹`-normalized resolvent solution `(∑ y)⁻¹ • y` where
`y = (1 - c • P)⁻¹ *ᵥ v`. -/
theorem isDampedPageRankEigen_iff_eq_normalized_resolvent [DecidableEq ι] {P : Matrix ι ι ℝ}
    (hP : P.IsColSubstochastic) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    {v : ι → ℝ} (hv_nn : ∀ i, 0 ≤ v i) (hv_sum : ∑ i, v i = 1) (x : ι → ℝ) :
    IsDampedPageRankEigen c v P x ↔
      x = (∑ i, (((1 : Matrix ι ι ℝ) - c • P)⁻¹ *ᵥ v) i)⁻¹ •
        (((1 : Matrix ι ι ℝ) - c • P)⁻¹ *ᵥ v) := by
  -- Step 1: Establish nonnegativity, positive coordinate sum, and fixed-point property of
  -- the unnormalized resolvent solution `y = (1 - c • P)⁻¹ *ᵥ v`.
  let y : ι → ℝ := ((1 : Matrix ι ι ℝ) - c • P)⁻¹ *ᵥ v
  have hy_eq : ((1 : Matrix ι ι ℝ) - c • P) *ᵥ y = v :=
    (one_sub_smul_mulVec_eq_iff_of_isColSubstochastic hP hc0 hc1 y v).mpr rfl
  have hy_fix : y = c • (P *ᵥ y) + v := by
    rw [sub_mulVec, one_mulVec, smul_mulVec] at hy_eq
    exact (eq_add_of_sub_eq hy_eq).trans (add_comm _ _)
  have hy_nn : ∀ i, 0 ≤ y i :=
    inv_one_sub_smul_mulVec_nonneg_of_isColSubstochastic hP hc0 hc1 hv_nn
  have hy_sum_pos : 0 < ∑ i, y i := by
    have hsum : ∑ i, y i = c * ∑ i, (P *ᵥ y) i + ∑ i, v i := by
      conv_lhs => rw [hy_fix]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    have hPy_nn : 0 ≤ ∑ i, (P *ᵥ y) i :=
      Finset.sum_nonneg fun i _ ↦ hP.mulVec_nonneg hy_nn i
    linarith [mul_nonneg hc0 hPy_nn]
  have hy_dot : (1 - c • (1 ᵥ* P)) ⬝ᵥ y = 1 := by
    calc
      (1 - c • (1 ᵥ* P)) ⬝ᵥ y = (1 : ι → ℝ) ⬝ᵥ y - c * ((1 ᵥ* P) ⬝ᵥ y) := by
        rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
      _ = (1 : ι → ℝ) ⬝ᵥ y - c * ((1 : ι → ℝ) ⬝ᵥ (P *ᵥ y)) := by
        rw [dotProduct_mulVec (1 : ι → ℝ) P y]
      _ = (1 : ι → ℝ) ⬝ᵥ (y - c • (P *ᵥ y)) := by
        rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
      _ = (1 : ι → ℝ) ⬝ᵥ (((1 : Matrix ι ι ℝ) - c • P) *ᵥ y) := by
        rw [sub_mulVec, one_mulVec, smul_mulVec]
      _ = (1 : ι → ℝ) ⬝ᵥ v := by rw [hy_eq]
      _ = 1 := by simpa [dotProduct] using hv_sum
  have hy_eig : dampedGoogleMatrix c v P *ᵥ y = y := by
    rw [dampedGoogleMatrix_mulVec, hy_dot, one_smul]
    exact hy_fix.symm
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · -- Step 2: Any probability fixed point `x` of `dampedGoogleMatrix c v P` solves
    -- `(1 - c • P) *ᵥ x = κ • v` and hence normalizes to `(∑ i, y i)⁻¹ • y`.
    have hx_sys : ((1 : Matrix ι ι ℝ) - c • P) *ᵥ x =
        ((1 - c • (1 ᵥ* P)) ⬝ᵥ x) • v := by
      have hmul := hx.mulVec_eq
      rw [dampedGoogleMatrix_mulVec] at hmul
      rw [sub_mulVec, one_mulVec, smul_mulVec]
      exact sub_eq_of_eq_add (hmul.symm.trans (add_comm _ _))
    have hx_y : x = ((1 - c • (1 ᵥ* P)) ⬝ᵥ x) • y := by
      have hsol := eq_inv_one_sub_smul_mulVec_of_isColSubstochastic hP hc0 hc1 hx_sys
      simpa only [mulVec_smul] using hsol
    have hkappa : ((1 - c • (1 ᵥ* P)) ⬝ᵥ x) * (∑ i, y i) = 1 := by
      calc
        ((1 - c • (1 ᵥ* P)) ⬝ᵥ x) * (∑ i, y i) =
            ∑ i, (((1 - c • (1 ᵥ* P)) ⬝ᵥ x) • y) i := by
          simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        _ = ∑ i, x i := by rw [← hx_y]
        _ = 1 := hx.sum_eq_one
    have hkappa_eq : (1 - c • (1 ᵥ* P)) ⬝ᵥ x = (∑ i, y i)⁻¹ :=
      eq_inv_of_mul_eq_one_left hkappa
    rwa [hkappa_eq] at hx_y
  · -- Step 3: Conversely, `(∑ i, y i)⁻¹ • y` is a nonnegative probability fixed point.
    rw [hx]
    refine ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hy_sum_pos.le) (hy_nn i), ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact inv_mul_cancel₀ hy_sum_pos.ne'
    · rw [mulVec_smul, hy_eig]

/-- Existence and uniqueness of the damped PageRank eigenvector for any column-substochastic
matrix `P`, damping factor `c ∈ [0, 1)`, and probability vector `v`. -/
theorem existsUnique_isDampedPageRankEigen {P : Matrix ι ι ℝ}
    (hP : P.IsColSubstochastic) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    {v : ι → ℝ} (hv_nn : ∀ i, 0 ≤ v i) (hv_sum : ∑ i, v i = 1) :
    ∃! x : ι → ℝ, IsDampedPageRankEigen c v P x := by
  classical
  exact ⟨(∑ i, (((1 : Matrix ι ι ℝ) - c • P)⁻¹ *ᵥ v) i)⁻¹ •
      (((1 : Matrix ι ι ℝ) - c • P)⁻¹ *ᵥ v),
    (isDampedPageRankEigen_iff_eq_normalized_resolvent hP hc0 hc1 hv_nn hv_sum _).mpr rfl,
    fun x hx ↦
      (isDampedPageRankEigen_iff_eq_normalized_resolvent hP hc0 hc1 hv_nn hv_sum x).mp hx⟩

/-- For a column-stochastic matrix `P` and `c ∈ [0, 1)`, the coordinate sum of
`(1 - c • P)⁻¹ *ᵥ v` equals `(1 - c)⁻¹ * ∑ i, v i`. -/
theorem sum_inv_one_sub_smul_mulVec_of_mem_colStochastic [DecidableEq ι] {P : Matrix ι ι ℝ}
    (hP : P ∈ colStochastic ℝ ι) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (v : ι → ℝ) :
    ∑ i, (((1 : Matrix ι ι ℝ) - c • P)⁻¹ *ᵥ v) i = (1 - c)⁻¹ * ∑ i, v i := by
  let y : ι → ℝ := ((1 : Matrix ι ι ℝ) - c • P)⁻¹ *ᵥ v
  have hy_eq : ((1 : Matrix ι ι ℝ) - c • P) *ᵥ y = v :=
    (one_sub_smul_mulVec_eq_iff_of_isColSubstochastic
      (IsColSubstochastic.of_mem_colStochastic hP) hc0 hc1 y v).mpr rfl
  have hsum_eq : (1 - c) * ∑ i, y i = ∑ i, v i := by
    have h1 : ∑ i, (((1 : Matrix ι ι ℝ) - c • P) *ᵥ y) i = ∑ i, v i :=
      Finset.sum_congr rfl fun i _ ↦ congrFun hy_eq i
    simp only [sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum, sum_mulVec_of_mem_colStochastic hP] at h1
    linarith
  have hne : 1 - c ≠ 0 := sub_ne_zero.mpr hc1.ne'
  exact (eq_inv_mul_iff_mul_eq₀ hne).mpr hsum_eq

/-- For a column-stochastic matrix `P`, `c ∈ [0, 1)`, and probability vector `v`, the damped
PageRank eigenvector simplifies to `(1 - c) • ((1 - c • P)⁻¹ *ᵥ v)`. -/
theorem isDampedPageRankEigen_iff_eq_smul_resolvent_of_mem_colStochastic [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P ∈ colStochastic ℝ ι) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    {v : ι → ℝ} (hv_nn : ∀ i, 0 ≤ v i) (hv_sum : ∑ i, v i = 1) (x : ι → ℝ) :
    IsDampedPageRankEigen c v P x ↔ x = (1 - c) • (((1 : Matrix ι ι ℝ) - c • P)⁻¹ *ᵥ v) := by
  rw [isDampedPageRankEigen_iff_eq_normalized_resolvent
    (IsColSubstochastic.of_mem_colStochastic hP) hc0 hc1 hv_nn hv_sum x,
    sum_inv_one_sub_smul_mulVec_of_mem_colStochastic hP hc0 hc1 v, hv_sum, mul_one, inv_inv]

end DampedPageRank

/-! ### 4. Concrete `Fin 2` witnesses and sharpness -/

section Witnesses

/-- Strictly column-substochastic `2 × 2` matrix with a pure dangling column:
`[[0, 0], [1, 0]]`. -/
@[expose] noncomputable def finTwoDanglingColSubstochastic : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(0 : ℝ), 0], ![1, 0]]

/-- Definitional formula for `Matrix.finTwoDanglingColSubstochastic`. -/
theorem finTwoDanglingColSubstochastic_def :
    finTwoDanglingColSubstochastic = Matrix.of ![![(0 : ℝ), 0], ![1, 0]] := rfl

/-- Entrywise evaluation of `Matrix.finTwoDanglingColSubstochastic`. -/
@[simp, grind =]
theorem finTwoDanglingColSubstochastic_apply (i j : Fin 2) :
    finTwoDanglingColSubstochastic i j = ![![(0 : ℝ), 0], ![1, 0]] i j := rfl

/-- Complete witness properties for `Matrix.finTwoDanglingColSubstochastic`: strictly
column-substochastic, not column-stochastic, `l1OpNorm = 1`, `perronRoot = 0`, explicit damped
resolvent `((1 - (1/2) • P)⁻¹ = [[1, 0], [1/2, 1]])`, and explicit PageRank eigenvector
`![2/5, 3/5]` for damping `c = 1/2` and uniform teleportation `![1/2, 1/2]`. -/
theorem finTwoDanglingColSubstochastic_properties :
    finTwoDanglingColSubstochastic.IsStrictlyColSubstochastic ∧
      finTwoDanglingColSubstochastic ∉ colStochastic ℝ (Fin 2) ∧
      l1OpNorm finTwoDanglingColSubstochastic = 1 ∧
      perronRoot finTwoDanglingColSubstochastic = 0 ∧
      IsUnit ((1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 / 2 : ℝ) • finTwoDanglingColSubstochastic) ∧
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 / 2 : ℝ) • finTwoDanglingColSubstochastic)⁻¹ =
        Matrix.of ![![(1 : ℝ), 0], ![1 / 2, 1]] ∧
      IsDampedPageRankEigen (1 / 2) ![(1 / 2 : ℝ), 1 / 2] finTwoDanglingColSubstochastic
        ![(2 / 5 : ℝ), 3 / 5] := by
  have hcol : finTwoDanglingColSubstochastic.IsColSubstochastic := by
    refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [finTwoDanglingColSubstochastic_apply]
    · fin_cases j <;> norm_num [finTwoDanglingColSubstochastic_apply, Fin.sum_univ_two]
  have hstrict : finTwoDanglingColSubstochastic.IsStrictlyColSubstochastic :=
    ⟨hcol, 1, by norm_num [finTwoDanglingColSubstochastic_apply, Fin.sum_univ_two]⟩
  have hl1 : l1OpNorm finTwoDanglingColSubstochastic = 1 :=
    l1OpNorm_eq_one_of_isColSubstochastic hcol 0 (by
      norm_num [finTwoDanglingColSubstochastic_apply, Fin.sum_univ_two])
  have hρ : perronRoot finTwoDanglingColSubstochastic = 0 := by
    rw [← perronRoot_transpose]
    have hT : finTwoDanglingColSubstochasticᵀ = Matrix.of ![![(0 : ℝ), 1], ![0, 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [finTwoDanglingColSubstochastic_apply]
    rw [hT]; exact perronRoot_fin_two_nilpotent
  have hinv :
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 / 2 : ℝ) • finTwoDanglingColSubstochastic)⁻¹ =
        Matrix.of ![![(1 : ℝ), 0], ![1 / 2, 1]] := Matrix.inv_eq_right_inv <| by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [finTwoDanglingColSubstochastic_apply, Matrix.mul_apply, Fin.sum_univ_two]
  have heig : IsDampedPageRankEigen (1 / 2) ![(1 / 2 : ℝ), 1 / 2]
      finTwoDanglingColSubstochastic ![(2 / 5 : ℝ), 3 / 5] := by
    refine ⟨fun i ↦ ?_, by norm_num [Fin.sum_univ_two], ?_⟩
    · fin_cases i <;> norm_num
    · ext i; fin_cases i <;> norm_num [dampedGoogleMatrix_apply, mulVec, dotProduct,
        finTwoDanglingColSubstochastic_apply, Fin.sum_univ_two]
  exact ⟨hstrict, hstrict.not_mem_colStochastic, hl1, hρ,
    isUnit_one_sub_smul_of_isColSubstochastic hcol (by norm_num) (by norm_num), hinv, heig⟩

/-- Asymmetric strictly column-substochastic `2 × 2` matrix `[[1, 1/2], [0, 0]]`, which is not
row-substochastic and has Perron root `1`. -/
@[expose] noncomputable def finTwoAsymmColSubstochastic : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(1 : ℝ), 1 / 2], ![0, 0]]

/-- Definitional formula for `Matrix.finTwoAsymmColSubstochastic`. -/
theorem finTwoAsymmColSubstochastic_def :
    finTwoAsymmColSubstochastic = Matrix.of ![![(1 : ℝ), 1 / 2], ![0, 0]] := rfl

/-- Entrywise evaluation of `Matrix.finTwoAsymmColSubstochastic`. -/
@[simp, grind =]
theorem finTwoAsymmColSubstochastic_apply (i j : Fin 2) :
    finTwoAsymmColSubstochastic i j = ![![(1 : ℝ), 1 / 2], ![0, 0]] i j := rfl

/-- Witness properties for `Matrix.finTwoAsymmColSubstochastic` and `c = 1` sharpness:
strictly column-substochastic yet not row-substochastic, `perronRoot = 1`, explicit resolvent
inverse `((1 - (1/2) • P)⁻¹ = [[2, 1/2], [0, 1]])`, and non-invertibility at `c = 1` for both
`finTwoAsymmColSubstochastic` and `(1 : Matrix (Fin 2) (Fin 2) ℝ)`. -/
theorem finTwoAsymmColSubstochastic_properties :
    finTwoAsymmColSubstochastic.IsStrictlyColSubstochastic ∧
      ¬ finTwoAsymmColSubstochastic.IsRowSubstochastic ∧
      l1OpNorm finTwoAsymmColSubstochastic = 1 ∧
      perronRoot finTwoAsymmColSubstochastic = 1 ∧
      IsUnit ((1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 / 2 : ℝ) • finTwoAsymmColSubstochastic) ∧
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 / 2 : ℝ) • finTwoAsymmColSubstochastic)⁻¹ =
        Matrix.of ![![(2 : ℝ), 1 / 2], ![0, 1]] ∧
      ¬ IsUnit ((1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 : ℝ) • finTwoAsymmColSubstochastic) ∧
      ¬ IsUnit ((1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  have hcol : finTwoAsymmColSubstochastic.IsColSubstochastic := by
    refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [finTwoAsymmColSubstochastic_apply]
    · fin_cases j <;> norm_num [finTwoAsymmColSubstochastic_apply, Fin.sum_univ_two]
  have hstrict : finTwoAsymmColSubstochastic.IsStrictlyColSubstochastic :=
    ⟨hcol, 1, by norm_num [finTwoAsymmColSubstochastic_apply, Fin.sum_univ_two]⟩
  have hnot_row : ¬ finTwoAsymmColSubstochastic.IsRowSubstochastic := fun hrow ↦ by
    have h0 := hrow.rowSum_le_one 0
    norm_num [finTwoAsymmColSubstochastic_apply, Fin.sum_univ_two] at h0
  have hl1 : l1OpNorm finTwoAsymmColSubstochastic = 1 :=
    l1OpNorm_eq_one_of_isColSubstochastic hcol 0 (by
      norm_num [finTwoAsymmColSubstochastic_apply, Fin.sum_univ_two])
  have hρ : perronRoot finTwoAsymmColSubstochastic = 1 := by
    refine le_antisymm (perronRoot_le_one_of_isColSubstochastic hcol) ?_
    simpa [finTwoAsymmColSubstochastic_apply] using diag_le_perronRoot hcol.nonneg 0
  have hinv :
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 / 2 : ℝ) • finTwoAsymmColSubstochastic)⁻¹ =
        Matrix.of ![![(2 : ℝ), 1 / 2], ![0, 1]] := Matrix.inv_eq_right_inv <| by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [finTwoAsymmColSubstochastic_apply, Matrix.mul_apply, Fin.sum_univ_two]
  have hsharp_asymm :
      ¬ IsUnit ((1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 : ℝ) • finTwoAsymmColSubstochastic) := by
    intro hu
    have hinj := mulVec_injective_iff_isUnit.mpr hu
    have hmul : ((1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 : ℝ) • finTwoAsymmColSubstochastic) *ᵥ
        ![(1 : ℝ), 0] =
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 : ℝ) • finTwoAsymmColSubstochastic) *ᵥ 0 := by
      ext i
      fin_cases i <;> norm_num [mulVec, dotProduct, finTwoAsymmColSubstochastic_apply,
        Fin.sum_univ_two]
    have h0 := congrFun (hinj hmul) 0
    norm_num at h0
  have hsharp_one :
      ¬ IsUnit ((1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    simpa only [one_smul] using
      not_isUnit_one_sub_of_mem_colStochastic (one_mem (colStochastic ℝ (Fin 2)))
  exact ⟨hstrict, hnot_row, hl1, hρ,
    isUnit_one_sub_smul_of_isColSubstochastic hcol (by norm_num) (by norm_num),
    hinv, hsharp_asymm, hsharp_one⟩

end Witnesses

end Matrix
