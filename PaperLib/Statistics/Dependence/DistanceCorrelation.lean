module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Topology.MetricSpace.Isometry

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort

/-!
# Empirical Distance Covariance and Distance Correlation

This module develops finite-sample distance covariance and distance correlation theory on
pseudometric, metric, and real normed spaces, together with one-dimensional real nonnegativity
and non-degeneracy via sorted cut-metric decompositions:

1. **Double Centering of Matrices**: The operator `ProbabilityTheory.doubleCenter` subtracting row,
   column, and grand means from square real matrices, its linearity, transpose commutation, symmetry
   preservation, zero row and column sums, annihilation of additive matrices `(i, l) ↦ f i + g l`,
   idempotence, and Frobenius projection symmetry.
2. **Empirical Distance Covariance and Distance Correlation**: Pairwise distance matrices
   `ProbabilityTheory.distMatrix`, squared empirical distance covariance
   `ProbabilityTheory.empiricalDistCovSq`, empirical distance variance
   `ProbabilityTheory.empiricalDistVarSq`, empirical distance covariance
   `ProbabilityTheory.empiricalDistCov`, empirical distance standard-deviation normalization
   `ProbabilityTheory.empiricalDistStd`, distance correlation `ProbabilityTheory.empiricalDistCorr`,
   and the signed normalization `ProbabilityTheory.empiricalDistCorrSq`. The correlation lies
   in `[0, 1]` and the signed quantity in `[-1, 1]`. It is the square of the correlation when
   the centered cross sum is nonnegative. Other results cover constant samples, isometries,
   and scaling and translation on real normed spaces.
3. **One-Dimensional Cut-Metric Decomposition, Nonnegativity, and Non-Degeneracy**: The recursive
   sorted-list cut-metric decomposition `ProbabilityTheory.cutMetricSum` representing `|u - v|` on
   strictly increasing lists, implying unconditional nonnegativity
   `ProbabilityTheory.empiricalDistCovSq_nonneg_real` on `ℝ`, exact zero-variance characterization
   `ProbabilityTheory.empiricalDistVarSq_eq_zero_iff` and
   `ProbabilityTheory.empiricalDistVarSq_eq_zero_iff_real`, and unit self- and affine-correlation
   for nonconstant real samples.
4. **Concrete Separation Examples**: Explicit three-point example `![(-1 : ℝ), 0, 1]` versus
   `![(1 : ℝ), 0, 1]` exhibiting zero sample mean and zero centered sample covariance alongside
   strictly positive empirical distance covariance and distance correlation, together with a
   constant-sample zero-correlation example.

## Main declarations

* `ProbabilityTheory.doubleCenter`, `ProbabilityTheory.doubleCenter_transpose`,
  `ProbabilityTheory.doubleCenter_symm`, `ProbabilityTheory.sum_doubleCenter_row`,
  `ProbabilityTheory.sum_doubleCenter_col`, `ProbabilityTheory.doubleCenter_eq_zero_of_add`,
  `ProbabilityTheory.doubleCenter_doubleCenter`, `ProbabilityTheory.sum_mul_doubleCenter`:
  double centering of square matrices and its algebraic projection laws.
* `ProbabilityTheory.distMatrix`, `ProbabilityTheory.empiricalDistCovSq`,
  `ProbabilityTheory.empiricalDistVarSq`, `ProbabilityTheory.empiricalDistCov`,
  `ProbabilityTheory.empiricalDistStd`, `ProbabilityTheory.empiricalDistCorr`,
  `ProbabilityTheory.empiricalDistCorrSq`: pairwise distance matrices and empirical distance
  dependence functionals.
* `ProbabilityTheory.empiricalDistCovSq_sq_le_mul`,
  `ProbabilityTheory.abs_empiricalDistCovSq_le_sqrt_mul`,
  `ProbabilityTheory.empiricalDistCorr_mem_Icc`, `ProbabilityTheory.empiricalDistCorr_le_one`,
  `ProbabilityTheory.empiricalDistCorr_nonneg`, `ProbabilityTheory.empiricalDistCorr_const_left`,
  `ProbabilityTheory.empiricalDistCorr_const_right`,
  `ProbabilityTheory.empiricalDistCovSq_map_isometry`,
  `ProbabilityTheory.empiricalDistCovSq_smul_add`,
  `ProbabilityTheory.empiricalDistCorr_smul_add`: Cauchy–Schwarz inequalities, unit-interval
  bounds, degeneracy, isometry invariance, and affine equivariance.
* `ProbabilityTheory.cutMetricSum`, `ProbabilityTheory.cutMetricSum_eq_abs_sub`,
  `ProbabilityTheory.empiricalDistCovSq_nonneg_real`,
  `ProbabilityTheory.empiricalDistCov_sq_eq_real`,
  `ProbabilityTheory.empiricalDistVarSq_eq_zero_iff`,
  `ProbabilityTheory.empiricalDistVarSq_eq_zero_iff_real`,
  `ProbabilityTheory.empiricalDistCorr_self`, `ProbabilityTheory.empiricalDistCorr_self_real`,
  `ProbabilityTheory.empiricalDistCorr_affine_self_real`: sorted cut-metric decomposition,
  one-dimensional nonnegativity, non-degeneracy, and extremal self-correlation.
* `ProbabilityTheory.empiricalDistCovSq_finThree_witness`,
  `ProbabilityTheory.empiricalDistCorr_separation_finThree`,
  `ProbabilityTheory.empiricalDistCorr_const_finThree`: concrete three-point nonlinear dependence
  separation and constant-sample examples.

## References

* Shuaifeng Li, Yasuhiro Miyazawa, Koshiro Yamaguchi, Panayotis G. Kevrekidis, Jinkyu Yang,
  *Geometry-informed dynamic mode decomposition in origami dynamics*, arXiv:2303.04323 (2023)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped Matrix

namespace ProbabilityTheory

/-! ### 1. Double Centering of Matrices -/

section DoubleCenter

variable {ι : Type*} [Fintype ι]

/-- **Double centering** of a square real matrix `M : Matrix ι ι ℝ`, subtracting row means, column
means, and adding back the grand mean so that all rows and columns sum to zero. -/
def doubleCenter (M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun j k ↦
    M j k - (Fintype.card ι : ℝ)⁻¹ * (∑ l, M j l) -
      (Fintype.card ι : ℝ)⁻¹ * (∑ i, M i k) +
      ((Fintype.card ι : ℝ) ^ 2)⁻¹ * (∑ i, ∑ l, M i l)

/-- Definitional expansion of `ProbabilityTheory.doubleCenter`. -/
theorem doubleCenter_def (M : Matrix ι ι ℝ) :
    doubleCenter M =
      Matrix.of fun j k ↦
        M j k - (Fintype.card ι : ℝ)⁻¹ * (∑ l, M j l) -
          (Fintype.card ι : ℝ)⁻¹ * (∑ i, M i k) +
          ((Fintype.card ι : ℝ) ^ 2)⁻¹ * (∑ i, ∑ l, M i l) := by rfl

/-- Entrywise formula for `ProbabilityTheory.doubleCenter`. -/
@[simp, grind =]
theorem doubleCenter_apply (M : Matrix ι ι ℝ) (j k : ι) :
    doubleCenter M j k =
      M j k - (Fintype.card ι : ℝ)⁻¹ * (∑ l, M j l) -
        (Fintype.card ι : ℝ)⁻¹ * (∑ i, M i k) +
        ((Fintype.card ι : ℝ) ^ 2)⁻¹ * (∑ i, ∑ l, M i l) := by rfl

/-- Double centering sends the zero matrix to zero. -/
@[simp, grind =]
theorem doubleCenter_zero : doubleCenter (0 : Matrix ι ι ℝ) = 0 := by ext j k; simp

/-- Double centering preserves matrix addition. -/
theorem doubleCenter_add (M N : Matrix ι ι ℝ) :
    doubleCenter (M + N) = doubleCenter M + doubleCenter N := by
  ext j k
  simp only [doubleCenter_apply, Matrix.add_apply, Finset.sum_add_distrib]
  ring

/-- Double centering preserves matrix subtraction. -/
theorem doubleCenter_sub (M N : Matrix ι ι ℝ) :
    doubleCenter (M - N) = doubleCenter M - doubleCenter N := by
  ext j k
  simp only [doubleCenter_apply, Matrix.sub_apply, Finset.sum_sub_distrib]
  ring

/-- Double centering commutes with scalar multiplication. -/
theorem doubleCenter_smul (c : ℝ) (M : Matrix ι ι ℝ) :
    doubleCenter (c • M) = c • doubleCenter M := by
  ext j k
  simp only [doubleCenter_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

/-- Double centering commutes with matrix transposition. -/
theorem doubleCenter_transpose (M : Matrix ι ι ℝ) :
    (doubleCenter M)ᵀ = doubleCenter Mᵀ := by
  ext j k
  simp only [Matrix.transpose_apply, doubleCenter_apply]
  rw [Finset.sum_comm (f := fun i l ↦ M l i)]
  ring

/-- Double centering preserves matrix symmetry. -/
theorem doubleCenter_symm {M : Matrix ι ι ℝ} (hM : M.IsSymm) : (doubleCenter M).IsSymm := by
  rw [Matrix.IsSymm, doubleCenter_transpose, hM.eq]

/-- Every row of `doubleCenter M` sums to zero. -/
theorem sum_doubleCenter_row (M : Matrix ι ι ℝ) (j : ι) : ∑ k, doubleCenter M j k = 0 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨j⟩).ne'
  simp only [doubleCenter_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun k i ↦ M i k)]
  field_simp [hn]
  ring

/-- Every column of `doubleCenter M` sums to zero. -/
theorem sum_doubleCenter_col (M : Matrix ι ι ℝ) (k : ι) : ∑ j, doubleCenter M j k = 0 := by
  simpa only [← doubleCenter_transpose, Matrix.transpose_apply] using sum_doubleCenter_row Mᵀ k

/-- Double centering annihilates every additively separable matrix `(i, l) ↦ f i + g l`. -/
theorem doubleCenter_eq_zero_of_add (f g : ι → ℝ) :
    doubleCenter (Matrix.of fun i l ↦ f i + g l) = 0 := by
  ext j k
  have hn : (Fintype.card ι : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨j⟩).ne'
  simp only [doubleCenter_apply, Matrix.of_apply, Matrix.zero_apply, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  field_simp [hn]
  ring

/-- Double centering annihilates any matrix with constant rows `(i, _) ↦ f i`. -/
theorem doubleCenter_const_row (f : ι → ℝ) : doubleCenter (Matrix.of fun i _ ↦ f i) = 0 := by
  simpa using doubleCenter_eq_zero_of_add f 0

/-- Double centering annihilates any matrix with constant columns `(_, l) ↦ g l`. -/
theorem doubleCenter_const_col (g : ι → ℝ) : doubleCenter (Matrix.of fun _ l ↦ g l) = 0 := by
  simpa using doubleCenter_eq_zero_of_add 0 g

/-- Double centering is idempotent: `doubleCenter (doubleCenter M) = doubleCenter M`. -/
theorem doubleCenter_doubleCenter (M : Matrix ι ι ℝ) :
    doubleCenter (doubleCenter M) = doubleCenter M := by
  ext j k
  have htot : ∑ i, ∑ l, doubleCenter M i l = 0 :=
    Finset.sum_eq_zero fun i _ ↦ sum_doubleCenter_row M i
  rw [doubleCenter_apply, sum_doubleCenter_row, sum_doubleCenter_col, htot]
  ring

/-- Frobenius inner-product projection property on the right: double-centering `M` annihilates the
row, column, and grand-mean terms of `N`. -/
theorem sum_mul_doubleCenter (M N : Matrix ι ι ℝ) :
    ∑ j, ∑ k, doubleCenter M j k * N j k =
      ∑ j, ∑ k, doubleCenter M j k * doubleCenter N j k := by
  have hzero_row : ∀ r : ι → ℝ, ∑ j, ∑ k, doubleCenter M j k * r j = 0 := fun r ↦ by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.sum_mul, sum_doubleCenter_row, zero_mul]
  have hzero_col : ∀ c : ι → ℝ, ∑ j, ∑ k, doubleCenter M j k * c k = 0 := fun c ↦ by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [← Finset.sum_mul, sum_doubleCenter_col, zero_mul]
  have hr := hzero_row (fun j ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ l, N j l)
  have hc := hzero_col (fun k ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i, N i k)
  have hg := hzero_row (fun _ ↦ ((Fintype.card ι : ℝ) ^ 2)⁻¹ * ∑ i, ∑ l, N i l)
  have hsplit : ∀ j k, doubleCenter N j k =
      N j k - (Fintype.card ι : ℝ)⁻¹ * ∑ l, N j l -
        (Fintype.card ι : ℝ)⁻¹ * ∑ i, N i k +
        ((Fintype.card ι : ℝ) ^ 2)⁻¹ * ∑ i, ∑ l, N i l := fun j k ↦
    doubleCenter_apply N j k
  simp_rw [hsplit, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith

/-- Frobenius inner-product projection property on the left. -/
theorem sum_doubleCenter_mul (M N : Matrix ι ι ℝ) :
    ∑ j, ∑ k, M j k * doubleCenter N j k =
      ∑ j, ∑ k, doubleCenter M j k * doubleCenter N j k := by
  simpa only [mul_comm] using sum_mul_doubleCenter N M

end DoubleCenter

/-! ### 2. Distance Matrix, Empirical Distance Covariance, and Distance Correlation -/

section DistanceCorrelation

/-- Pairwise distance matrix `D(x)_{j k} = dist (x j) (x k)` of a sample `x : ι → α` in a
pseudometric space. -/
def distMatrix {ι α : Type*} [PseudoMetricSpace α] (x : ι → α) : Matrix ι ι ℝ :=
  Matrix.of fun j k ↦ dist (x j) (x k)

/-- Definitional expansion of `ProbabilityTheory.distMatrix`. -/
theorem distMatrix_def {ι α : Type*} [PseudoMetricSpace α] (x : ι → α) :
    distMatrix x = Matrix.of fun j k ↦ dist (x j) (x k) := by rfl

/-- Entrywise formula for `ProbabilityTheory.distMatrix`. -/
@[simp, grind =]
theorem distMatrix_apply {ι α : Type*} [PseudoMetricSpace α] (x : ι → α) (j k : ι) :
    distMatrix x j k = dist (x j) (x k) := by rfl

/-- Entrywise symmetry of `ProbabilityTheory.distMatrix`. -/
theorem distMatrix_symm {ι α : Type*} [PseudoMetricSpace α] (x : ι → α) (j k : ι) :
    distMatrix x j k = distMatrix x k j :=
  dist_comm (x j) (x k)

/-- Every diagonal entry of `ProbabilityTheory.distMatrix` vanishes. -/
@[grind =]
theorem distMatrix_self {ι α : Type*} [PseudoMetricSpace α] (x : ι → α) (j : ι) :
    distMatrix x j j = 0 :=
  dist_self (x j)

/-- Transposing a pairwise distance matrix leaves it unchanged. -/
@[simp]
theorem distMatrix_transpose {ι α : Type*} [PseudoMetricSpace α] (x : ι → α) :
    (distMatrix x)ᵀ = distMatrix x := by ext j k; exact dist_comm (x k) (x j)

/-- Every pairwise distance matrix is symmetric. -/
theorem isSymm_distMatrix {ι α : Type*} [PseudoMetricSpace α] (x : ι → α) :
    (distMatrix x).IsSymm :=
  distMatrix_transpose x

/-- The pairwise distance matrix of a constant sample is zero. -/
@[simp]
theorem distMatrix_const {ι α : Type*} [PseudoMetricSpace α] (c : α) :
    distMatrix (fun _ : ι ↦ c) = 0 := by ext j k; simp

/-- Pairwise distance matrices are invariant under post-composition with an isometry. -/
theorem distMatrix_comp_isometry {ι α γ : Type*} [PseudoMetricSpace α] [PseudoMetricSpace γ]
    {f : α → γ} (hf : Isometry f) (x : ι → α) :
    distMatrix (f ∘ x) = distMatrix x := by ext j k; simp [hf.dist_eq]

/-- Centered empirical distance cross sum `𝒱_n²(x, y)`. Despite the conventional notation, this
quantity can be negative in general metric spaces. It is nonnegative for real-valued samples. -/
def empiricalDistCovSq {ι α β : Type*} [Fintype ι] [PseudoMetricSpace α] [PseudoMetricSpace β]
    (x : ι → α) (y : ι → β) : ℝ :=
  ((Fintype.card ι : ℝ) ^ 2)⁻¹ *
    ∑ j, ∑ k, doubleCenter (distMatrix x) j k * doubleCenter (distMatrix y) j k

/-- Definitional expansion of `ProbabilityTheory.empiricalDistCovSq`. -/
theorem empiricalDistCovSq_def {ι α β : Type*} [Fintype ι] [PseudoMetricSpace α]
    [PseudoMetricSpace β] (x : ι → α) (y : ι → β) :
    empiricalDistCovSq x y =
      ((Fintype.card ι : ℝ) ^ 2)⁻¹ *
        ∑ j, ∑ k, doubleCenter (distMatrix x) j k * doubleCenter (distMatrix y) j k := by rfl

/-- Squared empirical distance variance `𝒱_n²(x) = 𝒱_n²(x, x)` of a sample `x : ι → α`. -/
def empiricalDistVarSq {ι α : Type*} [Fintype ι] [PseudoMetricSpace α] (x : ι → α) : ℝ :=
  empiricalDistCovSq x x

/-- Definitional expansion of `ProbabilityTheory.empiricalDistVarSq`. -/
theorem empiricalDistVarSq_def {ι α : Type*} [Fintype ι] [PseudoMetricSpace α] (x : ι → α) :
    empiricalDistVarSq x = empiricalDistCovSq x x := by rfl

/-- Empirical distance covariance `𝒱_n(x, y) = √(𝒱_n²(x, y))`. On arbitrary pseudometric spaces,
Lean's real square root returns zero for a nonpositive centered cross sum. -/
def empiricalDistCov {ι α β : Type*} [Fintype ι] [PseudoMetricSpace α] [PseudoMetricSpace β]
    (x : ι → α) (y : ι → β) : ℝ :=
  Real.sqrt (empiricalDistCovSq x y)

/-- Definitional expansion of `ProbabilityTheory.empiricalDistCov`. -/
theorem empiricalDistCov_def {ι α β : Type*} [Fintype ι] [PseudoMetricSpace α]
    [PseudoMetricSpace β] (x : ι → α) (y : ι → β) :
    empiricalDistCov x y = Real.sqrt (empiricalDistCovSq x y) := by rfl

/-- Empirical distance standard-deviation denominator factor `√(𝒱_n(x, x)) = (𝒱_n²(x))^(1/4)`
for normalizing `empiricalDistCorr`. -/
def empiricalDistStd {ι α : Type*} [Fintype ι] [PseudoMetricSpace α] (x : ι → α) : ℝ :=
  Real.sqrt (empiricalDistCov x x)

/-- Definitional expansion of `ProbabilityTheory.empiricalDistStd`. -/
theorem empiricalDistStd_def {ι α : Type*} [Fintype ι] [PseudoMetricSpace α] (x : ι → α) :
    empiricalDistStd x = Real.sqrt (empiricalDistCov x x) := by rfl

/-- Empirical distance correlation `ℛ_n(x, y) = 𝒱_n(x, y) / (√𝒱_n(x) * √𝒱_n(y))`, evaluating
to `0` when either sample has zero distance variance. -/
def empiricalDistCorr {ι α β : Type*} [Fintype ι] [PseudoMetricSpace α] [PseudoMetricSpace β]
    (x : ι → α) (y : ι → β) : ℝ :=
  empiricalDistCov x y / (empiricalDistStd x * empiricalDistStd y)

/-- Definitional expansion of `ProbabilityTheory.empiricalDistCorr`. -/
theorem empiricalDistCorr_def {ι α β : Type*} [Fintype ι] [PseudoMetricSpace α]
    [PseudoMetricSpace β] (x : ι → α) (y : ι → β) :
    empiricalDistCorr x y = empiricalDistCov x y / (empiricalDistStd x * empiricalDistStd y) := by
  rfl

/-- Signed normalization `𝒱_n²(x, y) / √(𝒱_n²(x) * 𝒱_n²(y))`, or zero when a variance vanishes.
It is the square of `empiricalDistCorr` if `empiricalDistCovSq x y` is nonnegative; without this
hypothesis the quotient itself can be negative. -/
def empiricalDistCorrSq {ι α β : Type*} [Fintype ι] [PseudoMetricSpace α] [PseudoMetricSpace β]
    (x : ι → α) (y : ι → β) : ℝ :=
  empiricalDistCovSq x y / Real.sqrt (empiricalDistVarSq x * empiricalDistVarSq y)

/-- Definitional expansion of `ProbabilityTheory.empiricalDistCorrSq`. -/
theorem empiricalDistCorrSq_def {ι α β : Type*} [Fintype ι] [PseudoMetricSpace α]
    [PseudoMetricSpace β] (x : ι → α) (y : ι → β) :
    empiricalDistCorrSq x y =
      empiricalDistCovSq x y / Real.sqrt (empiricalDistVarSq x * empiricalDistVarSq y) := by rfl

section GeneralProperties

variable {ι α β : Type*} [Fintype ι] [PseudoMetricSpace α] [PseudoMetricSpace β]

/-- Squared empirical distance covariance is symmetric in its two sample arguments. -/
theorem empiricalDistCovSq_comm (x : ι → α) (y : ι → β) :
    empiricalDistCovSq x y = empiricalDistCovSq y x := by
  simp only [empiricalDistCovSq_def, mul_comm]

/-- Empirical distance covariance is symmetric in its two sample arguments. -/
theorem empiricalDistCov_comm (x : ι → α) (y : ι → β) :
    empiricalDistCov x y = empiricalDistCov y x := by
  rw [empiricalDistCov_def, empiricalDistCov_def, empiricalDistCovSq_comm]

/-- Empirical distance correlation is symmetric in its two sample arguments. -/
theorem empiricalDistCorr_comm (x : ι → α) (y : ι → β) :
    empiricalDistCorr x y = empiricalDistCorr y x := by
  rw [empiricalDistCorr_def, empiricalDistCorr_def, empiricalDistCov_comm, mul_comm]

/-- The signed empirical normalization is symmetric in its two sample arguments. -/
theorem empiricalDistCorrSq_comm (x : ι → α) (y : ι → β) :
    empiricalDistCorrSq x y = empiricalDistCorrSq y x := by
  rw [empiricalDistCorrSq_def, empiricalDistCorrSq_def, empiricalDistCovSq_comm,
    mul_comm (empiricalDistVarSq x)]

/-- Squared empirical distance variance is always nonnegative. -/
theorem empiricalDistVarSq_nonneg (x : ι → α) : 0 ≤ empiricalDistVarSq x := by
  rw [empiricalDistVarSq_def, empiricalDistCovSq_def]
  refine mul_nonneg (by positivity) ?_
  exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _

/-- **Empirical distance covariance Cauchy–Schwarz inequality**:
`empiricalDistCovSq x y ^ 2 ≤ empiricalDistVarSq x * empiricalDistVarSq y`. -/
theorem empiricalDistCovSq_sq_le_mul (x : ι → α) (y : ι → β) :
    empiricalDistCovSq x y ^ 2 ≤ empiricalDistVarSq x * empiricalDistVarSq y := by
  let A := doubleCenter (distMatrix x)
  let B := doubleCenter (distMatrix y)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (ι × ι)) (fun p ↦ A p.1 p.2) (fun p ↦ B p.1 p.2)
  simp only [Fintype.sum_prod_type] at hcs
  have hA : ∑ j, ∑ k, A j k ^ 2 = ∑ j, ∑ k, A j k * A j k :=
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ sq _
  have hB : ∑ j, ∑ k, B j k ^ 2 = ∑ j, ∑ k, B j k * B j k :=
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ sq _
  rw [empiricalDistCovSq_def, empiricalDistVarSq_def, empiricalDistCovSq_def,
    empiricalDistVarSq_def, empiricalDistCovSq_def, mul_pow, ← hA, ← hB]
  set c : ℝ := ((Fintype.card ι : ℝ) ^ 2)⁻¹
  calc
    c ^ 2 * (∑ j, ∑ k, A j k * B j k) ^ 2
      ≤ c ^ 2 * ((∑ j, ∑ k, A j k ^ 2) * (∑ j, ∑ k, B j k ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg c)
    _ = (c * ∑ j, ∑ k, A j k ^ 2) * (c * ∑ j, ∑ k, B j k ^ 2) := by ring

/-- Square-root Cauchy–Schwarz bound for empirical distance covariance:
`|empiricalDistCovSq x y| ≤ Real.sqrt (empiricalDistVarSq x * empiricalDistVarSq y)`. -/
theorem abs_empiricalDistCovSq_le_sqrt_mul (x : ι → α) (y : ι → β) :
    |empiricalDistCovSq x y| ≤ Real.sqrt (empiricalDistVarSq x * empiricalDistVarSq y) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (empiricalDistCovSq_sq_le_mul x y)

/-- Empirical distance correlation is always nonnegative. -/
theorem empiricalDistCorr_nonneg (x : ι → α) (y : ι → β) :
    0 ≤ empiricalDistCorr x y := by
  rw [empiricalDistCorr_def, empiricalDistCov_def, empiricalDistStd_def, empiricalDistStd_def]
  positivity

/-- Empirical distance correlation is at most `1`. -/
theorem empiricalDistCorr_le_one (x : ι → α) (y : ι → β) :
    empiricalDistCorr x y ≤ 1 := by
  rw [empiricalDistCorr_def]
  have hnum : empiricalDistCov x y ≤ empiricalDistStd x * empiricalDistStd y := by
    rw [empiricalDistCov_def, empiricalDistStd_def, empiricalDistStd_def,
      empiricalDistCov_def, empiricalDistCov_def, ← empiricalDistVarSq_def,
      ← empiricalDistVarSq_def, ← Real.sqrt_mul (Real.sqrt_nonneg _),
      ← Real.sqrt_mul (empiricalDistVarSq_nonneg x)]
    exact Real.sqrt_le_sqrt ((le_abs_self _).trans (abs_empiricalDistCovSq_le_sqrt_mul x y))
  by_cases hden : empiricalDistStd x * empiricalDistStd y = 0
  · simp [hden]
  · have hden_pos : 0 < empiricalDistStd x * empiricalDistStd y :=
      lt_of_le_of_ne (by rw [empiricalDistStd_def, empiricalDistStd_def]; positivity) (Ne.symm hden)
    exact (div_le_one hden_pos).mpr hnum

/-- Empirical distance correlation lies in the unit interval `[0, 1]`. -/
theorem empiricalDistCorr_mem_Icc (x : ι → α) (y : ι → β) :
    empiricalDistCorr x y ∈ Set.Icc 0 1 :=
  ⟨empiricalDistCorr_nonneg x y, empiricalDistCorr_le_one x y⟩

/-- The signed empirical normalization has absolute value at most `1`. -/
theorem abs_empiricalDistCorrSq_le_one (x : ι → α) (y : ι → β) :
    |empiricalDistCorrSq x y| ≤ 1 := by
  rw [empiricalDistCorrSq_def, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  by_cases hden : Real.sqrt (empiricalDistVarSq x * empiricalDistVarSq y) = 0
  · simp [hden]
  · have hden_pos : 0 < Real.sqrt (empiricalDistVarSq x * empiricalDistVarSq y) :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hden)
    exact (div_le_one hden_pos).mpr (abs_empiricalDistCovSq_le_sqrt_mul x y)

/-- When `0 ≤ empiricalDistCovSq x y`, `empiricalDistCorr x y ^ 2 = empiricalDistCorrSq x y`. -/
theorem empiricalDistCorr_sq_eq_of_nonneg {x : ι → α} {y : ι → β}
    (hxy : 0 ≤ empiricalDistCovSq x y) :
    empiricalDistCorr x y ^ 2 = empiricalDistCorrSq x y := by
  rw [empiricalDistCorr_def, empiricalDistCorrSq_def, div_pow, mul_pow,
    empiricalDistCov_def, empiricalDistStd_def, empiricalDistStd_def,
    empiricalDistCov_def, empiricalDistCov_def, ← empiricalDistVarSq_def,
    ← empiricalDistVarSq_def, Real.sq_sqrt hxy, Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt (Real.sqrt_nonneg _), ← Real.sqrt_mul (empiricalDistVarSq_nonneg x)]

/-- A constant left sample has zero squared empirical distance covariance. -/
@[simp]
theorem empiricalDistCovSq_const_left (c : α) (y : ι → β) :
    empiricalDistCovSq (fun _ : ι ↦ c) y = 0 := by
  rw [empiricalDistCovSq_def, distMatrix_const, doubleCenter_zero]; simp

/-- A constant right sample has zero squared empirical distance covariance. -/
@[simp]
theorem empiricalDistCovSq_const_right (x : ι → α) (c : β) :
    empiricalDistCovSq x (fun _ : ι ↦ c) = 0 := by
  rw [empiricalDistCovSq_def, distMatrix_const, doubleCenter_zero]; simp

/-- A constant sample has zero squared empirical distance variance. -/
@[simp]
theorem empiricalDistVarSq_const (c : α) : empiricalDistVarSq (fun _ : ι ↦ c) = 0 := by
  rw [empiricalDistVarSq_def, empiricalDistCovSq_const_left]

/-- A constant left sample has zero empirical distance correlation. -/
@[simp]
theorem empiricalDistCorr_const_left (c : α) (y : ι → β) :
    empiricalDistCorr (fun _ : ι ↦ c) y = 0 := by
  simp [empiricalDistCorr_def, empiricalDistCov_def]

/-- A constant right sample has zero empirical distance correlation. -/
@[simp]
theorem empiricalDistCorr_const_right (x : ι → α) (c : β) :
    empiricalDistCorr x (fun _ : ι ↦ c) = 0 := by
  simp [empiricalDistCorr_def, empiricalDistCov_def]

/-- Squared empirical distance covariance is invariant under metric isometries on both spaces. -/
theorem empiricalDistCovSq_map_isometry {γ δ : Type*} [PseudoMetricSpace γ] [PseudoMetricSpace δ]
    {f : α → γ} {g : β → δ} (hf : Isometry f) (hg : Isometry g) (x : ι → α) (y : ι → β) :
    empiricalDistCovSq (f ∘ x) (g ∘ y) = empiricalDistCovSq x y := by
  rw [empiricalDistCovSq_def, empiricalDistCovSq_def, distMatrix_comp_isometry hf,
    distMatrix_comp_isometry hg]

/-- Empirical distance correlation is invariant under metric isometries on both spaces. -/
theorem empiricalDistCorr_map_isometry {γ δ : Type*} [PseudoMetricSpace γ] [PseudoMetricSpace δ]
    {f : α → γ} {g : β → δ} (hf : Isometry f) (hg : Isometry g) (x : ι → α) (y : ι → β) :
    empiricalDistCorr (f ∘ x) (g ∘ y) = empiricalDistCorr x y := by
  simp only [empiricalDistCorr_def, empiricalDistStd_def, empiricalDistCov_def,
    empiricalDistCovSq_map_isometry hf hg, empiricalDistCovSq_map_isometry hf hf,
    empiricalDistCovSq_map_isometry hg hg]

end GeneralProperties

section NormedSpaceEquivariance

/-- Scaling and translating a sample in a real normed space scales its distance matrix by `|a|`. -/
theorem distMatrix_smul_add {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (x : ι → E) (c : E) :
    distMatrix (fun i ↦ a • x i + c) = |a| • distMatrix x := by
  ext j k
  simp only [distMatrix_apply, Matrix.smul_apply, smul_eq_mul, dist_add_right, dist_smul₀,
    Real.norm_eq_abs]

variable {ι E F : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Squared empirical distance covariance scales homogeneously by `|a| * |b|` under affine maps
`x ↦ a • x + c` and `y ↦ b • y + d` on real normed spaces. -/
theorem empiricalDistCovSq_smul_add (a b : ℝ) (x : ι → E) (y : ι → F) (c : E) (d : F) :
    empiricalDistCovSq (fun i ↦ a • x i + c) (fun i ↦ b • y i + d) =
      |a| * |b| * empiricalDistCovSq x y := by
  rw [empiricalDistCovSq_def, empiricalDistCovSq_def, distMatrix_smul_add, distMatrix_smul_add,
    doubleCenter_smul, doubleCenter_smul]
  have hsum :
      ∑ j, ∑ k, (|a| • doubleCenter (distMatrix x)) j k *
          (|b| • doubleCenter (distMatrix y)) j k =
        |a| * |b| * ∑ j, ∑ k, doubleCenter (distMatrix x) j k *
          doubleCenter (distMatrix y) j k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hsum]
  ring

/-- Empirical distance correlation is invariant under nonzero scaling and arbitrary translation on
real normed spaces. -/
theorem empiricalDistCorr_smul_add {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (x : ι → E) (y : ι → F) (c : E) (d : F) :
    empiricalDistCorr (fun i ↦ a • x i + c) (fun i ↦ b • y i + d) = empiricalDistCorr x y := by
  have ha_sq : √(|a| * |a| * empiricalDistCovSq x x) = |a| * √(empiricalDistCovSq x x) := by
    rw [Real.sqrt_mul (mul_nonneg (abs_nonneg a) (abs_nonneg a)), Real.sqrt_mul_self (abs_nonneg a)]
  have hb_sq : √(|b| * |b| * empiricalDistCovSq y y) = |b| * √(empiricalDistCovSq y y) := by
    rw [Real.sqrt_mul (mul_nonneg (abs_nonneg b) (abs_nonneg b)), Real.sqrt_mul_self (abs_nonneg b)]
  rw [empiricalDistCorr_def, empiricalDistCorr_def, empiricalDistCov_def, empiricalDistCov_def,
    empiricalDistStd_def, empiricalDistStd_def, empiricalDistStd_def, empiricalDistStd_def,
    empiricalDistCov_def, empiricalDistCov_def, empiricalDistCovSq_smul_add,
    empiricalDistCovSq_smul_add, empiricalDistCovSq_smul_add,
    Real.sqrt_mul (mul_nonneg (abs_nonneg a) (abs_nonneg b)), Real.sqrt_mul (abs_nonneg a),
    ha_sq, hb_sq, Real.sqrt_mul (abs_nonneg a), Real.sqrt_mul (abs_nonneg b)]
  have hmul :
      (√|a| * √(Real.sqrt (empiricalDistCovSq x x))) *
          (√|b| * √(Real.sqrt (empiricalDistCovSq y y))) =
        (√|a| * √|b|) *
          (√(Real.sqrt (empiricalDistCovSq x x)) * √(Real.sqrt (empiricalDistCovSq y y))) := by
    ring
  rw [hmul]
  have hpos : √|a| * √|b| ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr (abs_pos.mpr ha)).ne'
      (Real.sqrt_pos.mpr (abs_pos.mpr hb)).ne'
  exact mul_div_mul_left _ _ hpos

end NormedSpaceEquivariance

end DistanceCorrelation

/-! ### 3. One-Dimensional Cut-Metric Decomposition, Nonnegativity, and Non-Degeneracy -/

section RealCutMetric

/-- Recursive sorted-list cut-metric kernel summing `(b - a) * (1_{u ≤ a} - 1_{v ≤ a}) ^ 2` over
consecutive adjacent pairs `(a, b)` of a list `l : List ℝ`. -/
def cutMetricSum : List ℝ → ℝ → ℝ → ℝ
  | a :: b :: t, u, v =>
    (b - a) * ((if u ≤ a then (1 : ℝ) else 0) - (if v ≤ a then (1 : ℝ) else 0)) ^ 2 +
      cutMetricSum (b :: t) u v
  | _, _, _ => 0

/-- Base case of `ProbabilityTheory.cutMetricSum` on the empty list. -/
@[simp]
theorem cutMetricSum_nil (u v : ℝ) : cutMetricSum [] u v = 0 := by rfl

/-- Base case of `ProbabilityTheory.cutMetricSum` on a singleton list. -/
@[simp]
theorem cutMetricSum_singleton (a u v : ℝ) : cutMetricSum [a] u v = 0 := by rfl

/-- Unfolding equation of `ProbabilityTheory.cutMetricSum` on `a :: b :: t`. -/
theorem cutMetricSum_cons_cons (a b : ℝ) (t : List ℝ) (u v : ℝ) :
    cutMetricSum (a :: b :: t) u v =
      (b - a) * ((if u ≤ a then (1 : ℝ) else 0) - (if v ≤ a then (1 : ℝ) else 0)) ^ 2 +
        cutMetricSum (b :: t) u v := by rfl

/-- Symmetry of `ProbabilityTheory.cutMetricSum` in its two point arguments. -/
theorem cutMetricSum_symm : ∀ (l : List ℝ) (u v : ℝ), cutMetricSum l u v = cutMetricSum l v u
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | a :: b :: t, u, v => by
    rw [cutMetricSum_cons_cons, cutMetricSum_cons_cons, sub_sq_comm,
      cutMetricSum_symm (b :: t) u v]

/-- `ProbabilityTheory.cutMetricSum` vanishes on identical point arguments. -/
@[simp]
theorem cutMetricSum_self : ∀ (l : List ℝ) (u : ℝ), cutMetricSum l u u = 0
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: t, u => by
    rw [cutMetricSum_cons_cons, sub_self, sq, mul_zero, mul_zero, zero_add,
      cutMetricSum_self (b :: t) u]

private lemma cutMetricSum_eq_left_of_lt {l : List ℝ} (hl : l.Pairwise (· < ·))
    {a b v : ℝ} (hab : a ≤ b) (hb : ∀ z ∈ l, b ≤ z) :
    cutMetricSum l a v = cutMetricSum l b v := by
  match l with
  | [] => rfl
  | [_] => rfl
  | c :: d :: t =>
    have hbc : b ≤ c := hb c (by simp)
    have hac : a ≤ c := hab.trans hbc
    have htail : (d :: t).Pairwise (· < ·) := (List.pairwise_cons.mp hl).2
    have hbd : ∀ z ∈ d :: t, b ≤ z := fun z hz ↦ hb z (by simp [hz])
    simp only [cutMetricSum_cons_cons, hac, hbc, ↓reduceIte]
    rw [cutMetricSum_eq_left_of_lt htail hab hbd]

/-- **Sorted cut-metric decomposition on `ℝ`**: for any strictly increasing list `l : List ℝ` and
any `u, v ∈ l`, `cutMetricSum l u v = |u - v|`. -/
theorem cutMetricSum_eq_abs_sub :
    ∀ {l : List ℝ}, l.Pairwise (· < ·) → ∀ {u v : ℝ}, u ∈ l → v ∈ l →
      cutMetricSum l u v = |u - v|
  | [], _, u, _, hu, _ => by simp at hu
  | [a], _, u, v, hu, hv => by
    simp only [List.mem_singleton] at hu hv
    subst hu
    subst hv
    simp
  | a :: b :: t, hl, u, v, hu, hv => by
    obtain ⟨h_lt, htail⟩ := List.pairwise_cons.mp hl
    have hab : a < b := h_lt b (by simp)
    have h_le : ∀ z ∈ b :: t, b ≤ z := fun z hz ↦ by
      rcases List.mem_cons.mp hz with rfl | hzt
      · exact le_rfl
      · exact ((List.pairwise_cons.mp htail).1 z hzt).le
    rcases List.mem_cons.mp hu with rfl | hu' <;> rcases List.mem_cons.mp hv with rfl | hv'
    · simp
    · have h_uv : u < v := h_lt v hv'
      have ih := cutMetricSum_eq_abs_sub htail (by simp : b ∈ b :: t) hv'
      simp only [cutMetricSum_cons_cons, le_refl, ↓reduceIte, h_uv.not_ge]
      rw [cutMetricSum_eq_left_of_lt htail hab.le h_le, ih, abs_of_neg (sub_neg.mpr h_uv),
        abs_of_nonpos (sub_nonpos.mpr (h_le v hv'))]
      ring
    · have h_vu : v < u := h_lt u hu'
      have ih := cutMetricSum_eq_abs_sub htail (by simp : b ∈ b :: t) hu'
      rw [cutMetricSum_symm]
      simp only [cutMetricSum_cons_cons, le_refl, ↓reduceIte, h_vu.not_ge]
      rw [cutMetricSum_eq_left_of_lt htail hab.le h_le, ih, abs_of_nonneg (sub_nonneg.mpr h_vu.le),
        abs_of_nonpos (sub_nonpos.mpr (h_le u hu'))]
      ring
    · have h_au : ¬ u ≤ a := (h_lt u hu').not_ge
      have h_av : ¬ v ≤ a := (h_lt v hv').not_ge
      simp only [cutMetricSum_cons_cons, h_au, h_av, ↓reduceIte, sub_self, sq, mul_zero, zero_add]
      exact cutMetricSum_eq_abs_sub htail hu' hv'

private def cutDistMatrix {ι : Type*} (l : List ℝ) (x : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun j k ↦ cutMetricSum l (x j) (x k)

private def centerIndVec {ι : Type*} [Fintype ι] (x : ι → ℝ) (a : ℝ) (j : ι) : ℝ :=
  (if x j ≤ a then (1 : ℝ) else 0) -
    (Fintype.card ι : ℝ)⁻¹ * ∑ i, if x i ≤ a then (1 : ℝ) else 0

private lemma doubleCenter_mul_apply {ι : Type*} [Fintype ι] (u v : ι → ℝ) (j k : ι) :
    doubleCenter (Matrix.of fun p q ↦ u p * v q) j k =
      (u j - (Fintype.card ι : ℝ)⁻¹ * ∑ i, u i) *
        (v k - (Fintype.card ι : ℝ)⁻¹ * ∑ i, v i) := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨j⟩).ne'
  simp only [doubleCenter_apply, Matrix.of_apply, ← Finset.mul_sum, ← Finset.sum_mul]
  field_simp [hn]
  ring

private lemma doubleCenter_cutDistMatrix_cons_cons {ι : Type*} [Fintype ι]
    (a b : ℝ) (t : List ℝ) (x : ι → ℝ) (j k : ι) :
    doubleCenter (cutDistMatrix (a :: b :: t) x) j k =
      -(2 * (b - a)) * (centerIndVec x a j * centerIndVec x a k) +
        doubleCenter (cutDistMatrix (b :: t) x) j k := by
  have hmat : cutDistMatrix (a :: b :: t) x =
      (Matrix.of fun p q ↦
        (b - a) * (if x p ≤ a then (1 : ℝ) else 0) ^ 2 +
          (b - a) * (if x q ≤ a then (1 : ℝ) else 0) ^ 2) -
        (2 * (b - a)) • Matrix.of (fun p q ↦
          (if x p ≤ a then (1 : ℝ) else 0) * (if x q ≤ a then (1 : ℝ) else 0)) +
        cutDistMatrix (b :: t) x := by
    ext p q
    simp only [cutDistMatrix, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, cutMetricSum_cons_cons]
    ring
  rw [hmat, doubleCenter_add, doubleCenter_sub, doubleCenter_eq_zero_of_add, zero_sub,
    doubleCenter_smul]
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
    doubleCenter_mul_apply, centerIndVec]
  ring

private lemma sum_outer_mul_doubleCenter_cutDistMatrix_nonpos {ι : Type*} [Fintype ι]
    (y : ι → ℝ) (u : ι → ℝ) :
    ∀ {l : List ℝ}, l.Pairwise (· < ·) →
      ∑ j, ∑ k, (u j * u k) * doubleCenter (cutDistMatrix l y) j k ≤ 0
  | [], _ => by simp [cutDistMatrix]
  | [_], _ => by simp [cutDistMatrix]
  | a :: b :: t, hl => by
    obtain ⟨h_lt, htail⟩ := List.pairwise_cons.mp hl
    have hba : 0 ≤ b - a := sub_nonneg.mpr (h_lt b (by simp)).le
    have ih := sum_outer_mul_doubleCenter_cutDistMatrix_nonpos y u htail
    have hsplit : ∑ j, ∑ k, (u j * u k) * doubleCenter (cutDistMatrix (a :: b :: t) y) j k =
        -(2 * (b - a)) * (∑ j, u j * centerIndVec y a j) ^ 2 +
          ∑ j, ∑ k, (u j * u k) * doubleCenter (cutDistMatrix (b :: t) y) j k := by
      simp_rw [doubleCenter_cutDistMatrix_cons_cons, mul_add, Finset.sum_add_distrib]
      congr 1
      have hsq : ∑ j, ∑ k, (u j * u k) *
          (-(2 * (b - a)) * (centerIndVec y a j * centerIndVec y a k)) =
          -(2 * (b - a)) *
            ∑ j, ∑ k, (u j * centerIndVec y a j) * (u k * centerIndVec y a k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      rw [hsq, ← Finset.sum_mul_sum, sq]
    rw [hsplit]
    have hterm : -(2 * (b - a)) * (∑ j, u j * centerIndVec y a j) ^ 2 ≤ 0 := by
      nlinarith [sq_nonneg (∑ j, u j * centerIndVec y a j)]
    linarith

private lemma sum_doubleCenter_cutDistMatrix_mul_nonneg {ι : Type*} [Fintype ι]
    (x : ι → ℝ) (B : Matrix ι ι ℝ)
    (hB : ∀ u : ι → ℝ, ∑ j, ∑ k, (u j * u k) * B j k ≤ 0) :
    ∀ {l : List ℝ}, l.Pairwise (· < ·) →
      0 ≤ ∑ j, ∑ k, doubleCenter (cutDistMatrix l x) j k * B j k
  | [], _ => by simp [cutDistMatrix]
  | [_], _ => by simp [cutDistMatrix]
  | a :: b :: t, hl => by
    obtain ⟨h_lt, htail⟩ := List.pairwise_cons.mp hl
    have hba : 0 ≤ b - a := sub_nonneg.mpr (h_lt b (by simp)).le
    have ih := sum_doubleCenter_cutDistMatrix_mul_nonneg x B hB htail
    have hsplit : ∑ j, ∑ k, doubleCenter (cutDistMatrix (a :: b :: t) x) j k * B j k =
        -(2 * (b - a)) * ∑ j, ∑ k, (centerIndVec x a j * centerIndVec x a k) * B j k +
          ∑ j, ∑ k, doubleCenter (cutDistMatrix (b :: t) x) j k * B j k := by
      simp_rw [doubleCenter_cutDistMatrix_cons_cons, add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hsplit]
    have hu := hB (centerIndVec x a)
    have hterm : 0 ≤ -(2 * (b - a)) *
        ∑ j, ∑ k, (centerIndVec x a j * centerIndVec x a k) * B j k := by nlinarith
    linarith

/-- **One-dimensional real nonnegativity of squared empirical distance covariance**:
for any finite real samples `x, y : ι → ℝ`, `0 ≤ empiricalDistCovSq x y`. -/
theorem empiricalDistCovSq_nonneg_real {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    0 ≤ empiricalDistCovSq x y := by
  classical
  let lx : List ℝ := (Finset.univ.image x).sort (· ≤ ·)
  let ly : List ℝ := (Finset.univ.image y).sort (· ≤ ·)
  have hlx : lx.Pairwise (· < ·) := ((Finset.univ.image x).sortedLT_sort).pairwise
  have hly : ly.Pairwise (· < ·) := ((Finset.univ.image y).sortedLT_sort).pairwise
  have hdx : distMatrix x = cutDistMatrix lx x := by
    ext j k
    have hj : x j ∈ lx := by simp [lx]
    have hk : x k ∈ lx := by simp [lx]
    rw [distMatrix_apply, Real.dist_eq, cutDistMatrix, Matrix.of_apply,
      cutMetricSum_eq_abs_sub hlx hj hk]
  have hdy : distMatrix y = cutDistMatrix ly y := by
    ext j k
    have hj : y j ∈ ly := by simp [ly]
    have hk : y k ∈ ly := by simp [ly]
    rw [distMatrix_apply, Real.dist_eq, cutDistMatrix, Matrix.of_apply,
      cutMetricSum_eq_abs_sub hly hj hk]
  rw [empiricalDistCovSq_def, hdx, hdy]
  exact mul_nonneg (by positivity)
    (sum_doubleCenter_cutDistMatrix_mul_nonneg x (doubleCenter (cutDistMatrix ly y))
      (fun u ↦ sum_outer_mul_doubleCenter_cutDistMatrix_nonpos y u hly) hlx)

/-- On `ℝ`, the square of empirical distance covariance equals squared empirical distance
covariance. -/
theorem empiricalDistCov_sq_eq_real {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    empiricalDistCov x y ^ 2 = empiricalDistCovSq x y := by
  rw [empiricalDistCov_def, Real.sq_sqrt (empiricalDistCovSq_nonneg_real x y)]

/-- On `ℝ`, squared empirical distance correlation equals the square of empirical distance
correlation. -/
theorem empiricalDistCorr_sq_eq_real {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    empiricalDistCorr x y ^ 2 = empiricalDistCorrSq x y :=
  empiricalDistCorr_sq_eq_of_nonneg (empiricalDistCovSq_nonneg_real x y)

/-- **Non-degeneracy of empirical distance variance in any metric space**:
`empiricalDistVarSq x = 0` if and only if `x` is constant. -/
theorem empiricalDistVarSq_eq_zero_iff {ι α : Type*} [Fintype ι] [MetricSpace α] (x : ι → α) :
    empiricalDistVarSq x = 0 ↔ ∀ i j, x i = x j := by
  constructor
  · intro hv i j
    have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) ^ 2 := by
      have hc : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
      positivity
    rw [empiricalDistVarSq_def, empiricalDistCovSq_def, mul_eq_zero] at hv
    rcases hv with hinv | hsum
    · exact absurd hinv (inv_ne_zero hn_pos.ne')
    · have hsq_sum : ∑ p : ι, ∑ q : ι, (doubleCenter (distMatrix x) p q) ^ 2 = 0 := by
        simpa only [sq] using hsum
      have hzero : ∀ p q : ι, doubleCenter (distMatrix x) p q = 0 := by
        have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦
          Finset.sum_nonneg fun q _ ↦ sq_nonneg (doubleCenter (distMatrix x) p q)).mp hsq_sum
        intro p q
        have hcol := (Finset.sum_eq_zero_iff_of_nonneg fun q' _ ↦
          sq_nonneg (doubleCenter (distMatrix x) p q')).mp (hrow p (Finset.mem_univ p))
        exact sq_eq_zero_iff.mp (hcol q (Finset.mem_univ q))
      let r : ι → ℝ := fun p ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ l, dist (x p) (x l)
      let g : ℝ := ((Fintype.card ι : ℝ) ^ 2)⁻¹ * ∑ p, ∑ l, dist (x p) (x l)
      have hcol_eq : ∀ q : ι, (Fintype.card ι : ℝ)⁻¹ * ∑ p, dist (x p) (x q) = r q := fun q ↦ by
        simp only [r, dist_comm]
      have h_entry : ∀ p q : ι, dist (x p) (x q) = r p + r q - g := fun p q ↦ by
        have h := hzero p q
        rw [doubleCenter_apply] at h
        simp only [distMatrix_apply] at h
        rw [hcol_eq q] at h
        change dist (x p) (x q) - r p - r q + g = 0 at h
        linarith
      have hi := h_entry i i
      have hj := h_entry j j
      have hij := h_entry i j
      rw [dist_self] at hi hj
      exact dist_eq_zero.mp (by linarith)
  · intro hconst
    by_cases hne : Nonempty ι
    · obtain ⟨i₀⟩ := hne
      have hx : x = fun _ ↦ x i₀ := funext fun i ↦ hconst i i₀
      rw [hx, empiricalDistVarSq_const]
    · have hc : Fintype.card ι = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne)
      simp [empiricalDistVarSq_def, empiricalDistCovSq_def, hc]

/-- **One-dimensional real non-degeneracy**: `empiricalDistVarSq x = 0` for `x : ι → ℝ` if and
only if `x` is constant. -/
theorem empiricalDistVarSq_eq_zero_iff_real {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    empiricalDistVarSq x = 0 ↔ ∀ i j, x i = x j :=
  empiricalDistVarSq_eq_zero_iff x

/-- Any nonconstant finite sample in a metric space has empirical distance correlation `1` with
itself. -/
theorem empiricalDistCorr_self {ι α : Type*} [Fintype ι] [MetricSpace α] {x : ι → α}
    (hx : ∃ i j, x i ≠ x j) : empiricalDistCorr x x = 1 := by
  have hv_ne : empiricalDistVarSq x ≠ 0 := by
    intro h0
    obtain ⟨i, j, hij⟩ := hx
    exact hij ((empiricalDistVarSq_eq_zero_iff x).mp h0 i j)
  have hv_pos : 0 < empiricalDistVarSq x :=
    (empiricalDistVarSq_nonneg x).lt_of_ne' hv_ne
  have hcov_pos : 0 < empiricalDistCov x x := by
    rw [empiricalDistCov_def, ← empiricalDistVarSq_def]
    exact Real.sqrt_pos.mpr hv_pos
  rw [empiricalDistCorr_def, empiricalDistStd_def, Real.mul_self_sqrt hcov_pos.le,
    div_self hcov_pos.ne']

/-- Any nonconstant finite real sample has empirical distance correlation `1` with itself. -/
theorem empiricalDistCorr_self_real {ι : Type*} [Fintype ι] {x : ι → ℝ}
    (hx : ∃ i j, x i ≠ x j) : empiricalDistCorr x x = 1 :=
  empiricalDistCorr_self hx

/-- Any nonconstant finite real sample has empirical distance correlation `1` with every nonzero
affine transformation `i ↦ a * x i + c`. -/
theorem empiricalDistCorr_affine_self_real {ι : Type*} [Fintype ι] {x : ι → ℝ}
    (hx : ∃ i j, x i ≠ x j) {a : ℝ} (ha : a ≠ 0) (c : ℝ) :
    empiricalDistCorr x (fun i ↦ a * x i + c) = 1 := by
  have hsmul : empiricalDistCorr (fun i ↦ (1 : ℝ) • x i + 0) (fun i ↦ a • x i + c) =
      empiricalDistCorr x x :=
    empiricalDistCorr_smul_add one_ne_zero ha x x 0 c
  simpa only [one_smul, add_zero, smul_eq_mul, one_mul] using
    hsmul.trans (empiricalDistCorr_self_real hx)

end RealCutMetric

/-! ### 4. Concrete Separation Examples -/

section Examples

/-- Exact evaluation `empiricalDistCovSq ![(-1 : ℝ), 0, 1] ![(1 : ℝ), 0, 1] = 8 / 81`. -/
theorem empiricalDistCovSq_finThree_witness :
    empiricalDistCovSq ![(-1 : ℝ), 0, 1] ![(1 : ℝ), 0, 1] = 8 / 81 := by
  rw [empiricalDistCovSq_def]
  simp only [Fin.sum_univ_three, doubleCenter_apply, distMatrix_apply, Fintype.card_fin,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Real.dist_eq]
  norm_num

/-- Exact evaluation `empiricalDistVarSq ![(-1 : ℝ), 0, 1] = 40 / 81`. -/
theorem empiricalDistVarSq_finThree_sym :
    empiricalDistVarSq ![(-1 : ℝ), 0, 1] = 40 / 81 := by
  rw [empiricalDistVarSq_def, empiricalDistCovSq_def]
  simp only [Fin.sum_univ_three, doubleCenter_apply, distMatrix_apply, Fintype.card_fin,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Real.dist_eq]
  norm_num

/-- Exact evaluation `empiricalDistVarSq ![(1 : ℝ), 0, 1] = 16 / 81`. -/
theorem empiricalDistVarSq_finThree_sq :
    empiricalDistVarSq ![(1 : ℝ), 0, 1] = 16 / 81 := by
  rw [empiricalDistVarSq_def, empiricalDistCovSq_def]
  simp only [Fin.sum_univ_three, doubleCenter_apply, distMatrix_apply, Fintype.card_fin,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Real.dist_eq]
  norm_num

/-- **Nonlinear dependence separation example**: for `x = ![-1, 0, 1]` and `y = ![1, 0, 1]` on
`Fin 3`, the sample mean of `x` is `0` and the centered sample covariance vanishes, yet both the
squared empirical distance covariance and empirical distance correlation are strictly positive. -/
theorem empiricalDistCorr_separation_finThree :
    let x : Fin 3 → ℝ := ![(-1 : ℝ), 0, 1]
    let y : Fin 3 → ℝ := ![(1 : ℝ), 0, 1]
    (∑ i, x i) / 3 = 0 ∧
    (∑ i, (x i - (∑ j, x j) / 3) * (y i - (∑ j, y j) / 3)) = 0 ∧
    0 < empiricalDistCovSq x y ∧
    0 < empiricalDistCorr x y := by
  intro x y
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [x, Fin.sum_univ_three]
  · simp [x, y, Fin.sum_univ_three]
  · rw [empiricalDistCovSq_finThree_witness]
    norm_num
  · rw [empiricalDistCorr_def, empiricalDistCov_def, empiricalDistStd_def,
      empiricalDistStd_def, empiricalDistCov_def, empiricalDistCov_def,
      ← empiricalDistVarSq_def, ← empiricalDistVarSq_def,
      empiricalDistCovSq_finThree_witness, empiricalDistVarSq_finThree_sym,
      empiricalDistVarSq_finThree_sq]
    positivity

/-- Constant-sample example: `(fun _ : Fin 3 ↦ (1 : ℝ))` has zero empirical distance correlation
with `![(1 : ℝ), 0, 1]`. -/
theorem empiricalDistCorr_const_finThree :
    empiricalDistCorr (fun _ : Fin 3 ↦ (1 : ℝ)) ![(1 : ℝ), 0, 1] = 0 :=
  empiricalDistCorr_const_left 1 ![(1 : ℝ), 0, 1]

end Examples

end ProbabilityTheory

end
