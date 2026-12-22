module

public import PaperLib.Probability.Combinatorics.RandomPermutation.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Similarity-Graph Two-Sample Invariants, Gram Identities, and Permutation Moments

Finite-sample algebraic and permutation-moment theory of weighted similarity-graph two-sample
tests on $N = m + n$ pooled observations:
1. **Weight matrix operations and graph invariants**: symmetrization `graphSymmetrize`, hollow
   predicate `IsHollowMatrix`, vertex row sums `graphRowSum`, total weight invariants
   `graphWeightSum1` ($W_1$), `graphWeightSum2` ($W_2$), `graphWeightSum3` ($W_3$), centered
   bilinear invariants `graphCenteredWeight2` ($\widetilde{W}_2$) and `graphCenteredWeight3`
   ($\widetilde{W}_3$), centered row-sum vector `graphCenteredRowVec` ($\widetilde{W}_{i\cdot}$),
   and double-centered edge-residual matrix `graphDoubleCenteredMatrix` ($\widehat{\mathbf{W}}$).
2. **Exact Euclidean and Frobenius Gram-matrix identities**: representation of $\widetilde{W}_3$
   as the Euclidean inner product of centered row-sum vectors, zero row/column sums of
   $\widehat{\mathbf{W}}$, and representation of $\widetilde{W}_2 - \frac{2}{N - 2}\widetilde{W}_3$
   as the Frobenius inner product of double-centered weight matrices.
3. **Sample split, within-sample edge-weight sums, and exact permutation moments**: canonical
   index partition `graphSampleX` and `graphSampleY`, within-sample statistics `graphStatX` ($U_x$)
   and `graphStatY` ($U_y$), invariance under `graphSymmetrize`, pointwise Hoeffding projections,
   and exact expectations and covariances under `Equiv.Perm.uniformMeasure (Fin N)`.

## Main declarations

- `ProbabilityTheory.graphSymmetrize`, `ProbabilityTheory.IsHollowMatrix`,
  `ProbabilityTheory.graphRowSum`, `ProbabilityTheory.graphWeightSum1`,
  `ProbabilityTheory.graphWeightSum2`, `ProbabilityTheory.graphWeightSum3`,
  `ProbabilityTheory.graphCenteredWeight2`, `ProbabilityTheory.graphCenteredWeight3`,
  `ProbabilityTheory.graphCenteredRowVec`, `ProbabilityTheory.graphDoubleCenteredMatrix`.
- `ProbabilityTheory.sum_mul_graphCenteredRowVec_eq_graphCenteredWeight3`,
  `ProbabilityTheory.sum_sq_graphCenteredRowVec_eq_graphCenteredWeight3`,
  `ProbabilityTheory.graphRowSum_graphDoubleCenteredMatrix_eq_zero`,
  `ProbabilityTheory.sum_col_graphDoubleCenteredMatrix_eq_zero`,
  `ProbabilityTheory.graphWeightSum2_graphDoubleCenteredMatrix_eq`.
- `ProbabilityTheory.graphSampleX`, `ProbabilityTheory.graphSampleY`,
  `ProbabilityTheory.graphStatX`, `ProbabilityTheory.graphStatY`,
  `ProbabilityTheory.graphMeanX`, `ProbabilityTheory.graphMeanY`,
  `ProbabilityTheory.graphScaleC`, `ProbabilityTheory.graphCovXX`,
  `ProbabilityTheory.graphCovYY`, `ProbabilityTheory.graphCovXY`,
  `ProbabilityTheory.graphStatX_sub_graphMeanX_eq`,
  `ProbabilityTheory.graphStatY_sub_graphMeanY_eq`,
  `ProbabilityTheory.graphStatY_sub_graphMeanY_eq_sampleX`,
  `ProbabilityTheory.integral_graphStatX_uniformMeasure`,
  `ProbabilityTheory.integral_graphStatY_uniformMeasure`,
  `ProbabilityTheory.integral_sum_graphCenteredRowVec_mul_uniformMeasure`,
  `ProbabilityTheory.integral_graphStatX_doubleCentered_mul_sum_rowVec_eq_zero`,
  `ProbabilityTheory.integral_graphStatX_doubleCentered_mul_doubleCentered_uniformMeasure`,
  `ProbabilityTheory.cov_graphStatX_graphStatY_uniformMeasure`,
  `ProbabilityTheory.cov_graphStatX_graphStatX_uniformMeasure`,
  `ProbabilityTheory.cov_graphStatY_graphStatY_uniformMeasure`.

## References

* Zexi Cai, Wenbo Fei, Doudou Zhou, *MATES: Multi-view Aggregated Two-Sample Test*,
  arXiv:2412.16684 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped Finset

namespace ProbabilityTheory

/-! ### 1. Weight Matrix Operations and Graph Invariants -/

section WeightInvariants
variable {N : ℕ}

/-- Symmetrizes a weight matrix `W` via $\frac{1}{2}(W + W^{\mathsf{T}})$. -/
def graphSymmetrize (W : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (2 : ℝ)⁻¹ • (W + W.transpose)

/-- Definitional unfolding of `graphSymmetrize`. -/
theorem graphSymmetrize_def (W : Matrix (Fin N) (Fin N) ℝ) :
    graphSymmetrize W = (2 : ℝ)⁻¹ • (W + W.transpose) := rfl

/-- Entrywise evaluation of `graphSymmetrize`. -/
@[simp, grind =] theorem graphSymmetrize_apply (W : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    graphSymmetrize W i j = (2 : ℝ)⁻¹ * (W i j + W j i) := rfl

/-- The symmetrized weight matrix `graphSymmetrize W` is always symmetric. -/
@[simp] theorem isSymm_graphSymmetrize (W : Matrix (Fin N) (Fin N) ℝ) :
    (graphSymmetrize W).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, graphSymmetrize_apply, add_comm]

/-- If `W` is already symmetric, `graphSymmetrize W = W`. -/
theorem graphSymmetrize_eq_self {W : Matrix (Fin N) (Fin N) ℝ} (hW : W.IsSymm) :
    graphSymmetrize W = W := by ext i j; rw [graphSymmetrize_apply, ← hW.apply i j]; ring

/-- A weight matrix `W` is hollow if all its diagonal entries vanish ($\forall i,\, W_{ii} = 0$). -/
def IsHollowMatrix (W : Matrix (Fin N) (Fin N) ℝ) : Prop := ∀ i : Fin N, W i i = 0

/-- Definitional unfolding of `IsHollowMatrix`. -/
theorem isHollowMatrix_def (W : Matrix (Fin N) (Fin N) ℝ) :
    IsHollowMatrix W ↔ ∀ i : Fin N, W i i = 0 := Iff.rfl

/-- Diagonal vanishing characterization of `IsHollowMatrix`. -/
@[simp, grind =] theorem isHollowMatrix_iff (W : Matrix (Fin N) (Fin N) ℝ) :
    IsHollowMatrix W ↔ ∀ i : Fin N, W i i = 0 := Iff.rfl

/-- Diagonal entries of a hollow matrix vanish. -/
theorem IsHollowMatrix.apply_self {W : Matrix (Fin N) (Fin N) ℝ} (hW : IsHollowMatrix W)
    (i : Fin N) : W i i = 0 := hW i

/-- Symmetrizing a hollow matrix preserves hollowness. -/
theorem isHollowMatrix_graphSymmetrize {W : Matrix (Fin N) (Fin N) ℝ} (hW : IsHollowMatrix W) :
    IsHollowMatrix (graphSymmetrize W) := fun i ↦ by simp [hW i]

/-- The $i$-th row sum $W_{i\cdot} = \sum_{j=1}^N W_{ij}$ of a weight matrix `W`. -/
def graphRowSum (W : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) : ℝ := ∑ j : Fin N, W i j

/-- Definitional unfolding of `graphRowSum`. -/
theorem graphRowSum_def (W : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    graphRowSum W i = ∑ j : Fin N, W i j := rfl

/-- Pointwise evaluation of `graphRowSum`. -/
@[simp, grind =] theorem graphRowSum_apply (W : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    graphRowSum W i = ∑ j : Fin N, W i j := rfl

/-- For a symmetric matrix `W`, summing the $j$-th column equals `graphRowSum W j`. -/
theorem sum_col_eq_graphRowSum {W : Matrix (Fin N) (Fin N) ℝ} (hW : W.IsSymm) (j : Fin N) :
    (∑ i : Fin N, W i j) = graphRowSum W j :=
  Finset.sum_congr rfl fun i _ ↦ by simpa using (hW.apply i j).symm

/-- Total edge-weight sum $W_1 = \sum_{i=1}^N \sum_{j=1}^N W_{ij}$. -/
def graphWeightSum1 (W : Matrix (Fin N) (Fin N) ℝ) : ℝ := ∑ i : Fin N, ∑ j : Fin N, W i j

/-- Definitional unfolding of `graphWeightSum1`. -/
theorem graphWeightSum1_def (W : Matrix (Fin N) (Fin N) ℝ) :
    graphWeightSum1 W = ∑ i : Fin N, ∑ j : Fin N, W i j := rfl

/-- Expresses `graphWeightSum1 W` as the sum of vertex row sums $\sum_i W_{i\cdot}$. -/
theorem graphWeightSum1_eq_sum_graphRowSum (W : Matrix (Fin N) (Fin N) ℝ) :
    graphWeightSum1 W = ∑ i : Fin N, graphRowSum W i := rfl

/-- Transposing `W` preserves `graphWeightSum1`. -/
@[simp] theorem graphWeightSum1_transpose (W : Matrix (Fin N) (Fin N) ℝ) :
    graphWeightSum1 W.transpose = graphWeightSum1 W := by
  simpa [graphWeightSum1] using Finset.sum_comm

/-- Symmetrizing `W` preserves `graphWeightSum1`. -/
@[simp] theorem graphWeightSum1_graphSymmetrize (W : Matrix (Fin N) (Fin N) ℝ) :
    graphWeightSum1 (graphSymmetrize W) = graphWeightSum1 W := by
  simp only [graphWeightSum1, graphSymmetrize_apply, ← Finset.mul_sum, Finset.sum_add_distrib]
  have htr : (∑ x : Fin N, ∑ y : Fin N, W y x) = ∑ x : Fin N, ∑ y : Fin N, W x y :=
    Finset.sum_comm
  rw [htr]; ring

/-- Frobenius inner product $W_2(W, W') = \sum_{i=1}^N \sum_{j=1}^N W_{ij} W'_{ij}$. -/
def graphWeightSum2 (W W' : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, W i j * W' i j

/-- Definitional unfolding of `graphWeightSum2`. -/
theorem graphWeightSum2_def (W W' : Matrix (Fin N) (Fin N) ℝ) :
    graphWeightSum2 W W' = ∑ i : Fin N, ∑ j : Fin N, W i j * W' i j := rfl

/-- Symmetry of `graphWeightSum2`. -/
theorem graphWeightSum2_comm (W W' : Matrix (Fin N) (Fin N) ℝ) :
    graphWeightSum2 W W' = graphWeightSum2 W' W := by simp only [graphWeightSum2, mul_comm]

/-- Shared-vertex two-edge weight sum $W_3(W, W') = \sum_{i,j,r=1}^N W_{ij} W'_{ir}$. -/
def graphWeightSum3 (W W' : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, ∑ r : Fin N, W i j * W' i r

/-- Definitional unfolding of `graphWeightSum3`. -/
theorem graphWeightSum3_def (W W' : Matrix (Fin N) (Fin N) ℝ) :
    graphWeightSum3 W W' = ∑ i : Fin N, ∑ j : Fin N, ∑ r : Fin N, W i j * W' i r := rfl

/-- Factorizes $W_3(W, W')$ into the inner product of row sums $\sum_i W_{i\cdot} W'_{i\cdot}$. -/
theorem graphWeightSum3_eq_sum_mul_graphRowSum (W W' : Matrix (Fin N) (Fin N) ℝ) :
    graphWeightSum3 W W' = ∑ i : Fin N, graphRowSum W i * graphRowSum W' i := by
  simp only [graphWeightSum3, graphRowSum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [Finset.mul_sum]

/-- Symmetry of `graphWeightSum3`. -/
theorem graphWeightSum3_comm (W W' : Matrix (Fin N) (Fin N) ℝ) :
    graphWeightSum3 W W' = graphWeightSum3 W' W := by
  simp only [graphWeightSum3_eq_sum_mul_graphRowSum, mul_comm]

/-- Centered Frobenius weight invariant $\widetilde{W}_2 = W_2 - W_1(W)W_1(W')/(N(N-1))$. -/
def graphCenteredWeight2 (W W' : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  graphWeightSum2 W W' - graphWeightSum1 W * graphWeightSum1 W' / ((N : ℝ) * ((N : ℝ) - 1))

/-- Definitional unfolding of `graphCenteredWeight2`. -/
theorem graphCenteredWeight2_def (W W' : Matrix (Fin N) (Fin N) ℝ) :
    graphCenteredWeight2 W W' =
      graphWeightSum2 W W' - graphWeightSum1 W * graphWeightSum1 W' / ((N : ℝ) * ((N : ℝ) - 1)) :=
  rfl

/-- Symmetry of `graphCenteredWeight2`. -/
theorem graphCenteredWeight2_comm (W W' : Matrix (Fin N) (Fin N) ℝ) :
    graphCenteredWeight2 W W' = graphCenteredWeight2 W' W := by
  rw [graphCenteredWeight2, graphCenteredWeight2, graphWeightSum2_comm,
    mul_comm (graphWeightSum1 W)]

/-- Centered row-sum inner product invariant $\widetilde{W}_3 = W_3 - W_1(W)W_1(W')/N$. -/
def graphCenteredWeight3 (W W' : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  graphWeightSum3 W W' - graphWeightSum1 W * graphWeightSum1 W' / (N : ℝ)

/-- Definitional unfolding of `graphCenteredWeight3`. -/
theorem graphCenteredWeight3_def (W W' : Matrix (Fin N) (Fin N) ℝ) :
    graphCenteredWeight3 W W' =
      graphWeightSum3 W W' - graphWeightSum1 W * graphWeightSum1 W' / (N : ℝ) := rfl

/-- Symmetry of `graphCenteredWeight3`. -/
theorem graphCenteredWeight3_comm (W W' : Matrix (Fin N) (Fin N) ℝ) :
    graphCenteredWeight3 W W' = graphCenteredWeight3 W' W := by
  rw [graphCenteredWeight3, graphCenteredWeight3, graphWeightSum3_comm,
    mul_comm (graphWeightSum1 W)]

/-- Centered vertex row-sum vector $\widetilde{W}_{i\cdot} = W_{i\cdot} - W_1(W) / N$. -/
def graphCenteredRowVec (W : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) : ℝ :=
  graphRowSum W i - graphWeightSum1 W / (N : ℝ)

/-- Definitional unfolding of `graphCenteredRowVec`. -/
theorem graphCenteredRowVec_def (W : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    graphCenteredRowVec W i = graphRowSum W i - graphWeightSum1 W / (N : ℝ) := rfl

/-- Pointwise evaluation of `graphCenteredRowVec`. -/
@[simp, grind =] theorem graphCenteredRowVec_apply (W : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    graphCenteredRowVec W i = graphRowSum W i - graphWeightSum1 W / (N : ℝ) := rfl

/-- The entries of `graphCenteredRowVec W` sum to zero for $N \ge 1$. -/
theorem sum_graphCenteredRowVec_eq_zero (hN : 1 ≤ N) (W : Matrix (Fin N) (Fin N) ℝ) :
    (∑ i : Fin N, graphCenteredRowVec W i) = 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [graphCenteredRowVec_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← graphWeightSum1_eq_sum_graphRowSum]
  rw [mul_div_cancel₀ _ hN0, sub_self]

/-- Double-centered hollow edge-residual matrix $\widehat{\mathbf{W}}$. -/
def graphDoubleCenteredMatrix (W : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0
    else W i j - graphWeightSum1 W / ((N : ℝ) * ((N : ℝ) - 1)) -
      (graphCenteredRowVec W i + graphCenteredRowVec W j) / ((N : ℝ) - 2)

/-- Definitional unfolding of `graphDoubleCenteredMatrix`. -/
theorem graphDoubleCenteredMatrix_def (W : Matrix (Fin N) (Fin N) ℝ) :
    graphDoubleCenteredMatrix W = Matrix.of fun i j ↦ if i = j then 0
      else W i j - graphWeightSum1 W / ((N : ℝ) * ((N : ℝ) - 1)) -
        (graphCenteredRowVec W i + graphCenteredRowVec W j) / ((N : ℝ) - 2) := rfl

/-- Entrywise evaluation of `graphDoubleCenteredMatrix`. -/
@[simp, grind =]
theorem graphDoubleCenteredMatrix_apply (W : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    graphDoubleCenteredMatrix W i j = if i = j then 0
      else W i j - graphWeightSum1 W / ((N : ℝ) * ((N : ℝ) - 1)) -
        (graphCenteredRowVec W i + graphCenteredRowVec W j) / ((N : ℝ) - 2) := rfl

/-- Diagonal entries of `graphDoubleCenteredMatrix W` vanish. -/
theorem graphDoubleCenteredMatrix_apply_self (W : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    graphDoubleCenteredMatrix W i i = 0 := by simp [graphDoubleCenteredMatrix]

/-- Off-diagonal evaluation of `graphDoubleCenteredMatrix W`. -/
theorem graphDoubleCenteredMatrix_apply_of_ne (W : Matrix (Fin N) (Fin N) ℝ) {i j : Fin N}
    (hij : i ≠ j) :
    graphDoubleCenteredMatrix W i j = W i j - graphWeightSum1 W / ((N : ℝ) * ((N : ℝ) - 1)) -
      (graphCenteredRowVec W i + graphCenteredRowVec W j) / ((N : ℝ) - 2) := by
  simp [graphDoubleCenteredMatrix, hij]

end WeightInvariants

/-! ### 2. Exact Euclidean and Frobenius Gram-Matrix Identities -/

section GramIdentities
variable {N : ℕ}

/-- The Euclidean inner product of `graphCenteredRowVec W` and `graphCenteredRowVec W'` equals
`graphCenteredWeight3 W W'`. -/
theorem sum_mul_graphCenteredRowVec_eq_graphCenteredWeight3 (hN : 1 ≤ N)
    (W W' : Matrix (Fin N) (Fin N) ℝ) :
    (∑ i : Fin N, graphCenteredRowVec W i * graphCenteredRowVec W' i) =
      graphCenteredWeight3 W W' := by
  have hstep (i : Fin N) : graphCenteredRowVec W i * graphCenteredRowVec W' i =
      graphRowSum W i * graphRowSum W' i -
        (graphWeightSum1 W' / (N : ℝ)) * graphCenteredRowVec W i -
        (graphWeightSum1 W / (N : ℝ)) * graphRowSum W' i := by
    simp only [graphCenteredRowVec_apply]; ring
  simp_rw [hstep, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_graphCenteredRowVec_eq_zero hN W, mul_zero, sub_zero,
    ← graphWeightSum3_eq_sum_mul_graphRowSum, ← graphWeightSum1_eq_sum_graphRowSum,
    graphCenteredWeight3_def]; ring

/-- The squared Euclidean norm of `graphCenteredRowVec W` equals `graphCenteredWeight3 W W`. -/
theorem sum_sq_graphCenteredRowVec_eq_graphCenteredWeight3 (hN : 1 ≤ N)
    (W : Matrix (Fin N) (Fin N) ℝ) :
    (∑ i : Fin N, (graphCenteredRowVec W i) ^ 2) = graphCenteredWeight3 W W := by
  simp_rw [sq]; exact sum_mul_graphCenteredRowVec_eq_graphCenteredWeight3 hN W W

/-- If `W` is symmetric, then `graphDoubleCenteredMatrix W` is symmetric. -/
theorem isSymm_graphDoubleCenteredMatrix {W : Matrix (Fin N) (Fin N) ℝ} (hW : W.IsSymm) :
    (graphDoubleCenteredMatrix W).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, graphDoubleCenteredMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, Ne.symm hij, ↓reduceIte, hW.apply i j, add_comm (graphCenteredRowVec W j)]

/-- `graphDoubleCenteredMatrix W` is always a hollow matrix. -/
theorem isHollowMatrix_graphDoubleCenteredMatrix (W : Matrix (Fin N) (Fin N) ℝ) :
    IsHollowMatrix (graphDoubleCenteredMatrix W) := graphDoubleCenteredMatrix_apply_self W

/-- For $N \ge 3$ and any hollow matrix `W`, every row sum of `graphDoubleCenteredMatrix W`
vanishes. -/
theorem graphRowSum_graphDoubleCenteredMatrix_eq_zero (hN : 3 ≤ N)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : IsHollowMatrix W) (i : Fin N) :
    graphRowSum (graphDoubleCenteredMatrix W) i = 0 := by
  have hN1_le : 1 ≤ N := by omega
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN3_cast : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
  have hN2 : (N : ℝ) - 2 ≠ 0 := by linarith
  rw [graphRowSum_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    graphDoubleCenteredMatrix_apply_self, zero_add]
  have hcongr : ∀ j ∈ Finset.univ.erase i, graphDoubleCenteredMatrix W i j =
      W i j - graphWeightSum1 W / ((N : ℝ) * ((N : ℝ) - 1)) -
        (graphCenteredRowVec W i + graphCenteredRowVec W j) / ((N : ℝ) - 2) :=
    fun j hj ↦ graphDoubleCenteredMatrix_apply_of_ne W (Finset.mem_erase.mp hj).1.symm
  rw [Finset.sum_congr rfl hcongr]
  have hW_erase : (∑ j ∈ Finset.univ.erase i, W i j) = graphRowSum W i := by
    rw [graphRowSum_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hW i, zero_add]
  have hvec_erase :
      (∑ j ∈ Finset.univ.erase i, graphCenteredRowVec W j) = -graphCenteredRowVec W i := by
    have htot := sum_graphCenteredRowVec_eq_zero hN1_le W
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at htot; linarith
  have hcard : (#(Finset.univ.erase i) : ℝ) = (N : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub hN1_le, Nat.cast_one]
  simp only [add_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
    Finset.sum_const, nsmul_eq_mul, hcard, hW_erase, hvec_erase]
  rw [graphCenteredRowVec_apply]; field_simp [hN0, hN1, hN2]; ring

/-- For $N \ge 3$ and symmetric hollow `W`, every column sum of `graphDoubleCenteredMatrix W`
vanishes. -/
theorem sum_col_graphDoubleCenteredMatrix_eq_zero (hN : 3 ≤ N)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW_symm : W.IsSymm) (hW : IsHollowMatrix W) (j : Fin N) :
    (∑ i : Fin N, graphDoubleCenteredMatrix W i j) = 0 := by
  rw [sum_col_eq_graphRowSum (isSymm_graphDoubleCenteredMatrix hW_symm) j,
    graphRowSum_graphDoubleCenteredMatrix_eq_zero hN hW j]

/-- For $N \ge 3$ and symmetric hollow weight matrices `W` and `W'`, the Frobenius inner product of
their double-centered matrices satisfies
$\langle \widehat{\mathbf{W}}, \widehat{\mathbf{W}}' \rangle_{\mathrm{F}} =
\widetilde{W}_2(W, W') - \frac{2}{N - 2}\widetilde{W}_3(W, W')$. -/
theorem graphWeightSum2_graphDoubleCenteredMatrix_eq (hN : 3 ≤ N)
    {W W' : Matrix (Fin N) (Fin N) ℝ} (hW_symm : W.IsSymm) (hW'_symm : W'.IsSymm)
    (hW : IsHollowMatrix W) (hW' : IsHollowMatrix W') :
    graphWeightSum2 (graphDoubleCenteredMatrix W) (graphDoubleCenteredMatrix W') =
      graphCenteredWeight2 W W' - 2 / ((N : ℝ) - 2) * graphCenteredWeight3 W W' := by
  have hN1_le : 1 ≤ N := by omega
  have hproj : graphWeightSum2 (graphDoubleCenteredMatrix W) (graphDoubleCenteredMatrix W') =
      ∑ i : Fin N, ∑ j : Fin N, graphDoubleCenteredMatrix W i j * W' i j := by
    have hpoint (i j : Fin N) :
        graphDoubleCenteredMatrix W i j * graphDoubleCenteredMatrix W' i j =
          graphDoubleCenteredMatrix W i j * W' i j -
            (graphWeightSum1 W' / ((N : ℝ) * ((N : ℝ) - 1))) * graphDoubleCenteredMatrix W i j -
            (graphCenteredRowVec W' i / ((N : ℝ) - 2)) * graphDoubleCenteredMatrix W i j -
            graphDoubleCenteredMatrix W i j * (graphCenteredRowVec W' j / ((N : ℝ) - 2)) := by
      by_cases hij : i = j
      · subst hij; simp
      · rw [graphDoubleCenteredMatrix_apply_of_ne W' hij]; ring
    simp only [graphWeightSum2_def, hpoint, Finset.sum_sub_distrib]
    have hz (i : Fin N) : (∑ j : Fin N, graphDoubleCenteredMatrix W i j) = 0 :=
      graphRowSum_graphDoubleCenteredMatrix_eq_zero hN hW i
    have hz3 : (∑ i : Fin N, ∑ j : Fin N,
        graphDoubleCenteredMatrix W i j * (graphCenteredRowVec W' j / ((N : ℝ) - 2))) = 0 := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, sum_col_graphDoubleCenteredMatrix_eq_zero hN hW_symm hW,
        zero_mul, Finset.sum_const_zero]
    simp only [← Finset.mul_sum, hz, mul_zero, Finset.sum_const_zero, hz3, sub_zero]
  rw [hproj]
  have hpoint2 (i j : Fin N) : graphDoubleCenteredMatrix W i j * W' i j =
      W i j * W' i j - (graphWeightSum1 W / ((N : ℝ) * ((N : ℝ) - 1))) * W' i j -
        (1 / ((N : ℝ) - 2)) * (graphCenteredRowVec W i * W' i j) -
        (1 / ((N : ℝ) - 2)) * (graphCenteredRowVec W j * W' i j) := by
    by_cases hij : i = j
    · subst hij; simp [hW' i]
    · rw [graphDoubleCenteredMatrix_apply_of_ne W hij]; ring
  have hrow1 :
      (∑ i : Fin N, ∑ j : Fin N, graphCenteredRowVec W i * W' i j) =
        graphCenteredWeight3 W W' := by
    have hpull : (∑ i : Fin N, ∑ j : Fin N, graphCenteredRowVec W i * W' i j) =
        ∑ i : Fin N, graphCenteredRowVec W i * graphRowSum W' i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum, ← graphRowSum_apply]
    have hsplit (i : Fin N) : graphCenteredRowVec W i * graphRowSum W' i =
        graphCenteredRowVec W i * graphCenteredRowVec W' i +
          graphCenteredRowVec W i * (graphWeightSum1 W' / (N : ℝ)) := by
      simp only [graphCenteredRowVec_apply]; ring
    rw [hpull]
    simp only [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul,
      sum_graphCenteredRowVec_eq_zero hN1_le W, zero_mul, add_zero,
      sum_mul_graphCenteredRowVec_eq_graphCenteredWeight3 hN1_le W W']
  have hrow2 :
      (∑ i : Fin N, ∑ j : Fin N, graphCenteredRowVec W j * W' i j) =
        graphCenteredWeight3 W W' := by
    rw [Finset.sum_comm]
    have hcol : (∑ j : Fin N, ∑ i : Fin N, graphCenteredRowVec W j * W' i j) =
        ∑ j : Fin N, ∑ i : Fin N, graphCenteredRowVec W j * W' j i :=
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hW'_symm.apply i j]
    rw [hcol, hrow1]
  simp only [hpoint2, Finset.sum_sub_distrib]
  have hmul1 :
      (∑ i : Fin N, ∑ j : Fin N, (graphWeightSum1 W / ((N : ℝ) * ((N : ℝ) - 1))) * W' i j) =
        (graphWeightSum1 W / ((N : ℝ) * ((N : ℝ) - 1))) * graphWeightSum1 W' := by
    rw [graphWeightSum1_def W', Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]
  have hmul2 :
      (∑ i : Fin N, ∑ j : Fin N, (1 / ((N : ℝ) - 2)) * (graphCenteredRowVec W i * W' i j)) =
        (1 / ((N : ℝ) - 2)) * graphCenteredWeight3 W W' := by
    rw [← hrow1, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]
  have hmul3 :
      (∑ i : Fin N, ∑ j : Fin N, (1 / ((N : ℝ) - 2)) * (graphCenteredRowVec W j * W' i j)) =
        (1 / ((N : ℝ) - 2)) * graphCenteredWeight3 W W' := by
    rw [← hrow2, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]
  rw [hmul1, hmul2, hmul3, graphCenteredWeight2_def, graphWeightSum2_def]; ring

end GramIdentities

/-! ### 3. Sample Split, Within-Sample Edge-Weight Sums, and Exact Permutation Moments -/

section PermutationMoments
variable {N : ℕ}

/-- Sample $X$ index finset $\{i \in \mathrm{Fin}\,N \mid i < m\}$. -/
def graphSampleX (N m : ℕ) : Finset (Fin N) := Finset.univ.filter (fun i : Fin N ↦ i.val < m)

/-- Definitional unfolding of `graphSampleX`. -/
theorem graphSampleX_def (N m : ℕ) :
    graphSampleX N m = Finset.univ.filter (fun i : Fin N ↦ i.val < m) := rfl

/-- Membership in `graphSampleX N m`. -/
@[simp, grind =] theorem mem_graphSampleX_iff {N m : ℕ} {i : Fin N} :
    i ∈ graphSampleX N m ↔ i.val < m := by simp [graphSampleX]

/-- Sample $Y$ index finset $\{i \in \mathrm{Fin}\,N \mid m \le i\}$. -/
def graphSampleY (N m : ℕ) : Finset (Fin N) := Finset.univ.filter (fun i : Fin N ↦ m ≤ i.val)

/-- Definitional unfolding of `graphSampleY`. -/
theorem graphSampleY_def (N m : ℕ) :
    graphSampleY N m = Finset.univ.filter (fun i : Fin N ↦ m ≤ i.val) := rfl

/-- Membership in `graphSampleY N m`. -/
@[simp, grind =] theorem mem_graphSampleY_iff {N m : ℕ} {i : Fin N} :
    i ∈ graphSampleY N m ↔ m ≤ i.val := by simp [graphSampleY]

/-- `graphSampleX N m` and `graphSampleY N m` are disjoint. -/
theorem disjoint_graphSampleX_graphSampleY (N m : ℕ) :
    Disjoint (graphSampleX N m) (graphSampleY N m) := by
  rw [Finset.disjoint_left]; intro i hiX hiY
  rw [mem_graphSampleX_iff] at hiX; rw [mem_graphSampleY_iff] at hiY; omega

private lemma ne_of_mem_graphSampleX_mem_graphSampleY {m : ℕ} {i k : Fin N}
    (hi : i ∈ graphSampleX N m) (hk : k ∈ graphSampleY N m) : i ≠ k :=
  Finset.disjoint_iff_ne.mp (disjoint_graphSampleX_graphSampleY N m) i hi k hk

/-- `graphSampleX N m` and `graphSampleY N m` partition `Finset.univ`. -/
theorem graphSampleX_union_graphSampleY (N m : ℕ) :
    graphSampleX N m ∪ graphSampleY N m = Finset.univ := by
  ext i; simp only [Finset.mem_union, mem_graphSampleX_iff, mem_graphSampleY_iff, Finset.mem_univ,
    iff_true]; omega

/-- For $m \le N$, `#(graphSampleX N m) = m`. -/
theorem card_graphSampleX {N m : ℕ} (hm : m ≤ N) : #(graphSampleX N m) = m := by
  have heq : graphSampleX N m = (Finset.univ : Finset (Fin m)).map (Fin.castLEEmb hm) := by
    ext i; simp only [mem_graphSampleX_iff, Finset.mem_map, Finset.mem_univ, true_and,
      Fin.castLEEmb_apply]
    refine ⟨fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, ?_⟩; rintro ⟨j, rfl⟩; exact j.isLt
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- For $m + n = N$, `#(graphSampleY N m) = n`. -/
theorem card_graphSampleY {N m n : ℕ} (hmn : m + n = N) : #(graphSampleY N m) = n := by
  have hm : m ≤ N := by omega
  have hunion := congrArg Finset.card (graphSampleX_union_graphSampleY N m)
  rw [Finset.card_union_of_disjoint (disjoint_graphSampleX_graphSampleY N m),
    card_graphSampleX hm, Finset.card_univ, Fintype.card_fin] at hunion; omega

/-- Within-sample-$X$ edge-weight sum
$U_x(W, \sigma) = \sum_{i, j \in X} W_{\sigma(i)\sigma(j)}$. -/
def graphStatX (m : ℕ) (W : Matrix (Fin N) (Fin N) ℝ) (σ : Equiv.Perm (Fin N)) : ℝ :=
  ∑ i ∈ graphSampleX N m, ∑ j ∈ graphSampleX N m, W (σ i) (σ j)

/-- Definitional unfolding of `graphStatX`. -/
theorem graphStatX_def (m : ℕ) (W : Matrix (Fin N) (Fin N) ℝ) (σ : Equiv.Perm (Fin N)) :
    graphStatX m W σ = ∑ i ∈ graphSampleX N m, ∑ j ∈ graphSampleX N m, W (σ i) (σ j) := rfl

/-- Within-sample-$Y$ edge-weight sum
$U_y(W, \sigma) = \sum_{i, j \in Y} W_{\sigma(i)\sigma(j)}$. -/
def graphStatY (m : ℕ) (W : Matrix (Fin N) (Fin N) ℝ) (σ : Equiv.Perm (Fin N)) : ℝ :=
  ∑ i ∈ graphSampleY N m, ∑ j ∈ graphSampleY N m, W (σ i) (σ j)

/-- Definitional unfolding of `graphStatY`. -/
theorem graphStatY_def (m : ℕ) (W : Matrix (Fin N) (Fin N) ℝ) (σ : Equiv.Perm (Fin N)) :
    graphStatY m W σ = ∑ i ∈ graphSampleY N m, ∑ j ∈ graphSampleY N m, W (σ i) (σ j) := rfl

private lemma sum_finset_graphSymmetrize (s : Finset (Fin N)) (W : Matrix (Fin N) (Fin N) ℝ)
    (σ : Equiv.Perm (Fin N)) :
    (∑ i ∈ s, ∑ j ∈ s, graphSymmetrize W (σ i) (σ j)) = ∑ i ∈ s, ∑ j ∈ s, W (σ i) (σ j) := by
  simp only [graphSymmetrize_apply, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hcomm : (∑ i ∈ s, ∑ j ∈ s, W (σ j) (σ i)) = ∑ i ∈ s, ∑ j ∈ s, W (σ i) (σ j) :=
    Finset.sum_comm
  rw [hcomm]; ring

/-- Replacing `W` with `graphSymmetrize W` leaves `graphStatX` unchanged. -/
@[simp] theorem graphStatX_graphSymmetrize (m : ℕ) (W : Matrix (Fin N) (Fin N) ℝ)
    (σ : Equiv.Perm (Fin N)) :
    graphStatX m (graphSymmetrize W) σ = graphStatX m W σ :=
  sum_finset_graphSymmetrize (graphSampleX N m) W σ

/-- Replacing `W` with `graphSymmetrize W` leaves `graphStatY` unchanged. -/
@[simp] theorem graphStatY_graphSymmetrize (m : ℕ) (W : Matrix (Fin N) (Fin N) ℝ)
    (σ : Equiv.Perm (Fin N)) :
    graphStatY m (graphSymmetrize W) σ = graphStatY m W σ :=
  sum_finset_graphSymmetrize (graphSampleY N m) W σ

/-- Exact permutation mean $\mu_x(W) = \frac{m(m - 1)}{N(N - 1)} W_1(W)$ of `graphStatX`. -/
def graphMeanX (N m : ℕ) (W : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ((m : ℝ) * ((m : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1)) * graphWeightSum1 W

/-- Definitional unfolding of `graphMeanX`. -/
theorem graphMeanX_def (N m : ℕ) (W : Matrix (Fin N) (Fin N) ℝ) :
    graphMeanX N m W =
      ((m : ℝ) * ((m : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1)) * graphWeightSum1 W := rfl

/-- Exact permutation mean $\mu_y(W) = \frac{n(n - 1)}{N(N - 1)} W_1(W)$ of `graphStatY`. -/
def graphMeanY (N n : ℕ) (W : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ((n : ℝ) * ((n : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1)) * graphWeightSum1 W

/-- Definitional unfolding of `graphMeanY`. -/
theorem graphMeanY_def (N n : ℕ) (W : Matrix (Fin N) (Fin N) ℝ) :
    graphMeanY N n W =
      ((n : ℝ) * ((n : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1)) * graphWeightSum1 W := rfl

/-- Permutation covariance scale factor $C_{N,m,n} = \frac{2 m n}{N(N - 1)(N - 2)(N - 3)}$. -/
def graphScaleC (N m n : ℕ) : ℝ :=
  2 * (m : ℝ) * (n : ℝ) / ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3))

/-- Definitional unfolding of `graphScaleC`. -/
theorem graphScaleC_def (N m n : ℕ) :
    graphScaleC N m n = 2 * (m : ℝ) * (n : ℝ) /
      ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3)) := rfl

/-- Exact permutation covariance $\mathrm{Cov}(U_x(W), U_x(W'))$ between sample-$X$ statistics. -/
def graphCovXX (N m n : ℕ) (W W' : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  graphScaleC N m n * ((m : ℝ) - 1) *
    (((n : ℝ) - 1) * graphCenteredWeight2 W W' + 2 * ((m : ℝ) - 2) * graphCenteredWeight3 W W')

/-- Definitional unfolding of `graphCovXX`. -/
theorem graphCovXX_def (N m n : ℕ) (W W' : Matrix (Fin N) (Fin N) ℝ) :
    graphCovXX N m n W W' = graphScaleC N m n * ((m : ℝ) - 1) *
      (((n : ℝ) - 1) * graphCenteredWeight2 W W' + 2 * ((m : ℝ) - 2) * graphCenteredWeight3 W W') :=
  rfl

/-- Symmetry of `graphCovXX` in `(W, W')`. -/
theorem graphCovXX_comm (N m n : ℕ) (W W' : Matrix (Fin N) (Fin N) ℝ) :
    graphCovXX N m n W W' = graphCovXX N m n W' W := by
  rw [graphCovXX, graphCovXX, graphCenteredWeight2_comm, graphCenteredWeight3_comm]

/-- Exact permutation covariance $\mathrm{Cov}(U_y(W), U_y(W'))$ between sample-$Y$ statistics. -/
def graphCovYY (N m n : ℕ) (W W' : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  graphScaleC N m n * ((n : ℝ) - 1) *
    (((m : ℝ) - 1) * graphCenteredWeight2 W W' + 2 * ((n : ℝ) - 2) * graphCenteredWeight3 W W')

/-- Definitional unfolding of `graphCovYY`. -/
theorem graphCovYY_def (N m n : ℕ) (W W' : Matrix (Fin N) (Fin N) ℝ) :
    graphCovYY N m n W W' = graphScaleC N m n * ((n : ℝ) - 1) *
      (((m : ℝ) - 1) * graphCenteredWeight2 W W' + 2 * ((n : ℝ) - 2) * graphCenteredWeight3 W W') :=
  rfl

/-- Symmetry of `graphCovYY` in `(W, W')`. -/
theorem graphCovYY_comm (N m n : ℕ) (W W' : Matrix (Fin N) (Fin N) ℝ) :
    graphCovYY N m n W W' = graphCovYY N m n W' W := by
  rw [graphCovYY, graphCovYY, graphCenteredWeight2_comm, graphCenteredWeight3_comm]

/-- Exact permutation cross-covariance $\mathrm{Cov}(U_x(W), U_y(W'))$. -/
def graphCovXY (N m n : ℕ) (W W' : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  graphScaleC N m n * ((m : ℝ) - 1) * ((n : ℝ) - 1) *
    (graphCenteredWeight2 W W' - 2 * graphCenteredWeight3 W W')

/-- Definitional unfolding of `graphCovXY`. -/
theorem graphCovXY_def (N m n : ℕ) (W W' : Matrix (Fin N) (Fin N) ℝ) :
    graphCovXY N m n W W' = graphScaleC N m n * ((m : ℝ) - 1) * ((n : ℝ) - 1) *
      (graphCenteredWeight2 W W' - 2 * graphCenteredWeight3 W W') := rfl

/-- Symmetry of `graphCovXY` in `(W, W')`. -/
theorem graphCovXY_comm (N m n : ℕ) (W W' : Matrix (Fin N) (Fin N) ℝ) :
    graphCovXY N m n W W' = graphCovXY N m n W' W := by
  rw [graphCovXY, graphCovXY, graphCenteredWeight2_comm, graphCenteredWeight3_comm]

/-! #### Pointwise Hoeffding-projection identities on a sample partition -/

private lemma sum_hollow_eq_sum_erase (s : Finset (Fin N)) {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : IsHollowMatrix M) (σ : Equiv.Perm (Fin N)) :
    (∑ i ∈ s, ∑ j ∈ s, M (σ i) (σ j)) = ∑ i ∈ s, ∑ j ∈ s.erase i, M (σ i) (σ j) :=
  Finset.sum_congr rfl fun i hi ↦ by rw [← Finset.add_sum_erase _ _ hi, hM (σ i), zero_add]

private lemma sum_erase_erase_eq {u v : Fin N} (hv : v ∈ Finset.univ.erase u)
    (f : Fin N → ℝ) (hsum : (∑ x : Fin N, f x) = 0) :
    (∑ x ∈ (Finset.univ.erase u).erase v, f x) = -f u - f v := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), ← Finset.add_sum_erase _ _ hv] at hsum
  linarith

private lemma sum_finset_eq_sum_graphDoubleCenteredMatrix_add (s : Finset (Fin N))
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : IsHollowMatrix W) (σ : Equiv.Perm (Fin N)) :
    (∑ i ∈ s, ∑ j ∈ s, W (σ i) (σ j)) =
      (∑ i ∈ s, ∑ j ∈ s, graphDoubleCenteredMatrix W (σ i) (σ j)) +
        (((#s : ℝ) * ((#s : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1))) * graphWeightSum1 W +
        (2 * ((#s : ℝ) - 1) / ((N : ℝ) - 2)) * ∑ i ∈ s, graphCenteredRowVec W (σ i) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hs1 : 1 ≤ #s := Finset.Nonempty.card_pos hs
  have hcard_erase : ∀ i ∈ s, (#(s.erase i) : ℝ) = (#s : ℝ) - 1 := fun i hi ↦ by
    rw [Finset.card_erase_of_mem hi, Nat.cast_sub hs1, Nat.cast_one]
  rw [sum_hollow_eq_sum_erase s hW σ,
    sum_hollow_eq_sum_erase s (isHollowMatrix_graphDoubleCenteredMatrix W) σ]
  have hterm : ∀ i ∈ s, ∀ j ∈ s.erase i, W (σ i) (σ j) =
      graphDoubleCenteredMatrix W (σ i) (σ j) +
        graphWeightSum1 W / ((N : ℝ) * ((N : ℝ) - 1)) +
        graphCenteredRowVec W (σ i) / ((N : ℝ) - 2) +
        graphCenteredRowVec W (σ j) / ((N : ℝ) - 2) := fun i _ j hj ↦ by
    rw [graphDoubleCenteredMatrix_apply_of_ne W (σ.injective.ne (Finset.ne_of_mem_erase hj).symm)]
    ring
  have hrow : ∀ i ∈ s, (∑ j ∈ s.erase i, W (σ i) (σ j)) =
      (∑ j ∈ s.erase i, graphDoubleCenteredMatrix W (σ i) (σ j)) +
        ((#s : ℝ) - 1) * (graphWeightSum1 W / ((N : ℝ) * ((N : ℝ) - 1))) +
        ((#s : ℝ) - 1) * (graphCenteredRowVec W (σ i) / ((N : ℝ) - 2)) +
        (∑ j ∈ s.erase i, graphCenteredRowVec W (σ j)) / ((N : ℝ) - 2) := fun i hi ↦ by
    rw [Finset.sum_congr rfl (hterm i hi)]
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard_erase i hi,
      ← Finset.sum_div]
  rw [Finset.sum_congr rfl hrow]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div,
    Finset.sum_const, nsmul_eq_mul]
  have hsum_erase : (∑ i ∈ s, ∑ j ∈ s.erase i, graphCenteredRowVec W (σ j)) =
      ((#s : ℝ) - 1) * ∑ i ∈ s, graphCenteredRowVec W (σ i) := by
    have hinner : ∀ i ∈ s, (∑ j ∈ s.erase i, graphCenteredRowVec W (σ j)) =
        (∑ j ∈ s, graphCenteredRowVec W (σ j)) - graphCenteredRowVec W (σ i) := fun i hi ↦ by
      rw [← Finset.add_sum_erase _ _ hi]; ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
  rw [hsum_erase]; ring

/-- For $N \ge 1$, the centered row sums on `graphSampleX N m` and `graphSampleY N m` are
negatives of each other under any permutation $\sigma$. -/
theorem sum_graphSampleY_graphCenteredRowVec_eq_neg (hN : 1 ≤ N) (m : ℕ)
    (W : Matrix (Fin N) (Fin N) ℝ) (σ : Equiv.Perm (Fin N)) :
    (∑ k ∈ graphSampleY N m, graphCenteredRowVec W (σ k)) =
      -∑ i ∈ graphSampleX N m, graphCenteredRowVec W (σ i) := by
  have htot : (∑ i : Fin N, graphCenteredRowVec W (σ i)) = 0 := by
    rw [Equiv.sum_comp σ]; exact sum_graphCenteredRowVec_eq_zero hN W
  rw [← graphSampleX_union_graphSampleY N m,
    Finset.sum_union (disjoint_graphSampleX_graphSampleY N m)] at htot; linarith

/-- For $N \ge 3$ and symmetric hollow `W`, `graphStatX` and `graphStatY` coincide on
`graphDoubleCenteredMatrix W` at every permutation $\sigma$. -/
theorem graphStatY_graphDoubleCenteredMatrix_eq_graphStatX (hN : 3 ≤ N) (m : ℕ)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW_symm : W.IsSymm) (hW : IsHollowMatrix W)
    (σ : Equiv.Perm (Fin N)) :
    graphStatY m (graphDoubleCenteredMatrix W) σ =
      graphStatX m (graphDoubleCenteredMatrix W) σ := by
  let M := graphDoubleCenteredMatrix W
  have hM_symm : M.IsSymm := isSymm_graphDoubleCenteredMatrix hW_symm
  have hM_row (i : Fin N) : (∑ j : Fin N, M (σ i) (σ j)) = 0 := by
    rw [Equiv.sum_comp σ, ← graphRowSum_apply]
    exact graphRowSum_graphDoubleCenteredMatrix_eq_zero hN hW (σ i)
  have hX : graphStatX m M σ + (∑ i ∈ graphSampleX N m, ∑ k ∈ graphSampleY N m, M (σ i) (σ k)) =
      0 := by
    rw [graphStatX_def, ← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.sum_union (disjoint_graphSampleX_graphSampleY N m),
      graphSampleX_union_graphSampleY]; exact hM_row i
  have hY : (∑ k ∈ graphSampleY N m, ∑ i ∈ graphSampleX N m, M (σ k) (σ i)) + graphStatY m M σ =
      0 := by
    rw [graphStatY_def, ← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [← Finset.sum_union (disjoint_graphSampleX_graphSampleY N m),
      graphSampleX_union_graphSampleY]; exact hM_row k
  have hcross : (∑ k ∈ graphSampleY N m, ∑ i ∈ graphSampleX N m, M (σ k) (σ i)) =
      ∑ i ∈ graphSampleX N m, ∑ k ∈ graphSampleY N m, M (σ i) (σ k) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ hM_symm.apply (σ i) (σ k)
  linarith

/-- Pointwise Hoeffding decomposition of `graphStatX m W σ - graphMeanX N m W`. -/
theorem graphStatX_sub_graphMeanX_eq {m : ℕ} (hm : m ≤ N) {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : IsHollowMatrix W) (σ : Equiv.Perm (Fin N)) :
    graphStatX m W σ - graphMeanX N m W =
      graphStatX m (graphDoubleCenteredMatrix W) σ +
        (2 * ((m : ℝ) - 1) / ((N : ℝ) - 2)) *
          ∑ i ∈ graphSampleX N m, graphCenteredRowVec W (σ i) := by
  have h := sum_finset_eq_sum_graphDoubleCenteredMatrix_add (graphSampleX N m) hW σ
  rw [card_graphSampleX hm] at h; rw [graphStatX_def, graphMeanX_def, graphStatX_def, h]; ring

/-- Pointwise Hoeffding decomposition of `graphStatY m W σ - graphMeanY N n W`. -/
theorem graphStatY_sub_graphMeanY_eq {m n : ℕ} (hmn : m + n = N) {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : IsHollowMatrix W) (σ : Equiv.Perm (Fin N)) :
    graphStatY m W σ - graphMeanY N n W =
      graphStatY m (graphDoubleCenteredMatrix W) σ +
        (2 * ((n : ℝ) - 1) / ((N : ℝ) - 2)) *
          ∑ k ∈ graphSampleY N m, graphCenteredRowVec W (σ k) := by
  have h := sum_finset_eq_sum_graphDoubleCenteredMatrix_add (graphSampleY N m) hW σ
  rw [card_graphSampleY hmn] at h; rw [graphStatY_def, graphMeanY_def, graphStatY_def, h]; ring

/-- Pointwise Hoeffding decomposition of `graphStatY m W σ - graphMeanY N n W` expressed in terms
of `graphSampleX N m`. -/
theorem graphStatY_sub_graphMeanY_eq_sampleX {m n : ℕ} (hmn : m + n = N) (hN : 3 ≤ N)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW_symm : W.IsSymm) (hW : IsHollowMatrix W)
    (σ : Equiv.Perm (Fin N)) :
    graphStatY m W σ - graphMeanY N n W =
      graphStatX m (graphDoubleCenteredMatrix W) σ +
        (2 * -((n : ℝ) - 1) / ((N : ℝ) - 2)) *
          ∑ i ∈ graphSampleX N m, graphCenteredRowVec W (σ i) := by
  rw [graphStatY_sub_graphMeanY_eq hmn hW σ,
    graphStatY_graphDoubleCenteredMatrix_eq_graphStatX hN m hW_symm hW σ,
    sum_graphSampleY_graphCenteredRowVec_eq_neg (by omega) m W σ]; ring

/-! #### Exact permutation tuple marginals and moments -/

variable [MeasurableSpace (Equiv.Perm (Fin N))] [MeasurableSingletonClass (Equiv.Perm (Fin N))]

private lemma integral_ite_one_uniformMeasure (P : Equiv.Perm (Fin N) → Prop) [DecidablePred P] :
    ∫ σ, (if P σ then (1 : ℝ) else 0) ∂Equiv.Perm.uniformMeasure (Fin N) =
      (Equiv.Perm.uniformMeasure (Fin N)).real {σ : Equiv.Perm (Fin N) | P σ} := by
  have heq : (fun σ : Equiv.Perm (Fin N) ↦ if P σ then (1 : ℝ) else 0) =
      {σ : Equiv.Perm (Fin N) | P σ}.indicator (1 : Equiv.Perm (Fin N) → ℝ) := by
    ext σ; by_cases h : P σ <;> simp [h]
  rw [heq, integral_indicator_one (_root_.Set.Finite.measurableSet (_root_.Set.toFinite _))]

private lemma integral_sum_erase_eq (s : Finset (Fin N))
    (f : Fin N → Fin N → Equiv.Perm (Fin N) → ℝ) (c : ℝ)
    (hf : ∀ i ∈ s, ∀ j ∈ s.erase i,
      ∫ σ, f i j σ ∂Equiv.Perm.uniformMeasure (Fin N) = c) :
    ∫ σ, (∑ i ∈ s, ∑ j ∈ s.erase i, f i j σ) ∂Equiv.Perm.uniformMeasure (Fin N) =
      ((#s : ℝ) * ((#s : ℝ) - 1)) * c := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hs1 : 1 ≤ #s := Finset.Nonempty.card_pos hs
  rw [integral_finsetSum _ (fun _ _ ↦ Equiv.Perm.integrable_uniformMeasure _)]
  have hrow : ∀ i ∈ s,
      (∫ σ, (∑ j ∈ s.erase i, f i j σ) ∂Equiv.Perm.uniformMeasure (Fin N)) =
        ((#s : ℝ) - 1) * c := fun i hi ↦ by
    rw [integral_finsetSum _ (fun _ _ ↦ Equiv.Perm.integrable_uniformMeasure _),
      Finset.sum_congr rfl (hf i hi), Finset.sum_const, Finset.card_erase_of_mem hi,
      nsmul_eq_mul, Nat.cast_sub hs1, Nat.cast_one]
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul, mul_assoc]

private lemma integral_pair_apply_uniformMeasure {i j : Fin N} (hij : i ≠ j)
    (g : Fin N → Fin N → ℝ) :
    ∫ σ, g (σ i) (σ j) ∂Equiv.Perm.uniformMeasure (Fin N) =
      (1 / ((N : ℝ) * ((N : ℝ) - 1))) * ∑ u : Fin N, ∑ v ∈ Finset.univ.erase u, g u v := by
  have hexp (σ : Equiv.Perm (Fin N)) : g (σ i) (σ j) =
      ∑ u : Fin N, ∑ v ∈ Finset.univ.erase u,
        g u v * (if σ i = u ∧ σ j = v then (1 : ℝ) else 0) := by
    have hj : σ j ∈ Finset.univ.erase (σ i) :=
      Finset.mem_erase.mpr ⟨(σ.injective.ne hij).symm, Finset.mem_univ _⟩
    rw [Finset.sum_eq_single (σ i) (fun u _ hu ↦ by simp [hu.symm]) (by simp),
      Finset.sum_eq_single (σ j) (fun v _ hv ↦ by simp [hv.symm]) (fun h ↦ (h hj).elim)]; simp
  simp_rw [hexp]; rw [integral_finsetSum _ (fun _ _ ↦ Equiv.Perm.integrable_uniformMeasure _)]
  simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [integral_finsetSum _ (fun _ _ ↦ Equiv.Perm.integrable_uniformMeasure _)]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [integral_const_mul, integral_ite_one_uniformMeasure,
    Equiv.Perm.uniformMeasure_real_apply_pair_eq hij (Finset.mem_erase.mp hv).1.symm,
    Fintype.card_fin, mul_comm]

private lemma integral_sum_finset_uniformMeasure (s : Finset (Fin N))
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : IsHollowMatrix W) :
    ∫ σ, (∑ i ∈ s, ∑ j ∈ s, W (σ i) (σ j)) ∂Equiv.Perm.uniformMeasure (Fin N) =
      (((#s : ℝ) * ((#s : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1))) * graphWeightSum1 W := by
  rw [funext (sum_hollow_eq_sum_erase s hW), integral_sum_erase_eq s (fun i j σ ↦ W (σ i) (σ j))
    ((1 / ((N : ℝ) * ((N : ℝ) - 1))) * graphWeightSum1 W)]
  · ring
  · intro i _ j hj
    rw [integral_pair_apply_uniformMeasure (Finset.ne_of_mem_erase hj).symm (fun u v ↦ W u v)]
    congr 1; rw [graphWeightSum1_def]
    exact Finset.sum_congr rfl fun u _ ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), hW u, zero_add]

omit [MeasurableSpace (Equiv.Perm (Fin N))] [MeasurableSingletonClass (Equiv.Perm (Fin N))] in
/-- Exact permutation expectation of `graphStatX` under `Equiv.Perm.uniformMeasure (Fin N)`. -/
theorem integral_graphStatX_uniformMeasure {m : ℕ} (hm : m ≤ N)
    [MeasurableSpace (Equiv.Perm (Fin N))] [MeasurableSingletonClass (Equiv.Perm (Fin N))]
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : IsHollowMatrix W) :
    ∫ σ, graphStatX m W σ ∂Equiv.Perm.uniformMeasure (Fin N) = graphMeanX N m W := by
  simpa only [graphStatX_def, graphMeanX_def, card_graphSampleX hm] using
    integral_sum_finset_uniformMeasure (graphSampleX N m) hW

omit [MeasurableSpace (Equiv.Perm (Fin N))] [MeasurableSingletonClass (Equiv.Perm (Fin N))] in
/-- Exact permutation expectation of `graphStatY` under `Equiv.Perm.uniformMeasure (Fin N)`. -/
theorem integral_graphStatY_uniformMeasure {m n : ℕ} (hmn : m + n = N)
    [MeasurableSpace (Equiv.Perm (Fin N))] [MeasurableSingletonClass (Equiv.Perm (Fin N))]
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : IsHollowMatrix W) :
    ∫ σ, graphStatY m W σ ∂Equiv.Perm.uniformMeasure (Fin N) = graphMeanY N n W := by
  simpa only [graphStatY_def, graphMeanY_def, card_graphSampleY hmn] using
    integral_sum_finset_uniformMeasure (graphSampleY N m) hW

private lemma uniformMeasure_real_apply_triple_eq {i j k u v w : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    (Equiv.Perm.uniformMeasure (Fin N)).real
      {σ : Equiv.Perm (Fin N) | σ i = u ∧ σ j = v ∧ σ k = w} =
      1 / ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2)) := by
  let s : Finset (Fin N) := {i, j, k}
  let f : Fin N → Fin N := fun z ↦ if z = i then u else if z = j then v else w
  have hs : #s = 3 := by simp [s, hij, hik, hjk]
  have hinj : _root_.Set.InjOn f s := fun a ha b hb hab ↦ by
    simp only [s, Finset.coe_insert, Finset.coe_singleton, _root_.Set.mem_insert_iff,
      _root_.Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      simp [f, hij.symm, hik.symm, hjk.symm, huv, huv.symm, huw, huw.symm, hvw, hvw.symm] at hab ⊢
  have heq : {σ : Equiv.Perm (Fin N) | σ i = u ∧ σ j = v ∧ σ k = w} =
      {σ : Equiv.Perm (Fin N) | ∀ z ∈ s, σ z = f z} := by
    ext σ; simp [s, f, hij.symm, hik.symm, hjk.symm]
  have hn3 : 3 ≤ N := by simpa [hs, Fintype.card_fin] using Finset.card_le_univ s
  rw [heq, Equiv.Perm.uniformMeasure_real_eqOn_finset_eq_inv_descFactorial s f hinj, hs,
    Fintype.card_fin]
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, tsub_zero, Nat.cast_mul,
    Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_one,
    Nat.cast_ofNat, one_div]; ring

private lemma uniformMeasure_real_apply_quad_eq {i j k l u v x y : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (huv : u ≠ v) (hux : u ≠ x) (huy : u ≠ y) (hvx : v ≠ x) (hvy : v ≠ y) (hxy : x ≠ y) :
    (Equiv.Perm.uniformMeasure (Fin N)).real
      {σ : Equiv.Perm (Fin N) | σ i = u ∧ σ j = v ∧ σ k = x ∧ σ l = y} =
      1 / ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3)) := by
  let s : Finset (Fin N) := {i, j, k, l}
  let f : Fin N → Fin N := fun z ↦
    if z = i then u else if z = j then v else if z = k then x else y
  have hs : #s = 4 := by simp [s, hij, hik, hil, hjk, hjl, hkl]
  have hinj : _root_.Set.InjOn f s := fun a ha b hb hab ↦ by
    simp only [s, Finset.coe_insert, Finset.coe_singleton, _root_.Set.mem_insert_iff,
      _root_.Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      simp [f, hij.symm, hik.symm, hil.symm, hjk.symm, hjl.symm, hkl.symm, huv, huv.symm,
        hux, hux.symm, huy, huy.symm, hvx, hvx.symm, hvy, hvy.symm, hxy, hxy.symm] at hab ⊢
  have heq : {σ : Equiv.Perm (Fin N) | σ i = u ∧ σ j = v ∧ σ k = x ∧ σ l = y} =
      {σ : Equiv.Perm (Fin N) | ∀ z ∈ s, σ z = f z} := by
    ext σ; simp [s, f, hij.symm, hik.symm, hil.symm, hjk.symm, hjl.symm, hkl.symm]
  have hn4 : 4 ≤ N := by simpa [hs, Fintype.card_fin] using Finset.card_le_univ s
  rw [heq, Equiv.Perm.uniformMeasure_real_eqOn_finset_eq_inv_descFactorial s f hinj, hs,
    Fintype.card_fin]
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, tsub_zero, Nat.cast_mul,
    Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub (by omega : 2 ≤ N),
    Nat.cast_sub (by omega : 3 ≤ N), Nat.cast_one, Nat.cast_ofNat, one_div]; ring

private lemma integral_triple_apply_uniformMeasure {i j k : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (g : Fin N → Fin N → Fin N → ℝ) :
    ∫ σ, g (σ i) (σ j) (σ k) ∂Equiv.Perm.uniformMeasure (Fin N) =
      (1 / ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2))) *
        ∑ u : Fin N, ∑ v ∈ Finset.univ.erase u, ∑ w ∈ (Finset.univ.erase u).erase v, g u v w := by
  have hexp (σ : Equiv.Perm (Fin N)) : g (σ i) (σ j) (σ k) =
      ∑ u : Fin N, ∑ v ∈ Finset.univ.erase u, ∑ w ∈ (Finset.univ.erase u).erase v,
        g u v w * (if σ i = u ∧ σ j = v ∧ σ k = w then (1 : ℝ) else 0) := by
    have hj : σ j ∈ Finset.univ.erase (σ i) :=
      Finset.mem_erase.mpr ⟨(σ.injective.ne hij).symm, Finset.mem_univ _⟩
    have hk : σ k ∈ (Finset.univ.erase (σ i)).erase (σ j) :=
      Finset.mem_erase.mpr ⟨(σ.injective.ne hjk).symm,
        Finset.mem_erase.mpr ⟨(σ.injective.ne hik).symm, Finset.mem_univ _⟩⟩
    rw [Finset.sum_eq_single (σ i) (fun u _ hu ↦ by simp [hu.symm]) (by simp),
      Finset.sum_eq_single (σ j) (fun v _ hv ↦ by simp [hv.symm]) (fun h ↦ (h hj).elim),
      Finset.sum_eq_single (σ k) (fun w _ hw ↦ by simp [hw.symm]) (fun h ↦ (h hk).elim)]; simp
  simp_rw [hexp]; rw [integral_finsetSum _ (fun _ _ ↦ Equiv.Perm.integrable_uniformMeasure _)]
  simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [integral_finsetSum _ (fun _ _ ↦ Equiv.Perm.integrable_uniformMeasure _)]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [integral_finsetSum _ (fun _ _ ↦ Equiv.Perm.integrable_uniformMeasure _)]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [integral_const_mul, integral_ite_one_uniformMeasure,
    uniformMeasure_real_apply_triple_eq hij hik hjk (Finset.mem_erase.mp hv).1.symm
      (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1.symm (Finset.mem_erase.mp hw).1.symm,
    mul_comm]

private lemma integral_quad_apply_uniformMeasure {i j k l : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (g : Fin N → Fin N → Fin N → Fin N → ℝ) :
    ∫ σ, g (σ i) (σ j) (σ k) (σ l) ∂Equiv.Perm.uniformMeasure (Fin N) =
      (1 / ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3))) *
        ∑ u : Fin N, ∑ v ∈ Finset.univ.erase u, ∑ x ∈ (Finset.univ.erase u).erase v,
          ∑ y ∈ ((Finset.univ.erase u).erase v).erase x, g u v x y := by
  have hexp (σ : Equiv.Perm (Fin N)) : g (σ i) (σ j) (σ k) (σ l) =
      ∑ u : Fin N, ∑ v ∈ Finset.univ.erase u, ∑ x ∈ (Finset.univ.erase u).erase v,
        ∑ y ∈ ((Finset.univ.erase u).erase v).erase x,
          g u v x y * (if σ i = u ∧ σ j = v ∧ σ k = x ∧ σ l = y then (1 : ℝ) else 0) := by
    have hj : σ j ∈ Finset.univ.erase (σ i) :=
      Finset.mem_erase.mpr ⟨(σ.injective.ne hij).symm, Finset.mem_univ _⟩
    have hk : σ k ∈ (Finset.univ.erase (σ i)).erase (σ j) :=
      Finset.mem_erase.mpr ⟨(σ.injective.ne hjk).symm,
        Finset.mem_erase.mpr ⟨(σ.injective.ne hik).symm, Finset.mem_univ _⟩⟩
    have hl : σ l ∈ ((Finset.univ.erase (σ i)).erase (σ j)).erase (σ k) :=
      Finset.mem_erase.mpr ⟨(σ.injective.ne hkl).symm,
        Finset.mem_erase.mpr ⟨(σ.injective.ne hjl).symm,
          Finset.mem_erase.mpr ⟨(σ.injective.ne hil).symm, Finset.mem_univ _⟩⟩⟩
    rw [Finset.sum_eq_single (σ i) (fun u _ hu ↦ by simp [hu.symm]) (by simp),
      Finset.sum_eq_single (σ j) (fun v _ hv ↦ by simp [hv.symm]) (fun h ↦ (h hj).elim),
      Finset.sum_eq_single (σ k) (fun x _ hx ↦ by simp [hx.symm]) (fun h ↦ (h hk).elim),
      Finset.sum_eq_single (σ l) (fun y _ hy ↦ by simp [hy.symm]) (fun h ↦ (h hl).elim)]; simp
  simp_rw [hexp]; rw [integral_finsetSum _ (fun _ _ ↦ Equiv.Perm.integrable_uniformMeasure _)]
  simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [integral_finsetSum _ (fun _ _ ↦ Equiv.Perm.integrable_uniformMeasure _)]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [integral_finsetSum _ (fun _ _ ↦ Equiv.Perm.integrable_uniformMeasure _)]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [integral_finsetSum _ (fun _ _ ↦ Equiv.Perm.integrable_uniformMeasure _)]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [integral_const_mul, integral_ite_one_uniformMeasure,
    uniformMeasure_real_apply_quad_eq hij hik hil hjk hjl hkl (Finset.mem_erase.mp hv).1.symm
      (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1.symm
      (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2).1.symm
      (Finset.mem_erase.mp hx).1.symm (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1.symm
      (Finset.mem_erase.mp hy).1.symm, mul_comm]

/-! #### Three fundamental orthogonal-component moments -/

omit [MeasurableSpace (Equiv.Perm (Fin N))] [MeasurableSingletonClass (Equiv.Perm (Fin N))] in
/-- Exact permutation covariance of the sample-$X$ sums of `graphCenteredRowVec W` and
`graphCenteredRowVec W'` under `Equiv.Perm.uniformMeasure (Fin N)`. -/
theorem integral_sum_graphCenteredRowVec_mul_uniformMeasure
    {m n : ℕ} (hmn : m + n = N) (hN : 1 ≤ N)
    [MeasurableSpace (Equiv.Perm (Fin N))] [MeasurableSingletonClass (Equiv.Perm (Fin N))]
    (W W' : Matrix (Fin N) (Fin N) ℝ) :
    ∫ σ, (∑ i ∈ graphSampleX N m, graphCenteredRowVec W (σ i)) *
        (∑ j ∈ graphSampleX N m, graphCenteredRowVec W' (σ j))
        ∂Equiv.Perm.uniformMeasure (Fin N) =
      ((m : ℝ) * (n : ℝ)) / ((N : ℝ) * ((N : ℝ) - 1)) * graphCenteredWeight3 W W' := by
  have hm : m ≤ N := by omega
  have hneg (σ : Equiv.Perm (Fin N)) :
      (∑ i ∈ graphSampleX N m, graphCenteredRowVec W (σ i)) *
        (∑ j ∈ graphSampleX N m, graphCenteredRowVec W' (σ j)) =
        -(∑ i ∈ graphSampleX N m, ∑ k ∈ graphSampleY N m,
          graphCenteredRowVec W (σ i) * graphCenteredRowVec W' (σ k)) := by
    have hY := sum_graphSampleY_graphCenteredRowVec_eq_neg hN m W' σ
    have hmul : (∑ i ∈ graphSampleX N m, graphCenteredRowVec W (σ i)) *
        (∑ k ∈ graphSampleY N m, graphCenteredRowVec W' (σ k)) =
        ∑ i ∈ graphSampleX N m, ∑ k ∈ graphSampleY N m,
          graphCenteredRowVec W (σ i) * graphCenteredRowVec W' (σ k) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [← hmul, hY]; ring
  rw [funext hneg, integral_neg,
    integral_finsetSum _ (fun _ _ ↦ Equiv.Perm.integrable_uniformMeasure _)]
  have hterm : ∀ i ∈ graphSampleX N m,
      (∫ σ, (∑ k ∈ graphSampleY N m, graphCenteredRowVec W (σ i) * graphCenteredRowVec W' (σ k))
          ∂Equiv.Perm.uniformMeasure (Fin N)) =
        (n : ℝ) * (-(1 / ((N : ℝ) * ((N : ℝ) - 1))) * graphCenteredWeight3 W W') := fun i hi ↦ by
    rw [integral_finsetSum _ (fun _ _ ↦ Equiv.Perm.integrable_uniformMeasure _)]
    have hinner : ∀ k ∈ graphSampleY N m,
        (∫ σ, graphCenteredRowVec W (σ i) * graphCenteredRowVec W' (σ k)
            ∂Equiv.Perm.uniformMeasure (Fin N)) =
          -(1 / ((N : ℝ) * ((N : ℝ) - 1))) * graphCenteredWeight3 W W' := fun k hk ↦ by
      rw [integral_pair_apply_uniformMeasure (ne_of_mem_graphSampleX_mem_graphSampleY hi hk)
        (fun u v ↦ graphCenteredRowVec W u * graphCenteredRowVec W' v)]
      have hsum_v (u : Fin N) :
          (∑ v ∈ Finset.univ.erase u, graphCenteredRowVec W u * graphCenteredRowVec W' v) =
            -(graphCenteredRowVec W u * graphCenteredRowVec W' u) := by
        rw [← Finset.mul_sum]
        have htot := sum_graphCenteredRowVec_eq_zero hN W'
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)] at htot
        have hv : (∑ v ∈ Finset.univ.erase u, graphCenteredRowVec W' v) =
            -graphCenteredRowVec W' u := by linarith
        rw [hv, mul_neg]
      simp_rw [hsum_v, Finset.sum_neg_distrib,
        sum_mul_graphCenteredRowVec_eq_graphCenteredWeight3 hN W W']; ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, card_graphSampleY hmn, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_graphSampleX hm, nsmul_eq_mul]; ring

omit [MeasurableSpace (Equiv.Perm (Fin N))] [MeasurableSingletonClass (Equiv.Perm (Fin N))] in
/-- Exact permutation orthogonality between `graphStatX m (graphDoubleCenteredMatrix W)` and the
sample-$X$ sum of `graphCenteredRowVec W'` under `Equiv.Perm.uniformMeasure (Fin N)`. -/
theorem integral_graphStatX_doubleCentered_mul_sum_rowVec_eq_zero
    (hN : 3 ≤ N) (m : ℕ)
    [MeasurableSpace (Equiv.Perm (Fin N))] [MeasurableSingletonClass (Equiv.Perm (Fin N))]
    {W : Matrix (Fin N) (Fin N) ℝ}
    (hW_symm : W.IsSymm) (hW : IsHollowMatrix W) (W' : Matrix (Fin N) (Fin N) ℝ) :
    ∫ σ, graphStatX m (graphDoubleCenteredMatrix W) σ *
        (∑ i ∈ graphSampleX N m, graphCenteredRowVec W' (σ i))
        ∂Equiv.Perm.uniformMeasure (Fin N) = 0 := by
  have hN1 : 1 ≤ N := by omega
  let M := graphDoubleCenteredMatrix W
  have hM_hollow : IsHollowMatrix M := isHollowMatrix_graphDoubleCenteredMatrix W
  have hneg (σ : Equiv.Perm (Fin N)) :
      graphStatX m M σ * (∑ i ∈ graphSampleX N m, graphCenteredRowVec W' (σ i)) =
        -(∑ i ∈ graphSampleX N m, ∑ j ∈ (graphSampleX N m).erase i, ∑ k ∈ graphSampleY N m,
          M (σ i) (σ j) * graphCenteredRowVec W' (σ k)) := by
    have hY := sum_graphSampleY_graphCenteredRowVec_eq_neg hN1 m W' σ
    have hX : graphStatX m M σ =
        ∑ i ∈ graphSampleX N m, ∑ j ∈ (graphSampleX N m).erase i, M (σ i) (σ j) :=
      sum_hollow_eq_sum_erase (graphSampleX N m) hM_hollow σ
    have hmul : (∑ i ∈ graphSampleX N m, ∑ j ∈ (graphSampleX N m).erase i, M (σ i) (σ j)) *
        (∑ k ∈ graphSampleY N m, graphCenteredRowVec W' (σ k)) =
        ∑ i ∈ graphSampleX N m, ∑ j ∈ (graphSampleX N m).erase i, ∑ k ∈ graphSampleY N m,
          M (σ i) (σ j) * graphCenteredRowVec W' (σ k) := by
      simp only [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Finset.mul_sum]
    rw [hX, ← hmul, hY]; ring
  rw [funext hneg, integral_neg, neg_eq_zero,
    integral_finsetSum _ (fun _ _ ↦ Equiv.Perm.integrable_uniformMeasure _)]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [integral_finsetSum _ (fun _ _ ↦ Equiv.Perm.integrable_uniformMeasure _)]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [integral_finsetSum _ (fun _ _ ↦ Equiv.Perm.integrable_uniformMeasure _)]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [integral_triple_apply_uniformMeasure (Finset.mem_erase.mp hj).1.symm
    (ne_of_mem_graphSampleX_mem_graphSampleY hi hk)
    (ne_of_mem_graphSampleX_mem_graphSampleY (Finset.mem_erase.mp hj).2 hk)
    (fun u v w ↦ M u v * graphCenteredRowVec W' w)]
  suffices hzero : (∑ u : Fin N, ∑ v ∈ Finset.univ.erase u, ∑ w ∈ (Finset.univ.erase u).erase v,
      M u v * graphCenteredRowVec W' w) = 0 by rw [hzero, mul_zero]
  have hinner (u v : Fin N) (hv : v ∈ Finset.univ.erase u) :
      (∑ w ∈ (Finset.univ.erase u).erase v, M u v * graphCenteredRowVec W' w) =
        -(M u v * graphCenteredRowVec W' u) - M u v * graphCenteredRowVec W' v := by
    rw [← Finset.mul_sum,
      sum_erase_erase_eq hv _ (sum_graphCenteredRowVec_eq_zero hN1 W')]; ring
  have hmid (u : Fin N) : (∑ v ∈ Finset.univ.erase u, ∑ w ∈ (Finset.univ.erase u).erase v,
      M u v * graphCenteredRowVec W' w) = -(∑ v : Fin N, M u v * graphCenteredRowVec W' v) := by
    rw [Finset.sum_congr rfl (hinner u)]
    have hfull : (∑ v ∈ Finset.univ.erase u,
        (-(M u v * graphCenteredRowVec W' u) - M u v * graphCenteredRowVec W' v)) =
        ∑ v : Fin N, (-(M u v * graphCenteredRowVec W' u) - M u v * graphCenteredRowVec W' v) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), hM_hollow u]; ring
    rw [hfull, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul,
      ← graphRowSum_apply, graphRowSum_graphDoubleCenteredMatrix_eq_zero hN hW u, zero_mul,
      neg_zero, zero_sub]
  simp only [hmid, Finset.sum_neg_distrib, neg_eq_zero]; rw [Finset.sum_comm]
  simp only [M, ← Finset.sum_mul, sum_col_graphDoubleCenteredMatrix_eq_zero hN hW_symm hW,
    zero_mul, Finset.sum_const_zero]

omit [MeasurableSpace (Equiv.Perm (Fin N))] [MeasurableSingletonClass (Equiv.Perm (Fin N))] in
/-- Exact permutation covariance of `graphStatX m (graphDoubleCenteredMatrix W)` and
`graphStatX m (graphDoubleCenteredMatrix W')` under `Equiv.Perm.uniformMeasure (Fin N)`. -/
theorem integral_graphStatX_doubleCentered_mul_doubleCentered_uniformMeasure
    {m n : ℕ} (hmn : m + n = N) (hN : 3 ≤ N)
    [MeasurableSpace (Equiv.Perm (Fin N))] [MeasurableSingletonClass (Equiv.Perm (Fin N))]
    {W W' : Matrix (Fin N) (Fin N) ℝ}
    (hW_symm : W.IsSymm) (hW'_symm : W'.IsSymm) (hW : IsHollowMatrix W) (hW' : IsHollowMatrix W') :
    ∫ σ, graphStatX m (graphDoubleCenteredMatrix W) σ *
        graphStatX m (graphDoubleCenteredMatrix W') σ
        ∂Equiv.Perm.uniformMeasure (Fin N) =
      (2 * (m : ℝ) * (n : ℝ) * ((m : ℝ) - 1) * ((n : ℝ) - 1)) /
        ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3)) *
        (graphCenteredWeight2 W W' - 2 / ((N : ℝ) - 2) * graphCenteredWeight3 W W') := by
  have hm : m ≤ N := by omega
  let M := graphDoubleCenteredMatrix W
  let M' := graphDoubleCenteredMatrix W'
  have hM_hollow : IsHollowMatrix M := isHollowMatrix_graphDoubleCenteredMatrix W
  have hM'_hollow : IsHollowMatrix M' := isHollowMatrix_graphDoubleCenteredMatrix W'
  have hM'_symm : M'.IsSymm := isSymm_graphDoubleCenteredMatrix hW'_symm
  have hprod (σ : Equiv.Perm (Fin N)) :
      graphStatX m M σ * graphStatX m M' σ =
        ∑ i ∈ graphSampleX N m, ∑ j ∈ (graphSampleX N m).erase i,
          ∑ k ∈ graphSampleY N m, ∑ l ∈ (graphSampleY N m).erase k,
            M (σ i) (σ j) * M' (σ k) (σ l) := by
    rw [← graphStatY_graphDoubleCenteredMatrix_eq_graphStatX hN m hW'_symm hW' σ]
    have hX := sum_hollow_eq_sum_erase (graphSampleX N m) hM_hollow σ
    have hY := sum_hollow_eq_sum_erase (graphSampleY N m) hM'_hollow σ
    rw [graphStatX_def, graphStatY_def, hX, hY, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [Finset.mul_sum]
  rw [funext hprod]
  have hquad_sum (u v : Fin N) (hv : v ∈ Finset.univ.erase u) :
      (∑ x ∈ (Finset.univ.erase u).erase v, ∑ y ∈ ((Finset.univ.erase u).erase v).erase x,
        M u v * M' x y) = 2 * (M u v * M' u v) := by
    have hinner : ∀ x ∈ (Finset.univ.erase u).erase v,
        (∑ y ∈ ((Finset.univ.erase u).erase v).erase x, M u v * M' x y) =
          -(M u v * M' x u) - M u v * M' x v := fun x hx ↦ by
      have hfull : (∑ y ∈ ((Finset.univ.erase u).erase v).erase x, M' x y) =
          ∑ y ∈ (Finset.univ.erase u).erase v, M' x y := by
        rw [← Finset.add_sum_erase _ _ hx, hM'_hollow x, zero_add]
      rw [← Finset.mul_sum, hfull,
        sum_erase_erase_eq hv _ (graphRowSum_graphDoubleCenteredMatrix_eq_zero hN hW' x)]; ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum,
      sum_erase_erase_eq hv (fun x ↦ M' x u)
        (sum_col_graphDoubleCenteredMatrix_eq_zero hN hW'_symm hW' u),
      sum_erase_erase_eq hv (fun x ↦ M' x v)
        (sum_col_graphDoubleCenteredMatrix_eq_zero hN hW'_symm hW' v),
      hM'_hollow u, hM'_hollow v, hM'_symm.apply u v]; ring
  have htot_sum :
      (∑ u : Fin N, ∑ v ∈ Finset.univ.erase u, ∑ x ∈ (Finset.univ.erase u).erase v,
        ∑ y ∈ ((Finset.univ.erase u).erase v).erase x, M u v * M' x y) =
        2 * (graphCenteredWeight2 W W' - 2 / ((N : ℝ) - 2) * graphCenteredWeight3 W W') := by
    have hW2 : graphWeightSum2 M M' =
        graphCenteredWeight2 W W' - 2 / ((N : ℝ) - 2) * graphCenteredWeight3 W W' :=
      graphWeightSum2_graphDoubleCenteredMatrix_eq hN hW_symm hW'_symm hW hW'
    rw [← hW2, graphWeightSum2_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_congr rfl (hquad_sum u), ← Finset.mul_sum]; congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), hM_hollow u, zero_mul, zero_add]
  let c0 := (1 / ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3))) *
    (2 * (graphCenteredWeight2 W W' - 2 / ((N : ℝ) - 2) * graphCenteredWeight3 W W'))
  rw [integral_sum_erase_eq (graphSampleX N m) _
    ((#(graphSampleY N m) : ℝ) * ((#(graphSampleY N m) : ℝ) - 1) * c0)]
  · rw [card_graphSampleX hm, card_graphSampleY hmn]; dsimp only [c0]; ring
  · intro i hi j hj
    refine integral_sum_erase_eq (graphSampleY N m)
      (fun k l σ ↦ M (σ i) (σ j) * M' (σ k) (σ l)) c0 fun k hk l hl ↦ ?_
    have hjX : j ∈ graphSampleX N m := (Finset.mem_erase.mp hj).2
    have hlY : l ∈ graphSampleY N m := (Finset.mem_erase.mp hl).2
    rw [integral_quad_apply_uniformMeasure (Finset.mem_erase.mp hj).1.symm
      (ne_of_mem_graphSampleX_mem_graphSampleY hi hk)
      (ne_of_mem_graphSampleX_mem_graphSampleY hi hlY)
      (ne_of_mem_graphSampleX_mem_graphSampleY hjX hk)
      (ne_of_mem_graphSampleX_mem_graphSampleY hjX hlY) (Finset.mem_erase.mp hl).1.symm
      (fun u v x y ↦ M u v * M' x y), htot_sum]

private lemma integral_linear_comb_doubleCentered_rowVec
    {m n : ℕ} (hmn : m + n = N) (hN : 4 ≤ N) {W W' : Matrix (Fin N) (Fin N) ℝ}
    (hW_symm : W.IsSymm) (hW'_symm : W'.IsSymm) (hW : IsHollowMatrix W)
    (hW' : IsHollowMatrix W') (b d : ℝ) :
    ∫ σ, (graphStatX m (graphDoubleCenteredMatrix W) σ +
        (2 * b / ((N : ℝ) - 2)) * ∑ i ∈ graphSampleX N m, graphCenteredRowVec W (σ i)) *
      (graphStatX m (graphDoubleCenteredMatrix W') σ +
        (2 * d / ((N : ℝ) - 2)) * ∑ i ∈ graphSampleX N m, graphCenteredRowVec W' (σ i))
      ∂Equiv.Perm.uniformMeasure (Fin N) =
      graphScaleC N m n * (((m : ℝ) - 1) * ((n : ℝ) - 1) * graphCenteredWeight2 W W' +
        2 * (((N : ℝ) - 3) * b * d - ((m : ℝ) - 1) * ((n : ℝ) - 1)) / ((N : ℝ) - 2) *
          graphCenteredWeight3 W W') := by
  have hN1_le : 1 ≤ N := by omega
  have hN3_le : 3 ≤ N := by omega
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
  have hN2 : (N : ℝ) - 2 ≠ 0 := by linarith
  have hN3 : (N : ℝ) - 3 ≠ 0 := by linarith
  let b' := 2 * b / ((N : ℝ) - 2)
  let d' := 2 * d / ((N : ℝ) - 2)
  have hexp (σ : Equiv.Perm (Fin N)) :
      (graphStatX m (graphDoubleCenteredMatrix W) σ +
          b' * ∑ i ∈ graphSampleX N m, graphCenteredRowVec W (σ i)) *
        (graphStatX m (graphDoubleCenteredMatrix W') σ +
          d' * ∑ i ∈ graphSampleX N m, graphCenteredRowVec W' (σ i)) =
        (graphStatX m (graphDoubleCenteredMatrix W) σ *
            graphStatX m (graphDoubleCenteredMatrix W') σ +
          d' * (graphStatX m (graphDoubleCenteredMatrix W) σ *
            ∑ i ∈ graphSampleX N m, graphCenteredRowVec W' (σ i))) +
        (b' * (graphStatX m (graphDoubleCenteredMatrix W') σ *
            ∑ i ∈ graphSampleX N m, graphCenteredRowVec W (σ i)) +
          (b' * d') * ((∑ i ∈ graphSampleX N m, graphCenteredRowVec W (σ i)) *
            (∑ i ∈ graphSampleX N m, graphCenteredRowVec W' (σ i)))) := by ring
  rw [funext hexp, integral_add ((Equiv.Perm.integrable_uniformMeasure _).add
      (Equiv.Perm.integrable_uniformMeasure _))
      ((Equiv.Perm.integrable_uniformMeasure _).add
      (Equiv.Perm.integrable_uniformMeasure _)),
    integral_add (Equiv.Perm.integrable_uniformMeasure _) (Equiv.Perm.integrable_uniformMeasure _),
    integral_add (Equiv.Perm.integrable_uniformMeasure _) (Equiv.Perm.integrable_uniformMeasure _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_graphStatX_doubleCentered_mul_doubleCentered_uniformMeasure
      hmn hN3_le hW_symm hW'_symm hW hW',
    integral_graphStatX_doubleCentered_mul_sum_rowVec_eq_zero hN3_le m hW_symm hW W',
    integral_graphStatX_doubleCentered_mul_sum_rowVec_eq_zero hN3_le m hW'_symm hW' W,
    integral_sum_graphCenteredRowVec_mul_uniformMeasure hmn hN1_le W W', graphScaleC_def]
  dsimp only [b', d']; field_simp [hN0, hN1, hN2, hN3]; ring

/-! #### Exact permutation covariances of `graphStatX` and `graphStatY` -/

omit [MeasurableSpace (Equiv.Perm (Fin N))] [MeasurableSingletonClass (Equiv.Perm (Fin N))] in
/-- Exact permutation cross-covariance between `graphStatX m W` and `graphStatY m W'` under
`Equiv.Perm.uniformMeasure (Fin N)`. -/
theorem cov_graphStatX_graphStatY_uniformMeasure
    {m n : ℕ} (hmn : m + n = N) (hN : 4 ≤ N)
    [MeasurableSpace (Equiv.Perm (Fin N))] [MeasurableSingletonClass (Equiv.Perm (Fin N))]
    {W W' : Matrix (Fin N) (Fin N) ℝ}
    (hW_symm : W.IsSymm) (hW'_symm : W'.IsSymm) (hW : IsHollowMatrix W) (hW' : IsHollowMatrix W') :
    ∫ σ, (graphStatX m W σ - graphMeanX N m W) * (graphStatY m W' σ - graphMeanY N n W')
        ∂Equiv.Perm.uniformMeasure (Fin N) = graphCovXY N m n W W' := by
  have hm : m ≤ N := by omega
  have hN2 : (N : ℝ) - 2 ≠ 0 := by
    have : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  simp_rw [graphStatX_sub_graphMeanX_eq hm hW,
    graphStatY_sub_graphMeanY_eq_sampleX hmn (by omega) hW'_symm hW']
  rw [integral_linear_comb_doubleCentered_rowVec hmn hN hW_symm hW'_symm hW hW', graphCovXY_def]
  field_simp [hN2]; ring

omit [MeasurableSpace (Equiv.Perm (Fin N))] [MeasurableSingletonClass (Equiv.Perm (Fin N))] in
/-- Exact permutation covariance of `graphStatX m W` and `graphStatX m W'` under
`Equiv.Perm.uniformMeasure (Fin N)`. -/
theorem cov_graphStatX_graphStatX_uniformMeasure
    {m n : ℕ} (hmn : m + n = N) (hN : 4 ≤ N)
    [MeasurableSpace (Equiv.Perm (Fin N))] [MeasurableSingletonClass (Equiv.Perm (Fin N))]
    {W W' : Matrix (Fin N) (Fin N) ℝ}
    (hW_symm : W.IsSymm) (hW'_symm : W'.IsSymm) (hW : IsHollowMatrix W) (hW' : IsHollowMatrix W') :
    ∫ σ, (graphStatX m W σ - graphMeanX N m W) * (graphStatX m W' σ - graphMeanX N m W')
        ∂Equiv.Perm.uniformMeasure (Fin N) = graphCovXX N m n W W' := by
  have hm : m ≤ N := by omega
  have hN2 : (N : ℝ) - 2 ≠ 0 := by
    have : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hmn_cast : (n : ℝ) = (N : ℝ) - (m : ℝ) := by
    have : (m : ℝ) + (n : ℝ) = (N : ℝ) := by exact_mod_cast hmn
    linarith
  simp_rw [graphStatX_sub_graphMeanX_eq hm hW, graphStatX_sub_graphMeanX_eq hm hW']
  rw [integral_linear_comb_doubleCentered_rowVec hmn hN hW_symm hW'_symm hW hW', graphCovXX_def,
    hmn_cast]
  field_simp [hN2]; ring

omit [MeasurableSpace (Equiv.Perm (Fin N))] [MeasurableSingletonClass (Equiv.Perm (Fin N))] in
/-- Exact permutation covariance of `graphStatY m W` and `graphStatY m W'` under
`Equiv.Perm.uniformMeasure (Fin N)`. -/
theorem cov_graphStatY_graphStatY_uniformMeasure
    {m n : ℕ} (hmn : m + n = N) (hN : 4 ≤ N)
    [MeasurableSpace (Equiv.Perm (Fin N))] [MeasurableSingletonClass (Equiv.Perm (Fin N))]
    {W W' : Matrix (Fin N) (Fin N) ℝ}
    (hW_symm : W.IsSymm) (hW'_symm : W'.IsSymm) (hW : IsHollowMatrix W) (hW' : IsHollowMatrix W') :
    ∫ σ, (graphStatY m W σ - graphMeanY N n W) * (graphStatY m W' σ - graphMeanY N n W')
        ∂Equiv.Perm.uniformMeasure (Fin N) = graphCovYY N m n W W' := by
  have hN2 : (N : ℝ) - 2 ≠ 0 := by
    have : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hmn_cast : (m : ℝ) = (N : ℝ) - (n : ℝ) := by
    have : (m : ℝ) + (n : ℝ) = (N : ℝ) := by exact_mod_cast hmn
    linarith
  simp_rw [graphStatY_sub_graphMeanY_eq_sampleX hmn (by omega) hW_symm hW,
    graphStatY_sub_graphMeanY_eq_sampleX hmn (by omega) hW'_symm hW']
  rw [integral_linear_comb_doubleCentered_rowVec hmn hN hW_symm hW'_symm hW hW', graphCovYY_def,
    hmn_cast]
  field_simp [hN2]; ring

end PermutationMoments

end ProbabilityTheory

end
