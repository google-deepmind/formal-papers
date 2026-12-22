module

public import PaperLib.Statistics.Asymptotic.WaldWilks.Perturbation
public import PaperLib.Statistics.TwoSampleTest.GraphDecomposition

import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Asymptotic Regularity Functionals, Sparse Reductions, and Whitened Chi-Squared Identities

Asymptotic sample-ratio and hub/cycle regularity theory for multi-view weighted similarity-graph
two-sample permutation tests:
1. **Asymptotic regularity functionals, correlation matrices, and whitened statistics**:
   edge fourth-moment sum `graphEdgeFourthMomentSum`, Lyapunov third-moment ratio
   `graphLyapunovThirdMomentRatio`, maximum vertex degree ratio `graphMaxDegreeRatio`, maximum
   centered hub ratio `graphMaxHubRatio`, aggregated multi-view weight matrix
   `graphAggregatedMatrix`, cross-view two-path hub sum `graphTwoPathHubSum`, 4-cycle sum
   `graphFourCycleSum` and active 4-cycle count `graphFourCycleCount`, scale-invariant view
   correlation matrix `covToCorrMatrix`, and whitened permutation statistic vectors
   `multiViewWhitenedW`, `multiViewWhitenedDiff`, and `multiViewWhitenedVec`.
2. **Asymptotic equivalence of the double-centered Frobenius norm and sparse-graph sufficient
   bounds**: finite-sample and asymptotic proofs under standard Lean axioms that vanishing maximum
   degree ratio ($\max_i |W_{i\cdot}^{(s)}| / \sqrt{W_2^{(s,s)}} \to 0$) implies
   $(W_1^{(s)})^2 / (N(N - 1) W_2^{(s,s)}) \to 0$,
   $\widetilde{W}_3^{(s,s)} / ((N - 2) W_2^{(s,s)}) \to 0$, and
   $\|\widehat{\mathbf{W}}^{(s)}\|_{\mathrm{F}}^2 / W_2^{(s,s)} \to 1$, together with
   bounded-degree sparse similarity-graph ($k$-NNG / $k$-MST) reductions for the fourth-moment,
   Lyapunov third-moment, degree, two-path hub, and four-cycle regularity functionals.
3. **Star-graph $K_{1, N - 1}$ hub counterexample**: proof under standard Lean axioms that the
   unweighted star graph has diverging maximum degree ratio
   $\max_i |W_{i\cdot}| / \sqrt{W_2} = \sqrt{(N - 1)/2} \to \infty$ and identically vanishing
   within-sample component $\widehat{\mathbf{W}} = 0$ and $\mathrm{Var}(U_w) = 0$.
4. **Standard Gaussian squared-norm $\chi^2_{2S}$ law**: pushforward of
   $\mathcal{N}(\mathbf{0}_{2S}, \mathbf{I}_{2S})$ under $\|\cdot\|_2^2$ equals
   `chiSquaredMeasure (2 * S)`.

## Main declarations

- `ProbabilityTheory.graphEdgeFourthMomentSum`,
  `ProbabilityTheory.graphLyapunovThirdMomentSum`,
  `ProbabilityTheory.graphLyapunovThirdMomentRatio`,
  `ProbabilityTheory.graphMaxAbsRowSum`,
  `ProbabilityTheory.graphMaxDegreeRatio`,
  `ProbabilityTheory.graphMaxAbsCenteredRowSum`,
  `ProbabilityTheory.graphMaxHubRatio`,
  `ProbabilityTheory.graphAggregatedMatrix`,
  `ProbabilityTheory.graphVertexHubFactor`,
  `ProbabilityTheory.graphTwoPathHubSum`,
  `ProbabilityTheory.graphFourCycleSum`,
  `ProbabilityTheory.graphFourCycleCount`,
  `ProbabilityTheory.covToCorrMatrix`,
  `ProbabilityTheory.multiViewWhitenedW`,
  `ProbabilityTheory.multiViewWhitenedDiff`,
  `ProbabilityTheory.multiViewWhitenedVec`,
  `ProbabilityTheory.norm_sq_multiViewWhitenedW_eq_mahalanobisForm`,
  `ProbabilityTheory.norm_sq_multiViewWhitenedDiff_eq_mahalanobisForm`,
  `ProbabilityTheory.norm_sq_multiViewWhitenedVec_eq_multiViewTestStat`.
- `ProbabilityTheory.tendsto_graphWeightSum1_sq_div_of_tendsto_graphMaxDegreeRatio`,
  `ProbabilityTheory.tendsto_graphCenteredWeight3_div_of_tendsto_graphMaxDegreeRatio`,
  `ProbabilityTheory.graphEdgeFourthMomentSum_le_of_row_sum_sq_le`,
  `ProbabilityTheory.graphLyapunovThirdMomentRatio_le_graphMaxHubRatio`,
  `ProbabilityTheory.tendsto_graphLyapunovThirdMomentRatio_of_tendsto_graphMaxHubRatio`,
  `ProbabilityTheory.tendsto_graphMaxDegreeRatio_of_sparse_bounds`,
  `ProbabilityTheory.abs_graphTwoPathHubSum_le`,
  `ProbabilityTheory.tendsto_graphTwoPathHubSum_of_sparse_bounds`,
  `ProbabilityTheory.abs_graphFourCycleSum_le_mul_graphFourCycleCount`,
  `ProbabilityTheory.tendsto_graphFourCycleSum_of_sparse_bounds`.
- `ProbabilityTheory.starGraphWeightMatrix`,
  `ProbabilityTheory.starGraphWeightMatrix_eq_additiveDegreeWeightMatrix`,
  `ProbabilityTheory.graphMaxDegreeRatio_starGraphWeightMatrix`,
  `ProbabilityTheory.tendsto_graphMaxDegreeRatio_starGraphWeightMatrix_atTop`,
  `ProbabilityTheory.graphDoubleCenteredMatrix_starGraphWeightMatrix`.
- `ProbabilityTheory.map_norm_sq_multivariateGaussian_one`.

## References

* Zexi Cai, Wenbo Fei, Doudou Zhou, *MATES: Multi-view Aggregated Two-Sample Test*,
  arXiv:2412.16684 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability WithLp
open scoped BigOperators ENNReal MatrixOrder NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Asymptotic Regularity Functionals, Correlation Matrices, and Whitened Statistics -/

section RegularityFunctionals
variable {N S : ℕ}

/-- Edge fourth-moment concentration sum $\sum_{i=1}^N \bigl(\sum_{j=1}^N W_{ij}^2\bigr)^2$. -/
def graphEdgeFourthMomentSum (W : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ∑ i : Fin N, (∑ j : Fin N, (W i j) ^ 2) ^ 2

/-- Definitional unfolding of `graphEdgeFourthMomentSum`. -/
theorem graphEdgeFourthMomentSum_def (W : Matrix (Fin N) (Fin N) ℝ) :
    graphEdgeFourthMomentSum W = ∑ i : Fin N, (∑ j : Fin N, (W i j) ^ 2) ^ 2 := rfl

/-- `graphEdgeFourthMomentSum W` is always nonnegative. -/
theorem graphEdgeFourthMomentSum_nonneg (W : Matrix (Fin N) (Fin N) ℝ) :
    0 ≤ graphEdgeFourthMomentSum W :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Lyapunov third-moment sum $\sum_{i=1}^N |\widetilde{W}_{i\cdot}|^3$ of centered vertex row
sums. -/
def graphLyapunovThirdMomentSum (W : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ∑ i : Fin N, |graphCenteredRowVec W i| ^ 3

/-- Definitional unfolding of `graphLyapunovThirdMomentSum`. -/
theorem graphLyapunovThirdMomentSum_def (W : Matrix (Fin N) (Fin N) ℝ) :
    graphLyapunovThirdMomentSum W = ∑ i : Fin N, |graphCenteredRowVec W i| ^ 3 := rfl

/-- `graphLyapunovThirdMomentSum W` is always nonnegative. -/
theorem graphLyapunovThirdMomentSum_nonneg (W : Matrix (Fin N) (Fin N) ℝ) :
    0 ≤ graphLyapunovThirdMomentSum W :=
  Finset.sum_nonneg fun i _ ↦ pow_nonneg (abs_nonneg (graphCenteredRowVec W i)) 3

/-- Lyapunov third-moment ratio
$\bigl(\sum_{i=1}^N |\widetilde{W}_{i\cdot}|^3\bigr) / (\widetilde{W}_3)^{3/2}$. -/
def graphLyapunovThirdMomentRatio (W : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  graphLyapunovThirdMomentSum W / (graphCenteredWeight3 W W) ^ ((3 : ℝ) / 2)

/-- Definitional unfolding of `graphLyapunovThirdMomentRatio`. -/
theorem graphLyapunovThirdMomentRatio_def (W : Matrix (Fin N) (Fin N) ℝ) :
    graphLyapunovThirdMomentRatio W =
      graphLyapunovThirdMomentSum W / (graphCenteredWeight3 W W) ^ ((3 : ℝ) / 2) := rfl

/-- Maximum absolute vertex row sum $\max_{1 \le i \le N} |W_{i\cdot}|$ (equal to $0$ when
$N = 0$). -/
def graphMaxAbsRowSum (W : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ((Finset.univ.sup fun i : Fin N ↦ ‖graphRowSum W i‖₊ : ℝ≥0) : ℝ)

/-- Definitional unfolding of `graphMaxAbsRowSum`. -/
theorem graphMaxAbsRowSum_def (W : Matrix (Fin N) (Fin N) ℝ) :
    graphMaxAbsRowSum W = ((Finset.univ.sup fun i : Fin N ↦ ‖graphRowSum W i‖₊ : ℝ≥0) : ℝ) := rfl

/-- `graphMaxAbsRowSum W` is always nonnegative. -/
theorem graphMaxAbsRowSum_nonneg (W : Matrix (Fin N) (Fin N) ℝ) :
    0 ≤ graphMaxAbsRowSum W := NNReal.coe_nonneg _

/-- Every vertex row sum satisfies $|W_{i\cdot}| \le \mathrm{graphMaxAbsRowSum}(W)$. -/
theorem abs_graphRowSum_le_graphMaxAbsRowSum (W : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    |graphRowSum W i| ≤ graphMaxAbsRowSum W := by
  have h : ‖graphRowSum W i‖₊ ≤ Finset.univ.sup fun j : Fin N ↦ ‖graphRowSum W j‖₊ :=
    Finset.le_sup (f := fun j : Fin N ↦ ‖graphRowSum W j‖₊) (Finset.mem_univ i)
  simpa only [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, graphMaxAbsRowSum_def] using h

/-- For $0 \le M$, `graphMaxAbsRowSum W ≤ M` holds if and only if every vertex row sum satisfies
$|W_{i\cdot}| \le M$. -/
theorem graphMaxAbsRowSum_le_iff (W : Matrix (Fin N) (Fin N) ℝ) {M : ℝ} (hM : 0 ≤ M) :
    graphMaxAbsRowSum W ≤ M ↔ ∀ i : Fin N, |graphRowSum W i| ≤ M := by
  rw [graphMaxAbsRowSum_def, ← NNReal.coe_mk M hM, NNReal.coe_le_coe, Finset.sup_le_iff]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · simpa only [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_mk] using
      h i (Finset.mem_univ i)
  · simpa only [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_mk] using h i

/-- Maximum vertex degree ratio $\bigl(\max_{1 \le i \le N} |W_{i\cdot}|\bigr) / \sqrt{W_2}$. -/
def graphMaxDegreeRatio (W : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  graphMaxAbsRowSum W / √(graphWeightSum2 W W)

/-- Definitional unfolding of `graphMaxDegreeRatio`. -/
theorem graphMaxDegreeRatio_def (W : Matrix (Fin N) (Fin N) ℝ) :
    graphMaxDegreeRatio W = graphMaxAbsRowSum W / √(graphWeightSum2 W W) := rfl

/-- `graphMaxDegreeRatio W` is always nonnegative. -/
theorem graphMaxDegreeRatio_nonneg (W : Matrix (Fin N) (Fin N) ℝ) :
    0 ≤ graphMaxDegreeRatio W :=
  div_nonneg (graphMaxAbsRowSum_nonneg W) (Real.sqrt_nonneg _)

/-- Maximum absolute centered vertex row sum $\max_{1 \le i \le N} |\widetilde{W}_{i\cdot}|$. -/
def graphMaxAbsCenteredRowSum (W : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ((Finset.univ.sup fun i : Fin N ↦ ‖graphCenteredRowVec W i‖₊ : ℝ≥0) : ℝ)

/-- Definitional unfolding of `graphMaxAbsCenteredRowSum`. -/
theorem graphMaxAbsCenteredRowSum_def (W : Matrix (Fin N) (Fin N) ℝ) :
    graphMaxAbsCenteredRowSum W =
      ((Finset.univ.sup fun i : Fin N ↦ ‖graphCenteredRowVec W i‖₊ : ℝ≥0) : ℝ) := rfl

/-- `graphMaxAbsCenteredRowSum W` is always nonnegative. -/
theorem graphMaxAbsCenteredRowSum_nonneg (W : Matrix (Fin N) (Fin N) ℝ) :
    0 ≤ graphMaxAbsCenteredRowSum W := NNReal.coe_nonneg _

/-- Every centered vertex row sum satisfies
$|\widetilde{W}_{i\cdot}| \le \mathrm{graphMaxAbsCenteredRowSum}(W)$. -/
theorem abs_graphCenteredRowVec_le_graphMaxAbsCenteredRowSum (W : Matrix (Fin N) (Fin N) ℝ)
    (i : Fin N) :
    |graphCenteredRowVec W i| ≤ graphMaxAbsCenteredRowSum W := by
  have h : ‖graphCenteredRowVec W i‖₊ ≤
      Finset.univ.sup fun j : Fin N ↦ ‖graphCenteredRowVec W j‖₊ :=
    Finset.le_sup (f := fun j : Fin N ↦ ‖graphCenteredRowVec W j‖₊) (Finset.mem_univ i)
  simpa only [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
    graphMaxAbsCenteredRowSum_def] using h

/-- Maximum centered hub ratio
$\bigl(\max_{1 \le i \le N} |\widetilde{W}_{i\cdot}|\bigr) / \sqrt{\widetilde{W}_3}$. -/
def graphMaxHubRatio (W : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  graphMaxAbsCenteredRowSum W / √(graphCenteredWeight3 W W)

/-- Definitional unfolding of `graphMaxHubRatio`. -/
theorem graphMaxHubRatio_def (W : Matrix (Fin N) (Fin N) ℝ) :
    graphMaxHubRatio W = graphMaxAbsCenteredRowSum W / √(graphCenteredWeight3 W W) := rfl

/-- `graphMaxHubRatio W` is always nonnegative. -/
theorem graphMaxHubRatio_nonneg (W : Matrix (Fin N) (Fin N) ℝ) :
    0 ≤ graphMaxHubRatio W :=
  div_nonneg (graphMaxAbsCenteredRowSum_nonneg W) (Real.sqrt_nonneg _)

/-- Aggregated multi-view weight matrix $\mathbf{W} = \sum_{s=1}^S b_s \mathbf{W}^{(s)}$. -/
def graphAggregatedMatrix (b : Fin S → ℝ) (W : Fin S → Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  ∑ s : Fin S, b s • W s

/-- Definitional unfolding of `graphAggregatedMatrix`. -/
theorem graphAggregatedMatrix_def (b : Fin S → ℝ) (W : Fin S → Matrix (Fin N) (Fin N) ℝ) :
    graphAggregatedMatrix b W = ∑ s : Fin S, b s • W s := rfl

/-- Entrywise evaluation of `graphAggregatedMatrix`. -/
@[simp, grind =]
theorem graphAggregatedMatrix_apply (b : Fin S → ℝ) (W : Fin S → Matrix (Fin N) (Fin N) ℝ)
    (i j : Fin N) :
    graphAggregatedMatrix b W i j = ∑ s : Fin S, b s * W s i j := by
  simp [graphAggregatedMatrix, Matrix.sum_apply]

/-- Multi-view vertex hub factor
$\sum_{s=1}^S |\widetilde{W}_{i\cdot}^{(s)}| / \sqrt{\widetilde{W}_3^{(s,s)}}$ at vertex `i`. -/
def graphVertexHubFactor (W : Fin S → Matrix (Fin N) (Fin N) ℝ) (i : Fin N) : ℝ :=
  ∑ s : Fin S, |graphCenteredRowVec (W s) i| / √(graphCenteredWeight3 (W s) (W s))

/-- Definitional unfolding of `graphVertexHubFactor`. -/
theorem graphVertexHubFactor_def (W : Fin S → Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    graphVertexHubFactor W i =
      ∑ s : Fin S, |graphCenteredRowVec (W s) i| / √(graphCenteredWeight3 (W s) (W s)) := rfl

/-- `graphVertexHubFactor W i` is nonnegative and bounded above by
$\sum_{s=1}^S \mathrm{graphMaxHubRatio}(W^{(s)})$. -/
theorem graphVertexHubFactor_nonneg (W : Fin S → Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    0 ≤ graphVertexHubFactor W i :=
  Finset.sum_nonneg fun _ _ ↦ div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)

/-- Upper bound `graphVertexHubFactor W i ≤ ∑ s, graphMaxHubRatio (W s)`. -/
theorem graphVertexHubFactor_le_sum_graphMaxHubRatio (W : Fin S → Matrix (Fin N) (Fin N) ℝ)
    (i : Fin N) :
    graphVertexHubFactor W i ≤ ∑ s : Fin S, graphMaxHubRatio (W s) :=
  Finset.sum_le_sum fun s _ ↦ div_le_div_of_nonneg_right
    (abs_graphCenteredRowVec_le_graphMaxAbsCenteredRowSum (W s) i) (Real.sqrt_nonneg _)

/-- Cross-view two-path hub interaction sum
$\sum_{l=1}^N \sum_{i \neq j} W_{il} W_{jl}
\bigl(\sum_{s=1}^S |\widetilde{W}_{i\cdot}^{(s)}| / \sqrt{\widetilde{W}_3^{(s,s)}}\bigr)
\bigl(\sum_{s=1}^S |\widetilde{W}_{j\cdot}^{(s)}| / \sqrt{\widetilde{W}_3^{(s,s)}}\bigr)$. -/
def graphTwoPathHubSum (W_agg : Matrix (Fin N) (Fin N) ℝ)
    (W : Fin S → Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ∑ l : Fin N, ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
    W_agg i l * W_agg j l * graphVertexHubFactor W i * graphVertexHubFactor W j

/-- Definitional unfolding of `graphTwoPathHubSum`. -/
theorem graphTwoPathHubSum_def (W_agg : Matrix (Fin N) (Fin N) ℝ)
    (W : Fin S → Matrix (Fin N) (Fin N) ℝ) :
    graphTwoPathHubSum W_agg W =
      ∑ l : Fin N, ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        W_agg i l * W_agg j l * graphVertexHubFactor W i * graphVertexHubFactor W j := rfl

/-- Aggregated 4-cycle sum
$\sum_{i=1}^N \sum_{j=1}^N \sum_{r \neq i, j} \sum_{l \neq i, j} W_{ji} W_{ir} W_{jl} W_{rl}$. -/
def graphFourCycleSum (W_agg : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N,
    ∑ r ∈ (Finset.univ.erase i).erase j, ∑ l ∈ (Finset.univ.erase i).erase j,
      W_agg j i * W_agg i r * W_agg j l * W_agg r l

/-- Definitional unfolding of `graphFourCycleSum`. -/
theorem graphFourCycleSum_def (W_agg : Matrix (Fin N) (Fin N) ℝ) :
    graphFourCycleSum W_agg =
      ∑ i : Fin N, ∑ j : Fin N,
        ∑ r ∈ (Finset.univ.erase i).erase j, ∑ l ∈ (Finset.univ.erase i).erase j,
          W_agg j i * W_agg i r * W_agg j l * W_agg r l := rfl

/-- Number $N_{\mathrm{sq}}$ of active 4-cycles $(i, j, r, l)$ with $r \neq i, j$ and $l \neq i, j$
in the support of `W_agg`. -/
def graphFourCycleCount (W_agg : Matrix (Fin N) (Fin N) ℝ) : ℕ :=
  ∑ i : Fin N, ∑ j : Fin N,
    ∑ r ∈ (Finset.univ.erase i).erase j, ∑ l ∈ (Finset.univ.erase i).erase j,
      if W_agg j i * W_agg i r * W_agg j l * W_agg r l ≠ 0 then 1 else 0

/-- Definitional unfolding of `graphFourCycleCount`. -/
theorem graphFourCycleCount_def (W_agg : Matrix (Fin N) (Fin N) ℝ) :
    graphFourCycleCount W_agg =
      ∑ i : Fin N, ∑ j : Fin N,
        ∑ r ∈ (Finset.univ.erase i).erase j, ∑ l ∈ (Finset.univ.erase i).erase j,
          if W_agg j i * W_agg i r * W_agg j l * W_agg r l ≠ 0 then 1 else 0 := rfl

/-- Correlation matrix $\mathbf{R} = \mathrm{diag}(\mathbf{M})^{-1/2}\,\mathbf{M}\,
\mathrm{diag}(\mathbf{M})^{-1/2}$ of a covariance matrix `M : Matrix (Fin S) (Fin S) ℝ`. -/
def covToCorrMatrix (M : Matrix (Fin S) (Fin S) ℝ) : Matrix (Fin S) (Fin S) ℝ :=
  Matrix.of fun s t : Fin S ↦ M s t / (√(M s s) * √(M t t))

/-- Definitional unfolding of `covToCorrMatrix`. -/
theorem covToCorrMatrix_def (M : Matrix (Fin S) (Fin S) ℝ) :
    covToCorrMatrix M = Matrix.of fun s t : Fin S ↦ M s t / (√(M s s) * √(M t t)) := rfl

/-- Entrywise evaluation of `covToCorrMatrix`. -/
@[simp, grind =]
theorem covToCorrMatrix_apply (M : Matrix (Fin S) (Fin S) ℝ) (s t : Fin S) :
    covToCorrMatrix M s t = M s t / (√(M s s) * √(M t t)) := rfl

/-- Symmetry of `covToCorrMatrix M` when `M` is symmetric. -/
@[simp] theorem isSymm_covToCorrMatrix {M : Matrix (Fin S) (Fin S) ℝ} (hM : M.IsSymm) :
    (covToCorrMatrix M).IsSymm := by
  ext s t
  simp only [Matrix.transpose_apply, covToCorrMatrix_apply, hM.apply t s, mul_comm √(M t t)]

/-- Whitened within-sample multi-view vector
$\boldsymbol{\Sigma}_w^{-1/2} \mathbf{v}_w \in \mathbb{R}^S$. -/
def multiViewWhitenedW (N m n : ℕ) (W : Fin S → Matrix (Fin N) (Fin N) ℝ)
    (σ : Equiv.Perm (Fin N)) : EuclideanSpace ℝ (Fin S) :=
  ((CFC.sqrt (multiViewCovW N m n W))⁻¹).toEuclideanLin (multiViewCenteredW N m n W σ)

/-- Definitional unfolding of `multiViewWhitenedW`. -/
theorem multiViewWhitenedW_def (N m n : ℕ) (W : Fin S → Matrix (Fin N) (Fin N) ℝ)
    (σ : Equiv.Perm (Fin N)) :
    multiViewWhitenedW N m n W σ =
      ((CFC.sqrt (multiViewCovW N m n W))⁻¹).toEuclideanLin (multiViewCenteredW N m n W σ) := rfl

/-- Whitened scale-difference multi-view vector
$\boldsymbol{\Sigma}_{\mathrm{diff}}^{-1/2} \mathbf{v}_{\mathrm{diff}} \in \mathbb{R}^S$. -/
def multiViewWhitenedDiff (N m n : ℕ) (W : Fin S → Matrix (Fin N) (Fin N) ℝ)
    (σ : Equiv.Perm (Fin N)) : EuclideanSpace ℝ (Fin S) :=
  ((CFC.sqrt (multiViewCovDiff N m n W))⁻¹).toEuclideanLin (multiViewCenteredDiff N m n W σ)

/-- Definitional unfolding of `multiViewWhitenedDiff`. -/
theorem multiViewWhitenedDiff_def (N m n : ℕ) (W : Fin S → Matrix (Fin N) (Fin N) ℝ)
    (σ : Equiv.Perm (Fin N)) :
    multiViewWhitenedDiff N m n W σ =
      ((CFC.sqrt (multiViewCovDiff N m n W))⁻¹).toEuclideanLin
        (multiViewCenteredDiff N m n W σ) := rfl

/-- Joint $2S$-dimensional whitened statistic vector
$\mathbf{Z}_S = (\boldsymbol{\Sigma}_w^{-1/2}\mathbf{v}_w,
\boldsymbol{\Sigma}_{\mathrm{diff}}^{-1/2}\mathbf{v}_{\mathrm{diff}})^{\mathsf{T}} \in
\mathbb{R}^{2S}$. -/
def multiViewWhitenedVec (N m n : ℕ) (W : Fin S → Matrix (Fin N) (Fin N) ℝ)
    (σ : Equiv.Perm (Fin N)) : EuclideanSpace ℝ (Fin S ⊕ Fin S) :=
  toLp 2 (Sum.elim (multiViewWhitenedW N m n W σ).ofLp (multiViewWhitenedDiff N m n W σ).ofLp)

/-- Definitional unfolding of `multiViewWhitenedVec`. -/
theorem multiViewWhitenedVec_def (N m n : ℕ) (W : Fin S → Matrix (Fin N) (Fin N) ℝ)
    (σ : Equiv.Perm (Fin N)) :
    multiViewWhitenedVec N m n W σ =
      toLp 2 (Sum.elim (multiViewWhitenedW N m n W σ).ofLp
        (multiViewWhitenedDiff N m n W σ).ofLp) := rfl

/-- Squared Euclidean norm of `multiViewWhitenedW` equals the Mahalanobis quadratic form of
`multiViewCenteredW` when `multiViewCovW` is positive definite. -/
theorem norm_sq_multiViewWhitenedW_eq_mahalanobisForm {m n : ℕ}
    {W : Fin S → Matrix (Fin N) (Fin N) ℝ} (hPosW : (multiViewCovW N m n W).PosDef)
    (σ : Equiv.Perm (Fin N)) :
    ‖multiViewWhitenedW N m n W σ‖ ^ 2 =
      mahalanobisForm (multiViewCovW N m n W) (multiViewCenteredW N m n W σ) := by
  rw [multiViewWhitenedW_def, ← mahalanobisForm_eq_norm_sq_inv_cfcSqrt hPosW]

/-- Squared Euclidean norm of `multiViewWhitenedDiff` equals the Mahalanobis quadratic form of
`multiViewCenteredDiff` when `multiViewCovDiff` is positive definite. -/
theorem norm_sq_multiViewWhitenedDiff_eq_mahalanobisForm {m n : ℕ}
    {W : Fin S → Matrix (Fin N) (Fin N) ℝ} (hPosDiff : (multiViewCovDiff N m n W).PosDef)
    (σ : Equiv.Perm (Fin N)) :
    ‖multiViewWhitenedDiff N m n W σ‖ ^ 2 =
      mahalanobisForm (multiViewCovDiff N m n W) (multiViewCenteredDiff N m n W σ) := by
  rw [multiViewWhitenedDiff_def, ← mahalanobisForm_eq_norm_sq_inv_cfcSqrt hPosDiff]

/-- For $m + n = N \ge 4$ and positive definite component covariance matrices `multiViewCovW` and
`multiViewCovDiff`, the squared Euclidean norm of `multiViewWhitenedVec` equals the multi-view
Mahalanobis test statistic `multiViewTestStat`. -/
theorem norm_sq_multiViewWhitenedVec_eq_multiViewTestStat {m n : ℕ} (hmn : m + n = N)
    (hN : 4 ≤ N) {W : Fin S → Matrix (Fin N) (Fin N) ℝ}
    (hPosW : (multiViewCovW N m n W).PosDef) (hPosDiff : (multiViewCovDiff N m n W).PosDef)
    (σ : Equiv.Perm (Fin N)) :
    ‖multiViewWhitenedVec N m n W σ‖ ^ 2 = multiViewTestStat N m n W σ := by
  have hPos : (multiViewCovMatrix N m n W).PosDef :=
    (posDef_multiViewCovMatrix_iff hmn hN W).mpr ⟨hPosW, hPosDiff⟩
  rw [multiViewTestStat_eq_add_mahalanobisForm_of_posDef hmn hN hPos σ,
    ← norm_sq_multiViewWhitenedW_eq_mahalanobisForm hPosW σ,
    ← norm_sq_multiViewWhitenedDiff_eq_mahalanobisForm hPosDiff σ]
  simp only [← real_inner_self_eq_norm_sq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    multiViewWhitenedVec_def, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

end RegularityFunctionals

/-! ### 2. Asymptotic Equivalence of Double-Centered Frobenius Norm and Sparse-Graph Conditions -/

section SparseGraphSufficientConditions
variable {N S : ℕ}

/-- Triangle inequality bound $|W_1| \le N \max_{1 \le i \le N} |W_{i\cdot}|$. -/
theorem abs_graphWeightSum1_le_mul_graphMaxAbsRowSum (W : Matrix (Fin N) (Fin N) ℝ) :
    |graphWeightSum1 W| ≤ (N : ℝ) * graphMaxAbsRowSum W := by
  rw [graphWeightSum1_eq_sum_graphRowSum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hle : (∑ i : Fin N, |graphRowSum W i|) ≤ ∑ _i : Fin N, graphMaxAbsRowSum W :=
    Finset.sum_le_sum fun i _ ↦ abs_graphRowSum_le_graphMaxAbsRowSum W i
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hle

/-- Squared bound $W_1^2 \le N^2 \bigl(\max_{1 \le i \le N} |W_{i\cdot}|\bigr)^2$. -/
theorem sq_graphWeightSum1_le (W : Matrix (Fin N) (Fin N) ℝ) :
    (graphWeightSum1 W) ^ 2 ≤ (N : ℝ) ^ 2 * (graphMaxAbsRowSum W) ^ 2 := by
  calc
    (graphWeightSum1 W) ^ 2 = |graphWeightSum1 W| ^ 2 := (sq_abs _).symm
    _ ≤ ((N : ℝ) * graphMaxAbsRowSum W) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (abs_graphWeightSum1_le_mul_graphMaxAbsRowSum W) 2
    _ = (N : ℝ) ^ 2 * (graphMaxAbsRowSum W) ^ 2 := mul_pow _ _ 2

/-- For any matrix `W`, $\widetilde{W}_3(W, W) \le W_3(W, W)$. -/
theorem graphCenteredWeight3_self_le_graphWeightSum3_self (W : Matrix (Fin N) (Fin N) ℝ) :
    graphCenteredWeight3 W W ≤ graphWeightSum3 W W := by
  rw [graphCenteredWeight3_def]
  have hnn : 0 ≤ graphWeightSum1 W * graphWeightSum1 W / (N : ℝ) :=
    div_nonneg (mul_self_nonneg _) (Nat.cast_nonneg N)
  linarith

/-- Row-sum square bound $W_3(W, W) \le N \bigl(\max_{1 \le i \le N} |W_{i\cdot}|\bigr)^2$. -/
theorem graphWeightSum3_self_le_mul_sq_graphMaxAbsRowSum (W : Matrix (Fin N) (Fin N) ℝ) :
    graphWeightSum3 W W ≤ (N : ℝ) * (graphMaxAbsRowSum W) ^ 2 := by
  rw [graphWeightSum3_eq_sum_mul_graphRowSum]
  have hle : (∑ i : Fin N, graphRowSum W i * graphRowSum W i) ≤
      ∑ _i : Fin N, (graphMaxAbsRowSum W) ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ by
      rw [← sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_graphRowSum_le_graphMaxAbsRowSum W i) 2
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hle

/-- For $1 \le N$,
$0 \le \widetilde{W}_3(W, W) \le N \bigl(\max_{1 \le i \le N} |W_{i\cdot}|\bigr)^2$. -/
theorem graphCenteredWeight3_self_bounds (hN : 1 ≤ N) (W : Matrix (Fin N) (Fin N) ℝ) :
    0 ≤ graphCenteredWeight3 W W ∧
      graphCenteredWeight3 W W ≤ (N : ℝ) * (graphMaxAbsRowSum W) ^ 2 := by
  refine ⟨?_, (graphCenteredWeight3_self_le_graphWeightSum3_self W).trans
    (graphWeightSum3_self_le_mul_sq_graphMaxAbsRowSum W)⟩
  rw [← sum_sq_graphCenteredRowVec_eq_graphCenteredWeight3 hN W]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- For $2 \le N$ and $0 < W_2(W, W)$, the first relative centering correction satisfies
$0 \le \frac{W_1^2}{N(N - 1) W_2} \le \frac{N}{N - 1} (\mathrm{graphMaxDegreeRatio}(W))^2$. -/
theorem div_graphWeightSum1_sq_bounds (hN : 2 ≤ N) {W : Matrix (Fin N) (Fin N) ℝ}
    (hW2 : 0 < graphWeightSum2 W W) :
    0 ≤ (graphWeightSum1 W) ^ 2 / ((N : ℝ) * ((N : ℝ) - 1) * graphWeightSum2 W W) ∧
      (graphWeightSum1 W) ^ 2 / ((N : ℝ) * ((N : ℝ) - 1) * graphWeightSum2 W W) ≤
        ((N : ℝ) / ((N : ℝ) - 1)) * (graphMaxDegreeRatio W) ^ 2 := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : 0 < (N : ℝ) := by linarith
  have hN1_pos : 0 < (N : ℝ) - 1 := by linarith
  have hdenom_pos : 0 < (N : ℝ) * ((N : ℝ) - 1) * graphWeightSum2 W W := by positivity
  refine ⟨div_nonneg (sq_nonneg _) hdenom_pos.le, ?_⟩
  have hle := div_le_div_of_nonneg_right (sq_graphWeightSum1_le W) hdenom_pos.le
  refine hle.trans (le_of_eq ?_)
  rw [graphMaxDegreeRatio_def, div_pow, Real.sq_sqrt hW2.le]
  field_simp [hN_pos.ne', hN1_pos.ne', hW2.ne']

/-- For $3 \le N$ and $0 < W_2(W, W)$, the second relative centering correction satisfies
$0 \le \frac{\widetilde{W}_3}{(N - 2) W_2} \le
\frac{N}{N - 2} (\mathrm{graphMaxDegreeRatio}(W))^2$. -/
theorem div_graphCenteredWeight3_bounds (hN : 3 ≤ N) {W : Matrix (Fin N) (Fin N) ℝ}
    (hW2 : 0 < graphWeightSum2 W W) :
    0 ≤ graphCenteredWeight3 W W / (((N : ℝ) - 2) * graphWeightSum2 W W) ∧
      graphCenteredWeight3 W W / (((N : ℝ) - 2) * graphWeightSum2 W W) ≤
        ((N : ℝ) / ((N : ℝ) - 2)) * (graphMaxDegreeRatio W) ^ 2 := by
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN2_pos : 0 < (N : ℝ) - 2 := by linarith
  have hdenom_pos : 0 < ((N : ℝ) - 2) * graphWeightSum2 W W := by positivity
  obtain ⟨h3_nn, h3_le⟩ := graphCenteredWeight3_self_bounds (by omega) W
  refine ⟨div_nonneg h3_nn hdenom_pos.le, ?_⟩
  have hle := div_le_div_of_nonneg_right h3_le hdenom_pos.le
  refine hle.trans (le_of_eq ?_)
  rw [graphMaxDegreeRatio_def, div_pow, Real.sq_sqrt hW2.le]
  field_simp [hN2_pos.ne', hW2.ne']

/-- Exact ratio decomposition of $\|\widehat{\mathbf{W}}\|_{\mathrm{F}}^2 / W_2$ for $N \ge 3$ and
symmetric hollow `W` with $W_2 \neq 0$. -/
theorem graphWeightSum2_graphDoubleCenteredMatrix_div_eq (hN : 3 ≤ N)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW_symm : W.IsSymm) (hW : IsHollowMatrix W)
    (hW2 : graphWeightSum2 W W ≠ 0) :
    graphWeightSum2 (graphDoubleCenteredMatrix W) (graphDoubleCenteredMatrix W) /
        graphWeightSum2 W W =
      1 - (graphWeightSum1 W) ^ 2 / ((N : ℝ) * ((N : ℝ) - 1) * graphWeightSum2 W W) -
        2 * (graphCenteredWeight3 W W / (((N : ℝ) - 2) * graphWeightSum2 W W)) := by
  rw [graphWeightSum2_graphDoubleCenteredMatrix_eq hN hW_symm hW_symm hW hW,
    graphCenteredWeight2_def]
  field_simp [hW2]

private lemma tendsto_nat_div_sub_const_one {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) (c : ℝ) :
    Tendsto (fun k ↦ (N k : ℝ) / ((N k : ℝ) - c)) atTop (𝓝 1) := by
  have hN_real : Tendsto (fun k ↦ (N k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hinv_raw : Tendsto (fun k ↦ ((N k : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hN_real
  have hinv : Tendsto (fun k ↦ c * ((N k : ℝ))⁻¹) atTop (𝓝 0) := by
    have h := tendsto_const_nhds (x := c).mul hinv_raw
    rwa [mul_zero] at h
  have hsub : Tendsto (fun k ↦ (1 - c * ((N k : ℝ))⁻¹)⁻¹) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ)).sub hinv).inv₀ (by norm_num)
    simpa only [sub_zero, inv_one] using h
  refine hsub.congr' ?_
  filter_upwards [hN_real.eventually_gt_atTop 0] with k hk
  have hk0 : (N k : ℝ) ≠ 0 := hk.ne'
  field_simp [hk0]

/-- Under $N_k \to \infty$, $W_2(W_k, W_k) > 0$, and $\mathrm{graphMaxDegreeRatio}(W_k) \to 0$,
the first relative centering correction satisfies $(W_1)^2 / (N(N - 1) W_2) \to 0$. -/
theorem tendsto_graphWeightSum1_sq_div_of_tendsto_graphMaxDegreeRatio
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {W : (k : ℕ) → Matrix (Fin (N k)) (Fin (N k)) ℝ}
    (hW2 : ∀ k, 0 < graphWeightSum2 (W k) (W k))
    (hCond3 : Tendsto (fun k ↦ graphMaxDegreeRatio (W k)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ (graphWeightSum1 (W k)) ^ 2 /
      ((N k : ℝ) * ((N k : ℝ) - 1) * graphWeightSum2 (W k) (W k))) atTop (𝓝 0) := by
  have hupper : Tendsto (fun k ↦ ((N k : ℝ) / ((N k : ℝ) - 1)) * (graphMaxDegreeRatio (W k)) ^ 2)
      atTop (𝓝 0) := by
    simpa using (tendsto_nat_div_sub_const_one hN 1).mul (hCond3.pow 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [hN.eventually_ge_atTop 2] with k hk
    exact (div_graphWeightSum1_sq_bounds hk (hW2 k)).1
  · filter_upwards [hN.eventually_ge_atTop 2] with k hk
    exact (div_graphWeightSum1_sq_bounds hk (hW2 k)).2

/-- Under $N_k \to \infty$, $W_2(W_k, W_k) > 0$, and $\mathrm{graphMaxDegreeRatio}(W_k) \to 0$,
the second relative centering correction satisfies $\widetilde{W}_3 / ((N - 2) W_2) \to 0$. -/
theorem tendsto_graphCenteredWeight3_div_of_tendsto_graphMaxDegreeRatio
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {W : (k : ℕ) → Matrix (Fin (N k)) (Fin (N k)) ℝ}
    (hW2 : ∀ k, 0 < graphWeightSum2 (W k) (W k))
    (hCond3 : Tendsto (fun k ↦ graphMaxDegreeRatio (W k)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ graphCenteredWeight3 (W k) (W k) /
      (((N k : ℝ) - 2) * graphWeightSum2 (W k) (W k))) atTop (𝓝 0) := by
  have hupper : Tendsto (fun k ↦ ((N k : ℝ) / ((N k : ℝ) - 2)) * (graphMaxDegreeRatio (W k)) ^ 2)
      atTop (𝓝 0) := by
    simpa using (tendsto_nat_div_sub_const_one hN 2).mul (hCond3.pow 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [hN.eventually_ge_atTop 3] with k hk
    exact (div_graphCenteredWeight3_bounds hk (hW2 k)).1
  · filter_upwards [hN.eventually_ge_atTop 3] with k hk
    exact (div_graphCenteredWeight3_bounds hk (hW2 k)).2

/-- **Asymptotic equivalence of $\|\widehat{\mathbf{W}}\|_{\mathrm{F}}^2$ and $W_2$**: for
symmetric hollow weight matrices $W_k$ with $W_2(W_k, W_k) > 0$ and
$\mathrm{graphMaxDegreeRatio}(W_k) \to 0$ as $N_k \to \infty$,
$\|\widehat{\mathbf{W}}_k\|_{\mathrm{F}}^2 / W_2(W_k, W_k) \to 1$. -/
theorem tendsto_graphWeightSum2_graphDoubleCenteredMatrix_div_of_tendsto_graphMaxDegreeRatio
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {W : (k : ℕ) → Matrix (Fin (N k)) (Fin (N k)) ℝ}
    (hW_symm : ∀ k, (W k).IsSymm) (hW_hollow : ∀ k, IsHollowMatrix (W k))
    (hW2 : ∀ k, 0 < graphWeightSum2 (W k) (W k))
    (hCond3 : Tendsto (fun k ↦ graphMaxDegreeRatio (W k)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ graphWeightSum2 (graphDoubleCenteredMatrix (W k))
      (graphDoubleCenteredMatrix (W k)) / graphWeightSum2 (W k) (W k)) atTop (𝓝 1) := by
  have h1 := tendsto_graphWeightSum1_sq_div_of_tendsto_graphMaxDegreeRatio hN hW2 hCond3
  have h2 := tendsto_graphCenteredWeight3_div_of_tendsto_graphMaxDegreeRatio hN hW2 hCond3
  have hlim : Tendsto (fun k ↦ 1 - (graphWeightSum1 (W k)) ^ 2 /
        ((N k : ℝ) * ((N k : ℝ) - 1) * graphWeightSum2 (W k) (W k)) -
      2 * (graphCenteredWeight3 (W k) (W k) /
        (((N k : ℝ) - 2) * graphWeightSum2 (W k) (W k)))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub h1).sub (tendsto_const_nhds.mul h2)
  refine hlim.congr' ?_
  filter_upwards [hN.eventually_ge_atTop 3] with k hk
  exact (graphWeightSum2_graphDoubleCenteredMatrix_div_eq hk (hW_symm k)
    (hW_hollow k) (hW2 k).ne').symm

/-- Row-sum fourth-moment bound: if every row $\ell_2^2$ sum satisfies
$\sum_{j=1}^N W_{ij}^2 \le B$ with $0 \le B$, then
$\mathrm{graphEdgeFourthMomentSum}(W) \le N B^2$; in particular, if $N > 0$ and
$c_0 N B \le W_2(W, W)$ with $c_0 > 0$, then
$\mathrm{graphEdgeFourthMomentSum}(W) \le c_0^{-2} (W_2(W, W))^2 / N$. -/
theorem graphEdgeFourthMomentSum_le_of_row_sum_sq_le
    {W : Matrix (Fin N) (Fin N) ℝ} {B : ℝ}
    (hrow : ∀ i : Fin N, (∑ j : Fin N, (W i j) ^ 2) ≤ B) :
    graphEdgeFourthMomentSum W ≤ (N : ℝ) * B ^ 2 := by
  rw [graphEdgeFourthMomentSum_def]
  have hle : (∑ i : Fin N, (∑ j : Fin N, (W i j) ^ 2) ^ 2) ≤ ∑ _i : Fin N, B ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hrow i) 2
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hle

/-- For $1 \le N$ and $0 < \widetilde{W}_3(W, W)$, the Lyapunov third-moment ratio satisfies
$0 \le \mathrm{graphLyapunovThirdMomentRatio}(W) \le \mathrm{graphMaxHubRatio}(W)$. -/
theorem graphLyapunovThirdMomentRatio_le_graphMaxHubRatio (hN : 1 ≤ N)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW3 : 0 < graphCenteredWeight3 W W) :
    0 ≤ graphLyapunovThirdMomentRatio W ∧
      graphLyapunovThirdMomentRatio W ≤ graphMaxHubRatio W := by
  have hrpow_pos : 0 < (graphCenteredWeight3 W W) ^ ((3 : ℝ) / 2) :=
    Real.rpow_pos_of_pos hW3 _
  refine ⟨div_nonneg (graphLyapunovThirdMomentSum_nonneg W) hrpow_pos.le, ?_⟩
  have hsum_le : graphLyapunovThirdMomentSum W ≤
      graphMaxAbsCenteredRowSum W * graphCenteredWeight3 W W := by
    rw [graphLyapunovThirdMomentSum_def, ← sum_sq_graphCenteredRowVec_eq_graphCenteredWeight3 hN W,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hpow : |graphCenteredRowVec W i| ^ 3 =
        |graphCenteredRowVec W i| * (graphCenteredRowVec W i) ^ 2 := by
      rw [pow_succ', sq_abs]
    rw [hpow]
    exact mul_le_mul_of_nonneg_right
      (abs_graphCenteredRowVec_le_graphMaxAbsCenteredRowSum W i) (sq_nonneg _)
  have hrpow_eq : (graphCenteredWeight3 W W) ^ ((3 : ℝ) / 2) =
      √(graphCenteredWeight3 W W) * graphCenteredWeight3 W W := by
    have h32 : ((3 : ℝ) / 2) = (1 : ℝ) / 2 + 1 := by ring
    rw [h32, Real.rpow_add hW3, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [graphLyapunovThirdMomentRatio_def, graphMaxHubRatio_def]
  refine (div_le_div_of_nonneg_right hsum_le hrpow_pos.le).trans (le_of_eq ?_)
  rw [hrpow_eq, mul_div_mul_right _ _ hW3.ne']

/-- Whenever $\mathrm{graphMaxHubRatio}(W_k) \to 0$ as $N_k \to \infty$ with
$\widetilde{W}_3(W_k, W_k) > 0$, $\mathrm{graphLyapunovThirdMomentRatio}(W_k) \to 0$. -/
theorem tendsto_graphLyapunovThirdMomentRatio_of_tendsto_graphMaxHubRatio
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {W : (k : ℕ) → Matrix (Fin (N k)) (Fin (N k)) ℝ}
    (hW3 : ∀ k, 0 < graphCenteredWeight3 (W k) (W k))
    (hCond1' : Tendsto (fun k ↦ graphMaxHubRatio (W k)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ graphLyapunovThirdMomentRatio (W k)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hCond1' ?_ ?_
  · filter_upwards [hN.eventually_ge_atTop 1] with k hk
    exact (graphLyapunovThirdMomentRatio_le_graphMaxHubRatio hk (hW3 k)).1
  · filter_upwards [hN.eventually_ge_atTop 1] with k hk
    exact (graphLyapunovThirdMomentRatio_le_graphMaxHubRatio hk (hW3 k)).2

/-- Sparse bounded-degree reduction for the maximum degree ratio: if
$\max_i |W_{i\cdot}| \le C_1 d_k w_k$ and $c_2 N_k d_k w_k^2 \le W_2(W_k, W_k)$ with
$d_k / N_k \to 0$, then $\mathrm{graphMaxDegreeRatio}(W_k) \to 0$. -/
theorem tendsto_graphMaxDegreeRatio_of_sparse_bounds
    {N : ℕ → ℕ} {d w : ℕ → ℝ} {W : (k : ℕ) → Matrix (Fin (N k)) (Fin (N k)) ℝ}
    {C₁ c₂ : ℝ} (hC₁ : 0 ≤ C₁) (hc₂ : 0 < c₂)
    (hd : ∀ k, 0 < d k) (hw : ∀ k, 0 < w k) (hN_pos : ∀ k, 0 < N k)
    (hrow : ∀ k, graphMaxAbsRowSum (W k) ≤ C₁ * d k * w k)
    (hW2 : ∀ k, c₂ * (N k : ℝ) * d k * (w k) ^ 2 ≤ graphWeightSum2 (W k) (W k))
    (hdN : Tendsto (fun k ↦ d k / (N k : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ graphMaxDegreeRatio (W k)) atTop (𝓝 0) := by
  have hupper : Tendsto (fun k ↦ (C₁ / √c₂) * √(d k / (N k : ℝ))) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun k ↦ √(d k / (N k : ℝ))) atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp hdN
      rwa [Real.sqrt_zero] at h
    have hm := tendsto_const_nhds (x := C₁ / √c₂).mul hsqrt
    rwa [mul_zero] at hm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun k ↦ graphMaxDegreeRatio_nonneg (W k))
    (Eventually.of_forall fun k ↦ ?_)
  have hNk_pos : 0 < (N k : ℝ) := Nat.cast_pos.mpr (hN_pos k)
  have hdk : 0 < d k := hd k
  have hwk : 0 < w k := hw k
  have hlow_pos : 0 < c₂ * (N k : ℝ) * d k * (w k) ^ 2 := by positivity
  have hsqrt_le : √(c₂ * (N k : ℝ) * d k * (w k) ^ 2) ≤ √(graphWeightSum2 (W k) (W k)) :=
    Real.sqrt_le_sqrt (hW2 k)
  have hdiv_le : graphMaxDegreeRatio (W k) ≤
      (C₁ * d k * w k) / √(c₂ * (N k : ℝ) * d k * (w k) ^ 2) := by
    rw [graphMaxDegreeRatio_def]
    exact div_le_div₀ (by positivity) (hrow k) (Real.sqrt_pos.mpr hlow_pos) hsqrt_le
  refine hdiv_le.trans (le_of_eq ?_)
  have hsqrt_eq : √(c₂ * (N k : ℝ) * d k * (w k) ^ 2) = √c₂ * √(N k : ℝ) * √(d k) * w k := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul hc₂.le, Real.sqrt_sq hwk.le]
  rw [hsqrt_eq, Real.sqrt_div hdk.le]
  have hsd : √(d k) * √(d k) = d k := Real.mul_self_sqrt hdk.le
  have hsc₂ : √c₂ ≠ 0 := (Real.sqrt_pos.mpr hc₂).ne'
  have hsN : √(N k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNk_pos).ne'
  have hsd0 : √(d k) ≠ 0 := (Real.sqrt_pos.mpr hdk).ne'
  have hw0 : w k ≠ 0 := hwk.ne'
  calc
    C₁ * d k * w k / (√c₂ * √(N k : ℝ) * √(d k) * w k)
        = C₁ * (√(d k) * √(d k)) * w k / (√c₂ * √(N k : ℝ) * √(d k) * w k) := by rw [hsd]
    _ = C₁ / √c₂ * (√(d k) / √(N k : ℝ)) := by field_simp [hsc₂, hsN, hsd0, hw0]

/-- Two-path hub interaction bound: the absolute cross-view two-path hub sum is bounded by the
total absolute two-path weight multiplied by
$\bigl(\sum_{s=1}^S \mathrm{graphMaxHubRatio}(W^{(s)})\bigr)^2$. -/
theorem abs_graphTwoPathHubSum_le (W_agg : Matrix (Fin N) (Fin N) ℝ)
    (W : Fin S → Matrix (Fin N) (Fin N) ℝ) :
    |graphTwoPathHubSum W_agg W| ≤
      (∑ l : Fin N, ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, |W_agg i l * W_agg j l|) *
        (∑ s : Fin S, graphMaxHubRatio (W s)) ^ 2 := by
  let H := ∑ s : Fin S, graphMaxHubRatio (W s)
  have hH_nn : 0 ≤ H := Finset.sum_nonneg fun s _ ↦ graphMaxHubRatio_nonneg (W s)
  rw [graphTwoPathHubSum_def, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg (graphVertexHubFactor_nonneg W i),
    abs_of_nonneg (graphVertexHubFactor_nonneg W j), sq]
  have h1 : |W_agg i l * W_agg j l| * graphVertexHubFactor W i ≤
      |W_agg i l * W_agg j l| * H :=
    mul_le_mul_of_nonneg_left (graphVertexHubFactor_le_sum_graphMaxHubRatio W i) (abs_nonneg _)
  exact (mul_le_mul h1 (graphVertexHubFactor_le_sum_graphMaxHubRatio W j)
    (graphVertexHubFactor_nonneg W j) (mul_nonneg (abs_nonneg _) hH_nn)).trans
    (le_of_eq (mul_assoc _ _ _))

/-- Under bounded two-path total weight $O(a_k)$ and hub decay
$\sum_{s=1}^S \mathrm{graphMaxHubRatio}(W_k^{(s)}) = o(a_k^{-1/2})$ (such as
$a_k = O(N_k^\beta)$ and $\mathrm{graphMaxHubRatio}(W_k^{(s)}) = O(N_k^{-\gamma})$ with
$\gamma > \beta / 2$), `graphTwoPathHubSum` converges to $0$. -/
theorem tendsto_graphTwoPathHubSum_of_sparse_bounds
    {N : ℕ → ℕ} {W_agg : (k : ℕ) → Matrix (Fin (N k)) (Fin (N k)) ℝ}
    {W : (k : ℕ) → Fin S → Matrix (Fin (N k)) (Fin (N k)) ℝ}
    (hlim : Tendsto (fun k ↦
      (∑ l : Fin (N k), ∑ i : Fin (N k), ∑ j ∈ Finset.univ.erase i,
        |W_agg k i l * W_agg k j l|) *
      (∑ s : Fin S, graphMaxHubRatio (W k s)) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k ↦ graphTwoPathHubSum (W_agg k) (W k)) atTop (𝓝 0) :=
  squeeze_zero_norm (fun k ↦ by
    simpa only [Real.norm_eq_abs] using abs_graphTwoPathHubSum_le (W_agg k) (W k)) hlim

/-- Active 4-cycle bound: if every entry of `W_agg` satisfies
$|W_{\mathrm{agg},ij}| \le M_{\mathrm{edge}}$ with $0 \le M_{\mathrm{edge}}$, then
$|\mathrm{graphFourCycleSum}(W_{\mathrm{agg}})| \le
\mathrm{graphFourCycleCount}(W_{\mathrm{agg}}) \cdot M_{\mathrm{edge}}^4$. -/
theorem abs_graphFourCycleSum_le_mul_graphFourCycleCount
    {W_agg : Matrix (Fin N) (Fin N) ℝ} {M_edge : ℝ} (hM : 0 ≤ M_edge)
    (hedge : ∀ i j : Fin N, |W_agg i j| ≤ M_edge) :
    |graphFourCycleSum W_agg| ≤ (graphFourCycleCount W_agg : ℝ) * M_edge ^ 4 := by
  rw [graphFourCycleSum_def, graphFourCycleCount_def]
  push_cast
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  by_cases h0 : W_agg j i * W_agg i r * W_agg j l * W_agg r l = 0
  · simp [h0]
  · have h12 : |W_agg j i| * |W_agg i r| ≤ M_edge * M_edge :=
      mul_le_mul (hedge j i) (hedge i r) (abs_nonneg _) hM
    have h123 : |W_agg j i| * |W_agg i r| * |W_agg j l| ≤ M_edge * M_edge * M_edge :=
      mul_le_mul h12 (hedge j l) (abs_nonneg _) (by positivity)
    have h1234 : |W_agg j i| * |W_agg i r| * |W_agg j l| * |W_agg r l| ≤
        M_edge * M_edge * M_edge * M_edge :=
      mul_le_mul h123 (hedge r l) (abs_nonneg _) (by positivity)
    rw [abs_mul, abs_mul, abs_mul]
    refine h1234.trans (le_of_eq ?_)
    simp [h0]; ring

/-- Under aggregated edge bound $|W_{\mathrm{agg},ij}| \le M_k$ and
$\mathrm{graphFourCycleCount}(W_{\mathrm{agg},k}) \cdot M_k^4 \to 0$,
$\mathrm{graphFourCycleSum}(W_{\mathrm{agg},k}) \to 0$. -/
theorem tendsto_graphFourCycleSum_of_sparse_bounds
    {N : ℕ → ℕ} {W_agg : (k : ℕ) → Matrix (Fin (N k)) (Fin (N k)) ℝ}
    {M_edge : ℕ → ℝ} (hM : ∀ k, 0 ≤ M_edge k)
    (hedge : ∀ k (i j : Fin (N k)), |W_agg k i j| ≤ M_edge k)
    (hCond2' : Tendsto (fun k ↦ (graphFourCycleCount (W_agg k) : ℝ) * (M_edge k) ^ 4)
      atTop (𝓝 0)) :
    Tendsto (fun k ↦ graphFourCycleSum (W_agg k)) atTop (𝓝 0) :=
  squeeze_zero_norm (fun k ↦ by
    simpa only [Real.norm_eq_abs] using
      abs_graphFourCycleSum_le_mul_graphFourCycleCount (hM k) (hedge k)) hCond2'

end SparseGraphSufficientConditions

/-! ### 3. Star-Graph $K_{1, N - 1}$ Hub Counterexample -/

section StarGraphCounterexample
variable {N : ℕ}

/-- Unweighted star graph weight matrix $K_{1, N - 1}$ on `Fin N` with hub at vertex $0$:
$W_{ij} = 1$ if $i \neq j$ and ($i = 0$ or $j = 0$), and $0$ otherwise. -/
def starGraphWeightMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j : Fin N ↦ if i = j then 0 else if i.val = 0 ∨ j.val = 0 then 1 else 0

/-- Definitional unfolding of `starGraphWeightMatrix`. -/
theorem starGraphWeightMatrix_def (N : ℕ) :
    starGraphWeightMatrix N =
      Matrix.of fun i j : Fin N ↦
        if i = j then 0 else if i.val = 0 ∨ j.val = 0 then 1 else 0 := rfl

/-- Entrywise evaluation of `starGraphWeightMatrix`. -/
@[simp, grind =]
theorem starGraphWeightMatrix_apply (N : ℕ) (i j : Fin N) :
    starGraphWeightMatrix N i j =
      if i = j then 0 else if i.val = 0 ∨ j.val = 0 then 1 else 0 := rfl

/-- Identification of `starGraphWeightMatrix N` as `additiveDegreeWeightMatrix` with hub potential
$\alpha_0 = 1$ and leaf potentials $\alpha_j = 0$ ($j \neq 0$). -/
theorem starGraphWeightMatrix_eq_additiveDegreeWeightMatrix (N : ℕ) :
    starGraphWeightMatrix N =
      additiveDegreeWeightMatrix (fun i : Fin N ↦ if i.val = 0 then (1 : ℝ) else 0) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp only [starGraphWeightMatrix_apply, additiveDegreeWeightMatrix_apply, hij, ↓reduceIte]
    by_cases hi : i.val = 0
    · have hj : j.val ≠ 0 := fun h ↦ hij (Fin.ext (hi.trans h.symm))
      simp [hi, hj]
    · by_cases hj : j.val = 0 <;> simp [hi, hj]

/-- `starGraphWeightMatrix N` is symmetric. -/
@[simp] theorem isSymm_starGraphWeightMatrix (N : ℕ) :
    (starGraphWeightMatrix N).IsSymm := by
  rw [starGraphWeightMatrix_eq_additiveDegreeWeightMatrix]
  exact isSymm_additiveDegreeWeightMatrix _

/-- `starGraphWeightMatrix N` is hollow. -/
theorem isHollowMatrix_starGraphWeightMatrix (N : ℕ) :
    IsHollowMatrix (starGraphWeightMatrix N) := by
  rw [starGraphWeightMatrix_eq_additiveDegreeWeightMatrix]
  exact isHollowMatrix_additiveDegreeWeightMatrix _

private lemma sum_hub_potential (hN : 1 ≤ N) :
    (∑ r : Fin N, if r.val = 0 then (1 : ℝ) else 0) = 1 := by
  let i₀ : Fin N := ⟨0, by omega⟩
  rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ ?_) (by simp)]
  · simp [i₀]
  · have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
    simp [hj0]

/-- Vertex row sum of `starGraphWeightMatrix N` for $1 \le N$: the hub ($i = 0$) has degree
$N - 1$ and every leaf ($i \neq 0$) has degree $1$. -/
theorem graphRowSum_starGraphWeightMatrix (hN : 1 ≤ N) (i : Fin N) :
    graphRowSum (starGraphWeightMatrix N) i = if i.val = 0 then (N : ℝ) - 1 else 1 := by
  rw [starGraphWeightMatrix_eq_additiveDegreeWeightMatrix,
    graphRowSum_additiveDegreeWeightMatrix hN, sum_hub_potential hN]
  by_cases hi : i.val = 0
  · simp [hi]; ring
  · simp [hi]

/-- Total edge-weight sum $W_1 = 2(N - 1)$ of `starGraphWeightMatrix N` for $1 \le N$. -/
theorem graphWeightSum1_starGraphWeightMatrix (hN : 1 ≤ N) :
    graphWeightSum1 (starGraphWeightMatrix N) = 2 * ((N : ℝ) - 1) := by
  rw [starGraphWeightMatrix_eq_additiveDegreeWeightMatrix,
    graphWeightSum1_additiveDegreeWeightMatrix hN, sum_hub_potential hN, mul_one]

/-- Squared edge-weight sum $W_2 = 2(N - 1)$ of `starGraphWeightMatrix N` for $1 \le N$. -/
theorem graphWeightSum2_starGraphWeightMatrix (hN : 1 ≤ N) :
    graphWeightSum2 (starGraphWeightMatrix N) (starGraphWeightMatrix N) = 2 * ((N : ℝ) - 1) := by
  have hsq (i j : Fin N) :
      starGraphWeightMatrix N i j * starGraphWeightMatrix N i j = starGraphWeightMatrix N i j := by
    by_cases hij : i = j
    · subst hij; simp
    · by_cases h0 : i.val = 0 ∨ j.val = 0 <;> simp [hij, h0]
  simp only [graphWeightSum2_def, hsq, ← graphWeightSum1_def,
    graphWeightSum1_starGraphWeightMatrix hN]

/-- For $2 \le N$, the maximum absolute vertex row sum of `starGraphWeightMatrix N` is $N - 1$. -/
theorem graphMaxAbsRowSum_starGraphWeightMatrix (hN : 2 ≤ N) :
    graphMaxAbsRowSum (starGraphWeightMatrix N) = (N : ℝ) - 1 := by
  have hN1_le : 1 ≤ N := by omega
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  apply le_antisymm
  · rw [graphMaxAbsRowSum_le_iff _ (by linarith)]
    intro i
    rw [graphRowSum_starGraphWeightMatrix hN1_le]
    by_cases hi : i.val = 0
    · simp only [hi, ↓reduceIte, abs_of_nonneg (by linarith : 0 ≤ (N : ℝ) - 1), le_refl]
    · simp only [hi, ↓reduceIte, abs_one]; linarith
  · let i₀ : Fin N := ⟨0, by omega⟩
    have h0 := abs_graphRowSum_le_graphMaxAbsRowSum (starGraphWeightMatrix N) i₀
    have hrow0 : graphRowSum (starGraphWeightMatrix N) i₀ = (N : ℝ) - 1 := by
      rw [graphRowSum_starGraphWeightMatrix hN1_le]; rfl
    rw [hrow0, abs_of_nonneg (by linarith : 0 ≤ (N : ℝ) - 1)] at h0
    exact h0

/-- **Star-graph hub degree-ratio formula**: for $2 \le N$, the maximum vertex degree ratio of
`starGraphWeightMatrix N` equals $\sqrt{(N - 1) / 2}$. -/
theorem graphMaxDegreeRatio_starGraphWeightMatrix (hN : 2 ≤ N) :
    graphMaxDegreeRatio (starGraphWeightMatrix N) = √(((N : ℝ) - 1) / 2) := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1_pos : 0 < (N : ℝ) - 1 := by linarith
  rw [graphMaxDegreeRatio_def, graphMaxAbsRowSum_starGraphWeightMatrix hN,
    graphWeightSum2_starGraphWeightMatrix (by omega)]
  apply mul_right_cancel₀ (Real.sqrt_pos.mpr (by positivity : 0 < 2 * ((N : ℝ) - 1))).ne'
  rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr (by positivity)).ne',
    ← Real.sqrt_mul (by positivity)]
  have hprod : ((N : ℝ) - 1) / 2 * (2 * ((N : ℝ) - 1)) = ((N : ℝ) - 1) ^ 2 := by ring
  rw [hprod, Real.sqrt_sq hN1_pos.le]

/-- As $N \to \infty$, `graphMaxDegreeRatio (starGraphWeightMatrix N)` diverges to $+\infty$. -/
theorem tendsto_graphMaxDegreeRatio_starGraphWeightMatrix_atTop :
    Tendsto (fun N : ℕ ↦ graphMaxDegreeRatio (starGraphWeightMatrix N)) atTop atTop := by
  have hlin : Tendsto (fun N : ℕ ↦ ((N : ℝ) - 1) / 2) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const (by norm_num)
  have hsqrt : Tendsto (fun N : ℕ ↦ √(((N : ℝ) - 1) / 2)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hlin
  refine hsqrt.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  exact (graphMaxDegreeRatio_starGraphWeightMatrix hN).symm

/-- For $3 \le N$, the double-centered weight matrix of `starGraphWeightMatrix N` vanishes
identically (so $\mathrm{Var}(U_w) = 0$). -/
@[simp] theorem graphDoubleCenteredMatrix_starGraphWeightMatrix (hN : 3 ≤ N) :
    graphDoubleCenteredMatrix (starGraphWeightMatrix N) = 0 := by
  rw [starGraphWeightMatrix_eq_additiveDegreeWeightMatrix,
    graphDoubleCenteredMatrix_additiveDegreeWeightMatrix hN]

/-- For $3 \le N$, the within-sample variance `graphCovWW` of `starGraphWeightMatrix N` vanishes. -/
@[simp] theorem graphCovWW_starGraphWeightMatrix_eq_zero (hN : 3 ≤ N) (m n : ℕ) :
    graphCovWW N m n (starGraphWeightMatrix N) (starGraphWeightMatrix N) = 0 := by
  rw [starGraphWeightMatrix_eq_additiveDegreeWeightMatrix,
    graphCovWW_additiveDegreeWeightMatrix_eq_zero hN]

end StarGraphCounterexample

/-! ### 4. Standard Gaussian Squared-Norm $\chi^2_{2S}$ Law -/

section ChiSquaredNormLaw

/-- Pushforward of the standard $2S$-dimensional Gaussian measure
$\mathcal{N}(\mathbf{0}_{2S}, \mathbf{I}_{2S})$ under the squared Euclidean norm $\|\cdot\|_2^2$
is the chi-squared measure `chiSquaredMeasure (2 * S)`. -/
theorem map_norm_sq_multivariateGaussian_one (S : ℕ) :
    (multivariateGaussian 0 (1 : Matrix (Fin S ⊕ Fin S) (Fin S ⊕ Fin S) ℝ)).map
        (fun z : EuclideanSpace ℝ (Fin S ⊕ Fin S) ↦ ‖z‖ ^ 2) =
      chiSquaredMeasure (2 * (S : ℝ)) := by
  have hform : (fun z : EuclideanSpace ℝ (Fin S ⊕ Fin S) ↦ ‖z‖ ^ 2) =
      mahalanobisForm (1 : Matrix (Fin S ⊕ Fin S) (Fin S ⊕ Fin S) ℝ) := by
    ext z
    rw [mahalanobisForm_def, inv_one, ← real_inner_self_eq_norm_sq]
    have h1 : (1 : Matrix (Fin S ⊕ Fin S) (Fin S ⊕ Fin S) ℝ).toEuclideanLin z = z := by simp
    rw [h1]
  have hcard : (Fintype.card (Fin S ⊕ Fin S) : ℝ) = 2 * (S : ℝ) := by
    simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]; ring
  rw [hform, map_mahalanobisForm_multivariateGaussian_zero Matrix.PosDef.one, hcard]

/-- For every `S : ℕ`, `chiSquaredMeasure (2 * S)` is a probability measure. -/
scoped instance instIsProbabilityMeasureChiSquaredMeasureTwoMulNat (S : ℕ) :
    IsProbabilityMeasure (chiSquaredMeasure (2 * (S : ℝ))) :=
  isProbabilityMeasure_chiSquaredMeasure (by positivity)

/-- `chiSquaredMeasure 2` is a probability measure. -/
scoped instance instIsProbabilityMeasureChiSquaredMeasureTwo :
    IsProbabilityMeasure (chiSquaredMeasure 2) :=
  isProbabilityMeasure_chiSquaredMeasure (by positivity)

end ChiSquaredNormLaw

end ProbabilityTheory

end
