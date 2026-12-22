module

public import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
public import PaperLib.Statistics.TwoSampleTest.GraphPermutation

import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Orthogonal Mahalanobis Decomposition, Positive Definiteness, and Singularity Counterexamples

Orthogonal Hoeffding decomposition of the multi-view similarity-graph two-sample Mahalanobis test
statistic $T_S$, Gram-matrix linear-independence characterizations of positive definiteness,
exact finite-sample Gaussian $\chi^2_{2S}$ and degenerate $S = 0$ base cases, and explicit
regular-graph, complete-graph, additive-degree, and duplicate-view singularity counterexamples:
1. **Orthogonal components and multi-view Mahalanobis decomposition**: weighted within-sample sum
   `graphStatW` ($U_w$) and scale-difference contrast `graphStatDiff` ($U_{\mathrm{diff}}$), their
   pointwise Hoeffding identifications, permutation expectations, variances, and exact permutation
   orthogonality $\mathrm{Cov}(U_w, U_{\mathrm{diff}}) = 0$, multi-view covariance matrices
   `multiViewCovW` ($\boldsymbol{\Sigma}_w$), `multiViewCovDiff`
   ($\boldsymbol{\Sigma}_{\mathrm{diff}}$), and `multiViewCovMatrix` ($\boldsymbol{\Sigma}_S$),
   multi-view Mahalanobis test statistic `multiViewTestStat` ($T_S$), additive decomposition
   $T_S = T_w + T_{\mathrm{diff}}$, and the single-view ($S = 1$) squared-standardized
   decomposition.
2. **Linear-independence characterizations of positive definiteness**: equivalence of
   $\boldsymbol{\Sigma}_w \succ 0$ with linear independence of the double-centered weight matrices
   $(\widehat{\mathbf{W}}^{(s)})_{s=1}^S$, equivalence of
   $\boldsymbol{\Sigma}_{\mathrm{diff}} \succ 0$ with linear independence of the centered row-sum
   vectors $(\mathbf{W}_v^{(s)})_{s=1}^S$, and block equivalence
   $\boldsymbol{\Sigma}_S \succ 0 \iff \boldsymbol{\Sigma}_w \succ 0 \wedge
   \boldsymbol{\Sigma}_{\mathrm{diff}} \succ 0$.
3. **Finite-sample base cases and singularity counterexamples**: exact finite-sample $\chi^2_{2S}$
   law for orthogonal Gaussian random vectors, degenerate $S = 0$ base case ($T_0 = 0 \sim
   \chi^2_0$), constant-row-sum ($d$-regular graph) singularity of
   $\boldsymbol{\Sigma}_{\mathrm{diff}}$, complete hollow graph and additive-degree hollow matrix
   ($W_{ij} = \alpha_i + \alpha_j$ for $i \neq j$) singularity of $\boldsymbol{\Sigma}_w$, and
   proportional-view linear-dependence singularity.

## Main declarations

- `ProbabilityTheory.graphStatW`, `ProbabilityTheory.graphStatDiff`,
  `ProbabilityTheory.graphMeanW`, `ProbabilityTheory.graphMeanDiff`,
  `ProbabilityTheory.graphCovWW`, `ProbabilityTheory.graphCovDiff`,
  `ProbabilityTheory.graphStatW_sub_graphMeanW_eq`,
  `ProbabilityTheory.graphStatDiff_sub_graphMeanDiff_eq`,
  `ProbabilityTheory.integral_graphStatW_uniformMeasure`,
  `ProbabilityTheory.integral_graphStatDiff_uniformMeasure`,
  `ProbabilityTheory.cov_graphStatW_graphStatW_uniformMeasure`,
  `ProbabilityTheory.cov_graphStatDiff_graphStatDiff_uniformMeasure`,
  `ProbabilityTheory.cov_graphStatW_graphStatDiff_uniformMeasure_eq_zero`,
  `ProbabilityTheory.graphCovWW_self_eq_mul_sum_sq`,
  `ProbabilityTheory.graphCovDiff_self_eq_mul_sum_sq`,
  `ProbabilityTheory.graphCovWW_self_eq_zero_iff`,
  `ProbabilityTheory.graphCovDiff_self_eq_zero_iff`.
- `ProbabilityTheory.multiViewCenteredW`, `ProbabilityTheory.multiViewCenteredDiff`,
  `ProbabilityTheory.multiViewCenteredVec`, `ProbabilityTheory.multiViewCovW`,
  `ProbabilityTheory.multiViewCovDiff`, `ProbabilityTheory.multiViewCovMatrix`,
  `ProbabilityTheory.multiViewTestStat`,
  `ProbabilityTheory.multiViewTestStat_eq_add_mahalanobisForm`,
  `ProbabilityTheory.multiViewTestStat_fin_one_eq_add_sq`,
  `ProbabilityTheory.posDef_multiViewCovW_iff_linearIndependent`,
  `ProbabilityTheory.posDef_multiViewCovDiff_iff_linearIndependent`,
  `ProbabilityTheory.posDef_multiViewCovMatrix_iff`,
  `ProbabilityTheory.multiViewTestStat_eq_add_mahalanobisForm_of_posDef`.
- `ProbabilityTheory.hasLaw_mahalanobisForm_add_of_indepFun_multivariateGaussian_zero`,
  `ProbabilityTheory.multiViewTestStat_fin_zero_eq_zero`,
  `ProbabilityTheory.hasLaw_multiViewTestStat_fin_zero`,
  `ProbabilityTheory.graphCenteredRowVec_eq_zero_iff_rowSum_eq`,
  `ProbabilityTheory.graphCovDiff_self_eq_zero_of_rowSum_eq_const`,
  `ProbabilityTheory.graphStatDiff_eq_of_rowSum_eq_const`,
  `ProbabilityTheory.completeHollowWeightMatrix`,
  `ProbabilityTheory.graphDoubleCenteredMatrix_completeHollowWeightMatrix`,
  `ProbabilityTheory.graphCovWW_completeHollowWeightMatrix_eq_zero`,
  `ProbabilityTheory.graphCovDiff_completeHollowWeightMatrix_eq_zero`,
  `ProbabilityTheory.additiveDegreeWeightMatrix`,
  `ProbabilityTheory.graphDoubleCenteredMatrix_additiveDegreeWeightMatrix`,
  `ProbabilityTheory.graphCovWW_additiveDegreeWeightMatrix_eq_zero`,
  `ProbabilityTheory.graphCovDiff_additiveDegreeWeightMatrix_pos_of_ne`,
  `ProbabilityTheory.not_posDef_multiViewCovW_of_smul_eq`,
  `ProbabilityTheory.not_posDef_multiViewCovDiff_of_smul_eq`.

## References

* Zexi Cai, Wenbo Fei, Doudou Zhou, *MATES: Multi-view Aggregated Two-Sample Test*,
  arXiv:2412.16684 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Matrix TauCeti.Probability
open scoped Finset MatrixOrder RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Orthogonal Decomposition, Multi-View Mahalanobis Statistic, and Positive-Definiteness -/

section OrthogonalDecompositionAndPosDef
variable {N S : ℕ}

/-- Weighted within-sample edge-weight sum
$U_w(W, \sigma) = \frac{n - 1}{N - 2} U_x(W, \sigma) + \frac{m - 1}{N - 2} U_y(W, \sigma)$. -/
def graphStatW (N m n : ℕ) (W : Matrix (Fin N) (Fin N) ℝ) (σ : Equiv.Perm (Fin N)) : ℝ :=
  ((n : ℝ) - 1) / ((N : ℝ) - 2) * graphStatX m W σ +
    ((m : ℝ) - 1) / ((N : ℝ) - 2) * graphStatY m W σ

/-- Definitional unfolding of `graphStatW`. -/
theorem graphStatW_def (N m n : ℕ) (W : Matrix (Fin N) (Fin N) ℝ) (σ : Equiv.Perm (Fin N)) :
    graphStatW N m n W σ = ((n : ℝ) - 1) / ((N : ℝ) - 2) * graphStatX m W σ +
      ((m : ℝ) - 1) / ((N : ℝ) - 2) * graphStatY m W σ := rfl

/-- Scale-sensitive within-sample edge-weight difference $U_{\mathrm{diff}} = U_x - U_y$. -/
def graphStatDiff (m : ℕ) (W : Matrix (Fin N) (Fin N) ℝ) (σ : Equiv.Perm (Fin N)) : ℝ :=
  graphStatX m W σ - graphStatY m W σ

/-- Definitional unfolding of `graphStatDiff`. -/
theorem graphStatDiff_def (m : ℕ) (W : Matrix (Fin N) (Fin N) ℝ) (σ : Equiv.Perm (Fin N)) :
    graphStatDiff m W σ = graphStatX m W σ - graphStatY m W σ := rfl

/-- Exact permutation mean $\mu_w(W)$ of `graphStatW`. -/
def graphMeanW (N m n : ℕ) (W : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ((n : ℝ) - 1) / ((N : ℝ) - 2) * graphMeanX N m W +
    ((m : ℝ) - 1) / ((N : ℝ) - 2) * graphMeanY N n W

/-- Definitional unfolding of `graphMeanW`. -/
theorem graphMeanW_def (N m n : ℕ) (W : Matrix (Fin N) (Fin N) ℝ) :
    graphMeanW N m n W = ((n : ℝ) - 1) / ((N : ℝ) - 2) * graphMeanX N m W +
      ((m : ℝ) - 1) / ((N : ℝ) - 2) * graphMeanY N n W := rfl

/-- Exact permutation mean $\mu_{\mathrm{diff}}(W) = \mu_x(W) - \mu_y(W)$ of `graphStatDiff`. -/
def graphMeanDiff (N m n : ℕ) (W : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  graphMeanX N m W - graphMeanY N n W

/-- Definitional unfolding of `graphMeanDiff`. -/
theorem graphMeanDiff_def (N m n : ℕ) (W : Matrix (Fin N) (Fin N) ℝ) :
    graphMeanDiff N m n W = graphMeanX N m W - graphMeanY N n W := rfl

/-- Exact permutation covariance $\mathrm{Cov}(U_w(W), U_w(W'))$. -/
def graphCovWW (N m n : ℕ) (W W' : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  (2 * (m : ℝ) * (n : ℝ) * ((m : ℝ) - 1) * ((n : ℝ) - 1)) /
    ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3)) *
    (graphCenteredWeight2 W W' - 2 / ((N : ℝ) - 2) * graphCenteredWeight3 W W')

/-- Definitional unfolding of `graphCovWW`. -/
theorem graphCovWW_def (N m n : ℕ) (W W' : Matrix (Fin N) (Fin N) ℝ) :
    graphCovWW N m n W W' = (2 * (m : ℝ) * (n : ℝ) * ((m : ℝ) - 1) * ((n : ℝ) - 1)) /
      ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3)) *
      (graphCenteredWeight2 W W' - 2 / ((N : ℝ) - 2) * graphCenteredWeight3 W W') := rfl

/-- Symmetry of `graphCovWW` in `(W, W')`. -/
theorem graphCovWW_comm (N m n : ℕ) (W W' : Matrix (Fin N) (Fin N) ℝ) :
    graphCovWW N m n W W' = graphCovWW N m n W' W := by
  rw [graphCovWW, graphCovWW, graphCenteredWeight2_comm, graphCenteredWeight3_comm]

/-- Exact permutation covariance $\mathrm{Cov}(U_{\mathrm{diff}}(W), U_{\mathrm{diff}}(W'))$. -/
def graphCovDiff (N m n : ℕ) (W W' : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  (4 * (m : ℝ) * (n : ℝ)) / ((N : ℝ) * ((N : ℝ) - 1)) * graphCenteredWeight3 W W'

/-- Definitional unfolding of `graphCovDiff`. -/
theorem graphCovDiff_def (N m n : ℕ) (W W' : Matrix (Fin N) (Fin N) ℝ) :
    graphCovDiff N m n W W' =
      (4 * (m : ℝ) * (n : ℝ)) / ((N : ℝ) * ((N : ℝ) - 1)) * graphCenteredWeight3 W W' := rfl

/-- Symmetry of `graphCovDiff` in `(W, W')`. -/
theorem graphCovDiff_comm (N m n : ℕ) (W W' : Matrix (Fin N) (Fin N) ℝ) :
    graphCovDiff N m n W W' = graphCovDiff N m n W' W := by
  rw [graphCovDiff, graphCovDiff, graphCenteredWeight3_comm]

/-- Pointwise identification of `graphStatW N m n W σ - graphMeanW N m n W` with
`graphStatX m (graphDoubleCenteredMatrix W) σ`. -/
theorem graphStatW_sub_graphMeanW_eq {m n : ℕ} (hmn : m + n = N) (hN : 3 ≤ N)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW_symm : W.IsSymm) (hW : IsHollowMatrix W)
    (σ : Equiv.Perm (Fin N)) :
    graphStatW N m n W σ - graphMeanW N m n W =
      graphStatX m (graphDoubleCenteredMatrix W) σ := by
  have hm : m ≤ N := by omega
  have hN2 : (N : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hmn_cast : (m : ℝ) + (n : ℝ) = (N : ℝ) := by exact_mod_cast hmn
  have hlin : graphStatW N m n W σ - graphMeanW N m n W =
      ((n : ℝ) - 1) / ((N : ℝ) - 2) * (graphStatX m W σ - graphMeanX N m W) +
        ((m : ℝ) - 1) / ((N : ℝ) - 2) * (graphStatY m W σ - graphMeanY N n W) := by
    simp only [graphStatW_def, graphMeanW_def]; ring
  rw [hlin, graphStatX_sub_graphMeanX_eq hm hW σ,
    graphStatY_sub_graphMeanY_eq_sampleX hmn hN hW_symm hW σ]
  have hsum : ((n : ℝ) - 1) / ((N : ℝ) - 2) + ((m : ℝ) - 1) / ((N : ℝ) - 2) = 1 := by
    rw [← add_div, div_eq_iff hN2]; linarith
  linear_combination graphStatX m (graphDoubleCenteredMatrix W) σ * hsum

/-- Pointwise identification of `graphStatDiff m W σ - graphMeanDiff N m n W` with
$2 \sum_{i \in X} \widetilde{W}_{\sigma(i)\cdot}$. -/
theorem graphStatDiff_sub_graphMeanDiff_eq {m n : ℕ} (hmn : m + n = N) (hN : 3 ≤ N)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW_symm : W.IsSymm) (hW : IsHollowMatrix W)
    (σ : Equiv.Perm (Fin N)) :
    graphStatDiff m W σ - graphMeanDiff N m n W =
      2 * ∑ i ∈ graphSampleX N m, graphCenteredRowVec W (σ i) := by
  have hm : m ≤ N := by omega
  have hN2 : (N : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hmn_cast : (m : ℝ) + (n : ℝ) = (N : ℝ) := by exact_mod_cast hmn
  have hlin : graphStatDiff m W σ - graphMeanDiff N m n W =
      (graphStatX m W σ - graphMeanX N m W) - (graphStatY m W σ - graphMeanY N n W) := by
    simp only [graphStatDiff_def, graphMeanDiff_def]; ring
  rw [hlin, graphStatX_sub_graphMeanX_eq hm hW σ,
    graphStatY_sub_graphMeanY_eq_sampleX hmn hN hW_symm hW σ]
  have hsum : 2 * ((m : ℝ) - 1) / ((N : ℝ) - 2) + 2 * ((n : ℝ) - 1) / ((N : ℝ) - 2) = 2 := by
    rw [← add_div, div_eq_iff hN2]; linarith
  linear_combination (∑ i ∈ graphSampleX N m, graphCenteredRowVec W (σ i)) * hsum

section WithMeasure

/-- Exact permutation expectation of `graphStatW` under `Equiv.Perm.uniformMeasure (Fin N)`. -/
theorem integral_graphStatW_uniformMeasure {m n : ℕ} (hmn : m + n = N)
    [MeasurableSpace (Equiv.Perm (Fin N))] [MeasurableSingletonClass (Equiv.Perm (Fin N))]
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : IsHollowMatrix W) :
    ∫ σ, graphStatW N m n W σ ∂Equiv.Perm.uniformMeasure (Fin N) = graphMeanW N m n W := by
  have hm : m ≤ N := by omega
  simp_rw [graphStatW_def, graphMeanW_def]
  rw [integral_add (Equiv.Perm.integrable_uniformMeasure _)
      (Equiv.Perm.integrable_uniformMeasure _),
    integral_const_mul, integral_const_mul,
    integral_graphStatX_uniformMeasure hm hW, integral_graphStatY_uniformMeasure hmn hW]

/-- Exact permutation expectation of `graphStatDiff` under `Equiv.Perm.uniformMeasure (Fin N)`. -/
theorem integral_graphStatDiff_uniformMeasure {m n : ℕ} (hmn : m + n = N)
    [MeasurableSpace (Equiv.Perm (Fin N))] [MeasurableSingletonClass (Equiv.Perm (Fin N))]
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : IsHollowMatrix W) :
    ∫ σ, graphStatDiff m W σ ∂Equiv.Perm.uniformMeasure (Fin N) = graphMeanDiff N m n W := by
  have hm : m ≤ N := by omega
  simp_rw [graphStatDiff_def, graphMeanDiff_def]
  rw [integral_sub (Equiv.Perm.integrable_uniformMeasure _)
      (Equiv.Perm.integrable_uniformMeasure _),
    integral_graphStatX_uniformMeasure hm hW, integral_graphStatY_uniformMeasure hmn hW]

/-- Exact permutation covariance of `graphStatW N m n W` and `graphStatW N m n W'` under
`Equiv.Perm.uniformMeasure (Fin N)`. -/
theorem cov_graphStatW_graphStatW_uniformMeasure
    {m n : ℕ} (hmn : m + n = N) (hN : 3 ≤ N)
    [MeasurableSpace (Equiv.Perm (Fin N))] [MeasurableSingletonClass (Equiv.Perm (Fin N))]
    {W W' : Matrix (Fin N) (Fin N) ℝ}
    (hW_symm : W.IsSymm) (hW'_symm : W'.IsSymm) (hW : IsHollowMatrix W) (hW' : IsHollowMatrix W') :
    ∫ σ, (graphStatW N m n W σ - graphMeanW N m n W) *
        (graphStatW N m n W' σ - graphMeanW N m n W')
        ∂Equiv.Perm.uniformMeasure (Fin N) = graphCovWW N m n W W' := by
  simp_rw [graphStatW_sub_graphMeanW_eq hmn hN hW_symm hW,
    graphStatW_sub_graphMeanW_eq hmn hN hW'_symm hW']
  exact integral_graphStatX_doubleCentered_mul_doubleCentered_uniformMeasure
    hmn hN hW_symm hW'_symm hW hW'

/-- Exact permutation covariance of `graphStatDiff m W` and `graphStatDiff m W'` under
`Equiv.Perm.uniformMeasure (Fin N)`. -/
theorem cov_graphStatDiff_graphStatDiff_uniformMeasure
    {m n : ℕ} (hmn : m + n = N) (hN : 3 ≤ N)
    [MeasurableSpace (Equiv.Perm (Fin N))] [MeasurableSingletonClass (Equiv.Perm (Fin N))]
    {W W' : Matrix (Fin N) (Fin N) ℝ}
    (hW_symm : W.IsSymm) (hW'_symm : W'.IsSymm) (hW : IsHollowMatrix W) (hW' : IsHollowMatrix W') :
    ∫ σ, (graphStatDiff m W σ - graphMeanDiff N m n W) *
        (graphStatDiff m W' σ - graphMeanDiff N m n W')
        ∂Equiv.Perm.uniformMeasure (Fin N) = graphCovDiff N m n W W' := by
  have hrew (σ : Equiv.Perm (Fin N)) :
      (graphStatDiff m W σ - graphMeanDiff N m n W) *
        (graphStatDiff m W' σ - graphMeanDiff N m n W') =
        4 * ((∑ i ∈ graphSampleX N m, graphCenteredRowVec W (σ i)) *
          (∑ i ∈ graphSampleX N m, graphCenteredRowVec W' (σ i))) := by
    rw [graphStatDiff_sub_graphMeanDiff_eq hmn hN hW_symm hW σ,
      graphStatDiff_sub_graphMeanDiff_eq hmn hN hW'_symm hW' σ]; ring
  rw [funext hrew, integral_const_mul,
    integral_sum_graphCenteredRowVec_mul_uniformMeasure hmn (by omega) W W', graphCovDiff_def]; ring

/-- Exact permutation orthogonality $\mathrm{Cov}(U_w(W), U_{\mathrm{diff}}(W')) = 0$ under
`Equiv.Perm.uniformMeasure (Fin N)`. -/
theorem cov_graphStatW_graphStatDiff_uniformMeasure_eq_zero
    {m n : ℕ} (hmn : m + n = N) (hN : 3 ≤ N)
    [MeasurableSpace (Equiv.Perm (Fin N))] [MeasurableSingletonClass (Equiv.Perm (Fin N))]
    {W W' : Matrix (Fin N) (Fin N) ℝ}
    (hW_symm : W.IsSymm) (hW'_symm : W'.IsSymm) (hW : IsHollowMatrix W) (hW' : IsHollowMatrix W') :
    ∫ σ, (graphStatW N m n W σ - graphMeanW N m n W) *
        (graphStatDiff m W' σ - graphMeanDiff N m n W')
        ∂Equiv.Perm.uniformMeasure (Fin N) = 0 := by
  have hrew (σ : Equiv.Perm (Fin N)) :
      (graphStatW N m n W σ - graphMeanW N m n W) *
        (graphStatDiff m W' σ - graphMeanDiff N m n W') =
        2 * (graphStatX m (graphDoubleCenteredMatrix W) σ *
          ∑ i ∈ graphSampleX N m, graphCenteredRowVec W' (σ i)) := by
    rw [graphStatW_sub_graphMeanW_eq hmn hN hW_symm hW σ,
      graphStatDiff_sub_graphMeanDiff_eq hmn hN hW'_symm hW' σ]; ring
  rw [funext hrew, integral_const_mul,
    integral_graphStatX_doubleCentered_mul_sum_rowVec_eq_zero hN m hW_symm hW W', mul_zero]

end WithMeasure

/-! #### Variance proportionality and zero-variance characterizations -/

/-- The permutation variance `graphCovWW N m n W W` is proportional to the squared Frobenius norm
of `graphDoubleCenteredMatrix W`. -/
theorem graphCovWW_self_eq_mul_sum_sq (hN : 3 ≤ N) (m n : ℕ)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW_symm : W.IsSymm) (hW : IsHollowMatrix W) :
    graphCovWW N m n W W =
      (2 * (m : ℝ) * (n : ℝ) * ((m : ℝ) - 1) * ((n : ℝ) - 1)) /
        ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3)) *
        ∑ i : Fin N, ∑ j : Fin N, (graphDoubleCenteredMatrix W i j) ^ 2 := by
  rw [graphCovWW_def, ← graphWeightSum2_graphDoubleCenteredMatrix_eq hN hW_symm hW_symm hW hW,
    graphWeightSum2_def]; simp only [sq]

/-- The permutation variance `graphCovDiff N m n W W` is proportional to the squared Euclidean
norm of `graphCenteredRowVec W`. -/
theorem graphCovDiff_self_eq_mul_sum_sq (hN : 1 ≤ N) (m n : ℕ) (W : Matrix (Fin N) (Fin N) ℝ) :
    graphCovDiff N m n W W =
      (4 * (m : ℝ) * (n : ℝ)) / ((N : ℝ) * ((N : ℝ) - 1)) *
        ∑ i : Fin N, (graphCenteredRowVec W i) ^ 2 := by
  rw [graphCovDiff_def, ← sum_sq_graphCenteredRowVec_eq_graphCenteredWeight3 hN W]

private lemma graphCovWW_scale_pos {m n : ℕ} (hmn : m + n = N) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    0 < (2 * (m : ℝ) * (n : ℝ) * ((m : ℝ) - 1) * ((n : ℝ) - 1)) /
      ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3)) := by
  have hm_cast : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hN_cast : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 4 ≤ N)
  exact div_pos
    (mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith))
    (mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith))

private lemma graphCovDiff_scale_pos {m n : ℕ} (hmn : m + n = N) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    0 < (4 * (m : ℝ) * (n : ℝ)) / ((N : ℝ) * ((N : ℝ) - 1)) := by
  have hm_cast : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hn_cast : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hN_cast : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
  exact div_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
    (mul_pos (by linarith) (by linarith))

/-- For $m + n = N$ with $m, n \ge 2$ and symmetric hollow `W`, `graphCovWW N m n W W = 0` holds
if and only if `graphDoubleCenteredMatrix W = 0`. -/
theorem graphCovWW_self_eq_zero_iff {m n : ℕ} (hmn : m + n = N) (hm : 2 ≤ m) (hn : 2 ≤ n)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW_symm : W.IsSymm) (hW : IsHollowMatrix W) :
    graphCovWW N m n W W = 0 ↔ graphDoubleCenteredMatrix W = 0 := by
  rw [graphCovWW_self_eq_mul_sum_sq (by omega) m n hW_symm hW, mul_eq_zero,
    or_iff_right (graphCovWW_scale_pos hmn hm hn).ne']
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; simp⟩
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)).mp h
  ext i j
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp
    (h1 i (Finset.mem_univ i)) j (Finset.mem_univ j))

/-- For $m + n = N$ with $m, n \ge 1$ and $N \ge 2$, `graphCovDiff N m n W W = 0` holds if and
only if `graphCenteredRowVec W = 0`. -/
theorem graphCovDiff_self_eq_zero_iff {m n : ℕ} (hmn : m + n = N) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (W : Matrix (Fin N) (Fin N) ℝ) :
    graphCovDiff N m n W W = 0 ↔ graphCenteredRowVec W = 0 := by
  rw [graphCovDiff_self_eq_mul_sum_sq (by omega) m n W, mul_eq_zero,
    or_iff_right (graphCovDiff_scale_pos hmn hm hn).ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, funext_iff, Pi.zero_apply]

/-! #### Multi-view vectors, covariance matrices, and orthogonal decomposition of $T_S$ -/

/-- Centered multi-view weighted within-sample vector
$\mathbf{v}_w(\sigma) = (U_w(W^{(s)}, \sigma) - \mu_w(W^{(s)}))_{s=1}^S \in \mathbb{R}^S$. -/
def multiViewCenteredW (N m n : ℕ) (W : Fin S → Matrix (Fin N) (Fin N) ℝ)
    (σ : Equiv.Perm (Fin N)) : EuclideanSpace ℝ (Fin S) :=
  WithLp.toLp 2 (fun s : Fin S ↦ graphStatW N m n (W s) σ - graphMeanW N m n (W s))

/-- Definitional unfolding of `multiViewCenteredW`. -/
theorem multiViewCenteredW_def (N m n : ℕ) (W : Fin S → Matrix (Fin N) (Fin N) ℝ)
    (σ : Equiv.Perm (Fin N)) :
    multiViewCenteredW N m n W σ =
      WithLp.toLp 2 (fun s : Fin S ↦ graphStatW N m n (W s) σ - graphMeanW N m n (W s)) := rfl

/-- Coordinate evaluation of `multiViewCenteredW`. -/
@[simp, grind =]
theorem multiViewCenteredW_apply (N m n : ℕ) (W : Fin S → Matrix (Fin N) (Fin N) ℝ)
    (σ : Equiv.Perm (Fin N)) (s : Fin S) :
    multiViewCenteredW N m n W σ s = graphStatW N m n (W s) σ - graphMeanW N m n (W s) := rfl

/-- Centered multi-view difference vector
$\mathbf{v}_{\mathrm{diff}}(\sigma) = (U_{\mathrm{diff}}(W^{(s)}, \sigma) -
\mu_{\mathrm{diff}}(W^{(s)}))_{s=1}^S \in \mathbb{R}^S$. -/
def multiViewCenteredDiff (N m n : ℕ) (W : Fin S → Matrix (Fin N) (Fin N) ℝ)
    (σ : Equiv.Perm (Fin N)) : EuclideanSpace ℝ (Fin S) :=
  WithLp.toLp 2 (fun s : Fin S ↦ graphStatDiff m (W s) σ - graphMeanDiff N m n (W s))

/-- Definitional unfolding of `multiViewCenteredDiff`. -/
theorem multiViewCenteredDiff_def (N m n : ℕ) (W : Fin S → Matrix (Fin N) (Fin N) ℝ)
    (σ : Equiv.Perm (Fin N)) :
    multiViewCenteredDiff N m n W σ =
      WithLp.toLp 2 (fun s : Fin S ↦ graphStatDiff m (W s) σ - graphMeanDiff N m n (W s)) := rfl

/-- Coordinate evaluation of `multiViewCenteredDiff`. -/
@[simp, grind =]
theorem multiViewCenteredDiff_apply (N m n : ℕ) (W : Fin S → Matrix (Fin N) (Fin N) ℝ)
    (σ : Equiv.Perm (Fin N)) (s : Fin S) :
    multiViewCenteredDiff N m n W σ s = graphStatDiff m (W s) σ - graphMeanDiff N m n (W s) := rfl

/-- Stacked centered multi-view statistic vector
$\mathbf{v}_S(\sigma) \in \mathbb{R}^{S \oplus S}$. -/
def multiViewCenteredVec (N m n : ℕ) (W : Fin S → Matrix (Fin N) (Fin N) ℝ)
    (σ : Equiv.Perm (Fin N)) : EuclideanSpace ℝ (Fin S ⊕ Fin S) :=
  WithLp.toLp 2 (Sum.elim
    (fun s : Fin S ↦ graphStatX m (W s) σ - graphMeanX N m (W s))
    (fun s : Fin S ↦ graphStatY m (W s) σ - graphMeanY N n (W s)))

/-- Definitional unfolding of `multiViewCenteredVec`. -/
theorem multiViewCenteredVec_def (N m n : ℕ) (W : Fin S → Matrix (Fin N) (Fin N) ℝ)
    (σ : Equiv.Perm (Fin N)) :
    multiViewCenteredVec N m n W σ = WithLp.toLp 2 (Sum.elim
      (fun s : Fin S ↦ graphStatX m (W s) σ - graphMeanX N m (W s))
      (fun s : Fin S ↦ graphStatY m (W s) σ - graphMeanY N n (W s))) := rfl

/-- Left-block (`Sum.inl s`) evaluation of `multiViewCenteredVec`. -/
@[simp, grind =]
theorem multiViewCenteredVec_inl (N m n : ℕ) (W : Fin S → Matrix (Fin N) (Fin N) ℝ)
    (σ : Equiv.Perm (Fin N)) (s : Fin S) :
    multiViewCenteredVec N m n W σ (Sum.inl s) = graphStatX m (W s) σ - graphMeanX N m (W s) := rfl

/-- Right-block (`Sum.inr s`) evaluation of `multiViewCenteredVec`. -/
@[simp, grind =]
theorem multiViewCenteredVec_inr (N m n : ℕ) (W : Fin S → Matrix (Fin N) (Fin N) ℝ)
    (σ : Equiv.Perm (Fin N)) (s : Fin S) :
    multiViewCenteredVec N m n W σ (Sum.inr s) = graphStatY m (W s) σ - graphMeanY N n (W s) := rfl

/-- Multi-view covariance matrix $\boldsymbol{\Sigma}_w \in \mathbb{R}^{S \times S}$ of
`multiViewCenteredW`. -/
def multiViewCovW (N m n : ℕ) (W : Fin S → Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin S) (Fin S) ℝ :=
  Matrix.of fun s t : Fin S ↦ graphCovWW N m n (W s) (W t)

/-- Definitional unfolding of `multiViewCovW`. -/
theorem multiViewCovW_def (N m n : ℕ) (W : Fin S → Matrix (Fin N) (Fin N) ℝ) :
    multiViewCovW N m n W = Matrix.of fun s t : Fin S ↦ graphCovWW N m n (W s) (W t) := rfl

/-- Entrywise evaluation of `multiViewCovW`. -/
@[simp, grind =]
theorem multiViewCovW_apply (N m n : ℕ) (W : Fin S → Matrix (Fin N) (Fin N) ℝ) (s t : Fin S) :
    multiViewCovW N m n W s t = graphCovWW N m n (W s) (W t) := rfl

/-- Multi-view covariance matrix $\boldsymbol{\Sigma}_{\mathrm{diff}} \in \mathbb{R}^{S \times S}$
of `multiViewCenteredDiff`. -/
def multiViewCovDiff (N m n : ℕ) (W : Fin S → Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin S) (Fin S) ℝ :=
  Matrix.of fun s t : Fin S ↦ graphCovDiff N m n (W s) (W t)

/-- Definitional unfolding of `multiViewCovDiff`. -/
theorem multiViewCovDiff_def (N m n : ℕ) (W : Fin S → Matrix (Fin N) (Fin N) ℝ) :
    multiViewCovDiff N m n W = Matrix.of fun s t : Fin S ↦ graphCovDiff N m n (W s) (W t) := rfl

/-- Entrywise evaluation of `multiViewCovDiff`. -/
@[simp, grind =]
theorem multiViewCovDiff_apply (N m n : ℕ) (W : Fin S → Matrix (Fin N) (Fin N) ℝ) (s t : Fin S) :
    multiViewCovDiff N m n W s t = graphCovDiff N m n (W s) (W t) := rfl

/-- Full $2S \times 2S$ block covariance matrix $\boldsymbol{\Sigma}_S$ of
`multiViewCenteredVec`. -/
def multiViewCovMatrix (N m n : ℕ) (W : Fin S → Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin S ⊕ Fin S) (Fin S ⊕ Fin S) ℝ :=
  Matrix.fromBlocks
    (Matrix.of fun s t : Fin S ↦ graphCovXX N m n (W s) (W t))
    (Matrix.of fun s t : Fin S ↦ graphCovXY N m n (W s) (W t))
    (Matrix.of fun s t : Fin S ↦ graphCovXY N m n (W s) (W t))
    (Matrix.of fun s t : Fin S ↦ graphCovYY N m n (W s) (W t))

/-- Definitional unfolding of `multiViewCovMatrix`. -/
theorem multiViewCovMatrix_def (N m n : ℕ) (W : Fin S → Matrix (Fin N) (Fin N) ℝ) :
    multiViewCovMatrix N m n W = Matrix.fromBlocks
      (Matrix.of fun s t : Fin S ↦ graphCovXX N m n (W s) (W t))
      (Matrix.of fun s t : Fin S ↦ graphCovXY N m n (W s) (W t))
      (Matrix.of fun s t : Fin S ↦ graphCovXY N m n (W s) (W t))
      (Matrix.of fun s t : Fin S ↦ graphCovYY N m n (W s) (W t)) := rfl

/-- Generalized multi-view Mahalanobis test statistic
$T_S(\sigma) = \mathbf{v}_S(\sigma)^{\mathsf{T}} \boldsymbol{\Sigma}_S^{-1}
\mathbf{v}_S(\sigma)$. -/
def multiViewTestStat (N m n : ℕ) (W : Fin S → Matrix (Fin N) (Fin N) ℝ)
    (σ : Equiv.Perm (Fin N)) : ℝ :=
  mahalanobisForm (multiViewCovMatrix N m n W) (multiViewCenteredVec N m n W σ)

/-- Definitional unfolding of `multiViewTestStat`. -/
theorem multiViewTestStat_def (N m n : ℕ) (W : Fin S → Matrix (Fin N) (Fin N) ℝ)
    (σ : Equiv.Perm (Fin N)) :
    multiViewTestStat N m n W σ =
      mahalanobisForm (multiViewCovMatrix N m n W) (multiViewCenteredVec N m n W σ) := rfl

private def blockTransformL (N m n S : ℕ) : Matrix (Fin S ⊕ Fin S) (Fin S ⊕ Fin S) ℝ :=
  Matrix.fromBlocks
    ((((n : ℝ) - 1) / ((N : ℝ) - 2)) • (1 : Matrix (Fin S) (Fin S) ℝ))
    ((((m : ℝ) - 1) / ((N : ℝ) - 2)) • (1 : Matrix (Fin S) (Fin S) ℝ))
    (1 : Matrix (Fin S) (Fin S) ℝ) (-(1 : Matrix (Fin S) (Fin S) ℝ))

private def blockTransformR (N m n S : ℕ) : Matrix (Fin S ⊕ Fin S) (Fin S ⊕ Fin S) ℝ :=
  Matrix.fromBlocks (1 : Matrix (Fin S) (Fin S) ℝ)
    ((((m : ℝ) - 1) / ((N : ℝ) - 2)) • (1 : Matrix (Fin S) (Fin S) ℝ))
    (1 : Matrix (Fin S) (Fin S) ℝ)
    ((-(((n : ℝ) - 1) / ((N : ℝ) - 2))) • (1 : Matrix (Fin S) (Fin S) ℝ))

private lemma blockTransformL_mul_blockTransformR {m n : ℕ} (hmn : m + n = N) (hN : 3 ≤ N) :
    blockTransformL N m n S * blockTransformR N m n S = 1 := by
  have hN2 : (N : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hmn_cast : (m : ℝ) + (n : ℝ) = (N : ℝ) := by exact_mod_cast hmn
  have hsum : ((n : ℝ) - 1) / ((N : ℝ) - 2) + ((m : ℝ) - 1) / ((N : ℝ) - 2) = 1 := by
    rw [← add_div, div_eq_iff hN2]; linarith
  have hsum' : ((m : ℝ) - 1) / ((N : ℝ) - 2) + ((n : ℝ) - 1) / ((N : ℝ) - 2) = 1 := by
    linarith
  have hcancel :
      (((n : ℝ) - 1) / ((N : ℝ) - 2)) * (((m : ℝ) - 1) / ((N : ℝ) - 2)) +
        (((m : ℝ) - 1) / ((N : ℝ) - 2)) * (-(((n : ℝ) - 1) / ((N : ℝ) - 2))) = 0 := by ring
  rw [blockTransformL, blockTransformR, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  congr 1
  · rw [Matrix.mul_one, Matrix.mul_one, ← add_smul, hsum, one_smul]
  · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      smul_smul, smul_smul, ← add_smul, hcancel, zero_smul]
  · rw [Matrix.one_mul, Matrix.neg_mul, Matrix.one_mul, add_neg_cancel]
  · rw [Matrix.one_mul, Matrix.neg_mul, Matrix.one_mul, neg_smul, neg_neg, ← add_smul, hsum',
      one_smul]

private lemma blockTransformR_mul_blockTransformL {m n : ℕ} (hmn : m + n = N) (hN : 3 ≤ N) :
    blockTransformR N m n S * blockTransformL N m n S = 1 := by
  have hN2 : (N : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hmn_cast : (m : ℝ) + (n : ℝ) = (N : ℝ) := by exact_mod_cast hmn
  have hsum : ((n : ℝ) - 1) / ((N : ℝ) - 2) + ((m : ℝ) - 1) / ((N : ℝ) - 2) = 1 := by
    rw [← add_div, div_eq_iff hN2]; linarith
  have hsum' : ((m : ℝ) - 1) / ((N : ℝ) - 2) + ((n : ℝ) - 1) / ((N : ℝ) - 2) = 1 := by
    linarith
  rw [blockTransformR, blockTransformL, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  congr 1
  · rw [Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul, ← add_smul, hsum, one_smul]
  · rw [Matrix.one_mul, Matrix.mul_neg, Matrix.mul_one, add_neg_cancel]
  · rw [Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul, ← add_smul, add_neg_cancel, zero_smul]
  · rw [Matrix.one_mul, Matrix.mul_neg, Matrix.mul_one, neg_smul, neg_neg, ← add_smul, hsum',
      one_smul]

private lemma isUnit_blockTransformR {m n : ℕ} (hmn : m + n = N) (hN : 3 ≤ N) :
    IsUnit (blockTransformR N m n S) :=
  ⟨⟨blockTransformR N m n S, blockTransformL N m n S,
    blockTransformR_mul_blockTransformL hmn hN, blockTransformL_mul_blockTransformR hmn hN⟩, rfl⟩

private lemma blockTransformL_mul_multiViewCovMatrix_mul_transpose
    {m n : ℕ} (hmn : m + n = N) (hN : 4 ≤ N) (W : Fin S → Matrix (Fin N) (Fin N) ℝ) :
    blockTransformL N m n S * multiViewCovMatrix N m n W * (blockTransformL N m n S).transpose =
      Matrix.fromBlocks (multiViewCovW N m n W) 0 0 (multiViewCovDiff N m n W) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
  have hN2 : (N : ℝ) - 2 ≠ 0 := by linarith
  have hN3 : (N : ℝ) - 3 ≠ 0 := by linarith
  have hmn_cast : (n : ℝ) = (N : ℝ) - (m : ℝ) := by
    have : (m : ℝ) + (n : ℝ) = (N : ℝ) := by exact_mod_cast hmn
    linarith
  rw [blockTransformL, multiViewCovMatrix, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_neg,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    Matrix.neg_mul, Matrix.mul_neg]
  congr 1
  · ext s t; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      multiViewCovW_apply, graphCovWW_def, graphCovXX_def, graphCovXY_def, graphCovYY_def,
      graphScaleC_def, hmn_cast]; field_simp [hN0, hN1, hN2, hN3]; ring
  · ext s t; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.zero_apply, smul_eq_mul, graphCovXX_def, graphCovXY_def, graphCovYY_def,
      graphScaleC_def, hmn_cast]; field_simp [hN0, hN1, hN2, hN3]; ring
  · ext s t; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.zero_apply, smul_eq_mul, graphCovXX_def, graphCovXY_def, graphCovYY_def,
      graphScaleC_def, hmn_cast]; field_simp [hN0, hN1, hN2, hN3]; ring
  · ext s t; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.of_apply, multiViewCovDiff_apply,
      graphCovDiff_def, graphCovXX_def, graphCovXY_def, graphCovYY_def, graphScaleC_def, hmn_cast]
    field_simp [hN0, hN1, hN2, hN3]; ring

private lemma multiViewCovMatrix_eq_blockTransformR_mul_fromBlocks
    {m n : ℕ} (hmn : m + n = N) (hN : 4 ≤ N) (W : Fin S → Matrix (Fin N) (Fin N) ℝ) :
    multiViewCovMatrix N m n W =
      blockTransformR N m n S *
        Matrix.fromBlocks (multiViewCovW N m n W) 0 0 (multiViewCovDiff N m n W) *
        (blockTransformR N m n S).transpose := by
  rw [← blockTransformL_mul_multiViewCovMatrix_mul_transpose hmn hN W]
  calc multiViewCovMatrix N m n W =
      (blockTransformR N m n S * blockTransformL N m n S) * multiViewCovMatrix N m n W *
        (blockTransformR N m n S * blockTransformL N m n S).transpose := by
        rw [blockTransformR_mul_blockTransformL hmn (by omega), Matrix.one_mul,
          Matrix.transpose_one, Matrix.mul_one]
    _ = blockTransformR N m n S *
          (blockTransformL N m n S * multiViewCovMatrix N m n W *
            (blockTransformL N m n S).transpose) * (blockTransformR N m n S).transpose := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]

private lemma isUnit_of_mul_eq_one_real {a b : ℝ} (h : a * b = 1) : IsUnit a :=
  isUnit_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at h

private lemma fromBlocks_zero_inv_eq
    {A D : Matrix (Fin S) (Fin S) ℝ} (hdet : IsUnit A.det ↔ IsUnit D.det) :
    (Matrix.fromBlocks A 0 0 D)⁻¹ = Matrix.fromBlocks A⁻¹ 0 0 D⁻¹ := by
  by_cases hA : IsUnit A.det
  · have hD : IsUnit D.det := hdet.mp hA
    have hmul : Matrix.fromBlocks A 0 0 D * Matrix.fromBlocks A⁻¹ 0 0 D⁻¹ = 1 := by
      rw [Matrix.fromBlocks_multiply]
      simp [Matrix.mul_nonsing_inv A hA, Matrix.mul_nonsing_inv D hD, Matrix.fromBlocks_one]
    have hM : IsUnit (Matrix.fromBlocks A 0 0 D).det :=
      isUnit_of_mul_eq_one_real (by rw [← Matrix.det_mul, hmul, Matrix.det_one])
    calc (Matrix.fromBlocks A 0 0 D)⁻¹ =
        (Matrix.fromBlocks A 0 0 D)⁻¹ *
          (Matrix.fromBlocks A 0 0 D * Matrix.fromBlocks A⁻¹ 0 0 D⁻¹) := by
          rw [hmul, Matrix.mul_one]
      _ = ((Matrix.fromBlocks A 0 0 D)⁻¹ * Matrix.fromBlocks A 0 0 D) *
            Matrix.fromBlocks A⁻¹ 0 0 D⁻¹ := by rw [← Matrix.mul_assoc]
      _ = Matrix.fromBlocks A⁻¹ 0 0 D⁻¹ := by rw [Matrix.nonsing_inv_mul _ hM, Matrix.one_mul]
  · have hD : ¬IsUnit D.det := fun h ↦ hA (hdet.mpr h)
    have hM : ¬IsUnit (Matrix.fromBlocks A 0 0 D).det := by
      rw [Matrix.det_fromBlocks_zero₂₁, IsUnit.mul_iff, not_and_or]; exact Or.inl hA
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hM, Matrix.nonsing_inv_apply_not_isUnit _ hA,
      Matrix.nonsing_inv_apply_not_isUnit _ hD, Matrix.fromBlocks_zero]

private lemma multiViewCovMatrix_inv_eq
    {m n : ℕ} (hmn : m + n = N) (hN : 4 ≤ N) (W : Fin S → Matrix (Fin N) (Fin N) ℝ)
    (hdet : IsUnit (multiViewCovW N m n W).det ↔ IsUnit (multiViewCovDiff N m n W).det) :
    (multiViewCovMatrix N m n W)⁻¹ =
      (blockTransformL N m n S).transpose *
        Matrix.fromBlocks (multiViewCovW N m n W)⁻¹ 0 0 (multiViewCovDiff N m n W)⁻¹ *
        blockTransformL N m n S := by
  let B := Matrix.fromBlocks (multiViewCovW N m n W) 0 0 (multiViewCovDiff N m n W)
  let L := blockTransformL N m n S
  let R := blockTransformR N m n S
  have hLR : L * R = 1 := blockTransformL_mul_blockTransformR hmn (by omega)
  have hRL : R * L = 1 := blockTransformR_mul_blockTransformL hmn (by omega)
  have hRL_tr : R.transpose * L.transpose = 1 := by
    rw [← Matrix.transpose_mul, hLR, Matrix.transpose_one]
  have hR_det : IsUnit R.det :=
    isUnit_of_mul_eq_one_real (by rw [← Matrix.det_mul, hRL, Matrix.det_one])
  have hRt_det : IsUnit R.transpose.det := by rw [Matrix.det_transpose]; exact hR_det
  rw [multiViewCovMatrix_eq_blockTransformR_mul_fromBlocks hmn hN W, ← fromBlocks_zero_inv_eq hdet]
  by_cases hB : IsUnit B.det
  · have hmul : (R * B * R.transpose) * (L.transpose * B⁻¹ * L) = 1 := by
      calc (R * B * R.transpose) * (L.transpose * B⁻¹ * L) =
          R * B * (R.transpose * L.transpose) * B⁻¹ * L := by simp only [Matrix.mul_assoc]
        _ = R * (B * B⁻¹) * L := by rw [hRL_tr, Matrix.mul_one, Matrix.mul_assoc R B B⁻¹]
        _ = 1 := by rw [Matrix.mul_nonsing_inv B hB, Matrix.mul_one, hRL]
    have hM_det : IsUnit (R * B * R.transpose).det :=
      isUnit_of_mul_eq_one_real (by rw [← Matrix.det_mul, hmul, Matrix.det_one])
    calc (R * B * R.transpose)⁻¹ =
        (R * B * R.transpose)⁻¹ * ((R * B * R.transpose) * (L.transpose * B⁻¹ * L)) := by
          rw [hmul, Matrix.mul_one]
      _ = ((R * B * R.transpose)⁻¹ * (R * B * R.transpose)) * (L.transpose * B⁻¹ * L) := by
          rw [← Matrix.mul_assoc _ (R * B * R.transpose) (L.transpose * B⁻¹ * L)]
      _ = L.transpose * B⁻¹ * L := by rw [Matrix.nonsing_inv_mul _ hM_det, Matrix.one_mul]
  · have hM_det : ¬IsUnit (R * B * R.transpose).det := by
      rw [Matrix.det_mul, Matrix.det_mul, IsUnit.mul_iff, IsUnit.mul_iff]; tauto
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hM_det,
      Matrix.nonsing_inv_apply_not_isUnit _ hB, Matrix.mul_zero, Matrix.zero_mul]

private lemma mulVec_blockTransformL_multiViewCenteredVec
    (N m n : ℕ) (W : Fin S → Matrix (Fin N) (Fin N) ℝ) (σ : Equiv.Perm (Fin N)) :
    blockTransformL N m n S *ᵥ (multiViewCenteredVec N m n W σ).ofLp =
      Sum.elim (multiViewCenteredW N m n W σ).ofLp (multiViewCenteredDiff N m n W σ).ofLp := by
  ext (s | s)
  · simp only [blockTransformL, multiViewCenteredVec, multiViewCenteredW, graphStatW_def,
      graphMeanW_def, WithLp.ofLp_toLp, Matrix.fromBlocks_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Sum.elim_inl, Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]; ring
  · simp only [blockTransformL, multiViewCenteredVec, multiViewCenteredDiff, graphStatDiff_def,
      graphMeanDiff_def, WithLp.ofLp_toLp, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec,
      Matrix.one_mulVec, Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.add_apply,
      Pi.neg_apply]; ring

/-- **Orthogonal Mahalanobis decomposition of $T_S$**: for $m + n = N \ge 4$, whenever
`multiViewCovW N m n W` and `multiViewCovDiff N m n W` have equivalent invertibility (in
particular, when both are invertible or positive definite),
$T_S(\sigma) = \mathbf{v}_w(\sigma)^{\mathsf{T}} \boldsymbol{\Sigma}_w^{-1} \mathbf{v}_w(\sigma) +
\mathbf{v}_{\mathrm{diff}}(\sigma)^{\mathsf{T}} \boldsymbol{\Sigma}_{\mathrm{diff}}^{-1}
\mathbf{v}_{\mathrm{diff}}(\sigma)$. -/
theorem multiViewTestStat_eq_add_mahalanobisForm
    {m n : ℕ} (hmn : m + n = N) (hN : 4 ≤ N) (W : Fin S → Matrix (Fin N) (Fin N) ℝ)
    (hdet : IsUnit (multiViewCovW N m n W).det ↔ IsUnit (multiViewCovDiff N m n W).det)
    (σ : Equiv.Perm (Fin N)) :
    multiViewTestStat N m n W σ =
      mahalanobisForm (multiViewCovW N m n W) (multiViewCenteredW N m n W σ) +
        mahalanobisForm (multiViewCovDiff N m n W) (multiViewCenteredDiff N m n W σ) := by
  rw [multiViewTestStat_def, mahalanobisForm_def, mahalanobisForm_def, mahalanobisForm_def,
    multiViewCovMatrix_inv_eq hmn hN W hdet]
  have htr : (blockTransformL N m n S).transpose = (blockTransformL N m n S)ᴴ :=
    (Matrix.conjTranspose_eq_transpose_of_trivial (blockTransformL N m n S)).symm
  rw [htr, ← Matrix.inner_toEuclideanLin_toEuclideanLin]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, mulVec_blockTransformL_multiViewCenteredVec, Matrix.fromBlocks_mulVec,
    Matrix.zero_mulVec, add_zero, zero_add, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Sum.elim_comp_inl, Sum.elim_comp_inr]

/-- Single-view ($S = 1$) squared-standardized decomposition of `multiViewTestStat`. -/
theorem multiViewTestStat_fin_one_eq_add_sq
    {m n : ℕ} (hmn : m + n = N) (hN : 4 ≤ N) (W : Fin 1 → Matrix (Fin N) (Fin N) ℝ)
    (hvar : graphCovWW N m n (W 0) (W 0) ≠ 0 ↔ graphCovDiff N m n (W 0) (W 0) ≠ 0)
    (σ : Equiv.Perm (Fin N)) :
    multiViewTestStat N m n W σ =
      (graphStatW N m n (W 0) σ - graphMeanW N m n (W 0)) ^ 2 /
          graphCovWW N m n (W 0) (W 0) +
        (graphStatDiff m (W 0) σ - graphMeanDiff N m n (W 0)) ^ 2 /
          graphCovDiff N m n (W 0) (W 0) := by
  have hdet : IsUnit (multiViewCovW N m n W).det ↔ IsUnit (multiViewCovDiff N m n W).det := by
    rw [Matrix.det_fin_one, Matrix.det_fin_one, isUnit_iff_ne_zero, isUnit_iff_ne_zero,
      multiViewCovW_apply, multiViewCovDiff_apply]; exact hvar
  rw [multiViewTestStat_eq_add_mahalanobisForm hmn hN W hdet σ]
  have h1 (M : Matrix (Fin 1) (Fin 1) ℝ) (v : EuclideanSpace ℝ (Fin 1)) :
      mahalanobisForm M v = (v 0) ^ 2 / M 0 0 := by
    rw [mahalanobisForm_def]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Fin.sum_univ_one, Matrix.mulVec, dotProduct, Matrix.inv_def,
      Matrix.det_fin_one, Matrix.adjugate_fin_one, Ring.inverse_eq_inv',
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]; ring
  rw [h1, h1, multiViewCenteredW_apply, multiViewCovW_apply,
    multiViewCenteredDiff_apply, multiViewCovDiff_apply]

/-! #### Gram-matrix positive-definiteness characterizations -/

private lemma posDef_iff_linearIndependent_of_gram {α : Type*} [Fintype α]
    {c : ℝ} (hc : 0 < c) (v : Fin S → α → ℝ) :
    (Matrix.of fun s t : Fin S ↦ c * ∑ a : α, v s a * v t a).PosDef ↔
      LinearIndependent ℝ v := by
  let M : Matrix (Fin S) (Fin S) ℝ := Matrix.of fun s t : Fin S ↦ c * ∑ a : α, v s a * v t a
  have hM_herm : M.IsHermitian := by ext s t; simp [M, mul_comm]
  have hsum_apply (x : Fin S → ℝ) (a : α) :
      (∑ s : Fin S, x s • v s) a = ∑ s : Fin S, x s * v s a := by
    induction (Finset.univ : Finset (Fin S)) using Finset.induction_on with
    | empty => rfl
    | insert s t hst _ => simp [Finset.sum_insert hst]
  have hquad (x : Fin S → ℝ) :
      star x ⬝ᵥ (M *ᵥ x) = c * ∑ a : α, ((∑ s : Fin S, x s • v s) a) ^ 2 := by
    symm
    simp only [M, dotProduct, mulVec, Matrix.of_apply, star_trivial, hsum_apply,
      sq, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  rw [Matrix.posDef_iff_dotProduct_mulVec, and_iff_right hM_herm, Fintype.linearIndependent_iff]
  refine ⟨fun hPos x hx s ↦ ?_, fun hLI x hx ↦ ?_⟩
  · by_contra hxs
    have hpos := hPos (fun h0 ↦ hxs (congrFun h0 s))
    rw [hquad x, mul_pos_iff_of_pos_left hc, hx] at hpos; simp at hpos
  · rw [hquad x, mul_pos_iff_of_pos_left hc]
    have hcomb_ne : ∑ s : Fin S, x s • v s ≠ 0 := fun h0 ↦ hx (funext (hLI x h0))
    refine lt_of_le_of_ne (Finset.sum_nonneg fun a _ ↦ sq_nonneg _) fun hzero ↦ hcomb_ne ?_
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦ sq_nonneg _)).mp hzero.symm
    ext a; exact sq_eq_zero_iff.mp (hall a (Finset.mem_univ a))

/-- For $m + n = N$ with $m, n \ge 2$ and symmetric hollow views `W s`, the weighted within-sample
covariance matrix `multiViewCovW N m n W` is positive definite if and only if the double-centered
edge-residual matrices `fun s ↦ graphDoubleCenteredMatrix (W s)` are linearly independent over
$\mathbb{R}$. -/
theorem posDef_multiViewCovW_iff_linearIndependent
    {m n : ℕ} (hmn : m + n = N) (hm : 2 ≤ m) (hn : 2 ≤ n)
    {W : Fin S → Matrix (Fin N) (Fin N) ℝ}
    (hW_symm : ∀ s : Fin S, (W s).IsSymm) (hW : ∀ s : Fin S, IsHollowMatrix (W s)) :
    (multiViewCovW N m n W).PosDef ↔
      LinearIndependent ℝ (fun s : Fin S ↦ graphDoubleCenteredMatrix (W s)) := by
  let v : Fin S → Fin N × Fin N → ℝ := fun s p ↦ graphDoubleCenteredMatrix (W s) p.1 p.2
  have hM : multiViewCovW N m n W =
      Matrix.of fun s t : Fin S ↦
        ((2 * (m : ℝ) * (n : ℝ) * ((m : ℝ) - 1) * ((n : ℝ) - 1)) /
          ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3))) *
        ∑ p : Fin N × Fin N, v s p * v t p := by
    ext s t
    rw [multiViewCovW_apply, Matrix.of_apply, graphCovWW_def,
      ← graphWeightSum2_graphDoubleCenteredMatrix_eq (by omega)
        (hW_symm s) (hW_symm t) (hW s) (hW t),
      graphWeightSum2_def, Fintype.sum_prod_type]
  rw [hM, posDef_iff_linearIndependent_of_gram (graphCovWW_scale_pos hmn hm hn),
    Fintype.linearIndependent_iff, Fintype.linearIndependent_iff]
  refine forall_congr' fun g ↦ imp_congr_left ?_
  have hsum_v (p : Fin N × Fin N) :
      (∑ s : Fin S, g s • v s) p =
        (∑ s : Fin S, g s • graphDoubleCenteredMatrix (W s)) p.1 p.2 := by
    induction (Finset.univ : Finset (Fin S)) using Finset.induction_on with
    | empty => rfl
    | insert s t hst ih =>
      simp only [v, Finset.sum_insert hst, ih, Pi.add_apply, Pi.smul_apply, Matrix.add_apply,
        Matrix.smul_apply]
  simp only [funext_iff, ← Matrix.ext_iff, Prod.forall, Pi.zero_apply, Matrix.zero_apply]
  exact forall_congr' fun i ↦ forall_congr' fun j ↦ by rw [← hsum_v (i, j)]

/-- For $m + n = N$ with $m, n \ge 1$ and $N \ge 2$, the difference covariance matrix
`multiViewCovDiff N m n W` is positive definite if and only if the centered row-sum vectors
`fun s ↦ graphCenteredRowVec (W s)` are linearly independent over $\mathbb{R}$. -/
theorem posDef_multiViewCovDiff_iff_linearIndependent
    {m n : ℕ} (hmn : m + n = N) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (W : Fin S → Matrix (Fin N) (Fin N) ℝ) :
    (multiViewCovDiff N m n W).PosDef ↔
      LinearIndependent ℝ (fun s : Fin S ↦ graphCenteredRowVec (W s)) := by
  have hM : multiViewCovDiff N m n W =
      Matrix.of fun s t : Fin S ↦
        ((4 * (m : ℝ) * (n : ℝ)) / ((N : ℝ) * ((N : ℝ) - 1))) *
          ∑ i : Fin N, graphCenteredRowVec (W s) i * graphCenteredRowVec (W t) i := by
    ext s t
    rw [multiViewCovDiff_apply, Matrix.of_apply, graphCovDiff_def,
      ← sum_mul_graphCenteredRowVec_eq_graphCenteredWeight3 (by omega) (W s) (W t)]
  rw [hM, posDef_iff_linearIndependent_of_gram (graphCovDiff_scale_pos hmn hm hn)]

private lemma posDef_fromBlocks_zero_iff {A D : Matrix (Fin S) (Fin S) ℝ} :
    (Matrix.fromBlocks A 0 0 D).PosDef ↔ A.PosDef ∧ D.PosDef := by
  refine ⟨fun h ↦ ⟨h.submatrix Sum.inl_injective, h.submatrix Sum.inr_injective⟩,
    fun ⟨hA, hD⟩ ↦ ?_⟩
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext (i | i) (j | j)
    · exact congrFun (congrFun hA.isHermitian i) j
    · rfl
    · rfl
    · exact congrFun (congrFun hD.isHermitian i) j
  · have hdecomp : star x ⬝ᵥ (Matrix.fromBlocks A 0 0 D *ᵥ x) =
        star (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) +
          star (x ∘ Sum.inr) ⬝ᵥ (D *ᵥ (x ∘ Sum.inr)) := by
      conv_lhs => rw [← Sum.elim_comp_inl_inr x]
      simp [Matrix.fromBlocks_mulVec, dotProduct]
    rw [hdecomp]
    by_cases hx1 : x ∘ Sum.inl = 0
    · have hx2 : x ∘ Sum.inr ≠ 0 := fun h2 ↦ hx (by
        rw [← Sum.elim_comp_inl_inr x, hx1, h2]; ext (i | i) <;> rfl)
      exact add_pos_of_nonneg_of_pos
        (hA.posSemidef.dotProduct_mulVec_nonneg _) (hD.dotProduct_mulVec_pos hx2)
    · exact add_pos_of_pos_of_nonneg
        (hA.dotProduct_mulVec_pos hx1) (hD.posSemidef.dotProduct_mulVec_nonneg _)

/-- For $m + n = N \ge 4$, the full $2S \times 2S$ block covariance matrix
`multiViewCovMatrix N m n W` is positive definite if and only if both `multiViewCovW N m n W` and
`multiViewCovDiff N m n W` are positive definite. -/
theorem posDef_multiViewCovMatrix_iff
    {m n : ℕ} (hmn : m + n = N) (hN : 4 ≤ N) (W : Fin S → Matrix (Fin N) (Fin N) ℝ) :
    (multiViewCovMatrix N m n W).PosDef ↔
      (multiViewCovW N m n W).PosDef ∧ (multiViewCovDiff N m n W).PosDef := by
  rw [multiViewCovMatrix_eq_blockTransformR_mul_fromBlocks hmn hN W]
  have htr : (blockTransformR N m n S).transpose = star (blockTransformR N m n S) := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [htr, (isUnit_blockTransformR hmn (by omega)).posDef_star_right_conjugate_iff,
    posDef_fromBlocks_zero_iff]

/-- When `multiViewCovMatrix N m n W` is positive definite ($m + n = N \ge 4$),
`multiViewTestStat` decomposes into the sum of the component Mahalanobis forms. -/
theorem multiViewTestStat_eq_add_mahalanobisForm_of_posDef
    {m n : ℕ} (hmn : m + n = N) (hN : 4 ≤ N) {W : Fin S → Matrix (Fin N) (Fin N) ℝ}
    (hPos : (multiViewCovMatrix N m n W).PosDef) (σ : Equiv.Perm (Fin N)) :
    multiViewTestStat N m n W σ =
      mahalanobisForm (multiViewCovW N m n W) (multiViewCenteredW N m n W σ) +
        mahalanobisForm (multiViewCovDiff N m n W) (multiViewCenteredDiff N m n W σ) := by
  obtain ⟨hW, hDiff⟩ := (posDef_multiViewCovMatrix_iff hmn hN W).mp hPos
  exact multiViewTestStat_eq_add_mahalanobisForm hmn hN W
    (iff_of_true (isUnit_iff_ne_zero.mpr hW.det_pos.ne')
      (isUnit_iff_ne_zero.mpr hDiff.det_pos.ne')) σ

end OrthogonalDecompositionAndPosDef

/-! ### 2. Finite-Sample Base Cases and Singularity Counterexamples -/

section BaseCasesAndCounterexamples
variable {N S : ℕ}

/-- **Exact finite-sample $\chi^2_{2S}$ law for orthogonal Gaussian random vectors**: if
`V_w` and `V_diff` are independent centered multivariate Gaussian random vectors with positive
definite covariance matrices `Sw` and `Sdiff` on `Fin S`, then the sum of their Mahalanobis
quadratic forms has law `chiSquaredMeasure (2 * S)`. -/
theorem hasLaw_mahalanobisForm_add_of_indepFun_multivariateGaussian_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Sw Sdiff : Matrix (Fin S) (Fin S) ℝ}
    {V_w V_diff : Ω → EuclideanSpace ℝ (Fin S)}
    (hSw : Sw.PosDef) (hSdiff : Sdiff.PosDef)
    (hIndep : IndepFun V_w V_diff P)
    (hVw : HasLaw V_w (multivariateGaussian 0 Sw) P)
    (hVdiff : HasLaw V_diff (multivariateGaussian 0 Sdiff) P) :
    HasLaw (fun ω ↦ mahalanobisForm Sw (V_w ω) + mahalanobisForm Sdiff (V_diff ω))
      (chiSquaredMeasure (2 * (S : ℝ))) P := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure (Fintype.card (Fin S) : ℝ)) :=
    isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg _)
  have hmeas_w : Measurable (mahalanobisForm Sw) := by
    rw [funext (mahalanobisForm_eq_norm_sq_inv_cfcSqrt hSw)]; fun_prop
  have hmeas_diff : Measurable (mahalanobisForm Sdiff) := by
    rw [funext (mahalanobisForm_eq_norm_sq_inv_cfcSqrt hSdiff)]; fun_prop
  have hLaw_w := hasLaw_mahalanobisForm_multivariateGaussian_zero hSw hVw
  have hLaw_diff := hasLaw_mahalanobisForm_multivariateGaussian_zero hSdiff hVdiff
  have hIndep_quad : IndepFun (fun ω ↦ mahalanobisForm Sw (V_w ω))
      (fun ω ↦ mahalanobisForm Sdiff (V_diff ω)) P :=
    hIndep.comp hmeas_w hmeas_diff
  have hadd := hIndep_quad.hasLaw_add hLaw_w hLaw_diff
  rw [chiSquaredMeasure_conv_chiSquaredMeasure (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    Fintype.card_fin] at hadd
  have h2S : (S : ℝ) + (S : ℝ) = 2 * (S : ℝ) := by ring
  rw [← h2S]; exact hadd

/-- **Degenerate $S = 0$ base case**: for $S = 0$ views, `multiViewTestStat` vanishes
identically at every permutation $\sigma$. -/
@[simp, grind =]
theorem multiViewTestStat_fin_zero_eq_zero (N m n : ℕ) (W : Fin 0 → Matrix (Fin N) (Fin N) ℝ)
    (σ : Equiv.Perm (Fin N)) :
    multiViewTestStat N m n W σ = 0 := by
  have hv : multiViewCenteredVec N m n W σ = 0 := by ext (s | s) <;> exact Fin.elim0 s
  rw [multiViewTestStat_def, hv, mahalanobisForm_zero]

/-- For $S = 0$ views, `multiViewTestStat` has the degenerate chi-squared law
`chiSquaredMeasure 0 = Measure.dirac 0` under `Equiv.Perm.uniformMeasure (Fin N)`. -/
theorem hasLaw_multiViewTestStat_fin_zero (N m n : ℕ)
    [MeasurableSpace (Equiv.Perm (Fin N))] [MeasurableSingletonClass (Equiv.Perm (Fin N))]
    (W : Fin 0 → Matrix (Fin N) (Fin N) ℝ) :
    HasLaw (multiViewTestStat N m n W) (chiSquaredMeasure 0)
      (Equiv.Perm.uniformMeasure (Fin N)) := by
  rw [chiSquaredMeasure_zero]
  exact hasLaw_dirac_of_ae_eq (Filter.Eventually.of_forall
    (multiViewTestStat_fin_zero_eq_zero N m n W))

/-- For $N \ge 1$, the centered row-sum vector `graphCenteredRowVec W` vanishes if and only if all
vertex row sums `graphRowSum W i` are equal. -/
theorem graphCenteredRowVec_eq_zero_iff_rowSum_eq (hN : 1 ≤ N) (W : Matrix (Fin N) (Fin N) ℝ) :
    graphCenteredRowVec W = 0 ↔ ∀ i j : Fin N, graphRowSum W i = graphRowSum W j := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨fun h i j ↦ ?_, fun h ↦ ?_⟩
  · have hi : graphRowSum W i - graphWeightSum1 W / (N : ℝ) = 0 := congrFun h i
    have hj : graphRowSum W j - graphWeightSum1 W / (N : ℝ) = 0 := congrFun h j
    linarith
  · ext i
    have hW1 : graphWeightSum1 W = (N : ℝ) * graphRowSum W i := by
      rw [graphWeightSum1_eq_sum_graphRowSum,
        Finset.sum_congr rfl (fun j _ ↦ h j i), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    simp only [graphCenteredRowVec_apply, Pi.zero_apply, hW1, mul_div_cancel_left₀ _ hN0, sub_self]

/-- **Regular-graph singularity counterexample for $\boldsymbol{\Sigma}_{\mathrm{diff}}$**: if every
vertex row sum of `W` equals $d$, then `graphCovDiff N m n W W = 0`. -/
theorem graphCovDiff_self_eq_zero_of_rowSum_eq_const (hN : 1 ≤ N) (m n : ℕ)
    {W : Matrix (Fin N) (Fin N) ℝ} {d : ℝ} (hd : ∀ i : Fin N, graphRowSum W i = d) :
    graphCovDiff N m n W W = 0 := by
  have hzero : graphCenteredRowVec W = 0 :=
    (graphCenteredRowVec_eq_zero_iff_rowSum_eq hN W).mpr fun i j ↦ by rw [hd i, hd j]
  rw [graphCovDiff_self_eq_mul_sum_sq hN m n W, hzero]; simp

/-- If `W` is symmetric and hollow with constant vertex row sum $d$, then for $m + n = N$ the
difference statistic `graphStatDiff m W σ` is constant across all permutations $\sigma$ and equals
$(m - n) d$. -/
theorem graphStatDiff_eq_of_rowSum_eq_const {m n : ℕ} (hmn : m + n = N)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW_symm : W.IsSymm) {d : ℝ}
    (hd : ∀ i : Fin N, graphRowSum W i = d) (σ : Equiv.Perm (Fin N)) :
    graphStatDiff m W σ = ((m : ℝ) - (n : ℝ)) * d := by
  have hm : m ≤ N := by omega
  have hrow (i : Fin N) : (∑ j : Fin N, W (σ i) (σ j)) = d := by
    rw [Equiv.sum_comp σ, ← graphRowSum_apply, hd (σ i)]
  have hX : graphStatX m W σ + (∑ i ∈ graphSampleX N m, ∑ k ∈ graphSampleY N m, W (σ i) (σ k)) =
      (m : ℝ) * d := by
    rw [graphStatX_def, ← Finset.sum_add_distrib]
    have hinner : ∀ i ∈ graphSampleX N m,
        (∑ j ∈ graphSampleX N m, W (σ i) (σ j) + ∑ k ∈ graphSampleY N m, W (σ i) (σ k)) = d :=
      fun i _ ↦ by
        rw [← Finset.sum_union (disjoint_graphSampleX_graphSampleY N m),
          graphSampleX_union_graphSampleY]; exact hrow i
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, card_graphSampleX hm, nsmul_eq_mul]
  have hY : (∑ k ∈ graphSampleY N m, ∑ i ∈ graphSampleX N m, W (σ k) (σ i)) + graphStatY m W σ =
      (n : ℝ) * d := by
    rw [graphStatY_def, ← Finset.sum_add_distrib]
    have hinner : ∀ k ∈ graphSampleY N m,
        (∑ i ∈ graphSampleX N m, W (σ k) (σ i) + ∑ j ∈ graphSampleY N m, W (σ k) (σ j)) = d :=
      fun k _ ↦ by
        rw [← Finset.sum_union (disjoint_graphSampleX_graphSampleY N m),
          graphSampleX_union_graphSampleY]; exact hrow k
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, card_graphSampleY hmn, nsmul_eq_mul]
  have hcross : (∑ k ∈ graphSampleY N m, ∑ i ∈ graphSampleX N m, W (σ k) (σ i)) =
      ∑ i ∈ graphSampleX N m, ∑ k ∈ graphSampleY N m, W (σ i) (σ k) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ hW_symm.apply (σ i) (σ k)
  rw [graphStatDiff_def]; linarith

/-- Complete hollow weight matrix $W_{ij} = c\,\mathbf{1}_{\{i \neq j\}}$ on `Fin N`. -/
def completeHollowWeightMatrix (N : ℕ) (c : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j : Fin N ↦ if i = j then 0 else c

/-- Definitional unfolding of `completeHollowWeightMatrix`. -/
theorem completeHollowWeightMatrix_def (N : ℕ) (c : ℝ) :
    completeHollowWeightMatrix N c = Matrix.of fun i j : Fin N ↦ if i = j then 0 else c := rfl

/-- Entrywise evaluation of `completeHollowWeightMatrix`. -/
@[simp, grind =]
theorem completeHollowWeightMatrix_apply (N : ℕ) (c : ℝ) (i j : Fin N) :
    completeHollowWeightMatrix N c i j = if i = j then 0 else c := rfl

/-- `completeHollowWeightMatrix N c` is symmetric. -/
@[simp] theorem isSymm_completeHollowWeightMatrix (N : ℕ) (c : ℝ) :
    (completeHollowWeightMatrix N c).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, completeHollowWeightMatrix_apply, eq_comm]

/-- `completeHollowWeightMatrix N c` is hollow. -/
theorem isHollowMatrix_completeHollowWeightMatrix (N : ℕ) (c : ℝ) :
    IsHollowMatrix (completeHollowWeightMatrix N c) := fun i ↦ by simp

/-- Additive-degree hollow weight matrix $W_{ij} = (\alpha_i + \alpha_j)\,\mathbf{1}_{\{i \neq j\}}$
generated by a vertex potential $\alpha : \mathrm{Fin}\,N \to \mathbb{R}$. -/
def additiveDegreeWeightMatrix (α : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j : Fin N ↦ if i = j then 0 else α i + α j

/-- Definitional unfolding of `additiveDegreeWeightMatrix`. -/
theorem additiveDegreeWeightMatrix_def (α : Fin N → ℝ) :
    additiveDegreeWeightMatrix α = Matrix.of fun i j : Fin N ↦ if i = j then 0 else α i + α j :=
  rfl

/-- Entrywise evaluation of `additiveDegreeWeightMatrix`. -/
@[simp, grind =]
theorem additiveDegreeWeightMatrix_apply (α : Fin N → ℝ) (i j : Fin N) :
    additiveDegreeWeightMatrix α i j = if i = j then 0 else α i + α j := rfl

/-- `additiveDegreeWeightMatrix α` is symmetric. -/
@[simp] theorem isSymm_additiveDegreeWeightMatrix (α : Fin N → ℝ) :
    (additiveDegreeWeightMatrix α).IsSymm := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij, add_comm]

/-- `additiveDegreeWeightMatrix α` is hollow. -/
theorem isHollowMatrix_additiveDegreeWeightMatrix (α : Fin N → ℝ) :
    IsHollowMatrix (additiveDegreeWeightMatrix α) := fun i ↦ by simp

/-- Expresses `completeHollowWeightMatrix N c` as `additiveDegreeWeightMatrix` with constant
potential $c / 2$. -/
theorem completeHollowWeightMatrix_eq_additiveDegreeWeightMatrix (N : ℕ) (c : ℝ) :
    completeHollowWeightMatrix N c = additiveDegreeWeightMatrix (fun _ : Fin N ↦ c / 2) := by
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- Vertex row sum of `additiveDegreeWeightMatrix α` for $N \ge 1$. -/
theorem graphRowSum_additiveDegreeWeightMatrix (hN : 1 ≤ N) (α : Fin N → ℝ) (i : Fin N) :
    graphRowSum (additiveDegreeWeightMatrix α) i =
      ((N : ℝ) - 2) * α i + ∑ r : Fin N, α r := by
  rw [graphRowSum_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hdiag : additiveDegreeWeightMatrix α i i = 0 := by simp
  rw [hdiag, zero_add]
  have hcongr : ∀ j ∈ Finset.univ.erase i, additiveDegreeWeightMatrix α i j = α i + α j :=
    fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1.symm]
  have hcard : (#(Finset.univ.erase i) : ℝ) = (N : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub hN, Nat.cast_one]
  have herase : (∑ j ∈ Finset.univ.erase i, α j) = (∑ r : Fin N, α r) - α i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; ring
  rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    hcard, herase]; ring

/-- Total edge-weight sum $W_1$ of `additiveDegreeWeightMatrix α` for $N \ge 1$. -/
theorem graphWeightSum1_additiveDegreeWeightMatrix (hN : 1 ≤ N) (α : Fin N → ℝ) :
    graphWeightSum1 (additiveDegreeWeightMatrix α) =
      2 * ((N : ℝ) - 1) * ∑ r : Fin N, α r := by
  simp_rw [graphWeightSum1_eq_sum_graphRowSum, graphRowSum_additiveDegreeWeightMatrix hN,
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]; ring

/-- Centered row-sum vector of `additiveDegreeWeightMatrix α` for $N \ge 1$. -/
theorem graphCenteredRowVec_additiveDegreeWeightMatrix (hN : 1 ≤ N) (α : Fin N → ℝ) (i : Fin N) :
    graphCenteredRowVec (additiveDegreeWeightMatrix α) i =
      ((N : ℝ) - 2) * (α i - (∑ r : Fin N, α r) / (N : ℝ)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [graphCenteredRowVec_apply, graphRowSum_additiveDegreeWeightMatrix hN,
    graphWeightSum1_additiveDegreeWeightMatrix hN]
  field_simp [hN0]; ring

/-- **Additive-degree singularity counterexample for $\boldsymbol{\Sigma}_w$**: for $N \ge 3$ and
any vertex potential $\alpha : \mathrm{Fin}\,N \to \mathbb{R}$, the double-centered matrix of
`additiveDegreeWeightMatrix α` vanishes identically. -/
@[simp] theorem graphDoubleCenteredMatrix_additiveDegreeWeightMatrix (hN : 3 ≤ N) (α : Fin N → ℝ) :
    graphDoubleCenteredMatrix (additiveDegreeWeightMatrix α) = 0 := by
  have hN1_le : 1 ≤ N := by omega
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN3_cast : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
  have hN2 : (N : ℝ) - 2 ≠ 0 := by linarith
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · have hoff : additiveDegreeWeightMatrix α i j = α i + α j := by simp [hij]
    rw [graphDoubleCenteredMatrix_apply_of_ne _ hij, hoff,
      graphWeightSum1_additiveDegreeWeightMatrix hN1_le,
      graphCenteredRowVec_additiveDegreeWeightMatrix hN1_le,
      graphCenteredRowVec_additiveDegreeWeightMatrix hN1_le, Matrix.zero_apply]
    field_simp [hN0, hN1, hN2]; ring

/-- For $N \ge 3$, the permutation variance `graphCovWW` of `additiveDegreeWeightMatrix α`
vanishes for every vertex potential $\alpha$. -/
@[simp] theorem graphCovWW_additiveDegreeWeightMatrix_eq_zero (hN : 3 ≤ N) (m n : ℕ)
    (α : Fin N → ℝ) :
    graphCovWW N m n (additiveDegreeWeightMatrix α) (additiveDegreeWeightMatrix α) = 0 := by
  rw [graphCovWW_self_eq_mul_sum_sq hN m n (isSymm_additiveDegreeWeightMatrix α)
      (isHollowMatrix_additiveDegreeWeightMatrix α),
    graphDoubleCenteredMatrix_additiveDegreeWeightMatrix hN]; simp

/-- When the vertex potential $\alpha$ is nonconstant ($\alpha_i \neq \alpha_j$ for some $i, j$)
and $m + n = N \ge 3$ with $m, n \ge 1$, the difference variance `graphCovDiff` of
`additiveDegreeWeightMatrix α` is strictly positive even though `graphCovWW` vanishes. -/
theorem graphCovDiff_additiveDegreeWeightMatrix_pos_of_ne
    {m n : ℕ} (hmn : m + n = N) (hN : 3 ≤ N) (hm : 1 ≤ m) (hn : 1 ≤ n)
    {α : Fin N → ℝ} {i j : Fin N} (hij : α i ≠ α j) :
    0 < graphCovDiff N m n (additiveDegreeWeightMatrix α) (additiveDegreeWeightMatrix α) := by
  have hN1_le : 1 ≤ N := by omega
  have hN2 : (N : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hvec_ne : graphCenteredRowVec (additiveDegreeWeightMatrix α) ≠ 0 := by
    intro h0
    have hi := congrFun h0 i
    have hj := congrFun h0 j
    rw [graphCenteredRowVec_additiveDegreeWeightMatrix hN1_le] at hi hj
    simp only [Pi.zero_apply, mul_eq_zero, or_iff_right hN2] at hi hj
    exact hij (by linarith)
  have hne : graphCovDiff N m n (additiveDegreeWeightMatrix α) (additiveDegreeWeightMatrix α) ≠ 0 :=
    (graphCovDiff_self_eq_zero_iff hmn hm hn _).not.mpr hvec_ne
  refine lt_of_le_of_ne ?_ hne.symm
  rw [graphCovDiff_self_eq_mul_sum_sq hN1_le m n]
  exact mul_nonneg (graphCovDiff_scale_pos hmn hm hn).le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- **Complete hollow graph singularity counterexample**: for $N \ge 3$, the double-centered matrix
of `completeHollowWeightMatrix N c` vanishes identically. -/
@[simp] theorem graphDoubleCenteredMatrix_completeHollowWeightMatrix (hN : 3 ≤ N) (c : ℝ) :
    graphDoubleCenteredMatrix (completeHollowWeightMatrix N c) = 0 := by
  rw [completeHollowWeightMatrix_eq_additiveDegreeWeightMatrix,
    graphDoubleCenteredMatrix_additiveDegreeWeightMatrix hN]

/-- For $N \ge 3$, `graphCovWW` vanishes on `completeHollowWeightMatrix N c`. -/
@[simp] theorem graphCovWW_completeHollowWeightMatrix_eq_zero (hN : 3 ≤ N) (m n : ℕ) (c : ℝ) :
    graphCovWW N m n (completeHollowWeightMatrix N c) (completeHollowWeightMatrix N c) = 0 := by
  rw [completeHollowWeightMatrix_eq_additiveDegreeWeightMatrix,
    graphCovWW_additiveDegreeWeightMatrix_eq_zero hN]

/-- For $N \ge 1$, `graphCovDiff` vanishes on `completeHollowWeightMatrix N c`. -/
@[simp] theorem graphCovDiff_completeHollowWeightMatrix_eq_zero (hN : 1 ≤ N) (m n : ℕ) (c : ℝ) :
    graphCovDiff N m n (completeHollowWeightMatrix N c) (completeHollowWeightMatrix N c) = 0 := by
  refine graphCovDiff_self_eq_zero_of_rowSum_eq_const hN m n (d := ((N : ℝ) - 1) * c) fun i ↦ ?_
  rw [completeHollowWeightMatrix_eq_additiveDegreeWeightMatrix,
    graphRowSum_additiveDegreeWeightMatrix hN]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Scalar multiplication commutes with `graphCenteredRowVec`. -/
@[simp] theorem graphCenteredRowVec_smul (c : ℝ) (W : Matrix (Fin N) (Fin N) ℝ) :
    graphCenteredRowVec (c • W) = c • graphCenteredRowVec W := by
  ext i
  simp only [graphCenteredRowVec_apply, graphRowSum_apply, graphWeightSum1_def,
    Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, ← Finset.mul_sum]; ring

/-- Scalar multiplication commutes with `graphDoubleCenteredMatrix`. -/
@[simp] theorem graphDoubleCenteredMatrix_smul (c : ℝ) (W : Matrix (Fin N) (Fin N) ℝ) :
    graphDoubleCenteredMatrix (c • W) = c • graphDoubleCenteredMatrix W := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · have hL := graphDoubleCenteredMatrix_apply_of_ne (c • W) hij
    have hR := graphDoubleCenteredMatrix_apply_of_ne W hij
    rw [Matrix.smul_apply, hL, hR, graphCenteredRowVec_smul, graphWeightSum1_def,
      graphWeightSum1_def]
    simp only [Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring

private lemma not_linearIndependent_of_smul_eq {M : Type*} [AddCommGroup M] [Module ℝ M]
    {v : Fin S → M} {s t : Fin S} (hst : s ≠ t) {c : ℝ} (h : v t = c • v s) :
    ¬LinearIndependent ℝ v := by
  intro hLI
  rw [Fintype.linearIndependent_iff] at hLI
  let g : Fin S → ℝ := fun u ↦ if u = t then 1 else if u = s then -c else 0
  have hcomb : (∑ u : Fin S, g u • v u) = 0 := by
    have hrest : (∑ u ∈ (Finset.univ.erase t).erase s, g u • v u) = 0 :=
      Finset.sum_eq_zero fun u hu ↦ by
        have hut : u ≠ t := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
        have hus : u ≠ s := (Finset.mem_erase.mp hu).1
        simp [g, hut, hus]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hst, Finset.mem_univ s⟩),
      hrest, add_zero]
    simp [g, hst, h, neg_smul]
  have hgt : g t = 0 := hLI g hcomb t
  simp [g] at hgt

/-- **Proportional-view singularity counterexample for $\boldsymbol{\Sigma}_w$**: if two distinct
views satisfy `W t = c • W s` ($m + n = N$ with $m, n \ge 2$ and symmetric hollow views), then
`multiViewCovW N m n W` is not positive definite. -/
theorem not_posDef_multiViewCovW_of_smul_eq
    {m n : ℕ} (hmn : m + n = N) (hm : 2 ≤ m) (hn : 2 ≤ n)
    {W : Fin S → Matrix (Fin N) (Fin N) ℝ}
    (hW_symm : ∀ s : Fin S, (W s).IsSymm) (hW : ∀ s : Fin S, IsHollowMatrix (W s))
    {s t : Fin S} (hst : s ≠ t) {c : ℝ} (h : W t = c • W s) :
    ¬(multiViewCovW N m n W).PosDef := by
  rw [posDef_multiViewCovW_iff_linearIndependent hmn hm hn hW_symm hW]
  exact not_linearIndependent_of_smul_eq hst (by rw [h, graphDoubleCenteredMatrix_smul])

/-- **Proportional-view singularity counterexample for $\boldsymbol{\Sigma}_{\mathrm{diff}}$**: if
two distinct views satisfy `W t = c • W s` ($m + n = N$ with $m, n \ge 1$), then
`multiViewCovDiff N m n W` is not positive definite. -/
theorem not_posDef_multiViewCovDiff_of_smul_eq
    {m n : ℕ} (hmn : m + n = N) (hm : 1 ≤ m) (hn : 1 ≤ n)
    {W : Fin S → Matrix (Fin N) (Fin N) ℝ}
    {s t : Fin S} (hst : s ≠ t) {c : ℝ} (h : W t = c • W s) :
    ¬(multiViewCovDiff N m n W).PosDef := by
  rw [posDef_multiViewCovDiff_iff_linearIndependent hmn hm hn W]
  exact not_linearIndependent_of_smul_eq hst (by rw [h, graphCenteredRowVec_smul])

end BaseCasesAndCounterexamples

end ProbabilityTheory

end
