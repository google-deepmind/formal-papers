module

public import PaperLib.Statistics.TwoSampleTest.GraphAsymptotic
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.Statistics.TwoSampleTest.HoeffdingPermutationCLT
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Combinatorial Hoeffding Permutation Central Limit Theorem and Single-View Asymptotics

Asymptotic distribution theory for Hoeffding linear-plus-quadratic permutation statistics under
the uniform distribution on symmetric groups `Equiv.Perm (Fin N)`:
1. **Linear-plus-quadratic permutation statistics and exact moments**: absolute two-path
   interaction sum `graphAbsTwoPathSum`, standardized linear-plus-quadratic permutation statistic
   `hoeffdingLinearQuadraticPermStat`, homogeneous scaling laws, and exact zero-mean and
   unit-scale variance identities under `Equiv.Perm.uniformMeasure (Fin N)` proved under standard
   Lean axioms.
2. **Varying-space Cramér–Wold corollary for standard multivariate Gaussian limits**: convergence
   in distribution on `EuclideanSpace ℝ ι` across sequences of probability spaces `Ω : ℕ → Type*`
   from scalar inner-product projections, proved under standard Lean axioms (the general
   varying-space Cramér–Wold theorem is in `TauCeti.Probability.CramerWold`).
3. **Degenerate-variance base case and four-cycle sharpness counterexample**: unconditional proof
   under standard Lean axioms of convergence to `gaussianReal 0 0` when the combined permutation
   variance tends to `0`, and a hollow rank-one sign matrix family (`rankOneSignWeightMatrix`)
   satisfying all moment, hub, and degree conditions with unit asymptotic variance while
   violating the four-cycle condition (`graphFourCycleSum → 1`) and failing Gaussian convergence.
4. **Combinatorial Hoeffding permutation central limit theorem and single-view corollaries**:
   proof under standard Lean axioms of `zhu_chen_hoeffding_permutation_clt` (Zhu and Chen 2024;
   Zhou and Chen 2023; Chen and Friedman 2017; de Jong 1987) via de-Poissonization coupling to a
   Bernoulli martingale difference array (`HoeffdingPermutationCLT`), together with single-view
   (`S = 1`) bivariate Gaussian and `chiSquaredMeasure 2` limit theorems.

## Main declarations

- `ProbabilityTheory.graphAbsTwoPathSum`,
  `ProbabilityTheory.hoeffdingLinearQuadraticPermStat`,
  `ProbabilityTheory.integral_sum_graphSampleX_uniformMeasure`,
  `ProbabilityTheory.integral_sum_centered_uniformMeasure`,
  `ProbabilityTheory.integral_hoeffdingLinearQuadraticPermStat_uniformMeasure`,
  `ProbabilityTheory.integral_sq_hoeffdingLinearQuadraticPermStat_uniformMeasure`.
- `ProbabilityTheory.tendstoInDistribution_multivariateGaussian_zero_one_of_inner`.
- `ProbabilityTheory.tendstoInDistribution_hoeffdingLinearQuadraticPermStat_zero_var`,
  `ProbabilityTheory.balancedSignVec`,
  `ProbabilityTheory.rankOneSignWeightMatrix`,
  `ProbabilityTheory.tendsto_graphFourCycleSum_rankOneSignWeightMatrix`,
  `ProbabilityTheory.not_tendstoInDistribution_rankOneSignWeightMatrix`.
- `ProbabilityTheory.zhu_chen_hoeffding_permutation_clt`,
  `ProbabilityTheory.tendsto_singleView_whitenedVec_multivariateGaussian`,
  `ProbabilityTheory.tendsto_singleView_testStat_chiSquared_two`.

## References

* Zexi Cai, Wenbo Fei, Doudou Zhou, *MATES: Multi-view Aggregated Two-Sample Test*,
  arXiv:2412.16684 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability WithLp
open scoped BigOperators ENNReal Finset MatrixOrder NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Scalar Hoeffding Linear-Plus-Quadratic Permutation Statistic and Exact Moments -/

section MomentIdentities
variable {N : ℕ}

/-- Absolute two-path interaction sum
$\sum_{l=1}^N \sum_{i=1}^N \sum_{j \neq i} |W_{il} W_{jl}| \, |g_i| \, |g_j|$ controlling the
cross-covariance of linear and quadratic permutation increments. -/
def graphAbsTwoPathSum (W : Matrix (Fin N) (Fin N) ℝ) (g : Fin N → ℝ) : ℝ :=
  ∑ l : Fin N, ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, |W i l * W j l| * |g i| * |g j|

/-- Definitional unfolding of `graphAbsTwoPathSum`. -/
theorem graphAbsTwoPathSum_def (W : Matrix (Fin N) (Fin N) ℝ) (g : Fin N → ℝ) :
    graphAbsTwoPathSum W g =
      ∑ l : Fin N, ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        |W i l * W j l| * |g i| * |g j| := by rfl

/-- `graphAbsTwoPathSum W g` is always nonnegative. -/
theorem graphAbsTwoPathSum_nonneg (W : Matrix (Fin N) (Fin N) ℝ) (g : Fin N → ℝ) :
    0 ≤ graphAbsTwoPathSum W g :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Vanishing of `graphAbsTwoPathSum` when the linear weight vector is `0`. -/
@[simp] theorem graphAbsTwoPathSum_zero_right (W : Matrix (Fin N) (Fin N) ℝ) :
    graphAbsTwoPathSum W 0 = 0 := by simp [graphAbsTwoPathSum_def]

/-- Vanishing of `graphAbsTwoPathSum` when the matrix is `0`. -/
@[simp] theorem graphAbsTwoPathSum_zero_left (g : Fin N → ℝ) :
    graphAbsTwoPathSum 0 g = 0 := by simp [graphAbsTwoPathSum_def]

/-- Homogeneous bidegree-$(2, 2)$ scaling of `graphAbsTwoPathSum`. -/
theorem graphAbsTwoPathSum_smul (a b : ℝ) (W : Matrix (Fin N) (Fin N) ℝ) (g : Fin N → ℝ) :
    graphAbsTwoPathSum (a • W) (b • g) = a ^ 2 * b ^ 2 * graphAbsTwoPathSum W g := by
  rw [graphAbsTwoPathSum_def, graphAbsTwoPathSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  have ha : |a * W i l * (a * W j l)| = a ^ 2 * |W i l * W j l| := by
    rw [show a * W i l * (a * W j l) = (a * a) * (W i l * W j l) by ring, abs_mul,
      abs_mul_self, sq]
  have hb : |b * g i| * |b * g j| = b ^ 2 * (|g i| * |g j|) := by
    rw [abs_mul, abs_mul, show |b| * |g i| * (|b| * |g j|) = |b| ^ 2 * (|g i| * |g j|) by ring,
      sq_abs]
  linear_combination (|b * g i| * |b * g j|) * ha + a ^ 2 * |W i l * W j l| * hb

/-- Quartic scaling of `graphEdgeFourthMomentSum`. -/
theorem graphEdgeFourthMomentSum_smul (a : ℝ) (W : Matrix (Fin N) (Fin N) ℝ) :
    graphEdgeFourthMomentSum (a • W) = a ^ 4 * graphEdgeFourthMomentSum W := by
  rw [graphEdgeFourthMomentSum_def, graphEdgeFourthMomentSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h : (∑ j : Fin N, ((a • W) i j) ^ 2) = a ^ 2 * ∑ j : Fin N, (W i j) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.smul_apply, smul_eq_mul]; ring
  rw [h]; ring

/-- Absolute-homogeneous scaling of `graphMaxAbsRowSum`. -/
theorem graphMaxAbsRowSum_smul (a : ℝ) (W : Matrix (Fin N) (Fin N) ℝ) :
    graphMaxAbsRowSum (a • W) = |a| * graphMaxAbsRowSum W := by
  have hrow (i : Fin N) : graphRowSum (a • W) i = a * graphRowSum W i := by
    simp only [graphRowSum_def, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply le_antisymm
  · refine (graphMaxAbsRowSum_le_iff (a • W)
      (mul_nonneg (abs_nonneg a) (graphMaxAbsRowSum_nonneg W))).mpr fun i ↦ ?_
    rw [hrow i, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_graphRowSum_le_graphMaxAbsRowSum W i) (abs_nonneg a)
  · by_cases ha : a = 0
    · simp [ha, graphMaxAbsRowSum_def]
    · have hap : 0 < |a| := abs_pos.mpr ha
      rw [← le_div_iff₀' hap]
      refine (graphMaxAbsRowSum_le_iff W
        (div_nonneg (graphMaxAbsRowSum_nonneg (a • W)) hap.le)).mpr fun i ↦ ?_
      rw [le_div_iff₀' hap, ← abs_mul, ← hrow i]
      exact abs_graphRowSum_le_graphMaxAbsRowSum (a • W) i

/-- Quartic scaling of `graphFourCycleSum`. -/
theorem graphFourCycleSum_smul (a : ℝ) (W : Matrix (Fin N) (Fin N) ℝ) :
    graphFourCycleSum (a • W) = a ^ 4 * graphFourCycleSum W := by
  rw [graphFourCycleSum_def, graphFourCycleSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [Matrix.smul_apply, smul_eq_mul]; ring

/-- Standardized Hoeffding linear-plus-quadratic permutation statistic combining a centered
linear sample-$X$ sum and a double-centered quadratic sample-$X$ form. -/
def hoeffdingLinearQuadraticPermStat (N m n : ℕ)
    (g : Fin N → ℝ) (W : Matrix (Fin N) (Fin N) ℝ) (σ : Equiv.Perm (Fin N)) : ℝ :=
  (√((m : ℝ) * (n : ℝ) / ((N : ℝ) * ((N : ℝ) - 1))))⁻¹ *
      (∑ i ∈ graphSampleX N m, g (σ i)) +
    (√(2 * (m : ℝ) * (n : ℝ) * ((m : ℝ) - 1) * ((n : ℝ) - 1) /
      ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3))))⁻¹ *
      graphStatX m (graphDoubleCenteredMatrix W) σ

/-- Definitional unfolding of `hoeffdingLinearQuadraticPermStat`. -/
theorem hoeffdingLinearQuadraticPermStat_def (N m n : ℕ)
    (g : Fin N → ℝ) (W : Matrix (Fin N) (Fin N) ℝ) (σ : Equiv.Perm (Fin N)) :
    hoeffdingLinearQuadraticPermStat N m n g W σ =
      (√((m : ℝ) * (n : ℝ) / ((N : ℝ) * ((N : ℝ) - 1))))⁻¹ *
          (∑ i ∈ graphSampleX N m, g (σ i)) +
        (√(2 * (m : ℝ) * (n : ℝ) * ((m : ℝ) - 1) * ((n : ℝ) - 1) /
          ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3))))⁻¹ *
          graphStatX m (graphDoubleCenteredMatrix W) σ := by rfl

/-- Reduction of `hoeffdingLinearQuadraticPermStat` when the linear weight vector is `0`. -/
@[simp] theorem hoeffdingLinearQuadraticPermStat_zero_left (N m n : ℕ)
    (W : Matrix (Fin N) (Fin N) ℝ) (σ : Equiv.Perm (Fin N)) :
    hoeffdingLinearQuadraticPermStat N m n 0 W σ =
      (√(2 * (m : ℝ) * (n : ℝ) * ((m : ℝ) - 1) * ((n : ℝ) - 1) /
        ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3))))⁻¹ *
        graphStatX m (graphDoubleCenteredMatrix W) σ := by
  simp [hoeffdingLinearQuadraticPermStat_def]

private lemma graphRowSum_diagonal (g : Fin N → ℝ) (i : Fin N) :
    graphRowSum (Matrix.diagonal g) i = g i := by
  rw [graphRowSum_def, Finset.sum_eq_single i
    (fun j _ hj ↦ Matrix.diagonal_apply_ne _ (Ne.symm hj)) (by simp)]
  exact Matrix.diagonal_apply_eq g i

private lemma graphCenteredRowVec_diagonal_of_sum_eq_zero {g : Fin N → ℝ}
    (hg : (∑ i : Fin N, g i) = 0) :
    graphCenteredRowVec (Matrix.diagonal g) = g := by
  ext i
  rw [graphCenteredRowVec_def, graphRowSum_diagonal, graphWeightSum1_eq_sum_graphRowSum]
  simp_rw [graphRowSum_diagonal]
  rw [hg, zero_div, sub_zero]

private lemma graphCenteredWeight3_diagonal_of_sum_eq_zero {g : Fin N → ℝ}
    (hg : (∑ i : Fin N, g i) = 0) :
    graphCenteredWeight3 (Matrix.diagonal g) (Matrix.diagonal g) = ∑ i : Fin N, (g i) ^ 2 := by
  rw [graphCenteredWeight3_def, graphWeightSum3_eq_sum_mul_graphRowSum,
    graphWeightSum1_eq_sum_graphRowSum]
  simp_rw [graphRowSum_diagonal]
  rw [hg, zero_mul, zero_div, sub_zero]
  exact Finset.sum_congr rfl fun i _ ↦ (sq (g i)).symm

private lemma integral_apply_uniformMeasure (i : Fin N)
    [MeasurableSpace (Equiv.Perm (Fin N))] [MeasurableSingletonClass (Equiv.Perm (Fin N))]
    (g : Fin N → ℝ) :
    ∫ σ, g (σ i) ∂Equiv.Perm.uniformMeasure (Fin N) = (N : ℝ)⁻¹ * ∑ u : Fin N, g u := by
  have hexp (σ : Equiv.Perm (Fin N)) :
      g (σ i) = ∑ u : Fin N, g u * (if σ i = u then (1 : ℝ) else 0) := by
    rw [Finset.sum_eq_single (σ i) (fun u _ hu ↦ by simp [Ne.symm hu]) (by simp)]; simp
  simp_rw [hexp]
  rw [integral_finsetSum _ (fun _ _ ↦ Equiv.Perm.integrable_uniformMeasure _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hite : (fun σ : Equiv.Perm (Fin N) ↦ if σ i = u then (1 : ℝ) else 0) =
      {σ : Equiv.Perm (Fin N) | σ i = u}.indicator (1 : Equiv.Perm (Fin N) → ℝ) := by
    ext σ; by_cases h : σ i = u <;> simp [h]
  rw [integral_const_mul, hite,
    integral_indicator_one (_root_.Set.Finite.measurableSet (_root_.Set.toFinite _)),
    Equiv.Perm.uniformMeasure_real_apply_eq i u, Fintype.card_fin, mul_comm]

/-- Exact permutation expectation of the sample-$X$ sum of any vertex vector `g : Fin N → ℝ`
under `Equiv.Perm.uniformMeasure (Fin N)`. -/
theorem integral_sum_graphSampleX_uniformMeasure {m : ℕ} (hm : m ≤ N)
    [MeasurableSpace (Equiv.Perm (Fin N))] [MeasurableSingletonClass (Equiv.Perm (Fin N))]
    (g : Fin N → ℝ) :
    ∫ σ, (∑ i ∈ graphSampleX N m, g (σ i)) ∂Equiv.Perm.uniformMeasure (Fin N) =
      ((m : ℝ) / (N : ℝ)) * ∑ u : Fin N, g u := by
  rw [integral_finsetSum _ (fun _ _ ↦ Equiv.Perm.integrable_uniformMeasure _),
    Finset.sum_congr rfl (fun i _ ↦ integral_apply_uniformMeasure i g), Finset.sum_const,
    card_graphSampleX hm, nsmul_eq_mul, div_eq_mul_inv, mul_assoc]

/-- Exact zero permutation expectation of the sample-$X$ sum of a centered vector
($\sum_{i=1}^N g_i = 0$) under `Equiv.Perm.uniformMeasure (Fin N)`. -/
theorem integral_sum_centered_uniformMeasure (m : ℕ)
    [MeasurableSpace (Equiv.Perm (Fin N))] [MeasurableSingletonClass (Equiv.Perm (Fin N))]
    {g : Fin N → ℝ} (hg : (∑ i : Fin N, g i) = 0) :
    ∫ σ, (∑ i ∈ graphSampleX N m, g (σ i)) ∂Equiv.Perm.uniformMeasure (Fin N) = 0 := by
  rw [integral_finsetSum _ (fun _ _ ↦ Equiv.Perm.integrable_uniformMeasure _)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_apply_uniformMeasure i g, hg, mul_zero]

private lemma graphWeightSum1_graphDoubleCenteredMatrix_eq_zero
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : IsHollowMatrix W) :
    graphWeightSum1 (graphDoubleCenteredMatrix W) = 0 := by
  rcases lt_trichotomy N 2 with hlt | rfl | hgt
  · rw [graphWeightSum1_def]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    rw [show i = j from Fin.ext (by omega), graphDoubleCenteredMatrix_apply_self]
  · simp only [graphWeightSum1_def, Fin.sum_univ_two, graphDoubleCenteredMatrix_apply_self,
      graphDoubleCenteredMatrix_apply_of_ne W (by decide : (0 : Fin 2) ≠ 1),
      graphDoubleCenteredMatrix_apply_of_ne W (by decide : (1 : Fin 2) ≠ 0),
      hW.apply_self 0, hW.apply_self 1]
    norm_num; ring
  · rw [graphWeightSum1_eq_sum_graphRowSum]
    exact Finset.sum_eq_zero fun i _ ↦ graphRowSum_graphDoubleCenteredMatrix_eq_zero hgt hW i

/-- Exact zero permutation expectation of `hoeffdingLinearQuadraticPermStat` under
`Equiv.Perm.uniformMeasure (Fin N)` for any centered `g` and hollow `W`. -/
theorem integral_hoeffdingLinearQuadraticPermStat_uniformMeasure {m n : ℕ} (hmn : m + n = N)
    [MeasurableSpace (Equiv.Perm (Fin N))] [MeasurableSingletonClass (Equiv.Perm (Fin N))]
    {g : Fin N → ℝ} (hg : (∑ i : Fin N, g i) = 0)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW_hollow : IsHollowMatrix W) :
    ∫ σ, hoeffdingLinearQuadraticPermStat N m n g W σ
        ∂Equiv.Perm.uniformMeasure (Fin N) = 0 := by
  have hm : m ≤ N := Nat.le.intro hmn
  simp_rw [hoeffdingLinearQuadraticPermStat_def]
  rw [integral_add (Equiv.Perm.integrable_uniformMeasure _)
      (Equiv.Perm.integrable_uniformMeasure _),
    integral_const_mul, integral_const_mul, integral_sum_centered_uniformMeasure m hg,
    integral_graphStatX_uniformMeasure hm (isHollowMatrix_graphDoubleCenteredMatrix W),
    graphMeanX_def, graphWeightSum1_graphDoubleCenteredMatrix_eq_zero hW_hollow]
  ring

/-- Exact second moment of `hoeffdingLinearQuadraticPermStat` under
`Equiv.Perm.uniformMeasure (Fin N)` for $m + n = N$ with $m, n \ge 2$, centered `g`, and
symmetric hollow `W`: linear and quadratic parts are orthogonal and their standardized variances
sum to $\sum_{i=1}^N g_i^2 + \|\widehat{\mathbf{W}}\|_{\mathrm{F}}^2$. -/
theorem integral_sq_hoeffdingLinearQuadraticPermStat_uniformMeasure
    {m n : ℕ} (hmn : m + n = N) (hm : 2 ≤ m) (hn : 2 ≤ n)
    [MeasurableSpace (Equiv.Perm (Fin N))] [MeasurableSingletonClass (Equiv.Perm (Fin N))]
    {g : Fin N → ℝ} (hg : (∑ i : Fin N, g i) = 0)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW_symm : W.IsSymm) (hW_hollow : IsHollowMatrix W) :
    ∫ σ, (hoeffdingLinearQuadraticPermStat N m n g W σ) ^ 2
        ∂Equiv.Perm.uniformMeasure (Fin N) =
      (∑ i : Fin N, (g i) ^ 2) +
        graphWeightSum2 (graphDoubleCenteredMatrix W) (graphDoubleCenteredMatrix W) := by
  have hN4 : 4 ≤ N := by omega
  have hm_c : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hn_c : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hN_c : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
  let c₁ : ℝ := (m : ℝ) * (n : ℝ) / ((N : ℝ) * ((N : ℝ) - 1))
  let c₂ : ℝ := 2 * (m : ℝ) * (n : ℝ) * ((m : ℝ) - 1) * ((n : ℝ) - 1) /
    ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3))
  have hc₁ : 0 < c₁ := div_pos (mul_pos (by linarith) (by linarith))
    (mul_pos (by linarith) (by linarith))
  have hc₂ : 0 < c₂ := div_pos
    (mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith))
    (mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith))
  let D : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal g
  let S₁ : Equiv.Perm (Fin N) → ℝ := fun σ ↦ ∑ i ∈ graphSampleX N m, graphCenteredRowVec D (σ i)
  let S₂ : Equiv.Perm (Fin N) → ℝ := fun σ ↦ graphStatX m (graphDoubleCenteredMatrix W) σ
  have hexp (σ : Equiv.Perm (Fin N)) :
      (hoeffdingLinearQuadraticPermStat N m n g W σ) ^ 2 =
        ((√c₁)⁻¹ ^ 2 * (S₁ σ * S₁ σ) + 2 * (√c₁)⁻¹ * (√c₂)⁻¹ * (S₂ σ * S₁ σ)) +
          (√c₂)⁻¹ ^ 2 * (S₂ σ * S₂ σ) := by
    rw [hoeffdingLinearQuadraticPermStat_def]
    dsimp only [S₁, S₂, c₁, c₂]
    rw [graphCenteredRowVec_diagonal_of_sum_eq_zero hg]
    ring
  simp_rw [hexp]
  rw [integral_add (Equiv.Perm.integrable_uniformMeasure _)
      (Equiv.Perm.integrable_uniformMeasure _),
    integral_add (Equiv.Perm.integrable_uniformMeasure _)
      (Equiv.Perm.integrable_uniformMeasure _),
    integral_const_mul, integral_const_mul, integral_const_mul]
  have h1 : ∫ σ, S₁ σ * S₁ σ ∂Equiv.Perm.uniformMeasure (Fin N) =
      c₁ * ∑ i : Fin N, (g i) ^ 2 := by
    dsimp only [S₁, c₁]
    rw [integral_sum_graphCenteredRowVec_mul_uniformMeasure hmn (by omega) D D,
      graphCenteredWeight3_diagonal_of_sum_eq_zero hg]
  have h12 : ∫ σ, S₂ σ * S₁ σ ∂Equiv.Perm.uniformMeasure (Fin N) = 0 :=
    integral_graphStatX_doubleCentered_mul_sum_rowVec_eq_zero (by omega) m hW_symm hW_hollow D
  have h2 : ∫ σ, S₂ σ * S₂ σ ∂Equiv.Perm.uniformMeasure (Fin N) =
      c₂ * graphWeightSum2 (graphDoubleCenteredMatrix W) (graphDoubleCenteredMatrix W) := by
    dsimp only [S₂, c₂]
    rw [integral_graphStatX_doubleCentered_mul_doubleCentered_uniformMeasure hmn (by omega)
      hW_symm hW_symm hW_hollow hW_hollow,
      ← graphWeightSum2_graphDoubleCenteredMatrix_eq (by omega) hW_symm hW_symm hW_hollow
        hW_hollow]
  rw [h1, h12, h2, inv_pow, Real.sq_sqrt hc₁.le, inv_pow, Real.sq_sqrt hc₂.le,
    inv_mul_cancel_left₀ hc₁.ne', inv_mul_cancel_left₀ hc₂.ne', mul_zero, add_zero]

end MomentIdentities

/-! ### 2. Varying-Measure Cramér–Wold Device for Multivariate Gaussian Limits -/

section CramerWoldVarying

/-- **Varying-space Cramér–Wold theorem for standard multivariate Gaussian limits**: if for every
`t : EuclideanSpace ℝ ι`, the inner product `ω ↦ ⟪X k ω, t⟫` under `P k` converges in
distribution to `gaussianReal 0 (‖t‖₊ ^ 2)`, then `X k` converges in distribution to
`multivariateGaussian 0 1`. -/
theorem tendstoInDistribution_multivariateGaussian_zero_one_of_inner
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ℕ → Type*} {mΩ : ∀ k, MeasurableSpace (Ω k)}
    (P : (k : ℕ) → Measure (Ω k)) [∀ k, IsProbabilityMeasure (P k)]
    {X : (k : ℕ) → Ω k → EuclideanSpace ℝ ι}
    (hX : ∀ k, AEMeasurable (X k) (P k))
    (hproj : ∀ t : EuclideanSpace ℝ ι,
      TendstoInDistribution (fun k ω ↦ ⟪X k ω, t⟫) atTop (id : ℝ → ℝ) P
        (gaussianReal 0 (‖t‖₊ ^ 2))) :
    TendstoInDistribution X atTop (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) P
      (multivariateGaussian 0 (1 : Matrix ι ι ℝ)) := by
  refine TendstoInDistribution.of_tendsto_charFun hX aemeasurable_id fun t ↦ ?_
  have htarget :
      charFun ((multivariateGaussian 0 (1 : Matrix ι ι ℝ)).map id) t =
        charFun ((gaussianReal 0 (‖t‖₊ ^ 2)).map id) 1 := by
    rw [Measure.map_id, Measure.map_id, multivariateGaussian_zero_one, charFun_stdGaussian,
      charFun_gaussianReal]
    congr 1; simp only [NNReal.coe_pow, coe_nnNorm]; push_cast; ring
  rw [htarget]
  exact ((hproj t).tendsto_charFun 1).congr fun k ↦
    (charFun_map_eq_charFun_map_inner_one (hX k) t).symm

end CramerWoldVarying

/-! ### 3. Degenerate-Variance Base Case and Four-Cycle Sharpness Counterexample -/

section BaseCaseAndSharpness

private lemma sq_integral_abs_le_integral_sq {N : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin N))] [MeasurableSingletonClass (Equiv.Perm (Fin N))]
    (f : Equiv.Perm (Fin N) → ℝ) :
    (∫ σ, |f σ| ∂Equiv.Perm.uniformMeasure (Fin N)) ^ 2 ≤
      ∫ σ, (f σ) ^ 2 ∂Equiv.Perm.uniformMeasure (Fin N) := by
  let μ := Equiv.Perm.uniformMeasure (Fin N)
  let m : ℝ := ∫ σ, |f σ| ∂μ
  have hnn : 0 ≤ ∫ σ, (|f σ| - m) ^ 2 ∂μ := integral_nonneg fun σ ↦ sq_nonneg (|f σ| - m)
  have hexp (σ : Equiv.Perm (Fin N)) :
      (|f σ| - m) ^ 2 = ((f σ) ^ 2 - 2 * m * |f σ|) + m ^ 2 := by
    calc (|f σ| - m) ^ 2 = |f σ| ^ 2 - 2 * m * |f σ| + m ^ 2 := by ring
      _ = ((f σ) ^ 2 - 2 * m * |f σ|) + m ^ 2 := by rw [sq_abs]
  simp_rw [hexp] at hnn
  rw [integral_add (Equiv.Perm.integrable_uniformMeasure _) (integrable_const _),
    integral_sub (Equiv.Perm.integrable_uniformMeasure _)
      (Equiv.Perm.integrable_uniformMeasure _),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hnn
  dsimp only [m] at hnn ⊢; linarith

private lemma eventually_two_le_samples {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {m n N : ℕ → ℕ} (hmn : ∀ k, m k + n k = N k) (hN_top : Tendsto N atTop atTop)
    (hp_lim : Tendsto (fun k ↦ (m k : ℝ) / (N k : ℝ)) atTop (𝓝 p)) :
    ∀ᶠ k in atTop, 2 ≤ m k ∧ 2 ≤ n k := by
  have hN_r : Tendsto (fun k ↦ (N k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN_top
  have hm_top := Tendsto.pos_mul_atTop hp0 hp_lim hN_r
  have hn_top := Tendsto.pos_mul_atTop (sub_pos.mpr hp1) (tendsto_const_nhds.sub hp_lim) hN_r
  filter_upwards [hN_top.eventually_ge_atTop 1, hm_top.eventually_ge_atTop 2,
    hn_top.eventually_ge_atTop 2] with k hNk hmk hnk
  have hN0 : (N k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : (m k : ℝ) + (n k : ℝ) = (N k : ℝ) := by exact_mod_cast hmn k
  rw [div_mul_cancel₀ _ hN0] at hmk
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hN0, show (N k : ℝ) - (m k : ℝ) = (n k : ℝ) by linarith]
    at hnk
  exact ⟨by exact_mod_cast hmk, by exact_mod_cast hnk⟩

/-- **Degenerate-variance base case ($v = 0$)**: under standard Lean axioms (with no fourth-moment,
hub, or cycle bounds required), whenever the combined permutation second moment
$\sum_{i=1}^{N_k} g_{k,i}^2 + \|\widehat{\mathbf{W}}_k\|_{\mathrm{F}}^2$ converges to $0$ as
$N_k \to \infty$ with $m_k / N_k \to p \in (0, 1)$, `hoeffdingLinearQuadraticPermStat` converges
in distribution to `gaussianReal 0 0` ($\delta_0$). -/
theorem tendstoInDistribution_hoeffdingLinearQuadraticPermStat_zero_var
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {m n N : ℕ → ℕ} (hmn : ∀ k, m k + n k = N k)
    [∀ k, MeasurableSpace (Equiv.Perm (Fin (N k)))]
    [∀ k, MeasurableSingletonClass (Equiv.Perm (Fin (N k)))]
    (hN_top : Tendsto N atTop atTop)
    (hp_lim : Tendsto (fun k ↦ (m k : ℝ) / (N k : ℝ)) atTop (𝓝 p))
    (g : (k : ℕ) → Fin (N k) → ℝ) (W : (k : ℕ) → Matrix (Fin (N k)) (Fin (N k)) ℝ)
    (hg_zero : ∀ k, (∑ i : Fin (N k), g k i) = 0)
    (hW_symm : ∀ k, (W k).IsSymm) (hW_hollow : ∀ k, IsHollowMatrix (W k))
    (hvar0 : Tendsto (fun k ↦ (∑ i : Fin (N k), (g k i) ^ 2) +
      graphWeightSum2 (graphDoubleCenteredMatrix (W k)) (graphDoubleCenteredMatrix (W k)))
      atTop (𝓝 0)) :
    TendstoInDistribution
      (fun k ↦ hoeffdingLinearQuadraticPermStat (N k) (m k) (n k) (g k) (W k))
      atTop (id : ℝ → ℝ) (fun k ↦ Equiv.Perm.uniformMeasure (Fin (N k)))
      (gaussianReal 0 0) := by
  let L := fun k ↦ hoeffdingLinearQuadraticPermStat (N k) (m k) (n k) (g k) (W k)
  let μ := fun k ↦ Equiv.Perm.uniformMeasure (Fin (N k))
  have hmeas : ∀ k, Measurable (L k) := fun _ ↦ Measurable.of_discrete
  have hsq_lim : Tendsto (fun k ↦ ∫ σ, (L k σ) ^ 2 ∂(μ k)) atTop (𝓝 0) := by
    refine hvar0.congr' ?_
    filter_upwards [eventually_two_le_samples hp0 hp1 hmn hN_top hp_lim] with k ⟨hmk, hnk⟩
    exact (integral_sq_hoeffdingLinearQuadraticPermStat_uniformMeasure
      (hmn k) hmk hnk (hg_zero k) (hW_symm k) (hW_hollow k)).symm
  have habs_lim : Tendsto (fun k ↦ ∫ σ, |L k σ| ∂(μ k)) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun k ↦ √(∫ σ, (L k σ) ^ 2 ∂(μ k))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt
      (Eventually.of_forall fun k ↦ integral_nonneg fun σ ↦ abs_nonneg (L k σ))
      (Eventually.of_forall fun k ↦ Real.le_sqrt_of_sq_le (sq_integral_abs_le_integral_sq (L k)))
  refine TendstoInDistribution.of_tendsto_charFun (fun k ↦ (hmeas k).aemeasurable)
    aemeasurable_id fun t ↦ ?_
  have h0 : charFun ((gaussianReal 0 0).map id) t = 1 := by
    rw [Measure.map_id, charFun_gaussianReal]; simp
  rw [h0, tendsto_iff_norm_sub_tendsto_zero]
  have hbound : Tendsto (fun k ↦ |t| * ∫ σ, |L k σ| ∂(μ k)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds (x := |t|).mul habs_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun k ↦ ?_)
  have hcf : charFun ((μ k).map (L k)) t - 1 =
      ∫ σ, (Complex.exp (((t * L k σ : ℝ) : ℂ) * Complex.I) - 1) ∂(μ k) := by
    rw [charFun_apply_real, integral_map (hmeas k).aemeasurable (by fun_prop),
      integral_sub (Equiv.Perm.integrable_uniformMeasure _) (integrable_const (1 : ℂ)),
      integral_const (1 : ℂ), probReal_univ, one_smul ℝ]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun σ ↦ ?_)
    push_cast; ring_nf
  rw [hcf]
  calc
    ‖∫ σ, (Complex.exp (((t * L k σ : ℝ) : ℂ) * Complex.I) - 1) ∂(μ k)‖
        ≤ ∫ σ, ‖Complex.exp (((t * L k σ : ℝ) : ℂ) * Complex.I) - 1‖ ∂(μ k) :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ σ, |t * L k σ| ∂(μ k) :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Equiv.Perm.integrable_uniformMeasure _)
        (Eventually.of_forall fun σ ↦ Complex.norm_exp_ofReal_mul_I_sub_one_le (t * L k σ))
    _ = |t| * ∫ σ, |L k σ| ∂(μ k) := by simp_rw [abs_mul]; rw [integral_const_mul]

/-- Balanced $\pm 1$ sign vector on `Fin (2 * M)` equal to $+1$ on the first `M` indices and $-1$
on the remaining `M` indices. -/
def balancedSignVec (M : ℕ) (i : Fin (2 * M)) : ℝ :=
  if i.val < M then 1 else -1

/-- Definitional unfolding of `balancedSignVec`. -/
theorem balancedSignVec_def (M : ℕ) (i : Fin (2 * M)) :
    balancedSignVec M i = if i.val < M then 1 else -1 := by rfl

/-- Coordinate evaluation of `balancedSignVec`. -/
@[simp, grind =]
theorem balancedSignVec_apply (M : ℕ) (i : Fin (2 * M)) :
    balancedSignVec M i = if i.val < M then 1 else -1 := by rfl

private lemma mul_self_balancedSignVec (M : ℕ) (i : Fin (2 * M)) :
    balancedSignVec M i * balancedSignVec M i = 1 := by
  by_cases h : i.val < M <;> simp [h]

private lemma sum_balancedSignVec_eq_zero (M : ℕ) :
    (∑ i : Fin (2 * M), balancedSignVec M i) = 0 := by
  let τ : Equiv.Perm (Fin (2 * M)) :=
    { toFun := fun i ↦ ⟨if i.val < M then i.val + M else i.val - M, by split_ifs <;> omega⟩
      invFun := fun i ↦ ⟨if i.val < M then i.val + M else i.val - M, by split_ifs <;> omega⟩
      left_inv := fun i ↦ by ext; dsimp; split_ifs <;> omega
      right_inv := fun i ↦ by ext; dsimp; split_ifs <;> omega }
  have hneg (i : Fin (2 * M)) : balancedSignVec M (τ i) = -balancedSignVec M i := by
    simp only [balancedSignVec_apply, τ, Equiv.coe_fn_mk]
    by_cases hi : i.val < M
    · have hnot : ¬ (i.val + M < M) := by omega
      simp [hi, hnot]
    · have hlt : i.val - M < M := by omega
      simp [hi, hlt]
  have hsum := Equiv.sum_comp τ (balancedSignVec M)
  simp_rw [hneg, Finset.sum_neg_distrib] at hsum
  linarith

/-- Hollow rank-one balanced sign matrix on `Fin (2 * M)` with off-diagonal entries
$(2M)^{-1} s_i s_j$ (Gregory 1977 / de Jong 1987 degenerate quadratic-form counterexample). -/
def rankOneSignWeightMatrix (M : ℕ) : Matrix (Fin (2 * M)) (Fin (2 * M)) ℝ :=
  Matrix.of fun i j : Fin (2 * M) ↦
    if i = j then 0 else ((2 * M : ℝ))⁻¹ * balancedSignVec M i * balancedSignVec M j

/-- Definitional unfolding of `rankOneSignWeightMatrix`. -/
theorem rankOneSignWeightMatrix_def (M : ℕ) :
    rankOneSignWeightMatrix M =
      Matrix.of fun i j : Fin (2 * M) ↦
        if i = j then 0 else ((2 * M : ℝ))⁻¹ * balancedSignVec M i * balancedSignVec M j := by rfl

/-- Entrywise evaluation of `rankOneSignWeightMatrix`. -/
@[simp, grind =]
theorem rankOneSignWeightMatrix_apply (M : ℕ) (i j : Fin (2 * M)) :
    rankOneSignWeightMatrix M i j =
      if i = j then 0 else ((2 * M : ℝ))⁻¹ * balancedSignVec M i * balancedSignVec M j := by rfl

/-- Symmetry of `rankOneSignWeightMatrix M`. -/
@[simp] theorem isSymm_rankOneSignWeightMatrix (M : ℕ) :
    (rankOneSignWeightMatrix M).IsSymm := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [Matrix.transpose_apply, rankOneSignWeightMatrix_apply, hij, hji, ↓reduceIte]
    ring

/-- Hollowness of `rankOneSignWeightMatrix M`. -/
theorem isHollowMatrix_rankOneSignWeightMatrix (M : ℕ) :
    IsHollowMatrix (rankOneSignWeightMatrix M) := fun i ↦ by simp

/-- Constant vertex row sum $-(2M)^{-1}$ of `rankOneSignWeightMatrix M` (for $i \in
\mathrm{Fin}(2M)$, so $M \ge 1$). -/
theorem graphRowSum_rankOneSignWeightMatrix {M : ℕ} (i : Fin (2 * M)) :
    graphRowSum (rankOneSignWeightMatrix M) i = -((2 * M : ℝ))⁻¹ := by
  rw [graphRowSum_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hdiag : rankOneSignWeightMatrix M i i = 0 := by simp
  have hcongr : ∀ j ∈ Finset.univ.erase i,
      rankOneSignWeightMatrix M i j =
        ((2 * M : ℝ))⁻¹ * balancedSignVec M i * balancedSignVec M j := fun j hj ↦ by
    simp only [rankOneSignWeightMatrix_apply, (Finset.ne_of_mem_erase hj).symm, ↓reduceIte]
  rw [hdiag, zero_add, Finset.sum_congr rfl hcongr, ← Finset.mul_sum]
  have herase : (∑ j ∈ Finset.univ.erase i, balancedSignVec M j) = -balancedSignVec M i := by
    have htot := sum_balancedSignVec_eq_zero M
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at htot; linarith
  rw [herase, mul_neg, mul_assoc, mul_self_balancedSignVec, mul_one]

/-- Vanishing of `graphCenteredRowVec (rankOneSignWeightMatrix M)`. -/
@[simp] theorem graphCenteredRowVec_rankOneSignWeightMatrix (M : ℕ) :
    graphCenteredRowVec (rankOneSignWeightMatrix M) = 0 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · ext i; exact Fin.elim0 i
  · rw [graphCenteredRowVec_eq_zero_iff_rowSum_eq (by omega)]
    intro i j
    rw [graphRowSum_rankOneSignWeightMatrix i, graphRowSum_rankOneSignWeightMatrix j]

/-- Exact maximum absolute vertex row sum $(2M)^{-1}$ of `rankOneSignWeightMatrix M` for
$1 \le M$. -/
theorem graphMaxAbsRowSum_rankOneSignWeightMatrix {M : ℕ} (hM : 1 ≤ M) :
    graphMaxAbsRowSum (rankOneSignWeightMatrix M) = ((2 * M : ℝ))⁻¹ := by
  have hnn : 0 ≤ ((2 * M : ℝ))⁻¹ := by positivity
  apply le_antisymm
  · rw [graphMaxAbsRowSum_le_iff _ hnn]
    intro i; rw [graphRowSum_rankOneSignWeightMatrix i, abs_neg, abs_of_nonneg hnn]
  · let i₀ : Fin (2 * M) := ⟨0, by omega⟩
    have h0 := abs_graphRowSum_le_graphMaxAbsRowSum (rankOneSignWeightMatrix M) i₀
    rwa [graphRowSum_rankOneSignWeightMatrix i₀, abs_neg, abs_of_nonneg hnn] at h0

/-- For any $M_k \to \infty$, `graphMaxAbsRowSum (rankOneSignWeightMatrix (M k))` tends to $0$. -/
theorem tendsto_graphMaxAbsRowSum_rankOneSignWeightMatrix {M : ℕ → ℕ}
    (hM_top : Tendsto M atTop atTop) :
    Tendsto (fun k ↦ graphMaxAbsRowSum (rankOneSignWeightMatrix (M k))) atTop (𝓝 0) := by
  have h2M : Tendsto (fun k ↦ (2 * (M k : ℝ))) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) (tendsto_natCast_atTop_atTop.comp hM_top)
  refine (tendsto_inv_atTop_zero.comp h2M).congr' ?_
  filter_upwards [hM_top.eventually_ge_atTop 1] with k hk
  exact (graphMaxAbsRowSum_rankOneSignWeightMatrix hk).symm

private lemma row_sum_sq_rankOneSignWeightMatrix {M : ℕ} (hM : 1 ≤ M) (i : Fin (2 * M)) :
    (∑ j : Fin (2 * M), (rankOneSignWeightMatrix M i j) ^ 2) =
      ((2 * (M : ℝ)) - 1) * (((2 * (M : ℝ))) ^ 2)⁻¹ := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hdiag : (rankOneSignWeightMatrix M i i) ^ 2 = 0 := by simp
  rw [hdiag, zero_add]
  have hcongr : ∀ j ∈ Finset.univ.erase i,
      (rankOneSignWeightMatrix M i j) ^ 2 = (((2 * (M : ℝ))) ^ 2)⁻¹ := fun j hj ↦ by
    simp only [rankOneSignWeightMatrix_apply, (Finset.ne_of_mem_erase hj).symm, ↓reduceIte]
    calc
      ((2 * (M : ℝ))⁻¹ * balancedSignVec M i * balancedSignVec M j) ^ 2
          = ((2 * (M : ℝ)) ^ 2)⁻¹ * (balancedSignVec M i * balancedSignVec M i) *
              (balancedSignVec M j * balancedSignVec M j) := by ring
      _ = ((2 * (M : ℝ)) ^ 2)⁻¹ := by
        rw [mul_self_balancedSignVec, mul_self_balancedSignVec, mul_one, mul_one]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one]

/-- Exact Frobenius norm squared $1 - (2M)^{-1}$ of `rankOneSignWeightMatrix M` for $1 \le M$. -/
theorem graphWeightSum2_rankOneSignWeightMatrix {M : ℕ} (hM : 1 ≤ M) :
    graphWeightSum2 (rankOneSignWeightMatrix M) (rankOneSignWeightMatrix M) =
      1 - (2 * (M : ℝ))⁻¹ := by
  have hM0 : (2 * (M : ℝ)) ≠ 0 := by positivity
  rw [graphWeightSum2_def]
  have hrow (i : Fin (2 * M)) :
      (∑ j : Fin (2 * M), rankOneSignWeightMatrix M i j * rankOneSignWeightMatrix M i j) =
        ((2 * (M : ℝ)) - 1) * (((2 * (M : ℝ))) ^ 2)⁻¹ := by
    simpa only [sq] using row_sum_sq_rankOneSignWeightMatrix hM i
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
    Nat.cast_ofNat]
  field_simp [hM0]

/-- Uniform Frobenius bound `graphWeightSum2 (rankOneSignWeightMatrix M) (...) ≤ 1`. -/
theorem graphWeightSum2_rankOneSignWeightMatrix_le_one (M : ℕ) :
    graphWeightSum2 (rankOneSignWeightMatrix M) (rankOneSignWeightMatrix M) ≤ 1 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [graphWeightSum2_def]
  · rw [graphWeightSum2_rankOneSignWeightMatrix hM]
    linarith [show 0 ≤ (2 * (M : ℝ))⁻¹ by positivity]

/-- Convergence `graphWeightSum2 (rankOneSignWeightMatrix (M k)) (...) → 1` as
$M_k \to \infty$. -/
theorem tendsto_graphWeightSum2_rankOneSignWeightMatrix {M : ℕ → ℕ}
    (hM_top : Tendsto M atTop atTop) :
    Tendsto (fun k ↦ graphWeightSum2 (rankOneSignWeightMatrix (M k))
      (rankOneSignWeightMatrix (M k))) atTop (𝓝 1) := by
  have h2M : Tendsto (fun k ↦ (2 * (M k : ℝ))) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) (tendsto_natCast_atTop_atTop.comp hM_top)
  have hlim : Tendsto (fun k ↦ 1 - (2 * (M k : ℝ))⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp h2M)
  refine hlim.congr' ?_
  filter_upwards [hM_top.eventually_ge_atTop 1] with k hk
  exact (graphWeightSum2_rankOneSignWeightMatrix hk).symm

private lemma graphWeightSum1_rankOneSignWeightMatrix {M : ℕ} (hM : 1 ≤ M) :
    graphWeightSum1 (rankOneSignWeightMatrix M) = -1 := by
  rw [graphWeightSum1_eq_sum_graphRowSum,
    Finset.sum_congr rfl fun i _ ↦ graphRowSum_rankOneSignWeightMatrix i,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpos : (2 * (M : ℝ)) ≠ 0 := by positivity
  push_cast; field_simp [hpos]

/-- Convergence of the double-centered Frobenius norm squared of `rankOneSignWeightMatrix (M k)`
to $1$ as $M_k \to \infty$. -/
theorem tendsto_graphWeightSum2_doubleCentered_rankOneSignWeightMatrix {M : ℕ → ℕ}
    (hM_top : Tendsto M atTop atTop) :
    Tendsto (fun k ↦ graphWeightSum2 (graphDoubleCenteredMatrix (rankOneSignWeightMatrix (M k)))
      (graphDoubleCenteredMatrix (rankOneSignWeightMatrix (M k)))) atTop (𝓝 1) := by
  have hW2 := tendsto_graphWeightSum2_rankOneSignWeightMatrix hM_top
  have h2M : Tendsto (fun k ↦ (2 * (M k : ℝ))) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) (tendsto_natCast_atTop_atTop.comp hM_top)
  have hcorr : Tendsto (fun k ↦ 1 / ((2 * (M k : ℝ)) * (2 * (M k : ℝ) - 1))) atTop (𝓝 0) := by
    have hsub : Tendsto (fun k ↦ 2 * (M k : ℝ) - 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-1) h2M
    exact (tendsto_inv_atTop_zero.comp (h2M.atTop_mul_atTop₀ hsub)).congr fun k ↦
      (one_div _).symm
  have hlim : Tendsto (fun k ↦ graphWeightSum2 (rankOneSignWeightMatrix (M k))
      (rankOneSignWeightMatrix (M k)) -
      1 / ((2 * (M k : ℝ)) * (2 * (M k : ℝ) - 1))) atTop (𝓝 1) := by
    simpa using hW2.sub hcorr
  refine hlim.congr' ?_
  filter_upwards [hM_top.eventually_ge_atTop 2] with k hk
  have hk1 : 1 ≤ M k := by omega
  rw [graphWeightSum2_graphDoubleCenteredMatrix_eq (by omega : 3 ≤ 2 * M k)
      (isSymm_rankOneSignWeightMatrix _) (isSymm_rankOneSignWeightMatrix _)
      (isHollowMatrix_rankOneSignWeightMatrix _) (isHollowMatrix_rankOneSignWeightMatrix _),
    graphCenteredWeight2_def, graphWeightSum1_rankOneSignWeightMatrix hk1,
    ← sum_sq_graphCenteredRowVec_eq_graphCenteredWeight3 (by omega : 1 ≤ 2 * M k),
    graphCenteredRowVec_rankOneSignWeightMatrix (M k)]
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, mul_zero, sub_zero, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- Edge fourth-moment upper bound `graphEdgeFourthMomentSum (rankOneSignWeightMatrix M) ≤
1 / (2 * M)` for all `M : ℕ`. -/
theorem graphEdgeFourthMomentSum_rankOneSignWeightMatrix_le (M : ℕ) :
    graphEdgeFourthMomentSum (rankOneSignWeightMatrix M) ≤ 1 / (2 * M : ℝ) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [graphEdgeFourthMomentSum_def]
  · have hrow : ∀ i : Fin (2 * M),
        (∑ j : Fin (2 * M), (rankOneSignWeightMatrix M i j) ^ 2) ≤ (2 * (M : ℝ))⁻¹ := fun i ↦ by
      rw [row_sum_sq_rankOneSignWeightMatrix hM i]
      have hpos : 0 < 2 * (M : ℝ) := by positivity
      calc
        ((2 * (M : ℝ)) - 1) * ((2 * (M : ℝ)) ^ 2)⁻¹
            ≤ (2 * (M : ℝ)) * ((2 * (M : ℝ)) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (2 * (M : ℝ))⁻¹ := by field_simp [hpos.ne']
    refine (graphEdgeFourthMomentSum_le_of_row_sum_sq_le hrow).trans (le_of_eq ?_)
    have hpos : (2 * (M : ℝ)) ≠ 0 := by positivity
    push_cast; field_simp [hpos]

/-- Exact four-cycle sum of `rankOneSignWeightMatrix M` for $2 \le M$: every ordered quadruple of
distinct vertices contributes $(2M)^{-4}$, giving $(2M)(2M - 1)(2M - 2)(2M - 3) / (2M)^4$. -/
theorem graphFourCycleSum_rankOneSignWeightMatrix {M : ℕ} (hM : 2 ≤ M) :
    graphFourCycleSum (rankOneSignWeightMatrix M) =
      ((2 * (M : ℝ)) * ((2 * (M : ℝ)) - 1) * ((2 * (M : ℝ)) - 2) * ((2 * (M : ℝ)) - 3)) /
        (2 * (M : ℝ)) ^ 4 := by
  rw [graphFourCycleSum_def]
  let c : ℝ := ((2 * (M : ℝ)) ^ 4)⁻¹
  have houter (i : Fin (2 * M)) :
      (∑ j : Fin (2 * M), ∑ r ∈ (Finset.univ.erase i).erase j,
        ∑ l ∈ (Finset.univ.erase i).erase j,
          rankOneSignWeightMatrix M j i * rankOneSignWeightMatrix M i r *
            rankOneSignWeightMatrix M j l * rankOneSignWeightMatrix M r l) =
        ((2 * (M : ℝ)) - 1) * ((2 * (M : ℝ)) - 2) * ((2 * (M : ℝ)) - 3) * c := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hdiag : (∑ r ∈ (Finset.univ.erase i).erase i, ∑ l ∈ (Finset.univ.erase i).erase i,
        rankOneSignWeightMatrix M i i * rankOneSignWeightMatrix M i r *
          rankOneSignWeightMatrix M i l * rankOneSignWeightMatrix M r l) = 0 := by simp
    rw [hdiag, zero_add]
    have hj_eq : ∀ j ∈ Finset.univ.erase i,
        (∑ r ∈ (Finset.univ.erase i).erase j, ∑ l ∈ (Finset.univ.erase i).erase j,
          rankOneSignWeightMatrix M j i * rankOneSignWeightMatrix M i r *
            rankOneSignWeightMatrix M j l * rankOneSignWeightMatrix M r l) =
          ((2 * (M : ℝ)) - 2) * ((2 * (M : ℝ)) - 3) * c := fun j hj ↦ by
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      have hr_eq : ∀ r ∈ (Finset.univ.erase i).erase j,
          (∑ l ∈ (Finset.univ.erase i).erase j,
            rankOneSignWeightMatrix M j i * rankOneSignWeightMatrix M i r *
              rankOneSignWeightMatrix M j l * rankOneSignWeightMatrix M r l) =
            ((2 * (M : ℝ)) - 3) * c := fun r hr ↦ by
        rw [← Finset.add_sum_erase _ _ hr]
        have hrr : rankOneSignWeightMatrix M j i * rankOneSignWeightMatrix M i r *
            rankOneSignWeightMatrix M j r * rankOneSignWeightMatrix M r r = 0 := by simp
        rw [hrr, zero_add]
        have hri : r ≠ i := Finset.ne_of_mem_erase (Finset.mem_erase.mp hr).2
        have hl_eq : ∀ l ∈ ((Finset.univ.erase i).erase j).erase r,
            rankOneSignWeightMatrix M j i * rankOneSignWeightMatrix M i r *
              rankOneSignWeightMatrix M j l * rankOneSignWeightMatrix M r l = c := fun l hl ↦ by
          have hlr : l ≠ r := (Finset.mem_erase.mp hl).1
          have hlj : l ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
          simp only [rankOneSignWeightMatrix_apply, hji, hri.symm, hlj.symm, hlr.symm,
            ↓reduceIte, c]
          calc
            (2 * (M : ℝ))⁻¹ * balancedSignVec M j * balancedSignVec M i *
                ((2 * (M : ℝ))⁻¹ * balancedSignVec M i * balancedSignVec M r) *
                ((2 * (M : ℝ))⁻¹ * balancedSignVec M j * balancedSignVec M l) *
                ((2 * (M : ℝ))⁻¹ * balancedSignVec M r * balancedSignVec M l)
                = ((2 * (M : ℝ)) ^ 4)⁻¹ *
                    (balancedSignVec M i * balancedSignVec M i) *
                    (balancedSignVec M j * balancedSignVec M j) *
                    (balancedSignVec M r * balancedSignVec M r) *
                    (balancedSignVec M l * balancedSignVec M l) := by ring
            _ = ((2 * (M : ℝ)) ^ 4)⁻¹ := by
              rw [mul_self_balancedSignVec, mul_self_balancedSignVec,
                mul_self_balancedSignVec, mul_self_balancedSignVec]; ring
        have hcard_l : #(((Finset.univ.erase i).erase j).erase r) = 2 * M - 3 := by
          rw [Finset.card_erase_of_mem hr, Finset.card_erase_of_mem hj,
            Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          omega
        rw [Finset.sum_congr rfl hl_eq, Finset.sum_const, hcard_l, nsmul_eq_mul,
          Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
      have hcard_r : #((Finset.univ.erase i).erase j) = 2 * M - 2 := by
        rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin]; omega
      rw [Finset.sum_congr rfl hr_eq, Finset.sum_const, hcard_r, nsmul_eq_mul,
        Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
      ring
    have hcard_j : #(Finset.univ.erase i) = 2 * M - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_congr rfl hj_eq, Finset.sum_const, hcard_j, nsmul_eq_mul,
      Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring
  simp_rw [houter, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_ofNat, c]
  ring

/-- For $M_k \to \infty$, `graphFourCycleSum (rankOneSignWeightMatrix (M k))` converges to $1$. -/
theorem tendsto_graphFourCycleSum_rankOneSignWeightMatrix {M : ℕ → ℕ}
    (hM_top : Tendsto M atTop atTop) :
    Tendsto (fun k ↦ graphFourCycleSum (rankOneSignWeightMatrix (M k))) atTop (𝓝 1) := by
  have h2M : Tendsto (fun k ↦ (2 * (M k : ℝ))) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) (tendsto_natCast_atTop_atTop.comp hM_top)
  have hinv : Tendsto (fun k ↦ (2 * (M k : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp h2M
  have hfac (r : ℝ) : Tendsto (fun k ↦ 1 - r * (2 * (M k : ℝ))⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds (x := r).mul hinv)
  have hprod : Tendsto (fun k ↦
      (1 - 1 * (2 * (M k : ℝ))⁻¹) * (1 - 2 * (2 * (M k : ℝ))⁻¹) *
        (1 - 3 * (2 * (M k : ℝ))⁻¹)) atTop (𝓝 1) := by
    simpa using ((hfac 1).mul (hfac 2)).mul (hfac 3)
  refine hprod.congr' ?_
  filter_upwards [hM_top.eventually_ge_atTop 2] with k hk
  rw [graphFourCycleSum_rankOneSignWeightMatrix hk]
  have hpos : (2 * (M k : ℝ)) ≠ 0 := by positivity
  field_simp [hpos]

private lemma neg_two_le_hoeffding_rankOneSignWeightMatrix {M : ℕ} (hM : 2 ≤ M)
    (σ : Equiv.Perm (Fin (2 * M))) :
    -2 ≤ hoeffdingLinearQuadraticPermStat (2 * M) M M 0 (rankOneSignWeightMatrix M) σ := by
  let W := rankOneSignWeightMatrix M
  have hM_c : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM1 : 1 ≤ M := by omega
  let S := ∑ i ∈ graphSampleX (2 * M) M, balancedSignVec M (σ i)
  have hstat_ge : -(1 / 2 : ℝ) ≤ graphStatX M W σ := by
    have hterm : ∀ i ∈ graphSampleX (2 * M) M,
        (∑ j ∈ graphSampleX (2 * M) M, W (σ i) (σ j)) =
          ((2 * (M : ℝ)))⁻¹ * balancedSignVec M (σ i) * S - ((2 * (M : ℝ)))⁻¹ := fun i hi ↦ by
      have h1 := (Finset.add_sum_erase (graphSampleX (2 * M) M)
        (fun j ↦ W (σ i) (σ j)) hi).symm
      have h2 := (Finset.add_sum_erase (graphSampleX (2 * M) M)
        (fun j ↦ balancedSignVec M (σ j)) hi).symm
      have hdiag : W (σ i) (σ i) = 0 := by simp [W]
      have hoff : ∀ j ∈ (graphSampleX (2 * M) M).erase i,
          W (σ i) (σ j) =
            ((2 * (M : ℝ)))⁻¹ * balancedSignVec M (σ i) * balancedSignVec M (σ j) := fun j hj ↦ by
        simp only [W, rankOneSignWeightMatrix_apply,
          σ.injective.ne (Finset.ne_of_mem_erase hj).symm, ↓reduceIte]
      rw [h1, hdiag, zero_add, Finset.sum_congr rfl hoff]
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      dsimp only [S]
      rw [h2, mul_add (balancedSignVec M (σ i)), mul_self_balancedSignVec]
      ring
    have hexp : graphStatX M W σ = ((2 * (M : ℝ)))⁻¹ * S ^ 2 - (M : ℝ) * ((2 * (M : ℝ)))⁻¹ := by
      rw [graphStatX_def, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
        Finset.sum_const, card_graphSampleX (by omega : M ≤ 2 * M), nsmul_eq_mul]
      have hmul : (∑ x ∈ graphSampleX (2 * M) M,
          (2 * (M : ℝ))⁻¹ * balancedSignVec M (σ x) * S) = (2 * (M : ℝ))⁻¹ * S ^ 2 := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        dsimp only [S]; ring
      rw [hmul]
    have hhalf : (M : ℝ) * ((2 * (M : ℝ)))⁻¹ = 1 / 2 := by
      have : (M : ℝ) ≠ 0 := by linarith
      field_simp [this]
    linarith [hexp, hhalf, show 0 ≤ ((2 * (M : ℝ)))⁻¹ * S ^ 2 by positivity]
  have hmean_nonpos : graphMeanX (2 * M) M W ≤ 0 := by
    rw [graphMeanX_def, graphWeightSum1_rankOneSignWeightMatrix hM1]
    have hcoeff : 0 ≤ ((M : ℝ) * ((M : ℝ) - 1)) /
        (((2 * M : ℕ) : ℝ) * (((2 * M : ℕ) : ℝ) - 1)) := by
      push_cast
      exact div_nonneg (mul_nonneg (by linarith) (by linarith))
        (mul_nonneg (by linarith) (by linarith))
    linarith
  have hdc_ge : -(1 / 2 : ℝ) ≤ graphStatX M (graphDoubleCenteredMatrix W) σ := by
    have hsub := graphStatX_sub_graphMeanX_eq (by omega : M ≤ 2 * M)
      (isHollowMatrix_rankOneSignWeightMatrix M) σ
    rw [graphCenteredRowVec_rankOneSignWeightMatrix M] at hsub
    simp only [Pi.zero_apply, Finset.sum_const_zero, mul_zero, add_zero] at hsub
    linarith
  let c₂ : ℝ := 2 * (M : ℝ) * (M : ℝ) * ((M : ℝ) - 1) * ((M : ℝ) - 1) /
    (((2 * M : ℕ) : ℝ) * (((2 * M : ℕ) : ℝ) - 1) * (((2 * M : ℕ) : ℝ) - 2) *
      (((2 * M : ℕ) : ℝ) - 3))
  have hc₂_ge : (1 / 16 : ℝ) ≤ c₂ := by
    dsimp only [c₂]; push_cast
    rw [le_div_iff₀ (mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
      (by linarith))]
    have hquad : (1 / 8 : ℝ) * ((2 * (M : ℝ) - 1) * (2 * (M : ℝ) - 3)) ≤
        (M : ℝ) * ((M : ℝ) - 1) := by nlinarith
    have hfac : 0 ≤ 2 * (M : ℝ) * ((M : ℝ) - 1) := mul_nonneg (by linarith) (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hquad hfac
    linarith
  have hsqrt_ge : (1 / 4 : ℝ) ≤ √c₂ := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    exact Real.sqrt_le_sqrt (by norm_num; exact hc₂_ge)
  have hinv_le : (√c₂)⁻¹ ≤ 4 := by
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) hsqrt_ge
    norm_num at h; exact h
  rw [hoeffdingLinearQuadraticPermStat_zero_left]
  calc
    (-2 : ℝ) = 4 * (-(1 / 2 : ℝ)) := by norm_num
    _ ≤ (√c₂)⁻¹ * (-(1 / 2 : ℝ)) := mul_le_mul_of_nonpos_right hinv_le (by norm_num)
    _ ≤ (√c₂)⁻¹ * graphStatX M (graphDoubleCenteredMatrix W) σ :=
      mul_le_mul_of_nonneg_left hdc_ge (by positivity)

/-- **Hypothesis-sharpness counterexample (dropping four-cycle decay)**: for any
$M_k \to \infty$ (with $m_k = n_k = M_k$ and $N_k = 2 M_k$, so $m_k / N_k = 1/2$), the rank-one
sign matrices `rankOneSignWeightMatrix (M k)` satisfy symmetry, hollowness, $O(1 / N_k)$ edge
fourth-moment decay, vanishing maximum row sum, and unit asymptotic double-centered Frobenius
norm, yet have `graphFourCycleSum → 1` and fail to converge in distribution to `gaussianReal 0 1`
under standard Lean axioms. -/
theorem not_tendstoInDistribution_rankOneSignWeightMatrix
    {M : ℕ → ℕ} (hM_top : Tendsto M atTop atTop)
    [∀ k, MeasurableSpace (Equiv.Perm (Fin (2 * M k)))]
    [∀ k, MeasurableSingletonClass (Equiv.Perm (Fin (2 * M k)))] :
    ¬ TendstoInDistribution
      (fun k ↦ hoeffdingLinearQuadraticPermStat (2 * M k) (M k) (M k) 0
        (rankOneSignWeightMatrix (M k)))
      atTop (id : ℝ → ℝ)
      (fun k ↦ Equiv.Perm.uniformMeasure (Fin (2 * M k)))
      (gaussianReal 0 1) := by
  intro hconv
  let L := fun k ↦ hoeffdingLinearQuadraticPermStat (2 * M k) (M k) (M k) 0
    (rankOneSignWeightMatrix (M k))
  let μ := fun k ↦ Equiv.Perm.uniformMeasure (Fin (2 * M k))
  have hport := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hconv.tendsto
    (isOpen_Iio (a := (-2 : ℝ)))
  have hev_zero : (fun k ↦ ((μ k).map (L k)) (Set.Iio (-2 : ℝ))) =ᶠ[atTop] fun _ ↦ 0 := by
    filter_upwards [hM_top.eventually_ge_atTop 2] with k hk
    rw [Measure.map_apply Measurable.of_discrete isOpen_Iio.measurableSet]
    have hempty : L k ⁻¹' Set.Iio (-2 : ℝ) = ∅ := by
      ext σ; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_lt]
      exact neg_two_le_hoeffding_rankOneSignWeightMatrix hk σ
    rw [hempty, measure_empty]
  change ((gaussianReal 0 1).map id) (Set.Iio (-2 : ℝ)) ≤
    atTop.liminf (fun k ↦ ((μ k).map (L k)) (Set.Iio (-2 : ℝ))) at hport
  rw [Measure.map_id, Filter.liminf_congr hev_zero, Filter.liminf_const] at hport
  have hzero : gaussianReal 0 1 (Set.Iio (-2 : ℝ)) = 0 := nonpos_iff_eq_zero.mp hport
  have hvol_zero : volume (Set.Iio (-2 : ℝ)) = 0 :=
    gaussianReal_absolutelyContinuous' 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0) hzero
  simp [Real.volume_Iio] at hvol_zero

end BaseCaseAndSharpness

/-! ### 4. Combinatorial Hoeffding Permutation CLT and Single-View Asymptotic Corollaries -/

section HoeffdingAndSingleView

/-- **Combinatorial Hoeffding Linear-Plus-Quadratic Permutation Central Limit Theorem**
(Y. Zhu and H. Chen, *Bernoulli* **30** (2024), no. 1, 770–796; D. Zhou and H. Chen,
*Proc. 36th Annual Conference on Learning Theory (COLT)*, PMLR **195** (2023), 3615–3668;
H. Chen and J. H. Friedman, *J. Amer. Statist. Assoc.* **112** (2017), no. 517, 397–409;
P. de Jong, *J. Multivariate Anal.* **22** (1987), no. 1, 115–129):
as $m_k + n_k = N_k \to \infty$ with $m_k / N_k \to p \in (0, 1)$, for centered vectors
$g_k \in \mathbb{R}^{N_k}$ and symmetric hollow matrices $\mathbf{W}_k \in
\mathbb{R}^{N_k \times N_k}$ whose combined permutation variance converges to $v \ge 0$ under
bounded Frobenius norm, $O(1 / N_k)$ edge fourth-moment concentration, and vanishing Lyapunov
third-moment, maximum row-sum, two-path interaction, and four-cycle sums,
`hoeffdingLinearQuadraticPermStat` under `Equiv.Perm.uniformMeasure (Fin (N k))` converges in
distribution to `gaussianReal 0 v`. -/
theorem zhu_chen_hoeffding_permutation_clt
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {v : ℝ≥0}
    {m n N : ℕ → ℕ} (hmn : ∀ k, m k + n k = N k)
    [∀ k, MeasurableSpace (Equiv.Perm (Fin (N k)))]
    [∀ k, MeasurableSingletonClass (Equiv.Perm (Fin (N k)))]
    (hN_top : Tendsto N atTop atTop)
    (hp_lim : Tendsto (fun k ↦ (m k : ℝ) / (N k : ℝ)) atTop (𝓝 p))
    (g : (k : ℕ) → Fin (N k) → ℝ)
    (W : (k : ℕ) → Matrix (Fin (N k)) (Fin (N k)) ℝ)
    (hg_zero : ∀ k, (∑ i : Fin (N k), g k i) = 0)
    (hW_symm : ∀ k, (W k).IsSymm) (hW_hollow : ∀ k, IsHollowMatrix (W k))
    (hvar : Tendsto
      (fun k ↦ (∑ i : Fin (N k), (g k i) ^ 2) +
        graphWeightSum2 (graphDoubleCenteredMatrix (W k)) (graphDoubleCenteredMatrix (W k)))
      atTop (𝓝 (v : ℝ)))
    (hW2_bdd : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ k, graphWeightSum2 (W k) (W k) ≤ C₀)
    (hCond1 : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ k,
      graphEdgeFourthMomentSum (W k) ≤ C₁ / (N k : ℝ))
    (hCond2 : Tendsto (fun k ↦ ∑ i : Fin (N k), |g k i| ^ 3) atTop (𝓝 0))
    (hCond3 : Tendsto (fun k ↦ graphMaxAbsRowSum (W k)) atTop (𝓝 0))
    (hCond4 : Tendsto (fun k ↦ graphAbsTwoPathSum (W k) (g k)) atTop (𝓝 0))
    (hCond5 : Tendsto (fun k ↦ graphFourCycleSum (W k)) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun k ↦ hoeffdingLinearQuadraticPermStat (N k) (m k) (n k) (g k) (W k))
      atTop (id : ℝ → ℝ)
      (fun k ↦ Equiv.Perm.uniformMeasure (Fin (N k)))
      (gaussianReal 0 v) := by
  have heq : (fun k ↦ hoeffdingLinearQuadraticPermStat (N k) (m k) (n k) (g k) (W k)) =
      fun k σ ↦ (√((m k : ℝ) * (n k : ℝ) / ((N k : ℝ) * ((N k : ℝ) - 1))))⁻¹ *
        (∑ i ∈ graphSampleX (N k) (m k), g k (σ i)) +
        (√(2 * (m k : ℝ) * (n k : ℝ) * ((m k : ℝ) - 1) * ((n k : ℝ) - 1) /
          ((N k : ℝ) * ((N k : ℝ) - 1) * ((N k : ℝ) - 2) * ((N k : ℝ) - 3))))⁻¹ *
        graphStatX (m k) (graphDoubleCenteredMatrix (W k)) σ :=
    funext fun k ↦ funext fun σ ↦
      hoeffdingLinearQuadraticPermStat_def (N k) (m k) (n k) (g k) (W k) σ
  rw [heq]
  exact tendstoInDistribution_hoeffdingPermStat hp0 hp1 hmn hN_top hp_lim g W hg_zero hW_symm
    hW_hollow hvar hW2_bdd hCond1 hCond2 hCond3
    (by simpa only [graphAbsTwoPathSum_def] using hCond4) hCond5

private lemma graphWeightSum2_self_pos_of_ne_zero {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (h : M ≠ 0) : 0 < graphWeightSum2 M M := by
  by_contra! hle
  apply h
  have hsum : (∑ i : Fin N, ∑ j : Fin N, (M i j) ^ 2) = 0 :=
    le_antisymm (by simpa only [graphWeightSum2_def, sq] using hle)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hsum
  ext i j
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ ↦ sq_nonneg _)).mp (h1 i (Finset.mem_univ i)) j (Finset.mem_univ j))

private lemma graphWeightSum2_pos_of_doubleCentered_ne_zero {N : ℕ}
    {W : Matrix (Fin N) (Fin N) ℝ} (h : graphDoubleCenteredMatrix W ≠ 0) :
    0 < graphWeightSum2 W W := by
  refine graphWeightSum2_self_pos_of_ne_zero fun hW0 ↦ h ?_
  subst hW0
  simpa using graphDoubleCenteredMatrix_smul (0 : ℝ) (0 : Matrix (Fin N) (Fin N) ℝ)

private lemma graphCenteredWeight3_pos_of_ne_zero {N : ℕ}
    {W : Matrix (Fin N) (Fin N) ℝ} (h : graphCenteredRowVec W ≠ 0) :
    1 ≤ N ∧ 0 < graphCenteredWeight3 W W := by
  have hN : 1 ≤ N := by
    by_contra! h0
    have hN0 : N = 0 := by omega
    subst hN0; exact h (Subsingleton.elim _ _)
  refine ⟨hN, ?_⟩
  rw [← sum_sq_graphCenteredRowVec_eq_graphCenteredWeight3 hN W]
  by_contra! hle
  apply h
  have hsum := le_antisymm hle (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum
  ext i; exact sq_eq_zero_iff.mp (h1 i (Finset.mem_univ i))

private lemma linearIndependent_fin_one_of_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {v : V} (hv : v ≠ 0) : LinearIndependent ℝ (fun _ : Fin 1 ↦ v) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [Fin.sum_univ_one, smul_eq_zero] at hg
  exact Subsingleton.elim i 0 ▸ hg.resolve_right hv

private lemma inv_cfcSqrt_fin_one_apply {M : Matrix (Fin 1) (Fin 1) ℝ} (hM : M.PosDef) :
    ((CFC.sqrt M)⁻¹) 0 0 = (√(M 0 0))⁻¹ := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := (CFC.sqrt M)⁻¹
  have hA00 : 0 < A 0 0 := (posDef_inv_cfcSqrt hM).diag_pos
  have hS_sq : CFC.sqrt M * CFC.sqrt M = M := CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg
  have hM00 : 0 < M 0 0 := hM.diag_pos
  have hS_det : IsUnit (CFC.sqrt M).det := by
    rw [Matrix.det_fin_one, isUnit_iff_ne_zero]
    intro h0
    have hsq0 := congr_fun (congr_fun hS_sq 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_one, h0, mul_zero] at hsq0
    exact hM00.ne hsq0
  have hA_sq : A * A = M⁻¹ := by dsimp only [A]; rw [← Matrix.mul_inv_rev, hS_sq]
  have hentry : (A 0 0) ^ 2 = (M 0 0)⁻¹ := by
    have h1 := congr_fun (congr_fun hA_sq 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.inv_def, Matrix.det_fin_one,
      Matrix.adjugate_fin_one, Ring.inverse_eq_inv', Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one] at h1
    rwa [sq]
  rw [← Real.sqrt_inv, ← hentry, Real.sqrt_sq hA00.le]

private lemma inner_singleView_whitenedVec_eq_hoeffding {N m n : ℕ}
    (hmn : m + n = N) (hm : 2 ≤ m) (hn : 2 ≤ n)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW_symm : W.IsSymm) (hW_hollow : IsHollowMatrix W)
    (hdc : graphDoubleCenteredMatrix W ≠ 0) (hrow : graphCenteredRowVec W ≠ 0)
    (t : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (σ : Equiv.Perm (Fin N)) :
    ⟪multiViewWhitenedVec N m n (fun _ : Fin 1 ↦ W) σ, t⟫ =
      hoeffdingLinearQuadraticPermStat N m n
        ((t (Sum.inr 0) / √(graphCenteredWeight3 W W)) • graphCenteredRowVec W)
        ((t (Sum.inl 0) /
            √(graphWeightSum2 (graphDoubleCenteredMatrix W) (graphDoubleCenteredMatrix W))) • W)
        σ := by
  have hN4 : 4 ≤ N := by omega
  have hPosW : (multiViewCovW N m n (fun _ : Fin 1 ↦ W)).PosDef :=
    (posDef_multiViewCovW_iff_linearIndependent hmn hm hn (fun _ ↦ hW_symm)
      (fun _ ↦ hW_hollow)).mpr (linearIndependent_fin_one_of_ne_zero hdc)
  have hPosDiff : (multiViewCovDiff N m n (fun _ : Fin 1 ↦ W)).PosDef :=
    (posDef_multiViewCovDiff_iff_linearIndependent hmn (by omega) (by omega) _).mpr
      (linearIndependent_fin_one_of_ne_zero hrow)
  have hcovW_eq : (multiViewCovW N m n (fun _ : Fin 1 ↦ W)) 0 0 =
      (2 * (m : ℝ) * (n : ℝ) * ((m : ℝ) - 1) * ((n : ℝ) - 1) /
        ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3))) *
        graphWeightSum2 (graphDoubleCenteredMatrix W) (graphDoubleCenteredMatrix W) := by
    rw [multiViewCovW_apply, graphCovWW_self_eq_mul_sum_sq (by omega) m n hW_symm hW_hollow,
      graphWeightSum2_def]; simp only [sq]
  have hcovDiff_eq : (multiViewCovDiff N m n (fun _ : Fin 1 ↦ W)) 0 0 =
      4 * ((m : ℝ) * (n : ℝ) / ((N : ℝ) * ((N : ℝ) - 1))) * graphCenteredWeight3 W W := by
    rw [multiViewCovDiff_apply, graphCovDiff_def]; ring
  have hc₁_nn : 0 ≤ (m : ℝ) * (n : ℝ) / ((N : ℝ) * ((N : ℝ) - 1)) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
    exact div_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
  have hc₂_nn : 0 ≤ 2 * (m : ℝ) * (n : ℝ) * ((m : ℝ) - 1) * ((n : ℝ) - 1) /
      ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3)) := by
    have hm_c : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hn_c : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hN_c : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
    exact div_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
        (by linarith))
      (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
        (by linarith))
  have hw0 : (multiViewWhitenedW N m n (fun _ : Fin 1 ↦ W) σ) 0 =
      (√(2 * (m : ℝ) * (n : ℝ) * ((m : ℝ) - 1) * ((n : ℝ) - 1) /
        ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3))))⁻¹ *
        (√(graphWeightSum2 (graphDoubleCenteredMatrix W) (graphDoubleCenteredMatrix W)))⁻¹ *
        graphStatX m (graphDoubleCenteredMatrix W) σ := by
    simp only [multiViewWhitenedW_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_one, inv_cfcSqrt_fin_one_apply hPosW, hcovW_eq,
      multiViewCenteredW_apply, graphStatW_sub_graphMeanW_eq hmn (by omega) hW_symm hW_hollow σ]
    rw [Real.sqrt_mul hc₂_nn, mul_inv, mul_assoc]
  have hd0 : (multiViewWhitenedDiff N m n (fun _ : Fin 1 ↦ W) σ) 0 =
      (√((m : ℝ) * (n : ℝ) / ((N : ℝ) * ((N : ℝ) - 1))))⁻¹ *
        (√(graphCenteredWeight3 W W))⁻¹ *
        (∑ i ∈ graphSampleX N m, graphCenteredRowVec W (σ i)) := by
    simp only [multiViewWhitenedDiff_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_one, inv_cfcSqrt_fin_one_apply hPosDiff,
      hcovDiff_eq, multiViewCenteredDiff_apply,
      graphStatDiff_sub_graphMeanDiff_eq hmn (by omega) hW_symm hW_hollow σ]
    have hs4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), hs4, mul_inv, mul_inv]
    ring
  have hquad_smul (a : ℝ) :
      graphStatX m (graphDoubleCenteredMatrix (a • W)) σ =
        a * graphStatX m (graphDoubleCenteredMatrix W) σ := by
    rw [graphDoubleCenteredMatrix_smul, graphStatX_def, graphStatX_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.smul_apply, smul_eq_mul]
  have hlin_smul (b : ℝ) :
      (∑ i ∈ graphSampleX N m, (b • graphCenteredRowVec W) (σ i)) =
        b * ∑ i ∈ graphSampleX N m, graphCenteredRowVec W (σ i) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ rfl
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type,
    Fin.sum_univ_one, multiViewWhitenedVec_def, Sum.elim_inl, Sum.elim_inr,
    hoeffdingLinearQuadraticPermStat_def, hquad_smul, hlin_smul]
  rw [hw0, hd0]; ring

private lemma exists_pos_upper_bound_of_tendsto {u : ℕ → ℝ} {L : ℝ}
    (hu : Tendsto u atTop (𝓝 L)) : ∃ C : ℝ, 0 < C ∧ ∀ k, u k ≤ C := by
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hu 1 zero_lt_one
  let B : ℝ := ((Finset.range K).sup fun j ↦ ‖u j‖₊ : ℝ≥0)
  refine ⟨max 1 (max (|L| + 1) B), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun k ↦ ?_⟩
  by_cases hk : k < K
  · have hle_B : |u k| ≤ B := by
      exact_mod_cast Finset.le_sup (f := fun j ↦ ‖u j‖₊) (Finset.mem_range.mpr hk)
    exact (le_abs_self (u k)).trans (hle_B.trans ((le_max_right _ _).trans (le_max_right _ _)))
  · have hdist : |u k - L| < 1 := by simpa [Real.dist_eq] using hK k (not_lt.mp hk)
    exact (by linarith [abs_lt.mp hdist, le_abs_self L] : u k ≤ |L| + 1).trans
      ((le_max_left _ _).trans (le_max_right _ _))

/-- **Single-view ($S = 1$) bivariate Gaussian permutation limit** (Chen and Friedman 2017,
*J. Amer. Statist. Assoc.* **112**, 397–409): under scale-invariant single-view fourth-moment,
Lyapunov third-moment, degree, two-path, and four-cycle regularity hypotheses,
`multiViewWhitenedVec` ($S = 1$) converges in distribution to the standard bivariate normal law
`multivariateGaussian 0 1`. -/
theorem tendsto_singleView_whitenedVec_multivariateGaussian
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {m n N : ℕ → ℕ} (hmn : ∀ k, m k + n k = N k)
    [∀ k, MeasurableSpace (Equiv.Perm (Fin (N k)))]
    [∀ k, MeasurableSingletonClass (Equiv.Perm (Fin (N k)))]
    (hN_top : Tendsto N atTop atTop)
    (hp_lim : Tendsto (fun k ↦ (m k : ℝ) / (N k : ℝ)) atTop (𝓝 p))
    (W : (k : ℕ) → Matrix (Fin (N k)) (Fin (N k)) ℝ)
    (hW_symm : ∀ k, (W k).IsSymm) (hW_hollow : ∀ k, IsHollowMatrix (W k))
    (hW_dc_ne : ∀ k, graphDoubleCenteredMatrix (W k) ≠ 0)
    (hW_row_ne : ∀ k, graphCenteredRowVec (W k) ≠ 0)
    (hCond1 : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ k,
      graphEdgeFourthMomentSum (W k) ≤ C₁ * (graphWeightSum2 (W k) (W k)) ^ 2 / (N k : ℝ))
    (hCond2 : Tendsto (fun k ↦ graphLyapunovThirdMomentRatio (W k)) atTop (𝓝 0))
    (hCond3 : Tendsto (fun k ↦ graphMaxDegreeRatio (W k)) atTop (𝓝 0))
    (hCond4 : Tendsto (fun k ↦
      graphAbsTwoPathSum (W k) (graphCenteredRowVec (W k)) /
        (graphWeightSum2 (W k) (W k) * graphCenteredWeight3 (W k) (W k))) atTop (𝓝 0))
    (hCond5 : Tendsto (fun k ↦
      graphFourCycleSum (W k) / (graphWeightSum2 (W k) (W k)) ^ 2) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun k ↦ multiViewWhitenedVec (N k) (m k) (n k) (fun _ : Fin 1 ↦ W k))
      atTop (id : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
      (fun k ↦ Equiv.Perm.uniformMeasure (Fin (N k)))
      (multivariateGaussian 0 (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) := by
  have hW2_pos : ∀ k, 0 < graphWeightSum2 (W k) (W k) :=
    fun k ↦ graphWeightSum2_pos_of_doubleCentered_ne_zero (hW_dc_ne k)
  have hdc_pos : ∀ k, 0 < graphWeightSum2 (graphDoubleCenteredMatrix (W k))
      (graphDoubleCenteredMatrix (W k)) :=
    fun k ↦ graphWeightSum2_self_pos_of_ne_zero (hW_dc_ne k)
  have h3_info : ∀ k, 1 ≤ N k ∧ 0 < graphCenteredWeight3 (W k) (W k) :=
    fun k ↦ graphCenteredWeight3_pos_of_ne_zero (hW_row_ne k)
  let r : ℕ → ℝ := fun k ↦
    graphWeightSum2 (graphDoubleCenteredMatrix (W k)) (graphDoubleCenteredMatrix (W k)) /
      graphWeightSum2 (W k) (W k)
  have hr_lim : Tendsto r atTop (𝓝 1) :=
    tendsto_graphWeightSum2_graphDoubleCenteredMatrix_div_of_tendsto_graphMaxDegreeRatio
      hN_top hW_symm hW_hollow hW2_pos hCond3
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
    ((eventually_two_le_samples hp0 hp1 hmn hN_top hp_lim).and
      (hr_lim.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))))
  have hsmul_w2 {N' : ℕ} (a : ℝ) (M : Matrix (Fin N') (Fin N') ℝ) :
      graphWeightSum2 (a • M) (a • M) = a ^ 2 * graphWeightSum2 M M := by
    rw [graphWeightSum2_def, graphWeightSum2_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.smul_apply, smul_eq_mul]; ring
  refine tendstoInDistribution_multivariateGaussian_zero_one_of_inner
    (fun k ↦ Equiv.Perm.uniformMeasure (Fin (N k)))
    (fun _ ↦ Measurable.of_discrete.aemeasurable) fun t ↦ ?_
  let tw : ℝ := t (Sum.inl 0)
  let td : ℝ := t (Sum.inr 0)
  let g_aux : (k : ℕ) → Fin (N k) → ℝ := fun k ↦
    if k < K₀ then 0 else (td / √(graphCenteredWeight3 (W k) (W k))) • graphCenteredRowVec (W k)
  let W_aux : (k : ℕ) → Matrix (Fin (N k)) (Fin (N k)) ℝ := fun k ↦
    if k < K₀ then 0
    else (tw / √(graphWeightSum2 (graphDoubleCenteredMatrix (W k))
      (graphDoubleCenteredMatrix (W k)))) • W k
  have hnorm_t : td ^ 2 + tw ^ 2 = ‖t‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Fintype.sum_sum_type, Fin.sum_univ_one, tw, td]; ring
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := hCond1
  have hclt := zhu_chen_hoeffding_permutation_clt hp0 hp1 (v := ‖t‖₊ ^ 2)
    hmn hN_top hp_lim g_aux W_aux
    (fun k ↦ by
      dsimp only [g_aux]; split_ifs
      · simp
      · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
          sum_graphCenteredRowVec_eq_zero (h3_info k).1 (W k), mul_zero])
    (fun k ↦ by dsimp only [W_aux]; split_ifs; exacts [Matrix.isSymm_zero, (hW_symm k).smul _])
    (fun k ↦ by
      dsimp only [W_aux]; split_ifs
      · exact fun _ ↦ rfl
      · intro i; simp [(hW_hollow k).apply_self i])
    (by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop K₀] with k hk
      have hnot : ¬ k < K₀ := not_lt.mpr hk
      have hlin_sq : (∑ i : Fin (N k), (g_aux k i) ^ 2) = td ^ 2 := by
        simp only [g_aux, hnot, ↓reduceIte, Pi.smul_apply, smul_eq_mul, mul_pow,
          ← Finset.mul_sum, sum_sq_graphCenteredRowVec_eq_graphCenteredWeight3 (h3_info k).1,
          div_pow, Real.sq_sqrt (h3_info k).2.le, div_mul_cancel₀ _ (h3_info k).2.ne']
      have hquad_sq : graphWeightSum2 (graphDoubleCenteredMatrix (W_aux k))
          (graphDoubleCenteredMatrix (W_aux k)) = tw ^ 2 := by
        simp only [W_aux, hnot, ↓reduceIte, graphDoubleCenteredMatrix_smul, hsmul_w2,
          div_pow, Real.sq_sqrt (hdc_pos k).le, div_mul_cancel₀ _ (hdc_pos k).ne']
      rw [hlin_sq, hquad_sq, hnorm_t]
      simp only [NNReal.coe_pow, coe_nnNorm])
    (by
      have h1 : Tendsto (fun k ↦ tw ^ 2 / r k) atTop (𝓝 (tw ^ 2)) := by
        have hdiv := Tendsto.div (tendsto_const_nhds (x := tw ^ 2)) hr_lim one_ne_zero
        rw [div_one] at hdiv
        exact hdiv.congr fun _ ↦ rfl
      refine exists_pos_upper_bound_of_tendsto (h1.congr' ?_)
      filter_upwards [eventually_ge_atTop K₀] with k hk
      simp only [W_aux, not_lt.mpr hk, ↓reduceIte, hsmul_w2, div_pow,
        Real.sq_sqrt (hdc_pos k).le, r]
      field_simp [(hdc_pos k).ne', (hW2_pos k).ne'])
    (⟨max 1 (4 * tw ^ 4 * C₁), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun k ↦ by
      dsimp only [W_aux]; split_ifs with hk
      · rw [graphEdgeFourthMomentSum_def]
        simp only [Matrix.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          Finset.sum_const_zero]
        exact div_nonneg (le_trans zero_le_one (le_max_left _ _)) (Nat.cast_nonneg _)
      · have hr_ge : (1 / 2 : ℝ) ≤ r k := (hK₀ k (not_lt.mp hk)).2
        rw [graphEdgeFourthMomentSum_smul, div_pow,
          show √(graphWeightSum2 (graphDoubleCenteredMatrix (W k))
            (graphDoubleCenteredMatrix (W k))) ^ 4 =
            (graphWeightSum2 (graphDoubleCenteredMatrix (W k))
              (graphDoubleCenteredMatrix (W k))) ^ 2 by
            calc _ = (√_ ^ 2) ^ 2 := by ring
            _ = _ := by rw [Real.sq_sqrt (hdc_pos k).le]]
        refine (mul_le_mul_of_nonneg_left (hC₁ k) (by positivity)).trans ?_
        have hrr : tw ^ 4 / (graphWeightSum2 (graphDoubleCenteredMatrix (W k))
            (graphDoubleCenteredMatrix (W k))) ^ 2 *
            (C₁ * (graphWeightSum2 (W k) (W k)) ^ 2 / (N k : ℝ)) =
            (tw ^ 4 / (r k) ^ 2 * C₁) / (N k : ℝ) := by
          dsimp only [r]; field_simp [(hdc_pos k).ne', (hW2_pos k).ne']
        rw [hrr]
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        have hinv_r2 : ((r k) ^ 2)⁻¹ ≤ 4 := by
          have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4)
            (by nlinarith : (1 / 4 : ℝ) ≤ r k ^ 2)
          norm_num at h; exact h
        have hle4 : tw ^ 4 / (r k) ^ 2 * C₁ ≤ 4 * tw ^ 4 * C₁ := by
          rw [div_eq_mul_inv]
          calc
            tw ^ 4 * ((r k) ^ 2)⁻¹ * C₁ ≤ tw ^ 4 * 4 * C₁ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hinv_r2 (by positivity)) hC₁_pos.le
            _ = 4 * tw ^ 4 * C₁ := by ring
        exact hle4.trans (le_max_right _ _)⟩)
    (by
      have h2 : Tendsto (fun k ↦ |td| ^ 3 * graphLyapunovThirdMomentRatio (W k))
          atTop (𝓝 0) := by simpa using tendsto_const_nhds (x := |td| ^ 3).mul hCond2
      refine h2.congr' ?_
      filter_upwards [eventually_ge_atTop K₀] with k hk
      have hrpow : (graphCenteredWeight3 (W k) (W k)) ^ ((3 : ℝ) / 2) =
          (√(graphCenteredWeight3 (W k) (W k))) ^ 3 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (h3_info k).2.le]; norm_num
      simp only [g_aux, not_lt.mpr hk, ↓reduceIte, Pi.smul_apply, smul_eq_mul, abs_mul, mul_pow,
        ← Finset.mul_sum, ← graphLyapunovThirdMomentSum_def, graphLyapunovThirdMomentRatio_def,
        hrpow, abs_div, abs_of_pos (Real.sqrt_pos.mpr (h3_info k).2), div_pow]
      field_simp [(Real.sqrt_pos.mpr (h3_info k).2).ne'])
    (by
      have hsqrt_r : Tendsto (fun k ↦ √(r k)) atTop (𝓝 1) := by
        simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp hr_lim
      have h3 : Tendsto (fun k ↦ (|tw| / √(r k)) * graphMaxDegreeRatio (W k)) atTop (𝓝 0) := by
        simpa [Pi.div_apply] using
          (Tendsto.div (tendsto_const_nhds (x := |tw|)) hsqrt_r one_ne_zero).mul hCond3
      refine h3.congr' ?_
      filter_upwards [eventually_ge_atTop K₀] with k hk
      simp only [W_aux, not_lt.mpr hk, ↓reduceIte, graphMaxAbsRowSum_smul, abs_div,
        abs_of_pos (Real.sqrt_pos.mpr (hdc_pos k)), graphMaxDegreeRatio_def, r,
        Real.sqrt_div (hdc_pos k).le]
      field_simp [(Real.sqrt_pos.mpr (hdc_pos k)).ne', (Real.sqrt_pos.mpr (hW2_pos k)).ne'])
    (by
      have h4 : Tendsto (fun k ↦ (tw ^ 2 * td ^ 2 / r k) *
          (graphAbsTwoPathSum (W k) (graphCenteredRowVec (W k)) /
            (graphWeightSum2 (W k) (W k) * graphCenteredWeight3 (W k) (W k))))
          atTop (𝓝 0) := by
        simpa [Pi.div_apply] using
          (Tendsto.div (tendsto_const_nhds (x := tw ^ 2 * td ^ 2)) hr_lim one_ne_zero).mul hCond4
      refine h4.congr' ?_
      filter_upwards [eventually_ge_atTop K₀] with k hk
      simp only [W_aux, g_aux, not_lt.mpr hk, ↓reduceIte, graphAbsTwoPathSum_smul, div_pow,
        Real.sq_sqrt (hdc_pos k).le, Real.sq_sqrt (h3_info k).2.le, r]
      field_simp [(hdc_pos k).ne', (hW2_pos k).ne', (h3_info k).2.ne'])
    (by
      have h5 : Tendsto (fun k ↦ (tw ^ 4 / (r k) ^ 2) *
          (graphFourCycleSum (W k) / (graphWeightSum2 (W k) (W k)) ^ 2)) atTop (𝓝 0) := by
        simpa [Pi.div_apply] using (Tendsto.div (tendsto_const_nhds (x := tw ^ 4)) (hr_lim.pow 2)
          (pow_ne_zero 2 one_ne_zero)).mul hCond5
      refine h5.congr' ?_
      filter_upwards [eventually_ge_atTop K₀] with k hk
      have hnot : ¬ k < K₀ := not_lt.mpr hk
      rw [show W_aux k = (tw / √(graphWeightSum2 (graphDoubleCenteredMatrix (W k))
        (graphDoubleCenteredMatrix (W k)))) • W k by simp [W_aux, hnot],
        graphFourCycleSum_smul, div_pow tw _ 4,
        show √(graphWeightSum2 (graphDoubleCenteredMatrix (W k))
          (graphDoubleCenteredMatrix (W k))) ^ 4 =
          (graphWeightSum2 (graphDoubleCenteredMatrix (W k))
            (graphDoubleCenteredMatrix (W k))) ^ 2 by
          calc _ = (√_ ^ 2) ^ 2 := by ring
          _ = _ := by rw [Real.sq_sqrt (hdc_pos k).le]]
      dsimp only [r]; field_simp [(hdc_pos k).ne', (hW2_pos k).ne'])
  refine ⟨fun _ ↦ Measurable.of_discrete.aemeasurable, aemeasurable_id, hclt.tendsto.congr' ?_⟩
  filter_upwards [eventually_ge_atTop K₀] with k hk
  obtain ⟨⟨hmk, hnk⟩, _⟩ := hK₀ k hk
  refine Subtype.ext (Measure.map_congr (Eventually.of_forall fun σ ↦ ?_))
  simpa only [g_aux, W_aux, not_lt.mpr hk, ↓reduceIte, tw, td] using
    (inner_singleView_whitenedVec_eq_hoeffding (hmn k) hmk hnk (hW_symm k) (hW_hollow k)
      (hW_dc_ne k) (hW_row_ne k) t σ).symm

/-- **Single-view ($S = 1$) $\chi^2_2$ permutation limit** (Chen and Friedman 2017,
*J. Amer. Statist. Assoc.* **112**, 397–409): under scale-invariant single-view fourth-moment,
Lyapunov third-moment, degree, two-path, and four-cycle regularity hypotheses,
`multiViewTestStat` ($S = 1$) converges in distribution under
`Equiv.Perm.uniformMeasure (Fin (N k))` to `chiSquaredMeasure 2`. -/
theorem tendsto_singleView_testStat_chiSquared_two
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {m n N : ℕ → ℕ} (hmn : ∀ k, m k + n k = N k)
    [∀ k, MeasurableSpace (Equiv.Perm (Fin (N k)))]
    [∀ k, MeasurableSingletonClass (Equiv.Perm (Fin (N k)))]
    (hN_top : Tendsto N atTop atTop)
    (hp_lim : Tendsto (fun k ↦ (m k : ℝ) / (N k : ℝ)) atTop (𝓝 p))
    (W : (k : ℕ) → Matrix (Fin (N k)) (Fin (N k)) ℝ)
    (hW_symm : ∀ k, (W k).IsSymm) (hW_hollow : ∀ k, IsHollowMatrix (W k))
    (hW_dc_ne : ∀ k, graphDoubleCenteredMatrix (W k) ≠ 0)
    (hW_row_ne : ∀ k, graphCenteredRowVec (W k) ≠ 0)
    (hCond1 : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ k,
      graphEdgeFourthMomentSum (W k) ≤ C₁ * (graphWeightSum2 (W k) (W k)) ^ 2 / (N k : ℝ))
    (hCond2 : Tendsto (fun k ↦ graphLyapunovThirdMomentRatio (W k)) atTop (𝓝 0))
    (hCond3 : Tendsto (fun k ↦ graphMaxDegreeRatio (W k)) atTop (𝓝 0))
    (hCond4 : Tendsto (fun k ↦
      graphAbsTwoPathSum (W k) (graphCenteredRowVec (W k)) /
        (graphWeightSum2 (W k) (W k) * graphCenteredWeight3 (W k) (W k))) atTop (𝓝 0))
    (hCond5 : Tendsto (fun k ↦
      graphFourCycleSum (W k) / (graphWeightSum2 (W k) (W k)) ^ 2) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun k ↦ multiViewTestStat (N k) (m k) (n k) (fun _ : Fin 1 ↦ W k))
      atTop (id : ℝ → ℝ)
      (fun k ↦ Equiv.Perm.uniformMeasure (Fin (N k)))
      (chiSquaredMeasure 2) := by
  have hvec := tendsto_singleView_whitenedVec_multivariateGaussian hp0 hp1 hmn hN_top hp_lim W
    hW_symm hW_hollow hW_dc_ne hW_row_ne hCond1 hCond2 hCond3 hCond4 hCond5
  have hnorm_sq := hvec.continuous_comp (g := fun z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ ‖z‖ ^ 2)
    (continuous_norm.pow 2)
  have hlaw : (multivariateGaussian 0
      (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)).map
      ((fun z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ ‖z‖ ^ 2) ∘ id) =
      (chiSquaredMeasure 2).map id := by
    simpa [Function.comp_id, Measure.map_id] using map_norm_sq_multivariateGaussian_one 1
  have hchi := (tendstoInDistribution_congr_target_law
    ((continuous_norm.pow 2).measurable.aemeasurable) aemeasurable_id hlaw).mp hnorm_sq
  refine ⟨fun _ ↦ Measurable.of_discrete.aemeasurable, aemeasurable_id, hchi.tendsto.congr' ?_⟩
  filter_upwards [eventually_two_le_samples hp0 hp1 hmn hN_top hp_lim] with k ⟨hmk, hnk⟩
  have hmnk := hmn k
  have hPosW : (multiViewCovW (N k) (m k) (n k) (fun _ : Fin 1 ↦ W k)).PosDef :=
    (posDef_multiViewCovW_iff_linearIndependent hmnk hmk hnk (fun _ ↦ hW_symm k)
      (fun _ ↦ hW_hollow k)).mpr (linearIndependent_fin_one_of_ne_zero (hW_dc_ne k))
  have hPosDiff : (multiViewCovDiff (N k) (m k) (n k) (fun _ : Fin 1 ↦ W k)).PosDef :=
    (posDef_multiViewCovDiff_iff_linearIndependent hmnk (by omega) (by omega) _).mpr
      (linearIndependent_fin_one_of_ne_zero (hW_row_ne k))
  refine Subtype.ext (Measure.map_congr (Eventually.of_forall fun σ ↦ ?_))
  exact norm_sq_multiViewWhitenedVec_eq_multiViewTestStat hmnk (by omega) hPosW hPosDiff σ

end HoeffdingAndSingleView

end ProbabilityTheory

end
