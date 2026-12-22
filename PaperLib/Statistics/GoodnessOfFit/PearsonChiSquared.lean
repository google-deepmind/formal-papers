module

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Categorical.Basic
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Multinomial.Basic

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.Probability.Distributions.Multinomial.Sampling

/-!
# Pearson's Chi-Squared Goodness-of-Fit Statistic and Asymptotic Chi-Squared Theorem
This module defines Pearson's chi-squared goodness-of-fit statistic
`Statistics.pearsonChiSquaredStat` on an arbitrary finite category type `ι`, establishes its basic
finite-sample algebraic properties and exact bridge to `InformationTheory.chiSqDiv` via the
empirical categorical measure, develops the reduced multinomial covariance matrix and its
Sherman–Morrison precision inverse (identifying Pearson's statistic with the reduced Mahalanobis
quadratic form), proves Pearson's classical chi-squared limit theorem, and establishes exact
second-order U-statistic moments and the Balakrishnan–Wasserman finite-sample tail bound for
weighted multinomial chi-squared contrasts under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Goodness-of-fit statistic and `χ²`-divergence bridge**:
   `Statistics.pearsonChiSquaredStat`, nonnegativity, zero and strict positivity criteria, bijection
   invariance, the expanded ratio-sum minus sample-size identity, multiplicative scaling, degenerate
   one-category vanishing, measurability, and the exact identity
   `n * (chiSqDiv μ_hat (categoricalMeasure p)).toReal = pearsonChiSquaredStat n N p`.
2. **Reduced multinomial covariance and precision matrices**:
   For a strictly positive probability vector `p : Convexity.StdSimplex ℝ≥0 ι` and a dropped
   reference category `i₀ : ι`, the reduced covariance `Statistics.reducedMultinomialCov p i₀`
   on `{i : ι // i ≠ i₀}` and explicit Sherman–Morrison precision matrix
   `Statistics.reducedMultinomialPrecision p i₀` satisfy `Σ_κ * B_κ = 1`, `B_κ * Σ_κ = 1`,
   `B_κ.PosDef`, `Σ_κ⁻¹ = B_κ`, `Σ_κ.PosDef`, and exact equivalence between
   `ProbabilityTheory.mahalanobisForm (reducedMultinomialCov p i₀)` on centered normalized cell
   counts and `Statistics.pearsonChiSquaredStat`.
3. **Pearson's chi-squared asymptotic theorems**:
   `Statistics.tendstoInDistribution_pearsonChiSquaredStat_multinomialMeasure` (canonical
   multinomial convergence to `TauCeti.Probability.chiSquaredMeasure (|ι| - 1)`),
   `Statistics.tendstoInDistribution_pearsonChiSquaredStat` (general varying-space `HasLaw` form),
   and `Statistics.tendstoInDistribution_pearsonChiSquaredStat_iid`
   (i.i.d. categorical sequence form), covering both `|ι| = 1` (point mass at `0`) and `|ι| > 1`
   via the multivariate central limit theorem and continuous mapping of the reduced Mahalanobis
   form.
4. **Weighted chi-squared contrast moments and Balakrishnan–Wasserman tail bound**:
   `Statistics.integral_weightedChiSquaredContrast_eq`,
   `Statistics.integral_weightedChiSquaredContrast_sq_eq`,
   `Statistics.integral_weightedChiSquaredContrast_sq_le`, and
   `Statistics.balakrishnanWasserman_weighted_chiSquared_le`.

## References

* Xinchun Yu, Shuangqing Wei, Xiao-Ping Zhang, *Bounds on f-Divergences between Distributions
  within Generalized Quasi-$\varepsilon$-Neighborhood*, arXiv:2406.00939 (2024) (source licensed
  under CC BY 4.0). -/

public section

noncomputable section

open Convexity Filter InformationTheory MeasureTheory ProbabilityTheory Real TauCeti.Probability
  WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Statistics

/-! ### 1. Pearson's Chi-Squared Statistic and Empirical Chi-Squared Divergence Bridge -/

section GoodnessOfFitStat

variable {ι : Type*} [Fintype ι]

/-- **Pearson's chi-squared goodness-of-fit statistic**
$\sum_{i \in \iota} \frac{(N_i - n p_i)^2}{n p_i}$ for observed cell counts `N : ι → ℕ`,
total sample size `n : ℕ`, and null cell probabilities `p : ι → ℝ`. When `n = 0` or `p i = 0`,
totalized real division evaluates the corresponding summands to `0`. -/
@[expose]
def pearsonChiSquaredStat (n : ℕ) (N : ι → ℕ) (p : ι → ℝ) : ℝ :=
  ∑ i, ((N i : ℝ) - (n : ℝ) * p i) ^ 2 / ((n : ℝ) * p i)

/-- Definitional unfolding of `Statistics.pearsonChiSquaredStat`. -/
theorem pearsonChiSquaredStat_def (n : ℕ) (N : ι → ℕ) (p : ι → ℝ) :
    pearsonChiSquaredStat n N p = ∑ i, ((N i : ℝ) - (n : ℝ) * p i) ^ 2 / ((n : ℝ) * p i) := rfl

/-- With zero trials (`n = 0`), `Statistics.pearsonChiSquaredStat` equals `0` by totalized
division. -/
@[simp, grind =]
theorem pearsonChiSquaredStat_zero_trials (N : ι → ℕ) (p : ι → ℝ) :
    pearsonChiSquaredStat 0 N p = 0 := by
  simp [pearsonChiSquaredStat_def]

/-- Nonnegativity of `Statistics.pearsonChiSquaredStat` whenever all cell weights satisfy
`0 ≤ p i`. -/
theorem pearsonChiSquaredStat_nonneg {n : ℕ} {N : ι → ℕ} {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) :
    0 ≤ pearsonChiSquaredStat n N p :=
  Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg n) (hp i))

/-- For `n ≠ 0` and strictly positive cell weights `∀ i, 0 < p i`,
`Statistics.pearsonChiSquaredStat n N p = 0` holds if and only if every observed count `N i`
equals its expected count `(n : ℝ) * p i`. -/
theorem pearsonChiSquaredStat_eq_zero_iff {n : ℕ} {N : ι → ℕ} {p : ι → ℝ}
    (hn : n ≠ 0) (hp : ∀ i, 0 < p i) :
    pearsonChiSquaredStat n N p = 0 ↔ ∀ i, (N i : ℝ) = (n : ℝ) * p i := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [pearsonChiSquaredStat_def, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    div_nonneg (sq_nonneg _) (mul_pos hn_pos (hp i)).le]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ by rw [h i, sub_self, zero_pow two_ne_zero, zero_div]⟩
  have hden : (n : ℝ) * p i ≠ 0 := (mul_pos hn_pos (hp i)).ne'
  have hsq := h i (Finset.mem_univ i)
  rw [div_eq_zero_iff, or_iff_left hden] at hsq
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- For `n ≠ 0` and strictly positive cell weights `∀ i, 0 < p i`,
`0 < Statistics.pearsonChiSquaredStat n N p` holds if and only if some cell deviates from its
expected count `(n : ℝ) * p i`. -/
theorem pearsonChiSquaredStat_pos_iff {n : ℕ} {N : ι → ℕ} {p : ι → ℝ}
    (hn : n ≠ 0) (hp : ∀ i, 0 < p i) :
    0 < pearsonChiSquaredStat n N p ↔ ∃ i, (N i : ℝ) ≠ (n : ℝ) * p i := by
  rw [lt_iff_le_and_ne, and_iff_right (pearsonChiSquaredStat_nonneg fun i ↦ (hp i).le), ne_comm,
    ne_eq, pearsonChiSquaredStat_eq_zero_iff hn hp, not_forall]

/-- Bijection invariance of `Statistics.pearsonChiSquaredStat` under reindexing categories along an
equivalence `e : ι' ≃ ι`. -/
theorem pearsonChiSquaredStat_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι)
    (n : ℕ) (N : ι → ℕ) (p : ι → ℝ) :
    pearsonChiSquaredStat n (N ∘ e) (p ∘ e) = pearsonChiSquaredStat n N p := by
  simpa only [pearsonChiSquaredStat_def, Function.comp_apply] using
    e.sum_comp fun i ↦ ((N i : ℝ) - (n : ℝ) * p i) ^ 2 / ((n : ℝ) * p i)

/-- Classical expanded form of Pearson's chi-squared statistic: when `n ≠ 0`, `∑ i, N i = n`,
`∑ i, p i = 1`, and `∀ i, p i ≠ 0`,
`pearsonChiSquaredStat n N p = (∑ i, (N i : ℝ) ^ 2 / ((n : ℝ) * p i)) - n`. -/
theorem pearsonChiSquaredStat_eq_sum_div_sub {n : ℕ} {N : ι → ℕ} {p : ι → ℝ}
    (hn : n ≠ 0) (hN : ∑ i, N i = n) (hp_sum : ∑ i, p i = 1) (hp_ne : ∀ i, p i ≠ 0) :
    pearsonChiSquaredStat n N p = (∑ i, (N i : ℝ) ^ 2 / ((n : ℝ) * p i)) - (n : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hN_real : ∑ i, (N i : ℝ) = (n : ℝ) := by exact_mod_cast hN
  rw [pearsonChiSquaredStat_def]
  have hterm (i : ι) : ((N i : ℝ) - (n : ℝ) * p i) ^ 2 / ((n : ℝ) * p i) =
      (N i : ℝ) ^ 2 / ((n : ℝ) * p i) - 2 * (N i : ℝ) + (n : ℝ) * p i := by
    have hpi : p i ≠ 0 := hp_ne i
    field_simp [hn_ne, hpi]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hN_real,
    hp_sum]
  ring

/-- Scaling both the total sample size `n` and every cell count `N i` by a positive factor `c : ℕ`
scales `Statistics.pearsonChiSquaredStat` by `c`. -/
theorem pearsonChiSquaredStat_mul {c n : ℕ} (hc : c ≠ 0) (N : ι → ℕ) (p : ι → ℝ) :
    pearsonChiSquaredStat (c * n) (fun i ↦ c * N i) p = (c : ℝ) * pearsonChiSquaredStat n N p := by
  have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc
  simp only [pearsonChiSquaredStat_def, Nat.cast_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hnp : (n : ℝ) * p i = 0
  · simp [hnp, mul_assoc]
  · field_simp [hc_ne, hnp]

/-- On a single-category index type (`[Subsingleton ι]`), any count vector summing to `n` and
probability vector `p : StdSimplex ℝ≥0 ι` make `Statistics.pearsonChiSquaredStat` vanish. -/
theorem pearsonChiSquaredStat_eq_zero_of_subsingleton [Subsingleton ι]
    {n : ℕ} {N : ι → ℕ} {p : StdSimplex ℝ≥0 ι} (hN : ∑ i, N i = n) :
    pearsonChiSquaredStat n N (fun i ↦ p.weights i) = 0 := by
  rw [pearsonChiSquaredStat_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have huniv : (Finset.univ : Finset ι) = {i} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ i, fun j _ ↦ Subsingleton.elim j i⟩
  have hNi : N i = n := by rw [← hN, ← Finset.sum_singleton N i, ← huniv]
  have hpi : (p.weights i : ℝ) = 1 := by
    rw [← (by exact_mod_cast p.total_of_fintype : ∑ j, (p.weights j : ℝ) = 1),
      ← Finset.sum_singleton (fun j ↦ (p.weights j : ℝ)) i, ← huniv]
  rw [hNi, hpi]; simp

/-- For `q : Convexity.StdSimplex ℝ≥0 ι`, `Statistics.pearsonChiSquaredStat` equals the sum over
strictly positive cells `0 < (q.weights i : ℝ)`. -/
theorem pearsonChiSquaredStat_eq_if_pos (n : ℕ) (q : StdSimplex ℝ≥0 ι) (w : ι → ℕ) :
    pearsonChiSquaredStat n w (fun i ↦ (q.weights i : ℝ)) =
      ∑ i : ι, if 0 < (q.weights i : ℝ) then
        ((w i : ℝ) - (n : ℝ) * q.weights i) ^ 2 / ((n : ℝ) * q.weights i) else 0 := by
  rw [pearsonChiSquaredStat_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hq
  · rfl
  · have hq0 : (q.weights i : ℝ) = 0 :=
      le_antisymm (not_lt.mp hq) (q.weights i).coe_nonneg
    simp [hq0]

/-- Measurability of `Statistics.pearsonChiSquaredStat` on count vectors `ι → ℕ`. -/
@[fun_prop]
theorem measurable_pearsonChiSquaredStat (n : ℕ) (p : ι → ℝ) :
    Measurable (fun k : ι → ℕ ↦ pearsonChiSquaredStat n k p) := by
  simp_rw [pearsonChiSquaredStat_def]
  exact Finset.measurable_sum _ fun i _ ↦
    (((measurable_from_nat.comp (measurable_pi_apply i)).sub_const _).pow_const 2).div_const _

/-- The empirical categorical measure on `ι` associated with observed cell counts `N : ι → ℕ` and
total sample size `n : ℕ`, assigning mass `(N i : ℝ) / n` to each atom `i`. -/
@[expose]
def empiricalCategoricalMeasure [MeasurableSpace ι] (n : ℕ) (N : ι → ℕ) : Measure ι :=
  ∑ i, ENNReal.ofReal ((N i : ℝ) / (n : ℝ)) • Measure.dirac i

/-- Definitional formula for `Statistics.empiricalCategoricalMeasure`. -/
theorem empiricalCategoricalMeasure_def [MeasurableSpace ι] (n : ℕ) (N : ι → ℕ) :
    empiricalCategoricalMeasure n N = ∑ i, ENNReal.ofReal ((N i : ℝ) / (n : ℝ)) • Measure.dirac i :=
  rfl

/-- Singleton mass of `Statistics.empiricalCategoricalMeasure` when singletons are measurable. -/
@[simp, grind =]
theorem empiricalCategoricalMeasure_singleton [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (n : ℕ) (N : ι → ℕ) (i : ι) :
    empiricalCategoricalMeasure n N {i} = ENNReal.ofReal ((N i : ℝ) / (n : ℝ)) := by
  classical
  rw [empiricalCategoricalMeasure_def, _root_.sum_apply]
  simp [Measure.dirac_apply' _ (measurableSet_singleton _), Pi.single_apply]

/-- When `n ≠ 0` and `∑ i, N i = n`, `Statistics.empiricalCategoricalMeasure n N` is a probability
measure on `ι`. -/
theorem isProbabilityMeasure_empiricalCategoricalMeasure [MeasurableSpace ι]
    {n : ℕ} {N : ι → ℕ} (hn : n ≠ 0) (hN : ∑ i, N i = n) :
    IsProbabilityMeasure (empiricalCategoricalMeasure n N) := by
  rw [isProbabilityMeasure_iff, empiricalCategoricalMeasure_def, _root_.sum_apply]
  simp only [_root_.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
  have hsum : ∑ i : ι, (N i : ℝ) / (n : ℝ) = 1 := by
    have hN_real : ∑ i, (N i : ℝ) = (n : ℝ) := by exact_mod_cast hN
    rw [← Finset.sum_div, hN_real, div_self (Nat.cast_ne_zero.mpr hn)]
  rw [hsum, ENNReal.ofReal_one]

/-- **Exact bridge between Pearson's chi-squared statistic and Pearson `χ²`-divergence**: for a
positive sample size `n ≠ 0` and strictly positive probability vector `p : StdSimplex ℝ≥0 ι`,
scaling `InformationTheory.chiSqDiv (empiricalCategoricalMeasure n N) (categoricalMeasure p)` by
`n` recovers `Statistics.pearsonChiSquaredStat n N (fun i ↦ p.weights i)`. -/
theorem mul_toReal_chiSqDiv_empiricalCategoricalMeasure [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (n : ℕ) (N : ι → ℕ) (p : StdSimplex ℝ≥0 ι)
    (hn : n ≠ 0) (hp : ∀ i, 0 < p.weights i) :
    (n : ℝ) *
        (InformationTheory.chiSqDiv (empiricalCategoricalMeasure n N)
          (categoricalMeasure p)).toReal =
      pearsonChiSquaredStat n N (fun i ↦ p.weights i) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  set μ := empiricalCategoricalMeasure n N
  set ν := categoricalMeasure p
  have hμ_fin : IsFiniteMeasure μ := ⟨by
    dsimp only [μ]; rw [empiricalCategoricalMeasure_def, _root_.sum_apply]
    simp only [_root_.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top⟩
  have hp_sing (i : ι) : ν {i} ≠ 0 := by
    rw [categoricalMeasure_singleton]; exact ENNReal.coe_ne_zero.mpr (hp i).ne'
  have hrn (i : ι) : (μ.rnDeriv ν i).toReal = ((N i : ℝ) / (n : ℝ)) / (p.weights i : ℝ) := by
    rw [Measure.rnDeriv_eq_measure_singleton_div (hp_sing i)
      (by rw [categoricalMeasure_singleton]; exact ENNReal.coe_ne_top), ENNReal.toReal_div]
    simp only [μ, ν, empiricalCategoricalMeasure_singleton, categoricalMeasure_singleton,
      ENNReal.coe_toReal]
    rw [ENNReal.toReal_ofReal (by positivity)]
  rw [chiSqDiv_of_ac (TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hp_sing),
    lintegral_fintype]
  have hterm (i : ι) : ENNReal.ofReal (((μ.rnDeriv ν i).toReal - 1) ^ 2) * ν {i} =
      ENNReal.ofReal ((((N i : ℝ) / (n : ℝ)) / (p.weights i : ℝ) - 1) ^ 2 *
        (p.weights i : ℝ)) := by
    rw [hrn i, (by rw [categoricalMeasure_singleton, ENNReal.ofReal_coe_nnreal] :
      ν {i} = ENNReal.ofReal (p.weights i : ℝ)), ← ENNReal.ofReal_mul (sq_nonneg _)]
  simp_rw [hterm]
  rw [ENNReal.toReal_sum fun _ _ ↦ ENNReal.ofReal_ne_top]
  simp_rw [ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg _) (NNReal.coe_nonneg _))]
  rw [Finset.mul_sum, pearsonChiSquaredStat_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpi_ne : (p.weights i : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (hp i).ne'
  field_simp [hn_ne, hpi_ne]

end GoodnessOfFitStat

/-! ### 2. Reduced Multinomial Covariance Matrix and Mahalanobis Form Identity -/

section ReducedMultinomialCov

variable {ι : Type*} [DecidableEq ι]

/-- The reduced `(ι \ {i₀}) × (ι \ {i₀})` multinomial covariance matrix
$\Sigma_{\kappa} = \mathrm{diag}(p_{\kappa}) - p_{\kappa} p_{\kappa}^\top$ obtained by
dropping a single reference category `i₀ : ι`. -/
@[expose]
def reducedMultinomialCov (p : StdSimplex ℝ≥0 ι) (i₀ : ι) :
    Matrix {i : ι // i ≠ i₀} {i : ι // i ≠ i₀} ℝ :=
  Matrix.diagonal (fun j ↦ (p.weights j.val : ℝ)) -
    Matrix.vecMulVec (fun j ↦ (p.weights j.val : ℝ)) (fun j ↦ (p.weights j.val : ℝ))

/-- Definitional formula for `Statistics.reducedMultinomialCov`. -/
theorem reducedMultinomialCov_def (p : StdSimplex ℝ≥0 ι) (i₀ : ι) :
    reducedMultinomialCov p i₀ =
      Matrix.diagonal (fun j ↦ (p.weights j.val : ℝ)) -
        Matrix.vecMulVec (fun j ↦ (p.weights j.val : ℝ)) (fun j ↦ (p.weights j.val : ℝ)) := rfl

/-- The explicit Sherman–Morrison inverse of `Statistics.reducedMultinomialCov`:
$B_{\kappa} = \mathrm{diag}(p_{\kappa}^{-1}) + p_{i_0}^{-1} \mathbf{1}\mathbf{1}^\top$. -/
@[expose]
def reducedMultinomialPrecision (p : StdSimplex ℝ≥0 ι) (i₀ : ι) :
    Matrix {i : ι // i ≠ i₀} {i : ι // i ≠ i₀} ℝ :=
  Matrix.diagonal (fun j ↦ (p.weights j.val : ℝ)⁻¹) +
    (p.weights i₀ : ℝ)⁻¹ • Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))

/-- Definitional formula for `Statistics.reducedMultinomialPrecision`. -/
theorem reducedMultinomialPrecision_def (p : StdSimplex ℝ≥0 ι) (i₀ : ι) :
    reducedMultinomialPrecision p i₀ =
      Matrix.diagonal (fun j ↦ (p.weights j.val : ℝ)⁻¹) +
        (p.weights i₀ : ℝ)⁻¹ • Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) := rfl

/-- `Statistics.reducedMultinomialCov p i₀` is symmetric. -/
theorem isSymm_reducedMultinomialCov (p : StdSimplex ℝ≥0 ι) (i₀ : ι) :
    (reducedMultinomialCov p i₀).IsSymm := by
  ext j k
  by_cases hjk : j = k
  · subst hjk; simp [reducedMultinomialCov_def]
  · simp [reducedMultinomialCov_def, Matrix.vecMulVec_apply, hjk, Ne.symm hjk, mul_comm]

/-- `Statistics.reducedMultinomialPrecision p i₀` is symmetric. -/
theorem isSymm_reducedMultinomialPrecision (p : StdSimplex ℝ≥0 ι) (i₀ : ι) :
    (reducedMultinomialPrecision p i₀).IsSymm := by
  ext j k
  by_cases hjk : j = k
  · subst hjk; simp [reducedMultinomialPrecision_def]
  · simp [reducedMultinomialPrecision_def, Matrix.vecMulVec_apply, hjk, Ne.symm hjk]

private lemma sum_subtype_ne_add_self [Fintype ι] {M : Type*} [AddCommMonoid M]
    (f : ι → M) (i₀ : ι) :
    (∑ j : {i : ι // i ≠ i₀}, f j.val) + f i₀ = ∑ i : ι, f i := by
  have hsub : ∑ j : {i : ι // i ≠ i₀}, f j.val = ∑ i ∈ Finset.univ.erase i₀, f i := by
    simpa [Finset.mem_erase] using
      (Finset.sum_subtype (Finset.univ.erase i₀) (by simp) f).symm
  rw [hsub, Finset.sum_erase_add _ f (Finset.mem_univ i₀)]

private lemma sum_subtype_ne_weights [Fintype ι] (p : StdSimplex ℝ≥0 ι) (i₀ : ι) :
    ∑ j : {i : ι // i ≠ i₀}, (p.weights j.val : ℝ) = 1 - (p.weights i₀ : ℝ) := by
  have htot : ∑ i : ι, (p.weights i : ℝ) = 1 := by exact_mod_cast p.total_of_fintype
  have hadd := sum_subtype_ne_add_self (fun i ↦ (p.weights i : ℝ)) i₀
  linarith

/-- Positive definiteness of the reduced multinomial precision matrix
`Statistics.reducedMultinomialPrecision p i₀` whenever `∀ i, 0 < p.weights i`. -/
theorem posDef_reducedMultinomialPrecision [Finite ι] (p : StdSimplex ℝ≥0 ι)
    (hp : ∀ i, 0 < p.weights i) (i₀ : ι) :
    (reducedMultinomialPrecision p i₀).PosDef := by
  have := Fintype.ofFinite ι
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [Matrix.isHermitian_iff_isSymm]
    exact isSymm_reducedMultinomialPrecision p i₀
  · have hmv (j : {i : ι // i ≠ i₀}) :
        (reducedMultinomialPrecision p i₀).mulVec x j =
          (p.weights j.val : ℝ)⁻¹ * x j + (p.weights i₀ : ℝ)⁻¹ * ∑ k, x k := by
      rw [Matrix.mulVec, dotProduct]
      simp_rw [reducedMultinomialPrecision_def, Matrix.add_apply, Matrix.diagonal_apply,
        Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, mul_one, add_mul,
        Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj.symm]) (by simp)]; simp
      · rw [← Finset.mul_sum]
    have hdot : star x ⬝ᵥ (reducedMultinomialPrecision p i₀).mulVec x =
        (∑ j : {i : ι // i ≠ i₀}, (p.weights j.val : ℝ)⁻¹ * (x j) ^ 2) +
          (p.weights i₀ : ℝ)⁻¹ * (∑ j : {i : ι // i ≠ i₀}, x j) ^ 2 := by
      simp_rw [star_trivial, dotProduct, hmv, mul_add, Finset.sum_add_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun j _ ↦ by ring
      · calc
          ∑ j, x j * ((p.weights i₀ : ℝ)⁻¹ * ∑ k, x k)
              = ∑ j, (p.weights i₀ : ℝ)⁻¹ * (x j * ∑ k, x k) :=
                Finset.sum_congr rfl fun j _ ↦ by ring
          _ = (p.weights i₀ : ℝ)⁻¹ * (∑ j, x j) ^ 2 := by
                rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
    rw [hdot]
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hx
    have hq_pos : 0 < (p.weights j₀.val : ℝ)⁻¹ * (x j₀) ^ 2 :=
      mul_pos (inv_pos.mpr (NNReal.coe_pos.mpr (hp j₀.val))) (sq_pos_of_ne_zero hj₀)
    have hsum_pos : 0 < ∑ j : {i : ι // i ≠ i₀}, (p.weights j.val : ℝ)⁻¹ * (x j) ^ 2 :=
      lt_of_lt_of_le hq_pos
        (Finset.single_le_sum (fun j _ ↦ mul_nonneg (inv_nonneg.mpr (NNReal.coe_nonneg
          (p.weights j.val))) (sq_nonneg (x j))) (Finset.mem_univ j₀))
    have hp₀_nonneg : 0 ≤ (p.weights i₀ : ℝ)⁻¹ * (∑ j : {i : ι // i ≠ i₀}, x j) ^ 2 :=
      mul_nonneg (inv_nonneg.mpr (NNReal.coe_nonneg (p.weights i₀))) (sq_nonneg _)
    linarith

/-- Right-inverse matrix identity:
`reducedMultinomialCov p i₀ * reducedMultinomialPrecision p i₀ = 1`. -/
theorem reducedMultinomialCov_mul_precision [Fintype ι] (p : StdSimplex ℝ≥0 ι)
    (hp : ∀ i, 0 < p.weights i) (i₀ : ι) :
    reducedMultinomialCov p i₀ * reducedMultinomialPrecision p i₀ = 1 := by
  ext j k
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [reducedMultinomialCov_def, reducedMultinomialPrecision_def, Matrix.sub_apply,
    Matrix.add_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply, Matrix.smul_apply,
    smul_eq_mul, mul_one]
  have hpj : (p.weights j.val : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (hp j.val).ne'
  have hpk : (p.weights k.val : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (hp k.val).ne'
  have hp₀ : (p.weights i₀ : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (hp i₀).ne'
  have hsum : ∑ l : {i : ι // i ≠ i₀}, (p.weights l.val : ℝ) = 1 - (p.weights i₀ : ℝ) :=
    sum_subtype_ne_weights p i₀
  have hexp (l : {i : ι // i ≠ i₀}) :
      ((if j = l then (p.weights j.val : ℝ) else 0) -
          (p.weights j.val : ℝ) * (p.weights l.val : ℝ)) *
          ((if l = k then (p.weights l.val : ℝ)⁻¹ else 0) + (p.weights i₀ : ℝ)⁻¹) =
        (if j = l then if l =
            k then (p.weights j.val : ℝ) * (p.weights l.val : ℝ)⁻¹ else 0 else 0) +
          (if j = l then (p.weights j.val : ℝ) * (p.weights i₀ : ℝ)⁻¹ else 0) -
          (if l = k then (p.weights j.val : ℝ) * (p.weights l.val : ℝ) * (p.weights l.val : ℝ)⁻¹
            else 0) -
          (p.weights j.val : ℝ) * (p.weights i₀ : ℝ)⁻¹ * (p.weights l.val : ℝ) := by
    split_ifs <;> ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hs1 : ∑ l : {i : ι // i ≠ i₀},
      (if j = l then if l = k then (p.weights j.val : ℝ) * (p.weights l.val : ℝ)⁻¹ else 0 else 0) =
      if j = k then 1 else 0 := by
    rw [Finset.sum_eq_single j (fun l _ hlj ↦ by simp [hlj.symm]) (by simp)]
    by_cases hjk : j = k
    · subst hjk; simp [hpj]
    · simp [hjk]
  have hs2 : ∑ l : {i : ι // i ≠ i₀},
      (if j = l then (p.weights j.val : ℝ) * (p.weights i₀ : ℝ)⁻¹ else 0) =
      (p.weights j.val : ℝ) * (p.weights i₀ : ℝ)⁻¹ :=
    (Finset.sum_eq_single j (fun l _ hlj ↦ by simp [hlj.symm]) (by simp)).trans (by simp)
  have hs3 : ∑ l : {i : ι // i ≠ i₀},
      (if l = k then (p.weights j.val : ℝ) * (p.weights l.val : ℝ) *
          (p.weights l.val : ℝ)⁻¹ else 0) =
      (p.weights j.val : ℝ) :=
    (Finset.sum_eq_single k (fun l _ hlk ↦ by simp [hlk]) (by simp)).trans (by simp [hpk])
  have hs4 : ∑ l : {i : ι // i ≠ i₀},
      (p.weights j.val : ℝ) * (p.weights i₀ : ℝ)⁻¹ * (p.weights l.val : ℝ) =
      (p.weights j.val : ℝ) * (p.weights i₀ : ℝ)⁻¹ * (1 - (p.weights i₀ : ℝ)) :=
    (Finset.mul_sum _ _ _).symm.trans (congrArg _ hsum)
  rw [hs1, hs2, hs3, hs4]; field_simp [hp₀]; ring

/-- Left-inverse matrix identity:
`reducedMultinomialPrecision p i₀ * reducedMultinomialCov p i₀ = 1`. -/
theorem reducedMultinomialPrecision_mul_cov [Fintype ι] (p : StdSimplex ℝ≥0 ι)
    (hp : ∀ i, 0 < p.weights i) (i₀ : ι) :
    reducedMultinomialPrecision p i₀ * reducedMultinomialCov p i₀ = 1 := by
  have hT := congrArg Matrix.transpose (reducedMultinomialCov_mul_precision p hp i₀)
  rwa [Matrix.transpose_mul, (isSymm_reducedMultinomialCov p i₀).eq,
    (isSymm_reducedMultinomialPrecision p i₀).eq, Matrix.transpose_one] at hT

/-- Exact matrix inverse formula
`(reducedMultinomialCov p i₀)⁻¹ = reducedMultinomialPrecision p i₀`. -/
theorem inv_reducedMultinomialCov [Fintype ι] (p : StdSimplex ℝ≥0 ι) (hp : ∀ i, 0 < p.weights i)
    (i₀ : ι) :
    (reducedMultinomialCov p i₀)⁻¹ = reducedMultinomialPrecision p i₀ :=
  Matrix.inv_eq_right_inv (reducedMultinomialCov_mul_precision p hp i₀)

/-- Positive definiteness of the reduced multinomial covariance matrix
`Statistics.reducedMultinomialCov p i₀` whenever `∀ i, 0 < p.weights i`. -/
theorem posDef_reducedMultinomialCov [Finite ι] (p : StdSimplex ℝ≥0 ι) (hp : ∀ i, 0 < p.weights i)
    (i₀ : ι) :
    (reducedMultinomialCov p i₀).PosDef := by
  have := Fintype.ofFinite ι
  have hB_inv : (reducedMultinomialPrecision p i₀)⁻¹ = reducedMultinomialCov p i₀ :=
    Matrix.inv_eq_right_inv (reducedMultinomialPrecision_mul_cov p hp i₀)
  exact hB_inv ▸ (posDef_reducedMultinomialPrecision p hp i₀).inv

/-- **Mahalanobis quadratic-form representation of Pearson's chi-squared statistic**: for any
`n ≠ 0` and cell counts `N : ι → ℕ` summing to `n`, evaluating
`ProbabilityTheory.mahalanobisForm (reducedMultinomialCov p i₀)` on the reduced normalized residual
vector equals `Statistics.pearsonChiSquaredStat n N (fun i ↦ p.weights i)`. -/
theorem mahalanobisForm_reducedMultinomialCov_eq_pearsonChiSquaredStat [Fintype ι]
    (p : StdSimplex ℝ≥0 ι) (hp : ∀ i, 0 < p.weights i) (i₀ : ι)
    {n : ℕ} {N : ι → ℕ} (hn : n ≠ 0) (hN : ∑ i, N i = n) :
    mahalanobisForm (reducedMultinomialCov p i₀)
        ((EuclideanSpace.equiv {i : ι // i ≠ i₀} ℝ).symm
          fun j ↦ ((N j.val : ℝ) - (n : ℝ) * p.weights j.val) / √(n : ℝ)) =
      pearsonChiSquaredStat n N (fun i ↦ p.weights i) := by
  let x : EuclideanSpace ℝ {i : ι // i ≠ i₀} :=
    (EuclideanSpace.equiv {i : ι // i ≠ i₀} ℝ).symm
      fun j ↦ ((N j.val : ℝ) - (n : ℝ) * p.weights j.val) / √(n : ℝ)
  have hx_apply (j : {i : ι // i ≠ i₀}) :
      x j = ((N j.val : ℝ) - (n : ℝ) * p.weights j.val) / √(n : ℝ) := rfl
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hsum_x : ∑ j : {i : ι // i ≠ i₀}, x j =
      -(((N i₀ : ℝ) - (n : ℝ) * p.weights i₀) / √(n : ℝ)) := by
    have hN_sub : ∑ j : {i : ι // i ≠ i₀}, (N j.val : ℝ) = (n : ℝ) - (N i₀ : ℝ) := by
      have h1 := sum_subtype_ne_add_self (fun i ↦ (N i : ℝ)) i₀
      have h2 : ∑ i : ι, (N i : ℝ) = (n : ℝ) := by exact_mod_cast hN
      linarith
    have hp_sub := sum_subtype_ne_weights p i₀
    simp_rw [hx_apply, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hN_sub, hp_sub]
    ring
  have hinner : mahalanobisForm (reducedMultinomialCov p i₀) x =
      (∑ j : {i : ι // i ≠ i₀}, (p.weights j.val : ℝ)⁻¹ * (x j) ^ 2) +
        (p.weights i₀ : ℝ)⁻¹ * (∑ j : {i : ι // i ≠ i₀}, x j) ^ 2 := by
    rw [mahalanobisForm_def, inv_reducedMultinomialCov p hp i₀, PiLp.inner_apply]
    have hmv (j : {i : ι // i ≠ i₀}) :
        ((reducedMultinomialPrecision p i₀).toEuclideanLin x).ofLp j =
          (p.weights j.val : ℝ)⁻¹ * x j + (p.weights i₀ : ℝ)⁻¹ * ∑ k, x k := by
      rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
      simp_rw [reducedMultinomialPrecision_def, Matrix.add_apply, Matrix.diagonal_apply,
        Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, mul_one, add_mul,
        Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj.symm]) (by simp)]; simp
      · rw [← Finset.mul_sum]
    simp_rw [RCLike.inner_apply, conj_trivial, hmv, add_mul, Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ by ring
    · calc
        ∑ j, (p.weights i₀ : ℝ)⁻¹ * (∑ k, x k) * x.ofLp j
            = ∑ j, (p.weights i₀ : ℝ)⁻¹ * ((∑ k, x k) * x j) :=
              Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (p.weights i₀ : ℝ)⁻¹ * (∑ j, x j) ^ 2 := by
              rw [← Finset.mul_sum, ← Finset.mul_sum, sq]
  have hterm (i : ι) (y : ℝ) (hy : y = ((N i : ℝ) - (n : ℝ) * p.weights i) / √(n : ℝ)) :
      (p.weights i : ℝ)⁻¹ * y ^ 2 = ((N i : ℝ) - (n : ℝ) * p.weights i) ^ 2 /
        ((n : ℝ) * p.weights i) := by
    rw [hy, div_pow, Real.sq_sqrt hn_pos.le]
    have hpi : (p.weights i : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (hp i).ne'
    field_simp [hn_ne, hpi]
  rw [hinner, Finset.sum_congr rfl fun j _ ↦ hterm j.val (x j) (hx_apply j), hsum_x, neg_sq,
    hterm i₀ _ rfl, pearsonChiSquaredStat_def]
  exact sum_subtype_ne_add_self
    (fun i ↦ ((N i : ℝ) - (n : ℝ) * p.weights i) ^ 2 / ((n : ℝ) * p.weights i)) i₀

end ReducedMultinomialCov

/-! ### 3. Pearson's Chi-Squared Asymptotic Limit Theorem -/

section PearsonAsymptotics

private lemma tendstoInDistribution_pearsonChiSquaredStat_multinomialMeasure_subsingleton
    {ι : Type*} [Fintype ι] [Subsingleton ι] (p : StdSimplex ℝ≥0 ι) :
    let _ (n : ℕ) : IsProbabilityMeasure (multinomialMeasure n p) :=
      isProbabilityMeasure_multinomialMeasure n p
    let _ : IsProbabilityMeasure (chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)) :=
      isProbabilityMeasure_chiSquaredMeasure
        (sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos_iff.mpr p.nonempty))
    TendstoInDistribution
      (fun (n : ℕ) (k : ι → ℕ) ↦ pearsonChiSquaredStat n k (fun i ↦ p.weights i))
      atTop (id : ℝ → ℝ) (fun n ↦ multinomialMeasure n p)
      (chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)) := by
  classical
  have hdeg : (Fintype.card ι : ℝ) - 1 = 0 := by
    have hcard : Fintype.card ι = 1 := le_antisymm
      (Fintype.card_le_one_iff_subsingleton.mpr inferInstance) (Fintype.card_pos_iff.mpr p.nonempty)
    simp [hcard]
  let _ (n : ℕ) : IsProbabilityMeasure (multinomialMeasure n p) :=
    isProbabilityMeasure_multinomialMeasure n p
  let _ : IsProbabilityMeasure (chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)) :=
    isProbabilityMeasure_chiSquaredMeasure (by rw [hdeg])
  have hae (n : ℕ) :
      (fun k : ι → ℕ ↦ pearsonChiSquaredStat n k (fun i ↦ p.weights i)) =ᵐ[multinomialMeasure n p]
        fun _ ↦ (0 : ℝ) := by
    have hmeas : MeasurableSet {k : ι → ℕ | ∑ i, k i = n} :=
      (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i) (measurableSet_singleton n)
    have hset : (multinomialMeasure n p) {k | ∑ i, k i = n}ᶜ = 0 := by
      rw [measure_compl hmeas (measure_ne_top _ _), multinomialMeasure_sum_eq, measure_univ,
        tsub_self]
    filter_upwards [ae_iff.mpr (by simpa [Set.compl_ofPred] using hset)] with k hk
    exact pearsonChiSquaredStat_eq_zero_of_subsingleton hk
  refine ⟨fun n ↦ (measurable_pearsonChiSquaredStat n _).aemeasurable, aemeasurable_id, ?_⟩
  have hconst (n : ℕ) : ((multinomialMeasure n p).map
      (fun k : ι → ℕ ↦ pearsonChiSquaredStat n k (fun i ↦ p.weights i))).toProbabilityMeasure =
      ((chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)).map (id : ℝ → ℝ)).toProbabilityMeasure := by
    rw [Measure.toProbabilityMeasure_inj, Measure.map_congr (hae n), Measure.map_const,
      measure_univ, one_smul, Measure.map_id, hdeg, chiSquaredMeasure_zero]
  simp_rw [hconst]
  exact tendsto_const_nhds

/-- **Pearson's chi-squared theorem (canonical multinomial law)**: for any finite category type `ι`
and strictly positive null probability vector `p : Convexity.StdSimplex ℝ≥0 ι`, the statistic
`pearsonChiSquaredStat n k (fun i ↦ p.weights i)` under `multinomialMeasure n p` converges in
distribution as `n → ∞` to `chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)` (including the
degenerate `|ι| = 1` case where the limit is `chiSquaredMeasure 0 = Measure.dirac 0`). -/
theorem tendstoInDistribution_pearsonChiSquaredStat_multinomialMeasure
    {ι : Type*} [Fintype ι] (p : StdSimplex ℝ≥0 ι) (hp : ∀ i, 0 < p.weights i) :
    let _ (n : ℕ) : IsProbabilityMeasure (multinomialMeasure n p) :=
      isProbabilityMeasure_multinomialMeasure n p
    let _ : IsProbabilityMeasure (chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)) :=
      isProbabilityMeasure_chiSquaredMeasure
        (sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos_iff.mpr p.nonempty))
    TendstoInDistribution
      (fun (n : ℕ) (k : ι → ℕ) ↦ pearsonChiSquaredStat n k (fun i ↦ p.weights i))
      atTop (id : ℝ → ℝ) (fun n ↦ multinomialMeasure n p)
      (chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)) := by
  classical
  by_cases hsub : Subsingleton ι
  · exact tendstoInDistribution_pearsonChiSquaredStat_multinomialMeasure_subsingleton p
  · let _ : MeasurableSpace ι := ⊤
    have _ : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
    let i₀ : ι := p.nonempty.some
    let μ : Measure (ℕ → ι) := Measure.infinitePi fun _ : ℕ ↦ categoricalMeasure p
    let X : ℕ → (ℕ → ι) → ι := fun k ω ↦ ω k
    let N_cnt (n : ℕ) (ω : ℕ → ι) (i : ι) : ℕ :=
      ((Finset.range n).filter fun k ↦ X k ω = i).card
    have hX_law (k : ℕ) : HasLaw (X k) (categoricalMeasure p) μ :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ categoricalMeasure p) k).hasLaw
    have hX_ind : iIndepFun X μ := iIndepFun_infinitePi (fun _ ↦ measurable_id)
    have hN_law (n : ℕ) : HasLaw (N_cnt n) (multinomialMeasure n p) μ := by
      simpa [N_cnt, Finset.card_range] using
        hX_ind.hasLaw_card_filter_multinomialMeasure hX_law (Finset.range n)
    let ind : ι → EuclideanSpace ℝ {i : ι // i ≠ i₀} := fun i ↦
      (EuclideanSpace.equiv {i : ι // i ≠ i₀} ℝ).symm
        fun j : {i : ι // i ≠ i₀} ↦ if i = j.val then 1 else 0
    let Y : ℕ → (ℕ → ι) → EuclideanSpace ℝ {i : ι // i ≠ i₀} := fun k ω ↦ ind (X k ω)
    have hind_meas : Measurable ind := measurable_from_top
    have hY_ind : iIndepFun Y μ := hX_ind.comp (fun _ ↦ ind) (fun _ ↦ hind_meas)
    have hY_ident (k : ℕ) : IdentDistrib (Y k) (Y 0) μ μ :=
      (⟨(hX_law k).aemeasurable, (hX_law 0).aemeasurable,
        (hX_law k).map_eq.trans (hX_law 0).map_eq.symm⟩ : IdentDistrib (X k) (X 0) μ μ).comp
        hind_meas
    have hY_Lp : MemLp (Y 0) 2 μ := by
      refine MemLp.of_bound
        (hind_meas.comp_aemeasurable (hX_law 0).aemeasurable).aestronglyMeasurable
        (√(Fintype.card {i : ι // i ≠ i₀} : ℝ)) (.of_forall fun ω ↦ ?_)
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      calc
        ∑ j : {i : ι // i ≠ i₀}, ‖Y 0 ω j‖ ^ 2 ≤ ∑ _j : {i : ι // i ≠ i₀}, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ by
            change ‖(if X 0 ω = j.val then (1 : ℝ) else 0)‖ ^ 2 ≤ 1; split_ifs <;> norm_num
        _ = (Fintype.card {i : ι // i ≠ i₀} : ℝ) := by simp
    have hY_mean : ∫ ω, Y 0 ω ∂μ =
        (EuclideanSpace.equiv {i : ι // i ≠ i₀} ℝ).symm
          fun j : {i : ι // i ≠ i₀} ↦ (p.weights j.val : ℝ) := by
      change ∫ ω, ind (X 0 ω) ∂μ = _
      rw [← integral_map (hX_law 0).aemeasurable hind_meas.aestronglyMeasurable,
        (hX_law 0).map_eq, integral_categoricalMeasure]
      ext j; rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j.val]
      · simp [ind]
      · intro i _ hij; simp [ind, hij]
      · simp
    have hY_coord_mean (a : {i : ι // i ≠ i₀}) : ∫ ω, Y 0 ω a ∂μ = (p.weights a.val : ℝ) := by
      rw [← eval_integral_piLp (f := Y 0)
        (fun j ↦ (hY_Lp.eval_piLp j).integrable one_le_two) a, hY_mean]
      rfl
    have hY_cov : TauCeti.covMatrix (μ.map (Y 0)) = reducedMultinomialCov p i₀ := by
      refine Matrix.ext fun a b ↦ ?_
      rw [covMatrix_map_apply hY_Lp a b,
        covariance_eq_sub (hY_Lp.eval_piLp a) (hY_Lp.eval_piLp b)]
      have hprod_int :
          ∫ ω, Y 0 ω a * Y 0 ω b ∂μ = if a = b then (p.weights a.val : ℝ) else 0 := by
        let f : ι → ℝ := fun i ↦
          (if i = a.val then (1 : ℝ) else 0) * (if i = b.val then (1 : ℝ) else 0)
        have hint : ∫ ω, f (X 0 ω) ∂μ = ∫ i, f i ∂categoricalMeasure p := by
          rw [← (hX_law 0).map_eq]
          exact (integral_map (hX_law 0).aemeasurable
            (Measurable.aestronglyMeasurable measurable_from_top)).symm
        change ∫ ω, f (X 0 ω) ∂μ = _
        rw [hint, integral_categoricalMeasure]
        dsimp only [f]
        rw [Finset.sum_eq_single a.val]
        · by_cases hab : a = b
          · subst hab; simp
          · have hab1 : a.val ≠ b.val := fun h ↦ hab (Subtype.ext h)
            simp [hab, hab1]
        · intro i _ hia; simp [hia]
        · simp
      change ∫ ω, Y 0 ω a * Y 0 ω b ∂μ - (∫ ω, Y 0 ω a ∂μ) * (∫ ω, Y 0 ω b ∂μ) = _
      rw [hprod_int, hY_coord_mean a, hY_coord_mean b, reducedMultinomialCov_def]
      simp [Matrix.diagonal_apply, Matrix.vecMulVec_apply]
    have hS : (reducedMultinomialCov p i₀).PosDef := posDef_reducedMultinomialCov p hp i₀
    let P' : Measure (EuclideanSpace ℝ {i : ι // i ≠ i₀}) :=
      multivariateGaussian 0 (reducedMultinomialCov p i₀)
    have hclt_base := tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
      (P := μ) (P' := P') (Z := id) hY_ind hY_ident hY_Lp (hY_cov ▸ HasLaw.id)
    have hclt :
        TendstoInDistribution
          (fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ • (∑ k ∈ Finset.range n, Y k ω - (n : ℝ) • ∫ ω', Y 0 ω' ∂μ))
          atTop (id : EuclideanSpace ℝ {i : ι // i ≠ i₀} → EuclideanSpace ℝ {i : ι // i ≠ i₀})
          (fun _ ↦ μ) P' := by
      simpa only [hY_cov] using hclt_base
    have hQ_cont : Continuous (mahalanobisForm (reducedMultinomialCov p i₀)) := by
      rw [funext (mahalanobisForm_eq_norm_sq_inv_cfcSqrt hS)]; fun_prop
    have hQ_clt := hclt.continuous_comp hQ_cont
    have hQ_law :
        HasLaw (mahalanobisForm (reducedMultinomialCov p i₀) ∘ id)
          (chiSquaredMeasure (Fintype.card {i : ι // i ≠ i₀})) P' :=
      hasLaw_mahalanobisForm_multivariateGaussian_zero hS HasLaw.id
    have hcard_eq : (Fintype.card {i : ι // i ≠ i₀} : ℝ) = (Fintype.card ι : ℝ) - 1 := by
      have h1 := Fintype.card_subtype_compl (fun i : ι ↦ i = i₀)
      simp only [Fintype.card_unique] at h1
      rw [h1, Nat.cast_sub (Fintype.card_pos_iff.mpr p.nonempty), Nat.cast_one]
    have hN_sum (n : ℕ) (ω : ℕ → ι) : ∑ i : ι, N_cnt n ω i = n := by
      simpa [N_cnt, Finset.card_range] using
        (Finset.card_eq_sum_card_fiberwise (f := fun k ↦ X k ω)
          (s := Finset.range n) (t := (Finset.univ : Finset ι)) fun _ _ ↦ Finset.mem_univ _).symm
    have hvec_eq (n : ℕ) (ω : ℕ → ι) :
        (√(n : ℝ))⁻¹ • (∑ k ∈ Finset.range n, Y k ω - (n : ℝ) • ∫ ω', Y 0 ω' ∂μ) =
          (EuclideanSpace.equiv {i : ι // i ≠ i₀} ℝ).symm
            fun j ↦ ((N_cnt n ω j.val : ℝ) - (n : ℝ) * p.weights j.val) / √(n : ℝ) := by
      ext j
      rw [PiLp.smul_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
        WithLp.ofLp_sum, Finset.sum_apply, hY_mean]
      have hsum_ind : ∑ k ∈ Finset.range n, Y k ω j = (N_cnt n ω j.val : ℝ) := by
        change ∑ k ∈ Finset.range n, (if X k ω = j.val then (1 : ℝ) else 0) = _
        simp [N_cnt, Finset.sum_boole]
      rw [hsum_ind]
      change (√(n : ℝ))⁻¹ * ((N_cnt n ω j.val : ℝ) - (n : ℝ) * (p.weights j.val : ℝ)) = _
      rw [← div_eq_inv_mul]; rfl
    have hstat_aem (n : ℕ) :
        AEMeasurable (fun ω ↦ pearsonChiSquaredStat n (N_cnt n ω) (fun i ↦ p.weights i)) μ :=
      (measurable_pearsonChiSquaredStat n _).comp_aemeasurable (hN_law n).aemeasurable
    have hstat_ae : ∀ᶠ (n : ℕ) in atTop,
        (fun ω ↦ mahalanobisForm (reducedMultinomialCov p i₀)
          ((√(n : ℝ))⁻¹ • (∑ k ∈ Finset.range n, Y k ω - (n : ℝ) • ∫ ω', Y 0 ω' ∂μ))) =ᵐ[μ]
          fun ω ↦ pearsonChiSquaredStat n (N_cnt n ω) (fun i ↦ p.weights i) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      refine .of_forall fun ω ↦ ?_
      dsimp only; rw [hvec_eq n ω]
      exact mahalanobisForm_reducedMultinomialCov_eq_pearsonChiSquaredStat p hp i₀ (by omega)
        (hN_sum n ω)
    have hstat_clt := hQ_clt.congr' hstat_aem hstat_ae (.of_forall fun _ ↦ rfl)
    let _ (n : ℕ) : IsProbabilityMeasure (multinomialMeasure n p) :=
      isProbabilityMeasure_multinomialMeasure n p
    let _ : IsProbabilityMeasure (chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)) :=
      isProbabilityMeasure_chiSquaredMeasure
        (sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos_iff.mpr p.nonempty))
    refine hstat_clt.congr_map
      (fun n ↦ (measurable_pearsonChiSquaredStat n _).aemeasurable) aemeasurable_id
      (.of_forall fun n ↦ ?_) (by rw [hQ_law.map_eq, Measure.map_id, hcard_eq])
    rw [← (hN_law n).map_eq]
    exact (AEMeasurable.map_map_of_aemeasurable
      (measurable_pearsonChiSquaredStat n _).aemeasurable (hN_law n).aemeasurable).symm

/-- **Pearson's chi-squared theorem (general varying-space `HasLaw` form)**: along any filter
`l : Filter J` with sample sizes `r : J → ℕ` tending to `atTop`, if each count vector
`N j : Ω j → (ι → ℕ)` has law `multinomialMeasure (r j) p` under `P j` (where
`∀ i, 0 < p.weights i`) and `W : Ω' → ℝ` has law `chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)`
under `P'`, then `pearsonChiSquaredStat (r j) (N j ω) (fun i ↦ p.weights i)` converges in
distribution along `l` to `W`. -/
theorem tendstoInDistribution_pearsonChiSquaredStat
    {ι J Ω' : Type*} {Ω : J → Type*} [Fintype ι]
    [∀ j, MeasurableSpace (Ω j)] {P : (j : J) → Measure (Ω j)}
    [∀ j, IsProbabilityMeasure (P j)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l : Filter J} {r : J → ℕ} {N : (j : J) → Ω j → (ι → ℕ)} {W : Ω' → ℝ}
    {p : StdSimplex ℝ≥0 ι} (hp : ∀ i, 0 < p.weights i)
    (hr : Tendsto r l atTop)
    (hN : ∀ j, HasLaw (N j) (multinomialMeasure (r j) p) (P j))
    (hW : HasLaw W (chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)) P') :
    TendstoInDistribution
      (fun j ω ↦ pearsonChiSquaredStat (r j) (N j ω) (fun i ↦ p.weights i))
      l W P P' := by
  let _ (n : ℕ) : IsProbabilityMeasure (multinomialMeasure n p) :=
    isProbabilityMeasure_multinomialMeasure n p
  let _ : IsProbabilityMeasure (chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)) :=
    isProbabilityMeasure_chiSquaredMeasure
      (sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos_iff.mpr p.nonempty))
  have hcomp :=
    (tendstoInDistribution_pearsonChiSquaredStat_multinomialMeasure p hp).comp_tendsto hr
  refine hcomp.congr_map
    (fun j ↦ (measurable_pearsonChiSquaredStat (r j) _).comp_aemeasurable (hN j).aemeasurable)
    hW.aemeasurable (.of_forall fun j ↦ ?_) (by rw [Measure.map_id, hW.map_eq])
  rw [← (hN j).map_eq]
  exact AEMeasurable.map_map_of_aemeasurable
    (measurable_pearsonChiSquaredStat (r j) _).aemeasurable (hN j).aemeasurable

/-- **Pearson's chi-squared theorem (i.i.d. categorical sequence form)**: for an i.i.d. sequence
`X : ℕ → Ω → ι` with common law `TauCeti.Probability.categoricalMeasure p` (`∀ i, 0 < p.weights i`)
and any sample-size schedule `r : J → ℕ` tending to `atTop` along `l : Filter J`, Pearson's
statistic evaluated on the prefix cell counts `i ↦ #{k < r j : X k ω = i}` converges in
distribution along `l` to any `W` with law `chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)`. -/
theorem tendstoInDistribution_pearsonChiSquaredStat_iid
    {ι J Ω Ω' : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l : Filter J} {r : J → ℕ} {X : ℕ → Ω → ι} {W : Ω' → ℝ}
    {p : StdSimplex ℝ≥0 ι} (hp : ∀ i, 0 < p.weights i)
    (hr : Tendsto r l atTop) (hind : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (categoricalMeasure p) P)
    (hW : HasLaw W (chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)) P') :
    TendstoInDistribution
      (fun j ω ↦ pearsonChiSquaredStat (r j)
        (fun i ↦ ((Finset.range (r j)).filter fun k ↦ X k ω = i).card)
        (fun i ↦ p.weights i))
      l W (fun _ ↦ P) P' := by
  have hN (j : J) :
      HasLaw (fun ω i ↦ ((Finset.range (r j)).filter fun k ↦ X k ω = i).card)
        (multinomialMeasure (r j) p) P := by
    simpa only [Finset.card_range] using
      hind.hasLaw_card_filter_multinomialMeasure hX (Finset.range (r j))
  exact tendstoInDistribution_pearsonChiSquaredStat hp hr hN hW

end PearsonAsymptotics

/-! ### 4. Weighted Chi-Squared Contrast Moments and Balakrishnan–Wasserman Tail Bound -/

section WeightedContrastBW

private def bwCardCount {ι : Type*} [DecidableEq ι] (n : ℕ)
    (x : Fin n → ι) (i : ι) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ x j = i).card

private def catPhi {ι : Type*} [DecidableEq ι] (p : StdSimplex ℝ≥0 ι) (u i : ι) : ℝ :=
  (if u = i then (1 : ℝ) else 0) - (p.weights i : ℝ)

private def bwKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 ι) (w : ι → ℝ) (u v : ι) : ℝ :=
  ∑ i : ι, w i * catPhi p u i * catPhi p v i

private def bwDiag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 ι) (w : ι → ℝ) (u : ι) : ℝ :=
  -2 * ∑ i : ι, w i * (p.weights i : ℝ) * catPhi p u i

private lemma measurable_bwCardCount {ι : Type*} [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (n : ℕ) :
    Measurable (bwCardCount (ι := ι) n) := by
  refine .of_eval fun i ↦ ?_
  rw [show (fun x : Fin n → ι ↦ bwCardCount n x i) = fun x ↦
      ∑ j : Fin n, if x j = i then (1 : ℕ) else 0 from funext fun x ↦ Finset.card_filter _ _]
  exact Finset.measurable_sum Finset.univ fun j _ ↦ Measurable.ite
    ((measurableSet_singleton i).preimage (measurable_pi_apply j))
    measurable_const measurable_const

private lemma map_bwCardCount {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (n : ℕ) (p : StdSimplex ℝ≥0 ι) :
    (Measure.pi fun _ : Fin n ↦ categoricalMeasure p).map (bwCardCount n) =
      multinomialMeasure n p := by
  change (Measure.pi fun _ : Fin n ↦ categoricalMeasure p).map
      (fun x i ↦ (Finset.univ.filter fun j : Fin n ↦ x j = i).card) =
    multinomialMeasure n p
  simpa only [Fintype.card_fin] using map_card_filter_pi_categoricalMeasure (J := Fin n) p

private lemma integral_eval_pi_categorical {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {n : ℕ} (p : StdSimplex ℝ≥0 ι) (j : Fin n)
    (f : ι → ℝ) :
    ∫ x, f (x j) ∂Measure.pi (fun _ : Fin n ↦ categoricalMeasure p) =
      ∫ u, f u ∂categoricalMeasure p := by
  have hmp := measurePreserving_eval (fun _ : Fin n ↦ categoricalMeasure p) j
  rw [← integral_map hmp.measurable.aemeasurable (measurable_of_finite f).aestronglyMeasurable,
    hmp.map_eq]

private lemma bwKernel_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 ι) (w : ι → ℝ) (u v : ι) :
    bwKernel p w u v = bwKernel p w v u :=
  Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma bwCardCount_cast_sub {ι : Type*} [DecidableEq ι] (n : ℕ)
    (p : StdSimplex ℝ≥0 ι) (x : Fin n → ι) (i : ι) :
    (bwCardCount n x i : ℝ) - (n : ℝ) * (p.weights i : ℝ) = ∑ j : Fin n, catPhi p (x j) i := by
  simp only [bwCardCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, catPhi, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

private lemma bwWeightedCentered_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ)
    (p : StdSimplex ℝ≥0 ι) (w : ι → ℝ) (x : Fin n → ι) :
    ∑ i : ι, w i *
        (((bwCardCount n x i : ℝ) - (n : ℝ) * p.weights i) ^ 2 - (bwCardCount n x i : ℝ) +
          (n : ℝ) * (p.weights i : ℝ) ^ 2) =
      (∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, bwKernel p w (x j) (x k)) +
        (∑ j : Fin n, bwDiag p w (x j)) := by
  have hterm (i : ι) :
      ((bwCardCount n x i : ℝ) - (n : ℝ) * p.weights i) ^ 2 - (bwCardCount n x i : ℝ) +
          (n : ℝ) * (p.weights i : ℝ) ^ 2 =
        (∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, catPhi p (x j) i * catPhi p (x k) i) -
          2 * (p.weights i : ℝ) * (∑ j : Fin n, catPhi p (x j) i) := by
    rw [bwCardCount_cast_sub, sq, Finset.sum_mul_sum]
    have hsplit : (∑ j : Fin n, ∑ k : Fin n, catPhi p (x j) i * catPhi p (x k) i) =
        (∑ j : Fin n, catPhi p (x j) i ^ 2) +
          (∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, catPhi p (x j) i * catPhi p (x k) i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [sq, ← Finset.add_sum_erase Finset.univ
          (fun k ↦ catPhi p (x j) i * catPhi p (x k) i) (Finset.mem_univ j)]
    have hcard : (bwCardCount n x i : ℝ) = ∑ j : Fin n, if x j = i then (1 : ℝ) else 0 := by
      simp only [bwCardCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero]
    have hpw : ∀ j : Fin n, catPhi p (x j) i ^ 2 - (if x j = i then (1 : ℝ) else 0) =
        -2 * (p.weights i : ℝ) * catPhi p (x j) i - (p.weights i : ℝ) ^ 2 := fun j ↦ by
      by_cases h : x j = i <;> simp [catPhi, h] <;> ring
    have hdiag : (∑ j : Fin n, catPhi p (x j) i ^ 2) -
        (∑ j : Fin n, if x j = i then (1 : ℝ) else 0) =
        -2 * (p.weights i : ℝ) * (∑ j : Fin n, catPhi p (x j) i) -
          (n : ℝ) * (p.weights i : ℝ) ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      simp only [hpw, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
    rw [hsplit, hcard]; linarith
  simp_rw [hterm, mul_sub, Finset.sum_sub_distrib]
  have h1 : (∑ i : ι, w i * ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j,
      catPhi p (x j) i * catPhi p (x k) i) =
      ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, bwKernel p w (x j) (x k) := by
    simp_rw [bwKernel, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : (∑ i : ι, w i * (2 * (p.weights i : ℝ) * ∑ j : Fin n, catPhi p (x j) i)) =
      -(∑ j : Fin n, bwDiag p w (x j)) := by
    simp_rw [bwDiag, Finset.mul_sum, ← Finset.sum_neg_distrib]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2]; ring

private lemma bwDiag_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 ι) (w : ι → ℝ) (u : ι) : bwDiag p w u =
      -2 * (w u * (p.weights u : ℝ) - ∑ i : ι, w i * (p.weights i : ℝ) ^ 2) := by
  have h : ∀ i : ι, w i * (p.weights i : ℝ) * catPhi p u i =
      (if u = i then w u * (p.weights u : ℝ) else 0) - w i * (p.weights i : ℝ) ^ 2 :=
    fun i ↦ by
      by_cases hui : u = i <;> [subst hui; skip] <;> simp [catPhi, *] <;> ring
  simp only [bwDiag, h, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma integral_catPhi {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (p : StdSimplex ℝ≥0 ι) (i : ι) :
    ∫ u, catPhi p u i ∂categoricalMeasure p = 0 := by
  have htot : ∑ u : ι, (p.weights u : ℝ) = 1 := by exact_mod_cast p.total_of_fintype
  simp [integral_categoricalMeasure, catPhi, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, htot]

private lemma integral_catPhi_mul_catPhi {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (p : StdSimplex ℝ≥0 ι) (i₁ i₂ : ι) :
    ∫ u, catPhi p u i₁ * catPhi p u i₂ ∂categoricalMeasure p =
      (if i₁ = i₂ then (p.weights i₁ : ℝ) else 0) - (p.weights i₁ : ℝ) * (p.weights i₂ : ℝ) := by
  rw [integral_categoricalMeasure]
  have htot : ∑ u : ι, (p.weights u : ℝ) = 1 := by exact_mod_cast p.total_of_fintype
  have h1 : ∀ u : ι, (p.weights u : ℝ) • (catPhi p u i₁ * catPhi p u i₂) =
      (if u = i₁ ∧ u = i₂ then (p.weights i₁ : ℝ) else 0) -
        (if u = i₁ then (p.weights i₁ : ℝ) * (p.weights i₂ : ℝ) else 0) -
        (if u = i₂ then (p.weights i₁ : ℝ) * (p.weights i₂ : ℝ) else 0) +
        (p.weights u : ℝ) * ((p.weights i₁ : ℝ) * (p.weights i₂ : ℝ)) := fun u ↦ by
    by_cases h₁ : u = i₁ <;> by_cases h₂ : u = i₂ <;>
      [subst h₁ h₂; subst h₁; subst h₂; skip] <;> simp [catPhi, *] <;> ring
  simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul, htot, one_mul]
  have ha : ∑ u : ι, (if u = i₁ ∧ u = i₂ then (p.weights i₁ : ℝ) else 0) =
      if i₁ = i₂ then (p.weights i₁ : ℝ) else 0 := by
    by_cases hij : i₁ = i₂
    · subst hij; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
      exact Finset.sum_eq_zero fun u _ ↦
        ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ absurd (h1.symm.trans h2) hij
  rw [ha]; ring

private lemma integral_bwKernel_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (p : StdSimplex ℝ≥0 ι) (w : ι → ℝ) (v : ι) :
    ∫ u, bwKernel p w u v ∂categoricalMeasure p = 0 := by
  simp_rw [bwKernel, mul_right_comm _ _ (catPhi p v _)]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [integral_const_mul, integral_catPhi, mul_zero]

private lemma integral_bwDiag {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (p : StdSimplex ℝ≥0 ι) (w : ι → ℝ) :
    ∫ u, bwDiag p w u ∂categoricalMeasure p = 0 := by
  simp only [bwDiag, integral_const_mul]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  simp [integral_const_mul, integral_catPhi]

private lemma integral_pi_update_eq_zero {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    {n : ℕ} (p : StdSimplex ℝ≥0 ι) (r : Fin n)
    {F : (Fin n → ι) → ℝ} (hF : Integrable F (Measure.pi fun _ : Fin n ↦ categoricalMeasure p))
    (hzero : ∀ x : Fin n → ι, ∫ y, F (Function.update x r y) ∂categoricalMeasure p = 0) :
    ∫ x, F x ∂Measure.pi (fun _ : Fin n ↦ categoricalMeasure p) = 0 := by
  rw [← TauCeti.integral_integral_update_pi (fun _ : Fin n ↦ categoricalMeasure p) r hF]
  simp [hzero]

private lemma integral_bwKernel_sq_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (p : StdSimplex ℝ≥0 ι) (w : ι → ℝ) :
    ∫ q : ι × ι, bwKernel p w q.1 q.2 ^ 2 ∂(categoricalMeasure p).prod (categoricalMeasure p) =
      ∑ i : ι, w i ^ 2 * (p.weights i : ℝ) ^ 2 -
        2 * ∑ i : ι, w i ^ 2 * (p.weights i : ℝ) ^ 3 +
        (∑ i : ι, w i * (p.weights i : ℝ) ^ 2) ^ 2 := by
  have hexp : ∀ q : ι × ι, bwKernel p w q.1 q.2 ^ 2 =
      ∑ i₁ : ι, ∑ i₂ : ι, w i₁ * w i₂ *
        ((catPhi p q.1 i₁ * catPhi p q.1 i₂) * (catPhi p q.2 i₁ * catPhi p q.2 i₂)) := fun q ↦ by
    simp only [bwKernel, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hexp]; rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  have hsum : ∑ i₁ : ι, ∫ q : ι × ι, ∑ i₂ : ι, w i₁ * w i₂ *
        ((catPhi p q.1 i₁ * catPhi p q.1 i₂) * (catPhi p q.2 i₁ * catPhi p q.2 i₂))
        ∂(categoricalMeasure p).prod (categoricalMeasure p) =
      ∑ i₁ : ι, ∑ i₂ : ι, w i₁ * w i₂ *
        ((if i₁ = i₂ then (p.weights i₁ : ℝ) else 0) -
          (p.weights i₁ : ℝ) * (p.weights i₂ : ℝ)) ^ 2 :=
    Finset.sum_congr rfl fun i₁ _ ↦ by
      rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
      exact Finset.sum_congr rfl fun i₂ _ ↦ by
        rw [integral_const_mul, integral_prod_mul (f := fun u ↦ catPhi p u i₁ * catPhi p u i₂)
          (g := fun v ↦ catPhi p v i₁ * catPhi p v i₂), integral_catPhi_mul_catPhi, ← sq]
  rw [hsum]
  have hpw : ∀ i₁ i₂ : ι, w i₁ * w i₂ *
        ((if i₁ = i₂ then (p.weights i₁ : ℝ) else 0) -
          (p.weights i₁ : ℝ) * (p.weights i₂ : ℝ)) ^ 2 =
      (if i₁ = i₂ then w i₁ ^ 2 * (p.weights i₁ : ℝ) ^ 2 else 0) -
        (if i₁ = i₂ then 2 * w i₁ ^ 2 * (p.weights i₁ : ℝ) ^ 3 else 0) +
        (w i₁ * (p.weights i₁ : ℝ) ^ 2) * (w i₂ * (p.weights i₂ : ℝ) ^ 2) := by
    intro i₁ i₂; by_cases h : i₁ = i₂ <;> simp [h] <;> ring
  simp only [hpw, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  rw [← Finset.sum_mul_sum, ← sq, show (∑ x : ι, 2 * w x ^ 2 * (p.weights x : ℝ) ^ 3) =
    2 * ∑ i : ι, w i ^ 2 * (p.weights i : ℝ) ^ 3 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]

private lemma integral_bwDiag_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (p : StdSimplex ℝ≥0 ι) (w : ι → ℝ) :
    ∫ u, bwDiag p w u ^ 2 ∂categoricalMeasure p =
      4 * (∑ i : ι, w i ^ 2 * (p.weights i : ℝ) ^ 3 -
        (∑ i : ι, w i * (p.weights i : ℝ) ^ 2) ^ 2) := by
  rw [integral_categoricalMeasure]
  let m : ℝ := ∑ i : ι, w i * (p.weights i : ℝ) ^ 2
  have htot : ∑ u : ι, (p.weights u : ℝ) = 1 := by exact_mod_cast p.total_of_fintype
  have hterm : ∀ u : ι, (p.weights u : ℝ) • bwDiag p w u ^ 2 =
      4 * (w u ^ 2 * (p.weights u : ℝ) ^ 3 -
        2 * m * (w u * (p.weights u : ℝ) ^ 2) + (p.weights u : ℝ) * m ^ 2) := fun u ↦ by
    rw [smul_eq_mul, bwDiag_eq]; dsimp only [m]; ring
  simp only [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, htot, one_mul]
  change 4 * (∑ u : ι, w u ^ 2 * (p.weights u : ℝ) ^ 3 - 2 * m * m + m ^ 2) =
    4 * (∑ i : ι, w i ^ 2 * (p.weights i : ℝ) ^ 3 - m ^ 2)
  ring

private lemma sum_sq_mul_weights_sq_le_cube {ι : Type*} [Fintype ι]
    (p : StdSimplex ℝ≥0 ι) (w : ι → ℝ) :
    (∑ i : ι, w i * (p.weights i : ℝ) ^ 2) ^ 2 ≤
      ∑ i : ι, w i ^ 2 * (p.weights i : ℝ) ^ 3 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun i ↦ w i * (p.weights i : ℝ) * √(p.weights i : ℝ)) (fun i ↦ √(p.weights i : ℝ))
  have h1 :
      ∑ i : ι, (w i * (p.weights i : ℝ) * √(p.weights i : ℝ)) * √(p.weights i : ℝ) =
        ∑ i : ι, w i * (p.weights i : ℝ) ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
    rw [mul_assoc, Real.mul_self_sqrt (p.weights i).coe_nonneg]; ring
  have h2 : ∑ i : ι, (w i * (p.weights i : ℝ) * √(p.weights i : ℝ)) ^ 2 =
      ∑ i : ι, w i ^ 2 * (p.weights i : ℝ) ^ 3 := Finset.sum_congr rfl fun i _ ↦ by
    rw [mul_pow, mul_pow, Real.sq_sqrt (p.weights i).coe_nonneg]; ring
  have h3 : ∑ i : ι, (√(p.weights i : ℝ)) ^ 2 = 1 := by
    simp_rw [Real.sq_sqrt (p.weights _).coe_nonneg]; exact_mod_cast p.total_of_fintype
  rw [h1, h2, h3, mul_one] at hcs; exact hcs

private lemma integral_bwOffDiag_add_bwDiag_sq_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {n : ℕ} (p : StdSimplex ℝ≥0 ι) (w : ι → ℝ) :
    ∫ x, ((∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, bwKernel p w (x j) (x k)) +
        ∑ j : Fin n, bwDiag p w (x j)) ^ 2
      ∂Measure.pi (fun _ : Fin n ↦ categoricalMeasure p) =
      2 * (n : ℝ) * ((n : ℝ) - 1) * ((∑ i : ι, w i ^ 2 * (p.weights i : ℝ) ^ 2) -
          (∑ i : ι, w i * (p.weights i : ℝ) ^ 2) ^ 2) -
        4 * (n : ℝ) * ((n : ℝ) - 2) * (∑ i : ι, w i ^ 2 * (p.weights i : ℝ) ^ 3 -
          (∑ i : ι, w i * (p.weights i : ℝ) ^ 2) ^ 2) := by
  let μ := Measure.pi (fun _ : Fin n ↦ categoricalMeasure p)
  let K (j k : Fin n) (x : Fin n → ι) : ℝ := bwKernel p w (x j) (x k)
  let G (m : Fin n) (x : Fin n → ι) : ℝ := bwDiag p w (x m)
  let A (x : Fin n → ι) : ℝ := ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, K j k x
  let B (x : Fin n → ι) : ℝ := ∑ j : Fin n, G j x
  let S₂ : ℝ := ∑ i : ι, w i ^ 2 * (p.weights i : ℝ) ^ 2
  let D : ℝ := ∑ i : ι, w i ^ 2 * (p.weights i : ℝ) ^ 3 -
    (∑ i : ι, w i * (p.weights i : ℝ) ^ 2) ^ 2
  change ∫ x, (A x + B x) ^ 2 ∂μ = _
  rw [show (fun x ↦ (A x + B x) ^ 2) = fun x ↦ (A x ^ 2 + 2 * (A x * B x)) + B x ^ 2 from
      funext fun x ↦ by ring,
    integral_add Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul]
  have hzero_k : ∀ {r s j k : Fin n}, r ≠ s → r ≠ j → r ≠ k →
      ∫ x, K r s x * K j k x ∂μ = 0 := fun {r s j k} hrs hrj hrk ↦
    integral_pi_update_eq_zero p r Integrable.of_finite fun x ↦ by
      simp only [K, Function.update_self, Function.update_of_ne hrs.symm,
        Function.update_of_ne hrj.symm, Function.update_of_ne hrk.symm,
        integral_mul_const, integral_bwKernel_left, zero_mul]
  have hAB : ∫ x, A x * B x ∂μ = 0 := by
    have hAB_exp : ∀ x, A x * B x =
        ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, ∑ m : Fin n, K j k x * G m x := fun x ↦ by
      dsimp only [A, B]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    simp_rw [hAB_exp]
    rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    by_cases hmj : m = j
    · refine integral_pi_update_eq_zero p k Integrable.of_finite fun x ↦ ?_
      simp only [K, G, Function.update_self, Function.update_of_ne hkj.symm,
        Function.update_of_ne (hmj ▸ hkj.symm)]
      rw [integral_mul_const]; simp_rw [bwKernel_comm p w (x j)]
      rw [integral_bwKernel_left, zero_mul]
    · refine integral_pi_update_eq_zero p j Integrable.of_finite fun x ↦ ?_
      simp only [K, G, Function.update_self, Function.update_of_ne hkj, Function.update_of_ne hmj]
      rw [integral_mul_const, integral_bwKernel_left, zero_mul]
  have hB2 : ∫ x, B x ^ 2 ∂μ = 4 * (n : ℝ) * D := by
    have hB_exp : ∀ x, B x ^ 2 = ∑ m₁ : Fin n, ∑ m₂ : Fin n, G m₁ x * G m₂ x := fun x ↦ by
      dsimp only [B]; rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    simp_rw [hB_exp]
    rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    have hB_term : ∀ m₁ : Fin n, (∫ x, ∑ m₂ : Fin n, G m₁ x * G m₂ x ∂μ) =
          ∫ u, bwDiag p w u ^ 2 ∂categoricalMeasure p := fun m₁ ↦ by
      rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite, Finset.sum_eq_single m₁]
      · simpa only [G, ← sq] using
          integral_eval_pi_categorical p m₁ (fun u ↦ bwDiag p w u ^ 2)
      · intro m₂ _ hm₂; refine integral_pi_update_eq_zero p m₂ Integrable.of_finite fun x ↦ ?_
        simp only [G, Function.update_self, Function.update_of_ne hm₂.symm]
        rw [integral_const_mul, integral_bwDiag, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [Finset.sum_congr rfl fun m₁ _ ↦ hB_term m₁, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, integral_bwDiag_sq]
    change (n : ℝ) * (4 * D) = 4 * (n : ℝ) * D; ring
  have hA2 : ∫ x, A x ^ 2 ∂μ = 2 * (n : ℝ) * ((n : ℝ) - 1) *
      (S₂ - 2 * D - (∑ i : ι, w i * (p.weights i : ℝ) ^ 2) ^ 2) := by
    let I₂ := ∫ q : ι × ι, bwKernel p w q.1 q.2 ^ 2
      ∂(categoricalMeasure p).prod (categoricalMeasure p)
    have hI₂ : ∀ {j k : Fin n}, k ≠ j → ∫ x, K j k x ^ 2 ∂μ = I₂ := fun {j k} hkj ↦ by
      rw [TauCeti.integral_pi_eq_integral_integral_update
        (fun _ : Fin n ↦ categoricalMeasure p) j k Integrable.of_finite]
      have hupd : ∀ z : Fin n → ι, (∫ q : ι × ι, bwKernel p w
            (Function.update (Function.update z j q.1) k q.2 j)
            (Function.update (Function.update z j q.1) k q.2 k) ^ 2
          ∂(categoricalMeasure p).prod (categoricalMeasure p)) = I₂ := fun z ↦ by
        congr 1; funext q
        rw [Function.update_of_ne hkj.symm, Function.update_self, Function.update_self]
      simp_rw [K, hupd, integral_const, probReal_univ, one_smul]
    have hA_exp : ∀ x, A x ^ 2 = ∑ j₁ : Fin n, ∑ k₁ ∈ Finset.univ.erase j₁,
        ∑ j₂ : Fin n, ∑ k₂ ∈ Finset.univ.erase j₂, K j₁ k₁ x * K j₂ k₂ x := fun x ↦ by
      dsimp only [A]; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    simp_rw [hA_exp]
    rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    have houter : ∀ j₁ : Fin n, (∫ x, ∑ k₁ ∈ Finset.univ.erase j₁, ∑ j₂ : Fin n,
          ∑ k₂ ∈ Finset.univ.erase j₂, K j₁ k₁ x * K j₂ k₂ x ∂μ) =
        ((n : ℝ) - 1) * (2 * I₂) := fun j₁ ↦ by
      rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
      have hpair : ∀ k₁ ∈ Finset.univ.erase j₁, (∫ x, ∑ j₂ : Fin n,
            ∑ k₂ ∈ Finset.univ.erase j₂, K j₁ k₁ x * K j₂ k₂ x ∂μ) = 2 * I₂ := by
        intro k₁ hk₁; have hkj : k₁ ≠ j₁ := (Finset.mem_erase.mp hk₁).1
        have hj1 : (∑ k₂ ∈ Finset.univ.erase j₁, ∫ x, K j₁ k₁ x * K j₁ k₂ x ∂μ) = I₂ := by
          rw [Finset.sum_eq_single k₁]
          · simpa only [sq] using hI₂ hkj
          · intro b _ hbk
            have hswap : ∀ x, K j₁ k₁ x * K j₁ b x = K k₁ j₁ x * K j₁ b x :=
              fun x ↦ by simp only [K, bwKernel_comm]
            simp_rw [hswap]; exact hzero_k hkj hkj hbk.symm
          · intro h; exact (h hk₁).elim
        have hk1 : (∑ k₂ ∈ Finset.univ.erase k₁, ∫ x, K j₁ k₁ x * K k₁ k₂ x ∂μ) = I₂ := by
          rw [Finset.sum_eq_single j₁]
          · have hsqk : ∀ x, K j₁ k₁ x * K k₁ j₁ x = K j₁ k₁ x ^ 2 :=
              fun x ↦ by simp only [K, bwKernel_comm p w (x k₁), sq]
            simp_rw [hsqk]; exact hI₂ hkj
          · intro b _ hbj; exact hzero_k hkj.symm hkj.symm hbj.symm
          · intro h; exact (h (Finset.mem_erase.mpr ⟨hkj.symm, Finset.mem_univ j₁⟩)).elim
        have hrest : (∑ j₂ ∈ (Finset.univ.erase j₁).erase k₁, ∑ k₂ ∈ Finset.univ.erase j₂,
            ∫ x, K j₁ k₁ x * K j₂ k₂ x ∂μ) = 0 :=
          Finset.sum_eq_zero fun j₂ hj₂ ↦ Finset.sum_eq_zero fun k₂ _ ↦ by
            have hj₂k : j₂ ≠ k₁ := (Finset.mem_erase.mp hj₂).1
            have hj₂j : j₂ ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj₂).2).1
            by_cases hkj₂ : k₁ = k₂
            · subst hkj₂; exact hzero_k hkj.symm hj₂j.symm hkj.symm
            · have hswap : ∀ x, K j₁ k₁ x * K j₂ k₂ x = K k₁ j₁ x * K j₂ k₂ x :=
                fun x ↦ by simp only [K, bwKernel_comm]
              simp_rw [hswap]; exact hzero_k hkj hj₂k.symm hkj₂
        rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
        simp_rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁), hj1,
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k₁⟩),
          hk1, hrest]; ring
      rw [Finset.sum_congr rfl hpair, Finset.sum_const, Finset.card_erase_of_mem
        (Finset.mem_univ j₁), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rcases n with _ | m
      · exact Fin.elim0 j₁
      · simp [Nat.cast_add]
    simp_rw [houter]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [I₂]; rw [integral_bwKernel_sq_prod]
    change (n : ℝ) * (((n : ℝ) - 1) * (2 * (S₂ - 2 *
      (∑ i : ι, w i ^ 2 * (p.weights i : ℝ) ^ 3) +
      (∑ i : ι, w i * (p.weights i : ℝ) ^ 2) ^ 2))) = _
    dsimp [D]; ring
  rw [hA2, hAB, hB2]; ring

private lemma bwContrast_bound_of_ge_two {ι : Type*} [Fintype ι] {n : ℕ} (hn : 2 ≤ n)
    (p : StdSimplex ℝ≥0 ι) (w : ι → ℝ) :
    2 * (n : ℝ) * ((n : ℝ) - 1) * ((∑ i : ι, w i ^ 2 * (p.weights i : ℝ) ^ 2) -
        (∑ i : ι, w i * (p.weights i : ℝ) ^ 2) ^ 2) -
      4 * (n : ℝ) * ((n : ℝ) - 2) * (∑ i : ι, w i ^ 2 * (p.weights i : ℝ) ^ 3 -
        (∑ i : ι, w i * (p.weights i : ℝ) ^ 2) ^ 2) ≤
      2 * (n : ℝ) ^ 2 * ∑ i : ι, w i ^ 2 * (p.weights i : ℝ) ^ 2 := by
  have hD : 0 ≤ ∑ i : ι, w i ^ 2 * (p.weights i : ℝ) ^ 3 -
      (∑ i : ι, w i * (p.weights i : ℝ) ^ 2) ^ 2 :=
    sub_nonneg.mpr (sum_sq_mul_weights_sq_le_cube p w)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hS₂ : 0 ≤ ∑ i : ι, w i ^ 2 * (p.weights i : ℝ) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hnonneg : 0 ≤ 4 * (n : ℝ) * ((n : ℝ) - 2) *
      (∑ i : ι, w i ^ 2 * (p.weights i : ℝ) ^ 3 -
        (∑ i : ι, w i * (p.weights i : ℝ) ^ 2) ^ 2) := by positivity
  have hsub : 2 * (n : ℝ) * ((n : ℝ) - 1) *
      (∑ i : ι, w i ^ 2 * (p.weights i : ℝ) ^ 2 -
        (∑ i : ι, w i * (p.weights i : ℝ) ^ 2) ^ 2) ≤
      2 * (n : ℝ) * ((n : ℝ) - 1) * ∑ i : ι, w i ^ 2 * (p.weights i : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (by nlinarith)
  nlinarith only [hnonneg, hsub, hn2, hS₂]

/-- Exact expectation of the weighted truncated multinomial chi-squared contrast
`∑ i, w_i ((W_i - n p_i)^2 - W_i)` under `W ~ multinomialMeasure n p`. -/
theorem integral_weightedChiSquaredContrast_eq {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} (n : ℕ) (p : StdSimplex ℝ≥0 ι)
    (w : ι → ℝ) {W : Ω → ι → ℕ} (hW : HasLaw W (multinomialMeasure n p) P) :
    ∫ ω, ∑ i : ι, w i * (((W ω i : ℝ) - n * p.weights i) ^ 2 - (W ω i : ℝ)) ∂P =
      -(n : ℝ) * ∑ i : ι, w i * (p.weights i : ℝ) ^ 2 := by
  classical
  let _ : MeasurableSpace ι := ⊤
  have _ : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  let _ := isProbabilityMeasure_multinomialMeasure n p
  let g : (ι → ℕ) → ℝ := fun u ↦
    ∑ i : ι, w i * (((u i : ℝ) - n * p.weights i) ^ 2 - (u i : ℝ))
  let m₀ : ℝ := (n : ℝ) * ∑ i : ι, w i * (p.weights i : ℝ) ^ 2
  have hg : Measurable g := Finset.measurable_sum Finset.univ fun i _ ↦ Measurable.const_mul
    (((measurable_from_top.comp (measurable_pi_apply i)).sub measurable_const).pow_const 2 |>.sub
      (measurable_from_top.comp (measurable_pi_apply i))) _
  have hC : Measurable (fun u : ι → ℕ ↦ g u + m₀) := hg.add measurable_const
  have hint_zero : ∫ u, (g u + m₀) ∂multinomialMeasure n p = 0 := by
    rw [← map_bwCardCount n p,
      integral_map (measurable_bwCardCount n).aemeasurable hC.aestronglyMeasurable]
    have hrew : (fun x : Fin n → ι ↦ g (bwCardCount n x) + m₀) = fun x ↦
        (∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, bwKernel p w (x j) (x k)) +
          (∑ j : Fin n, bwDiag p w (x j)) := by
      ext x; rw [← bwWeightedCentered_eq]
      dsimp only [g, m₀]; simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hrew, integral_add Integrable.of_finite Integrable.of_finite,
      integral_finsetSum _ fun _ _ ↦ Integrable.of_finite,
      integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    have hA : ∑ j : Fin n, ∫ x, ∑ k ∈ Finset.univ.erase j, bwKernel p w (x j) (x k)
        ∂Measure.pi (fun _ : Fin n ↦ categoricalMeasure p) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
        exact Finset.sum_eq_zero fun k hk ↦
          integral_pi_update_eq_zero p j Integrable.of_finite fun x ↦ by
            simp only [Function.update_self, Function.update_of_ne (Finset.ne_of_mem_erase hk)]
            exact integral_bwKernel_left p w (x k)
    have hB : ∑ j : Fin n, ∫ x, bwDiag p w (x j)
        ∂Measure.pi (fun _ : Fin n ↦ categoricalMeasure p) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [integral_eval_pi_categorical, integral_bwDiag]
    rw [hA, hB, zero_add]
  have hadd : ∫ u, (g u + m₀) ∂multinomialMeasure n p =
      (∫ u, g u ∂multinomialMeasure n p) + m₀ := by
    rw [integral_add (integrable_multinomialMeasure _ n p) (integrable_const m₀),
      integral_const, probReal_univ, one_smul]
  rw [← integral_map hW.aemeasurable hg.aestronglyMeasurable, hW.map_eq, neg_mul]
  change ∫ u, g u ∂multinomialMeasure n p = -m₀
  linarith

/-- Exact second moment of the centered weighted multinomial chi-squared contrast
`∑ i, w_i ((W_i - n p_i)^2 - W_i + n p_i^2)` under `W ~ multinomialMeasure n p`. -/
theorem integral_weightedChiSquaredContrast_sq_eq {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} (n : ℕ) (p : StdSimplex ℝ≥0 ι)
    (w : ι → ℝ) {W : Ω → ι → ℕ} (hW : HasLaw W (multinomialMeasure n p) P) :
    ∫ ω, (∑ i : ι, w i *
        (((W ω i : ℝ) - n * p.weights i) ^ 2 - (W ω i : ℝ) + n * (p.weights i : ℝ) ^ 2)) ^ 2
        ∂P =
      2 * (n : ℝ) * ((n : ℝ) - 1) * ((∑ i : ι, w i ^ 2 * (p.weights i : ℝ) ^ 2) -
          (∑ i : ι, w i * (p.weights i : ℝ) ^ 2) ^ 2) -
        4 * (n : ℝ) * ((n : ℝ) - 2) * (∑ i : ι, w i ^ 2 * (p.weights i : ℝ) ^ 3 -
          (∑ i : ι, w i * (p.weights i : ℝ) ^ 2) ^ 2) := by
  classical
  let _ : MeasurableSpace ι := ⊤
  have _ : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  let g : (ι → ℕ) → ℝ := fun u ↦ (∑ i : ι, w i *
    (((u i : ℝ) - n * p.weights i) ^ 2 - (u i : ℝ) + n * (p.weights i : ℝ) ^ 2)) ^ 2
  have hg : Measurable g := (Finset.measurable_sum Finset.univ fun i _ ↦ Measurable.const_mul
    ((((measurable_from_top.comp (measurable_pi_apply i)).sub measurable_const).pow_const 2).sub
      (measurable_from_top.comp (measurable_pi_apply i)) |>.add measurable_const) _).pow_const 2
  rw [← integral_map hW.aemeasurable hg.aestronglyMeasurable, hW.map_eq, ← map_bwCardCount n p,
    integral_map (measurable_bwCardCount n).aemeasurable hg.aestronglyMeasurable]
  simp_rw [g, bwWeightedCentered_eq]
  exact integral_bwOffDiag_add_bwDiag_sq_eq p w

/-- Second-moment upper bound for the centered weighted multinomial chi-squared contrast
when `2 ≤ n`:
`E[(∑ i, w_i ((W_i - n p_i)^2 - W_i + n p_i^2))^2] ≤ 2 n^2 ∑ i, w_i^2 p_i^2`. -/
theorem integral_weightedChiSquaredContrast_sq_le {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 2 ≤ n)
    (p : StdSimplex ℝ≥0 ι) (w : ι → ℝ) {W : Ω → ι → ℕ}
    (hW : HasLaw W (multinomialMeasure n p) P) :
    ∫ ω, (∑ i : ι, w i *
        (((W ω i : ℝ) - n * p.weights i) ^ 2 - (W ω i : ℝ) + n * (p.weights i : ℝ) ^ 2)) ^ 2
        ∂P ≤
      2 * (n : ℝ) ^ 2 * ∑ i : ι, w i ^ 2 * (p.weights i : ℝ) ^ 2 :=
  (integral_weightedChiSquaredContrast_sq_eq n p w hW).trans_le
    (bwContrast_bound_of_ge_two hn p w)

private lemma bwWeightedCentered_n_one_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 ι) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (x : Fin 1 → ι) :
    ∑ i : ι, w i *
        (((bwCardCount 1 x i : ℝ) - ((1 : ℕ) : ℝ) * p.weights i) ^ 2 -
          (bwCardCount 1 x i : ℝ)) ≤
      √(∑ i : ι, w i ^ 2 * (p.weights i : ℝ) ^ 2) := by
  have hterm : ∀ i : ι,
      ((bwCardCount 1 x i : ℝ) - ((1 : ℕ) : ℝ) * p.weights i) ^ 2 -
          (bwCardCount 1 x i : ℝ) ≤ (p.weights i : ℝ) ^ 2 := fun i ↦ by
    have hle := Finset.card_le_univ (Finset.univ.filter fun j : Fin 1 ↦ x j = i)
    simp only [Fintype.card_fin] at hle; change bwCardCount 1 x i ≤ 1 at hle
    rcases (by omega : bwCardCount 1 x i = 0 ∨ bwCardCount 1 x i = 1) with h0 | h1
    · simp [h0]
    · simp only [h1, Nat.cast_one, one_mul]; linarith [(p.weights i).coe_nonneg]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    mul_le_mul_of_nonneg_left (hterm i) (hw i)
  have hp2 : ∑ i : ι, (p.weights i : ℝ) ^ 2 ≤ 1 := by
    have hle : ∑ i : ι, (p.weights i : ℝ) ^ 2 ≤ ∑ i : ι, (p.weights i : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ by
        nlinarith only [(p.weights i).coe_nonneg,
          (by exact_mod_cast p.weights_apply_le_one i : (p.weights i : ℝ) ≤ 1)]
    exact hle.trans (by exact_mod_cast p.total_of_fintype : ∑ i : ι, (p.weights i : ℝ) = 1).le
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun i ↦ w i * (p.weights i : ℝ)) (fun i ↦ (p.weights i : ℝ))
  simp_rw [mul_assoc, ← sq] at hcs
  simp_rw [mul_pow] at hcs
  exact hsum.trans (Real.le_sqrt_of_sq_le (hcs.trans (mul_le_of_le_one_right (by positivity) hp2)))

/-- **Balakrishnan–Wasserman weighted finite-sample tail bound**: for any multinomial sample
`W ~ multinomialMeasure n p` with `n ≥ 1`, nonnegative cell weights `w : ι → ℝ` satisfying
`0 < ∑ i, w i ^ 2 * p_i ^ 2`, and significance level `α > 0`,
$$
\mathbb{P}\!\left(\sum_{i \in \iota} w_i \bigl((W_i - n p_i)^2 - W_i\bigr)
  \ge n \sqrt{\frac{2}{\alpha}\sum_{i \in \iota} w_i^2 p_i^2}\right) \le \alpha.
$$ -/
theorem balakrishnanWasserman_weighted_chiSquared_le {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n)
    (p : StdSimplex ℝ≥0 ι) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw_pos : 0 < ∑ i : ι, w i ^ 2 * (p.weights i : ℝ) ^ 2)
    {W : Ω → ι → ℕ} (hW : HasLaw W (multinomialMeasure n p) P)
    {α : ℝ} (hα : 0 < α) :
    P.real {ω | (n : ℝ) * √(2 / α * ∑ i : ι, w i ^ 2 * (p.weights i : ℝ) ^ 2) ≤
      ∑ i : ι, w i * (((W ω i : ℝ) - n * p.weights i) ^ 2 - (W ω i : ℝ))} ≤ α := by
  classical
  by_cases hα1 : 1 ≤ α
  · exact (measureReal_mono (Set.subset_univ _)).trans (by simp [hα1])
  have hα_lt : α < 1 := lt_of_not_ge hα1
  let _ : MeasurableSpace ι := ⊤
  have _ : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  let μ := Measure.pi (fun _ : Fin n ↦ categoricalMeasure p)
  let Z : (ι → ℕ) → ℝ := fun u ↦
    ∑ i : ι, w i * (((u i : ℝ) - (n : ℝ) * p.weights i) ^ 2 - (u i : ℝ))
  let C : (ι → ℕ) → ℝ := fun u ↦
    ∑ i : ι, w i * (((u i : ℝ) - (n : ℝ) * p.weights i) ^ 2 - (u i : ℝ) +
      (n : ℝ) * (p.weights i : ℝ) ^ 2)
  let τ : ℝ := (n : ℝ) * √(2 / α * ∑ i : ι, w i ^ 2 * (p.weights i : ℝ) ^ 2)
  have hZ_meas : Measurable Z := Finset.measurable_sum Finset.univ fun i _ ↦ Measurable.const_mul
    ((((measurable_from_top.comp (measurable_pi_apply i)).sub measurable_const).pow_const 2).sub
      (measurable_from_top.comp (measurable_pi_apply i))) _
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · have hmap_eq : P.real {ω | τ ≤ Z (W ω)} = μ.real {x | τ ≤ Z (bwCardCount 1 x)} := by
      have hset : MeasurableSet {u : ι → ℕ | τ ≤ Z u} := measurableSet_le measurable_const hZ_meas
      change (P (W ⁻¹' {u | τ ≤ Z u})).toReal = μ.real {x | τ ≤ Z (bwCardCount 1 x)}
      rw [← Measure.map_apply_of_aemeasurable hW.aemeasurable hset, hW.map_eq,
        ← map_bwCardCount 1 p, Measure.map_apply (measurable_bwCardCount 1) hset, ← measureReal_def]
      rfl
    rw [hmap_eq]
    have hS₂_lt : √(∑ i : ι, w i ^ 2 * (p.weights i : ℝ) ^ 2) < τ := by
      dsimp only [τ]; rw [Nat.cast_one, one_mul]
      exact Real.sqrt_lt_sqrt (by positivity)
        (lt_mul_of_one_lt_left hw_pos ((one_lt_div hα).mpr (by linarith)))
    have hempty : {x : Fin 1 → ι | τ ≤ Z (bwCardCount 1 x)} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact (bwWeightedCentered_n_one_le p w hw x).trans_lt hS₂_lt
    rw [hempty, measureReal_empty]; exact hα.le
  · let m₀ : ℝ := (n : ℝ) * ∑ i : ι, w i * (p.weights i : ℝ) ^ 2
    have hm₀ : 0 ≤ m₀ := mul_nonneg (Nat.cast_nonneg n)
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _))
    have hτ_pos : 0 < τ :=
      mul_pos (Nat.cast_pos.mpr (by omega)) (Real.sqrt_pos.mpr (by positivity))
    have hZ_eq : ∀ u : ι → ℕ, C u = Z u + m₀ := fun u ↦ by
      dsimp only [C, Z, m₀]
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsub : {ω | τ ≤ Z (W ω)} ⊆ {ω | τ ^ 2 ≤ (C (W ω)) ^ 2} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [hZ_eq (W ω)]
      exact pow_le_pow_left₀ hτ_pos.le (by linarith only [hω, hm₀]) 2
    have hC_meas : Measurable C := Finset.measurable_sum Finset.univ fun i _ ↦ Measurable.const_mul
      (((((measurable_from_top.comp (measurable_pi_apply i)).sub measurable_const).pow_const 2).sub
        (measurable_from_top.comp (measurable_pi_apply i))).add measurable_const) _
    have hC_int : Integrable (fun ω ↦ (C (W ω)) ^ 2) P := by
      let _ := isProbabilityMeasure_multinomialMeasure n p
      exact (integrable_map_measure (hC_meas.pow_const 2).aestronglyMeasurable
        hW.aemeasurable).mp (hW.map_eq ▸ integrable_multinomialMeasure _ n p)
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P)
      (ae_of_all _ fun ω ↦ sq_nonneg (C (W ω))) hC_int (τ ^ 2)
    have hτ_sq : τ ^ 2 = (n : ℝ) ^ 2 * (2 / α * ∑ i : ι, w i ^ 2 * (p.weights i : ℝ) ^ 2) := by
      dsimp only [τ]; rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hbound : τ ^ 2 * P.real {ω | τ ≤ Z (W ω)} ≤ τ ^ 2 * α := calc
      τ ^ 2 * P.real {ω | τ ≤ Z (W ω)}
          ≤ τ ^ 2 * P.real {ω | τ ^ 2 ≤ (C (W ω)) ^ 2} :=
            mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg _)
      _ ≤ ∫ ω, (C (W ω)) ^ 2 ∂P := hmarkov
      _ ≤ 2 * (n : ℝ) ^ 2 * ∑ i : ι, w i ^ 2 * (p.weights i : ℝ) ^ 2 :=
            integral_weightedChiSquaredContrast_sq_le hn2 p w hW
      _ = τ ^ 2 * α := by rw [hτ_sq]; field_simp [hα.ne']
    exact le_of_mul_le_mul_left hbound (sq_pos_of_pos hτ_pos)

end WeightedContrastBW

/-! ### 5. Non-Vacuity Witness on `Fin 3` -/

section Witness

-- Active non-vacuity witness on `Fin 3` with non-uniform null `(1/2, 1/4, 1/4)`, sample size
-- `n = 8`, and counts `N = (3, 3, 2)`.
example :
    let _ : IsProbabilityMeasure (chiSquaredMeasure 2) :=
      isProbabilityMeasure_chiSquaredMeasure (by norm_num)
    Nontrivial (Fin 3) ∧
      ∃ (p : StdSimplex ℝ≥0 (Fin 3)) (N : Fin 3 → ℕ),
        (∀ i, 0 < p.weights i) ∧
        ∑ i, N i = 8 ∧
        pearsonChiSquaredStat 8 N (fun i ↦ p.weights i) = 3 / 4 ∧
        0 < pearsonChiSquaredStat 8 N (fun i ↦ p.weights i) ∧
        (8 : ℝ) *
            (InformationTheory.chiSqDiv (empiricalCategoricalMeasure 8 N)
              (categoricalMeasure p)).toReal =
          pearsonChiSquaredStat 8 N (fun i ↦ p.weights i) ∧
        (reducedMultinomialCov p 0).PosDef ∧
        (reducedMultinomialCov p 0)⁻¹ = reducedMultinomialPrecision p 0 ∧
        mahalanobisForm (reducedMultinomialCov p 0)
            ((EuclideanSpace.equiv {i : Fin 3 // i ≠ 0} ℝ).symm
              fun j ↦ ((N j.val : ℝ) - 8 * p.weights j.val) / √8) =
          pearsonChiSquaredStat 8 N (fun i ↦ p.weights i) ∧
        let _ (n : ℕ) : IsProbabilityMeasure (multinomialMeasure n p) :=
          isProbabilityMeasure_multinomialMeasure n p
        TendstoInDistribution
          (fun (n : ℕ) (k : Fin 3 → ℕ) ↦ pearsonChiSquaredStat n k (fun i ↦ p.weights i))
          atTop (id : ℝ → ℝ) (fun n ↦ multinomialMeasure n p) (chiSquaredMeasure 2) := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure 2) :=
    isProbabilityMeasure_chiSquaredMeasure (by norm_num)
  let p : StdSimplex ℝ≥0 (Fin 3) :=
    { weights := Finsupp.equivFunOnFinite.symm ![1 / 2, 1 / 4, 1 / 4]
      nonneg := fun _ ↦ bot_le
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        simp only [Finsupp.coe_equivFunOnFinite_symm, Fin.sum_univ_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
        norm_num }
  let N : Fin 3 → ℕ := ![3, 3, 2]
  have hp : ∀ i, 0 < p.weights i := fun i ↦ by fin_cases i <;> simp [p]
  have hN : ∑ i, N i = 8 := by decide
  have hstat : pearsonChiSquaredStat 8 N (fun i ↦ p.weights i) = 3 / 4 := by
    rw [pearsonChiSquaredStat_def, Fin.sum_univ_three]; simp [p, N]; norm_num
  have hclt' :
      let _ (n : ℕ) : IsProbabilityMeasure (multinomialMeasure n p) :=
        isProbabilityMeasure_multinomialMeasure n p
      TendstoInDistribution
        (fun (n : ℕ) (k : Fin 3 → ℕ) ↦ pearsonChiSquaredStat n k (fun i ↦ p.weights i))
        atTop (id : ℝ → ℝ) (fun n ↦ multinomialMeasure n p) (chiSquaredMeasure 2) := by
    let _ (n : ℕ) : IsProbabilityMeasure (multinomialMeasure n p) :=
      isProbabilityMeasure_multinomialMeasure n p
    let _ : IsProbabilityMeasure (chiSquaredMeasure ((Fintype.card (Fin 3) : ℝ) - 1)) :=
      isProbabilityMeasure_chiSquaredMeasure (by norm_num)
    refine (tendstoInDistribution_pearsonChiSquaredStat_multinomialMeasure p hp).congr_map
      (fun n ↦ (measurable_pearsonChiSquaredStat n _).aemeasurable) aemeasurable_id
      (.of_forall fun _ ↦ rfl) ?_
    rw [Measure.map_id, Measure.map_id]; congr 1; norm_num
  let _ (n : ℕ) : IsProbabilityMeasure (multinomialMeasure n p) :=
    isProbabilityMeasure_multinomialMeasure n p
  refine ⟨inferInstance, p, N, hp, hN, hstat, by linarith,
    mul_toReal_chiSqDiv_empiricalCategoricalMeasure 8 N p (by omega) hp,
    posDef_reducedMultinomialCov p hp 0, inv_reducedMultinomialCov p hp 0, ?_, hclt'⟩
  simpa using mahalanobisForm_reducedMultinomialCov_eq_pearsonChiSquaredStat p hp 0 (by omega) hN

end Witness

end Statistics

end
