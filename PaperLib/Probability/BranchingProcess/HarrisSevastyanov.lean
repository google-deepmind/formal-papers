module

public import PaperLib.Probability.BranchingProcess.Extinction

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# Harris–Sevastyanov Transform, Extinction Slope, and Residual Convergence

This module develops the Harris–Sevastyanov subcritical transform measure and the foundational
analytic machinery for Galton–Watson extinction asymptotics:

1. **Harris–Sevastyanov subcritical transform measure**:
   `ProbabilityTheory.harrisSevastyanovMeasure` on $\mathbb{N}$, assigning weight
   $\mu_{\mathbb{R}}(\{0\}) / q_{\mathrm{ext}}(\mu)$ at $0$ and
   $\mu_{\mathbb{R}}(\{k\})\,q_{\mathrm{ext}}(\mu)^{k - 1}$ at $k \ge 1$ (totalized to $\delta_0$
   when $q_{\mathrm{ext}}(\mu) = 0$), with probability-measure closure, generating function scaling
   $G_{\tilde\mu}(s) = G_\mu(q s) / q$, finite offspring mean equal to
   `ProbabilityTheory.gwExtinctionSlope`, and subcriticality whenever $0 < \mu(\{0\})$,
   $\mu_{\mathbb{R}}(\{0\}) + \mu_{\mathbb{R}}(\{1\}) < 1$, and $m(\mu) \ne 1$.
2. **Extinction slope, second factorial moment at $q$, residual, and Kolmogorov limit**:
   `ProbabilityTheory.gwExtinctionSlope`, `ProbabilityTheory.gwExtinctionSecondDeriv`,
   `ProbabilityTheory.gwResidual`, `ProbabilityTheory.gwKolmogorovLimit`, and
   `ProbabilityTheory.kolmogorovConstant`, together with positivity, sub-unity $0 < \gamma < 1$,
   and left-hand derivative limits along $\mathcal{N}_<(q)$.
3. **Uniform convergence and sub-extinction residual monotonicity**:
   pointwise convergence $G_\mu^{\circ n}(s) \to q$ on $[0, 1)$, uniform convergence on $[0, r]$
   for $r < 1$, forward invariance of $[0, q)$, and antitonicity and convergence of
   $\gamma^{-n}(q - G_\mu^{\circ n}(s))$ on $[0, q)$.

## Main declarations

- `ProbabilityTheory.harrisSevastyanovMeasure`: Harris–Sevastyanov subcritical transform measure.
- `ProbabilityTheory.gwExtinctionSlope`, `ProbabilityTheory.gwExtinctionSecondDeriv`,
  `ProbabilityTheory.gwResidual`, `ProbabilityTheory.gwKolmogorovLimit`,
  `ProbabilityTheory.kolmogorovConstant`: extinction slope, second factorial moment at $q$,
  residual, Kolmogorov limit function, and Kolmogorov constant.
- `ProbabilityTheory.isProbabilityMeasure_harrisSevastyanovMeasure`,
  `ProbabilityTheory.pgf_harrisSevastyanovMeasure`,
  `ProbabilityTheory.offspringMean_harrisSevastyanovMeasure`,
  `ProbabilityTheory.isSubcriticalOffspring_harrisSevastyanovMeasure`: Harris–Sevastyanov API.
- `ProbabilityTheory.gwExtinctionSlope_pos`, `ProbabilityTheory.gwExtinctionSlope_lt_one`,
  `ProbabilityTheory.tendsto_deriv_pgf_nhdsLT_gwExtinctionProb`,
  `ProbabilityTheory.tendsto_iteratedDeriv_two_pgf_nhdsLT_gwExtinctionProb`: extinction-point
  derivative API.
- `ProbabilityTheory.tendstoUniformlyOn_iterate_pgf_Icc`,
  `ProbabilityTheory.antitone_gwResidual_div_pow`,
  `ProbabilityTheory.tendsto_gwResidual_div_pow_of_mem_Ico`,
  `ProbabilityTheory.kolmogorovConstant_le_gwExtinctionProb`: convergence and monotonicity on
  $[0, q)$.

## References

* Azam Imomov, Misliddin Murtazaev, *On explicit form of the Kolmogorov constant in the theory
  of Galton-Watson Branching Processes*, arXiv:2205.03024 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology

namespace ProbabilityTheory

/-! ### 1. Harris–Sevastyanov subcritical transform measure -/

section HarrisSevastyanov

/-- The Harris–Sevastyanov subcritical transform measure $\tilde\mu$ on $\mathbb{N}$, assigning
weight $\mu_{\mathbb{R}}(\{0\}) / q_{\mathrm{ext}}(\mu)$ at $0$ and
$\mu_{\mathbb{R}}(\{k\})\,q_{\mathrm{ext}}(\mu)^{k - 1}$ at $k \ge 1$, explicitly totalized to
$\delta_0$ when $q_{\mathrm{ext}}(\mu) = 0$. -/
def harrisSevastyanovMeasure (μ : Measure ℕ) : Measure ℕ :=
  if gwExtinctionProb μ = 0 then Measure.dirac 0
  else
    Measure.sum fun k : ℕ ↦
      ENNReal.ofReal
        (if k = 0 then μ.real {0} / gwExtinctionProb μ
        else μ.real {k} * (gwExtinctionProb μ) ^ (k - 1)) • Measure.dirac k

/-- Definitional unfolding of `ProbabilityTheory.harrisSevastyanovMeasure`. -/
theorem harrisSevastyanovMeasure_def (μ : Measure ℕ) :
    harrisSevastyanovMeasure μ =
      if gwExtinctionProb μ = 0 then Measure.dirac 0
      else
        Measure.sum fun k : ℕ ↦
          ENNReal.ofReal
            (if k = 0 then μ.real {0} / gwExtinctionProb μ
            else μ.real {k} * (gwExtinctionProb μ) ^ (k - 1)) • Measure.dirac k := rfl

private lemma harrisSevastyanovMeasure_eq_sum (μ : Measure ℕ) (hq : 0 < gwExtinctionProb μ) :
    harrisSevastyanovMeasure μ =
      Measure.sum fun k : ℕ ↦
        ENNReal.ofReal
          (if k = 0 then μ.real {0} / gwExtinctionProb μ
          else μ.real {k} * (gwExtinctionProb μ) ^ (k - 1)) • Measure.dirac k := by
  rw [harrisSevastyanovMeasure_def, ite_eq_right_iff.mpr fun h ↦ absurd h hq.ne']

/-- When `gwExtinctionProb μ = 0`, `harrisSevastyanovMeasure μ` equals `Measure.dirac 0`. -/
theorem harrisSevastyanovMeasure_eq_dirac_zero {μ : Measure ℕ} (hq : gwExtinctionProb μ = 0) :
    harrisSevastyanovMeasure μ = Measure.dirac 0 := by
  rw [harrisSevastyanovMeasure_def, ite_eq_left_iff.mpr fun h ↦ absurd hq h]

/-- Real singleton mass of `harrisSevastyanovMeasure μ` at `0` for `0 < gwExtinctionProb μ`. -/
@[simp, grind =]
theorem harrisSevastyanovMeasure_real_singleton_zero (μ : Measure ℕ)
    (hq : 0 < gwExtinctionProb μ) :
    (harrisSevastyanovMeasure μ).real {0} = μ.real {0} / gwExtinctionProb μ := by
  rw [harrisSevastyanovMeasure_eq_sum μ hq, measureReal_def, Measure.sum_smul_dirac_singleton]
  simp only [↓reduceIte]
  rw [ENNReal.toReal_ofReal (div_nonneg measureReal_nonneg hq.le)]

/-- Real singleton mass of `harrisSevastyanovMeasure μ` at `k + 1` for `0 < gwExtinctionProb μ`. -/
@[simp, grind =]
theorem harrisSevastyanovMeasure_real_singleton_succ (μ : Measure ℕ)
    (hq : 0 < gwExtinctionProb μ) (k : ℕ) :
    (harrisSevastyanovMeasure μ).real {k + 1} = μ.real {k + 1} * (gwExtinctionProb μ) ^ k := by
  rw [harrisSevastyanovMeasure_eq_sum μ hq, measureReal_def, Measure.sum_smul_dirac_singleton]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
  rw [ENNReal.toReal_ofReal (mul_nonneg measureReal_nonneg (pow_nonneg hq.le k))]

private lemma hasSum_harrisSevastyanov_weights (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hq : 0 < gwExtinctionProb μ) :
    HasSum (fun k : ℕ ↦
      if k = 0 then μ.real {0} / gwExtinctionProb μ
      else μ.real {k} * (gwExtinctionProb μ) ^ (k - 1)) 1 := by
  set q := gwExtinctionProb μ
  have hq_mem := gwExtinctionProb_mem_Icc μ
  have hpgf : HasSum (fun k : ℕ ↦ μ.real {k} * q ^ k) q := by
    have h := TauCeti.Probability.hasSum_pgf μ (abs_le.mpr ⟨by linarith [hq_mem.1], hq_mem.2⟩)
    rwa [pgf_gwExtinctionProb μ] at h
  have hdiv : HasSum (fun k : ℕ ↦ μ.real {k} * q ^ k / q) 1 := by
    simpa [div_self hq.ne'] using hpgf.div_const q
  refine hdiv.congr_fun fun k ↦ ?_
  rcases k with _ | k
  · simp [q]
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      pow_succ]
    change _ = μ.real {k + 1} * (gwExtinctionProb μ ^ k * gwExtinctionProb μ) / gwExtinctionProb μ
    rw [mul_div_assoc, mul_div_cancel_right₀ _ hq.ne']

/-- When `0 < gwExtinctionProb μ`, `harrisSevastyanovMeasure μ` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_harrisSevastyanovMeasure (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hq : 0 < gwExtinctionProb μ) :
    IsProbabilityMeasure (harrisSevastyanovMeasure μ) := by
  rw [harrisSevastyanovMeasure_eq_sum μ hq]
  refine (hasSum_harrisSevastyanov_weights μ hq).isProbabilityMeasure_sum_dirac fun k ↦ ?_
  rcases k with _ | k
  · simpa using div_nonneg measureReal_nonneg hq.le
  · simpa using mul_nonneg measureReal_nonneg (pow_nonneg hq.le k)

/-- For any probability measure `μ` on `ℕ`, `harrisSevastyanovMeasure μ` is a probability
measure. -/
instance instIsProbabilityMeasureHarrisSevastyanovMeasure (μ : Measure ℕ)
    [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (harrisSevastyanovMeasure μ) := by
  rcases eq_or_lt_of_le (gwExtinctionProb_mem_Icc μ).1 with h0 | hpos
  · rw [harrisSevastyanovMeasure_eq_dirac_zero h0.symm]; infer_instance
  · exact isProbabilityMeasure_harrisSevastyanovMeasure μ hpos

/-- Generating function of `harrisSevastyanovMeasure μ`: for `0 < gwExtinctionProb μ` and
`|s| ≤ 1`,
`pgf id (harrisSevastyanovMeasure μ) s = pgf id μ (gwExtinctionProb μ * s) / gwExtinctionProb μ`.
-/
theorem pgf_harrisSevastyanovMeasure (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hq : 0 < gwExtinctionProb μ) {s : ℝ} (hs : |s| ≤ 1) :
    TauCeti.Probability.pgf id (harrisSevastyanovMeasure μ) s =
      TauCeti.Probability.pgf id μ (gwExtinctionProb μ * s) / gwExtinctionProb μ := by
  set q := gwExtinctionProb μ
  have hqs : |q * s| ≤ 1 := by
    rw [abs_mul, abs_of_pos hq]
    exact (mul_le_mul_of_nonneg_right (gwExtinctionProb_mem_Icc μ).2 (abs_nonneg s)).trans
      (by simpa using hs)
  have hdiv := (TauCeti.Probability.hasSum_pgf μ hqs).div_const q
  refine (TauCeti.Probability.hasSum_pgf (harrisSevastyanovMeasure μ) hs).unique
    (hdiv.congr_fun fun k ↦ ?_)
  rcases k with _ | k
  · simp [harrisSevastyanovMeasure_real_singleton_zero μ hq, q]
  · rw [harrisSevastyanovMeasure_real_singleton_succ μ hq k, mul_pow, pow_succ, pow_succ]
    change μ.real {k + 1} * gwExtinctionProb μ ^ k * (s ^ k * s) =
      μ.real {k + 1} * (gwExtinctionProb μ ^ k * gwExtinctionProb μ * (s ^ k * s)) /
        gwExtinctionProb μ
    have hmul : μ.real {k + 1} * (gwExtinctionProb μ ^ k * gwExtinctionProb μ * (s ^ k * s)) =
        (μ.real {k + 1} * gwExtinctionProb μ ^ k * (s ^ k * s)) * gwExtinctionProb μ := by ring
    rw [hmul, mul_div_cancel_right₀ _ hq.ne']

/-- When `gwExtinctionProb μ = 1`, `harrisSevastyanovMeasure μ` equals `μ`. -/
theorem harrisSevastyanovMeasure_eq_self (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hq : gwExtinctionProb μ = 1) :
    harrisSevastyanovMeasure μ = μ := by
  have hqpos : 0 < gwExtinctionProb μ := by linarith
  refine Measure.ext_of_measureReal_singleton fun k ↦ ?_
  rcases k with _ | k
  · rw [harrisSevastyanovMeasure_real_singleton_zero μ hqpos, hq, div_one]
  · rw [harrisSevastyanovMeasure_real_singleton_succ μ hqpos k, hq, one_pow, mul_one]

private lemma summable_natCast_mul_pow_of_lt_one (μ : Measure ℕ) [IsFiniteMeasure μ]
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun k : ℕ ↦ μ.real {k + 1} * q ^ k * ((k + 1 : ℕ) : ℝ)) := by
  have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
  have hsum : Summable (fun k : ℕ ↦ μ.real Set.univ * (((k + 1 : ℕ) : ℝ) * q ^ k)) :=
    ((((summable_pow_mul_geometric_of_norm_lt_one 1 hq_norm).add
      (summable_geometric_of_lt_one hq0 hq1)).congr fun k ↦ by
      simp [Nat.cast_add]; ring).mul_left _)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hsum
  have hle : μ.real {k + 1} ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
  calc
    μ.real {k + 1} * q ^ k * ((k + 1 : ℕ) : ℝ)
      = μ.real {k + 1} * (((k + 1 : ℕ) : ℝ) * q ^ k) := by ring
    _ ≤ μ.real Set.univ * (((k + 1 : ℕ) : ℝ) * q ^ k) :=
        mul_le_mul_of_nonneg_right hle (by positivity)

/-- When `0 < gwExtinctionProb μ < 1`, `harrisSevastyanovMeasure μ` has finite offspring mean even
without assuming `HasFiniteOffspringMean μ`. -/
theorem hasFiniteOffspringMean_harrisSevastyanovMeasure_of_lt_one (μ : Measure ℕ)
    [IsProbabilityMeasure μ] (hq0 : 0 < gwExtinctionProb μ) (hq1 : gwExtinctionProb μ < 1) :
    HasFiniteOffspringMean (harrisSevastyanovMeasure μ) where
  toIsProbabilityMeasure := isProbabilityMeasure_harrisSevastyanovMeasure μ hq0
  integrable_natCast := by
    rw [harrisSevastyanovMeasure_eq_sum μ hq0, integrable_sum_dirac_iff]
    · rw [← summable_nat_add_iff 1]
      refine (summable_natCast_mul_pow_of_lt_one μ hq0.le hq1).congr fun k ↦ ?_
      have hnn : 0 ≤ μ.real {k + 1} * (gwExtinctionProb μ) ^ k :=
        mul_nonneg measureReal_nonneg (pow_nonneg hq0.le k)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k)), Nat.add_sub_cancel,
        ENNReal.toReal_ofReal hnn, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    · intro k; simp

/-- When `μ` has finite offspring mean and `0 < gwExtinctionProb μ`, `harrisSevastyanovMeasure μ`
has finite offspring mean. -/
theorem hasFiniteOffspringMean_harrisSevastyanovMeasure (μ : Measure ℕ)
    [HasFiniteOffspringMean μ] (hq : 0 < gwExtinctionProb μ) :
    HasFiniteOffspringMean (harrisSevastyanovMeasure μ) := by
  rcases eq_or_lt_of_le (gwExtinctionProb_mem_Icc μ).2 with h1 | h1
  · rwa [harrisSevastyanovMeasure_eq_self μ h1]
  · exact hasFiniteOffspringMean_harrisSevastyanovMeasure_of_lt_one μ hq h1

end HarrisSevastyanov

/-! ### 2. Extinction slope, second factorial moment, residual, and Kolmogorov limit -/

section DefinitionsAndSlopes

/-- Extinction slope $\gamma(\mu)$ of $\mu$, equal to $G_\mu'(q_{\mathrm{ext}}(\mu))$ when
$q_{\mathrm{ext}}(\mu) < 1$ and $m(\mu)$ when $q_{\mathrm{ext}}(\mu) \ge 1$. -/
def gwExtinctionSlope (μ : Measure ℕ) : ℝ :=
  if gwExtinctionProb μ < 1 then deriv (TauCeti.Probability.pgf id μ) (gwExtinctionProb μ)
  else offspringMean μ

/-- Definitional unfolding of `ProbabilityTheory.gwExtinctionSlope`. -/
theorem gwExtinctionSlope_def (μ : Measure ℕ) :
    gwExtinctionSlope μ =
      if gwExtinctionProb μ < 1 then deriv (TauCeti.Probability.pgf id μ) (gwExtinctionProb μ)
      else offspringMean μ := rfl

/-- Second factorial moment $G_\mu''(q_{\mathrm{ext}}(\mu))$ of $\mu$ at $q_{\mathrm{ext}}(\mu)$,
equal to `iteratedDeriv 2 (TauCeti.Probability.pgf id μ) (gwExtinctionProb μ)` when
$q_{\mathrm{ext}}(\mu) < 1$ and $\int_{\mathbb{N}} k(k - 1)\,\mathrm{d}\mu(k)$ when
$q_{\mathrm{ext}}(\mu) \ge 1$. -/
def gwExtinctionSecondDeriv (μ : Measure ℕ) : ℝ :=
  if gwExtinctionProb μ < 1 then
    iteratedDeriv 2 (TauCeti.Probability.pgf id μ) (gwExtinctionProb μ)
  else ∫ k : ℕ, (k.descFactorial 2 : ℝ) ∂μ

/-- Definitional unfolding of `ProbabilityTheory.gwExtinctionSecondDeriv`. -/
theorem gwExtinctionSecondDeriv_def (μ : Measure ℕ) :
    gwExtinctionSecondDeriv μ =
      if gwExtinctionProb μ < 1 then
        iteratedDeriv 2 (TauCeti.Probability.pgf id μ) (gwExtinctionProb μ)
      else ∫ k : ℕ, (k.descFactorial 2 : ℝ) ∂μ := rfl

/-- The generation-$n$ extinction residual $q_{\mathrm{ext}}(\mu) - G_\mu^{\circ n}(s)$. -/
def gwResidual (μ : Measure ℕ) (n : ℕ) (s : ℝ) : ℝ :=
  gwExtinctionProb μ - (TauCeti.Probability.pgf id μ)^[n] s

/-- Definitional unfolding of `ProbabilityTheory.gwResidual`. -/
theorem gwResidual_def (μ : Measure ℕ) (n : ℕ) :
    gwResidual μ n = fun s ↦ gwExtinctionProb μ - (TauCeti.Probability.pgf id μ)^[n] s := rfl

/-- Pointwise evaluation of `ProbabilityTheory.gwResidual`. -/
@[grind =]
theorem gwResidual_apply (μ : Measure ℕ) (n : ℕ) (s : ℝ) :
    gwResidual μ n s = gwExtinctionProb μ - (TauCeti.Probability.pgf id μ)^[n] s := rfl

/-- At generation $n = 0$, `gwResidual μ 0 s = gwExtinctionProb μ - s`. -/
@[simp, grind =]
theorem gwResidual_zero (μ : Measure ℕ) (s : ℝ) :
    gwResidual μ 0 s = gwExtinctionProb μ - s := rfl

/-- The Kolmogorov–Schröder limit function
$K_\mu(s) = \lim_{n \to \infty} (q_{\mathrm{ext}}(\mu) - G_\mu^{\circ n}(s)) / \gamma(\mu)^n$. -/
def gwKolmogorovLimit (μ : Measure ℕ) (s : ℝ) : ℝ :=
  Filter.limUnder Filter.atTop (fun n : ℕ ↦ gwResidual μ n s / (gwExtinctionSlope μ) ^ n)

/-- Definitional unfolding of `ProbabilityTheory.gwKolmogorovLimit`. -/
theorem gwKolmogorovLimit_def (μ : Measure ℕ) :
    gwKolmogorovLimit μ =
      fun s ↦ Filter.limUnder Filter.atTop
        (fun n : ℕ ↦ gwResidual μ n s / (gwExtinctionSlope μ) ^ n) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.gwKolmogorovLimit`. -/
@[grind =]
theorem gwKolmogorovLimit_apply (μ : Measure ℕ) (s : ℝ) :
    gwKolmogorovLimit μ s =
      Filter.limUnder Filter.atTop
        (fun n : ℕ ↦ gwResidual μ n s / (gwExtinctionSlope μ) ^ n) := rfl

/-- Kolmogorov's asymptotic survival constant $\kappa(\mu) = K_\mu(0)$. -/
def kolmogorovConstant (μ : Measure ℕ) : ℝ :=
  gwKolmogorovLimit μ 0

/-- Definitional unfolding of `ProbabilityTheory.kolmogorovConstant`. -/
theorem kolmogorovConstant_def (μ : Measure ℕ) :
    kolmogorovConstant μ = gwKolmogorovLimit μ 0 := rfl

/-- Power-series `HasSum` representation of `deriv (TauCeti.Probability.pgf id μ) y` on
`|y| < 1`. -/
lemma hasSum_deriv_pgf (μ : Measure ℕ) [IsFiniteMeasure μ] {y : ℝ} (hy : |y| < 1) :
    HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * μ.real {k + 1} * y ^ k)
      (deriv (TauCeti.Probability.pgf id μ) y) := by
  have hy_ball : ‖y‖ₑ < (1 : ℝ≥0∞) := by
    rw [← ofReal_norm, ENNReal.ofReal_lt_one]; simpa [Real.norm_eq_abs] using hy
  have h :=
    (TauCeti.Probability.hasFPowerSeriesOnBall_pgf μ).iteratedDeriv_eq_tsum_descFactorial_mul_pow
      hy_ball 1
  rw [iteratedDeriv_one] at h
  have hsum1 : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * μ.real {k + 1} * y ^ k) := by
    refine Summable.of_norm ?_
    refine (summable_natCast_mul_pow_of_lt_one μ (abs_nonneg y) hy).congr fun k ↦ ?_
    have hk_nn : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg hk_nn,
      abs_of_nonneg measureReal_nonneg]
    ring
  have hsum_full :
      Summable (fun k : ℕ ↦ (k.descFactorial 1 : ℝ) * μ.real {k} * y ^ (k - 1)) :=
    (summable_nat_add_iff 1).mp (hsum1.congr fun k ↦ by simp)
  rw [h, ← hsum_full.sum_add_tsum_nat_add 1, Finset.sum_range_one]
  simpa using hsum1.hasSum

/-- Power-series `HasSum` representation of `iteratedDeriv 2 (TauCeti.Probability.pgf id μ) y` on
`|y| < 1`. -/
lemma hasSum_iteratedDeriv_two_pgf (μ : Measure ℕ) [IsFiniteMeasure μ] {y : ℝ}
    (hy : |y| < 1) :
    HasSum (fun k : ℕ ↦ (((k + 2).descFactorial 2 : ℕ) : ℝ) * μ.real {k + 2} * y ^ k)
      (iteratedDeriv 2 (TauCeti.Probability.pgf id μ) y) := by
  have hy_ball : ‖y‖ₑ < (1 : ℝ≥0∞) := by
    rw [← ofReal_norm, ENNReal.ofReal_lt_one]; simpa [Real.norm_eq_abs] using hy
  have h :=
    (TauCeti.Probability.hasFPowerSeriesOnBall_pgf μ).iteratedDeriv_eq_tsum_descFactorial_mul_pow
      hy_ball 2
  have hyn : ‖|y|‖ < 1 := by rwa [Real.norm_eq_abs, abs_abs]
  have hbase : Summable (fun k : ℕ ↦ μ.real Set.univ * (((k + 2 : ℕ) : ℝ) ^ 2 * |y| ^ k)) :=
    ((((summable_pow_mul_geometric_of_norm_lt_one 2 hyn).add
      ((summable_pow_mul_geometric_of_norm_lt_one 1 hyn).mul_left 4)).add
      ((summable_geometric_of_lt_one (abs_nonneg y) hy).mul_left 4)).congr fun k ↦ by
      push_cast; ring).mul_left _
  have hnorm : Summable (fun k : ℕ ↦
      ‖(((k + 2).descFactorial 2 : ℕ) : ℝ) * μ.real {k + 2} * y ^ k‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hbase
    have hle1 : μ.real {k + 2} ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
    have hle2 : ((k + 2).descFactorial 2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast (k + 2).descFactorial_le_pow 2
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg ((k + 2).descFactorial 2)), abs_of_nonneg measureReal_nonneg]
    calc
      (((k + 2).descFactorial 2 : ℕ) : ℝ) * μ.real {k + 2} * |y| ^ k
        = μ.real {k + 2} * ((((k + 2).descFactorial 2 : ℕ) : ℝ) * |y| ^ k) := by ring
      _ ≤ μ.real Set.univ * (((k + 2 : ℕ) : ℝ) ^ 2 * |y| ^ k) := by gcongr
  have hsum := hnorm.of_norm
  have hsum_full : Summable (fun k : ℕ ↦ (k.descFactorial 2 : ℝ) * μ.real {k} * y ^ (k - 2)) :=
    (summable_nat_add_iff 2).mp (hsum.congr fun k ↦ by simp)
  rw [h, ← hsum_full.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one]
  simpa using hsum.hasSum

/-- The offspring mean of `harrisSevastyanovMeasure μ` equals `gwExtinctionSlope μ` whenever
`0 < gwExtinctionProb μ < 1`. -/
theorem offspringMean_harrisSevastyanovMeasure_of_lt_one (μ : Measure ℕ)
    [IsProbabilityMeasure μ] (hq0 : 0 < gwExtinctionProb μ) (hq1 : gwExtinctionProb μ < 1) :
    offspringMean (harrisSevastyanovMeasure μ) = gwExtinctionSlope μ := by
  have hfin := hasFiniteOffspringMean_harrisSevastyanovMeasure_of_lt_one μ hq0 hq1
  have hsum : Summable (fun k : ℕ ↦ (harrisSevastyanovMeasure μ).real {k} * (k : ℝ)) := by
    simpa [Real.norm_of_nonneg (Nat.cast_nonneg _)] using
      summable_measureReal_mul_norm_of_integrable hfin.integrable_natCast
  rw [offspringMean_def, integral_countable hfin.integrable_natCast]
  simp_rw [smul_eq_mul]
  rw [← hsum.sum_add_tsum_nat_add 1, Finset.sum_range_one]
  simp only [Nat.cast_zero, mul_zero, zero_add]
  have hq_abs : |gwExtinctionProb μ| < 1 := by rwa [abs_of_pos hq0]
  rw [gwExtinctionSlope_def, ite_eq_left_iff.mpr fun hc ↦ absurd hq1 hc,
    ← (hasSum_deriv_pgf μ hq_abs).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  rw [harrisSevastyanovMeasure_real_singleton_succ μ hq0 k]
  ring

/-- The offspring mean of `harrisSevastyanovMeasure μ` equals `gwExtinctionSlope μ` whenever
`0 < gwExtinctionProb μ` and `μ` has finite offspring mean. -/
theorem offspringMean_harrisSevastyanovMeasure (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (hq : 0 < gwExtinctionProb μ) :
    offspringMean (harrisSevastyanovMeasure μ) = gwExtinctionSlope μ := by
  rcases eq_or_lt_of_le (gwExtinctionProb_mem_Icc μ).2 with h1 | h1
  · rw [harrisSevastyanovMeasure_eq_self μ h1, gwExtinctionSlope_def,
      ite_eq_right_iff.mpr fun hc ↦ by linarith]
  · exact offspringMean_harrisSevastyanovMeasure_of_lt_one μ hq h1

/-- Non-degeneracy `μ.real {0} + μ.real {1} < 1` implies existence of `k ≥ 2` with `μ {k} ≠ 0`. -/
lemma exists_two_le_singleton_ne_zero_of_add_lt_one (μ : Measure ℕ)
    [IsProbabilityMeasure μ] (h01 : μ.real {0} + μ.real {1} < 1) :
    ∃ k : ℕ, 2 ≤ k ∧ μ {k} ≠ 0 := by
  by_contra! hall
  have hsum : ∑' k : ℕ, μ.real {k} = 1 := by
    simpa using (TauCeti.Probability.hasSum_pgf μ (t := 1) (by norm_num)).tsum_eq
  have hfin : ∑' k : ℕ, μ.real {k} = μ.real {0} + μ.real {1} := by
    rw [tsum_eq_sum (s := Finset.range 2), Finset.sum_range_succ, Finset.sum_range_one]
    intro k hk
    simp only [Finset.mem_range, not_lt] at hk
    simp [Measure.real, hall k hk]
  linarith

/-- Positivity `0 < μ {0}` implies `0 < gwExtinctionProb μ`. -/
lemma gwExtinctionProb_pos_of_singleton_zero_pos (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : 0 < μ {0}) :
    0 < gwExtinctionProb μ := by
  have hp0 : 0 < μ.real {0} := by
    rw [measureReal_def]; exact ENNReal.toReal_pos h0.ne' (measure_ne_top μ _)
  have h1 : (TauCeti.Probability.pgf id μ)^[1] 0 = μ.real {0} := by
    simp [TauCeti.Probability.pgf_zero]
  have hle : (TauCeti.Probability.pgf id μ)^[1] 0 ≤ gwExtinctionProb μ := by
    rw [gwExtinctionProb_def]
    refine le_ciSup (f := fun n : ℕ ↦ (TauCeti.Probability.pgf id μ)^[n] 0) ⟨1, ?_⟩ 1
    rintro _ ⟨n, rfl⟩; exact (iterate_pgf_zero_mem_Icc μ n).2
  linarith

/-- Continuity of `TauCeti.Probability.pgf id μ` on `Icc (-1) 1` for any finite measure `μ`. -/
lemma continuousOn_pgf_Icc_unit (μ : Measure ℕ) [IsFiniteMeasure μ] :
    ContinuousOn (TauCeti.Probability.pgf id μ) (Icc (-1 : ℝ) 1) := by
  have hsum : Summable (fun k : ℕ ↦ μ.real {k}) := by
    simpa using summable_measureReal_mul_norm_of_integrable (integrable_const (μ := μ) (1 : ℝ))
  have hunif : TendstoUniformlyOn (fun (s : Finset ℕ) (t : ℝ) ↦ ∑ k ∈ s, μ.real {k} * t ^ k)
      (fun t : ℝ ↦ ∑' k : ℕ, μ.real {k} * t ^ k) atTop (Icc (-1 : ℝ) 1) :=
    tendstoUniformlyOn_tsum hsum fun k t ht ↦ by
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, norm_pow, Real.norm_eq_abs]
      exact mul_le_of_le_one_right measureReal_nonneg
        (pow_le_one₀ (abs_nonneg t) (abs_le.mpr ht))
  exact (hunif.continuousOn ((Eventually.of_forall fun s : Finset ℕ ↦
    continuousOn_finsetSum s fun k _ ↦ continuousOn_const.mul (continuousOn_pow k)).frequently)
    ).congr fun t ht ↦ TauCeti.Probability.pgf_eq_tsum μ (abs_le.mpr ht)

/-- Strict monotonicity of `deriv (TauCeti.Probability.pgf id μ)` on `Ico 0 1` under support
at some `k ≥ 2`. -/
lemma strictMonoOn_deriv_pgf (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hsupp : ∃ k : ℕ, 2 ≤ k ∧ μ {k} ≠ 0) :
    StrictMonoOn (deriv (TauCeti.Probability.pgf id μ)) (Ico (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have hfx := hasSum_deriv_pgf μ (by rw [abs_of_nonneg hx.1]; exact hx.2)
  have hfy := hasSum_deriv_pgf μ (by rw [abs_of_nonneg hy.1]; exact hy.2)
  obtain ⟨k₀, hk₀2, hk₀nz⟩ := hsupp
  have hk₀_pos : 0 < μ.real {k₀} := by
    rw [measureReal_def]; exact ENNReal.toReal_pos hk₀nz (measure_ne_top μ _)
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k₀ = m + 2 := ⟨k₀ - 2, by omega⟩
  rw [← hfx.tsum_eq, ← hfy.tsum_eq]
  refine hfx.summable.tsum_lt_tsum (i := m + 1) (fun k ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hxy.le k) (by positivity)) ?_ hfy.summable
  have hpow : x ^ (m + 1) < y ^ (m + 1) := pow_lt_pow_left₀ hxy hx.1 (Nat.succ_ne_zero m)
  have hcoeff : 0 < ((m + 1 + 1 : ℕ) : ℝ) * μ.real {m + 1 + 1} := by
    simpa [Nat.add_assoc] using mul_pos (by positivity) hk₀_pos
  exact mul_lt_mul_of_pos_left hpow hcoeff

/-- Monotonicity of `deriv (TauCeti.Probability.pgf id μ)` on `Ico 0 1`. -/
lemma monotoneOn_deriv_pgf (μ : Measure ℕ) [IsFiniteMeasure μ] :
    MonotoneOn (deriv (TauCeti.Probability.pgf id μ)) (Ico (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have hfx := hasSum_deriv_pgf μ (by rw [abs_of_nonneg hx.1]; exact hx.2)
  have hfy := hasSum_deriv_pgf μ (by rw [abs_of_nonneg hy.1]; exact hy.2)
  rw [← hfx.tsum_eq, ← hfy.tsum_eq]
  exact hfx.summable.tsum_le_tsum
    (fun k ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hxy k) (by positivity)) hfy.summable

/-- Monotonicity of `iteratedDeriv 2 (TauCeti.Probability.pgf id μ)` on `Ico 0 1`. -/
lemma monotoneOn_iteratedDeriv_two_pgf (μ : Measure ℕ) [IsFiniteMeasure μ] :
    MonotoneOn (iteratedDeriv 2 (TauCeti.Probability.pgf id μ)) (Ico (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have hfx := hasSum_iteratedDeriv_two_pgf μ (by rw [abs_of_nonneg hx.1]; exact hx.2)
  have hfy := hasSum_iteratedDeriv_two_pgf μ (by rw [abs_of_nonneg hy.1]; exact hy.2)
  rw [← hfx.tsum_eq, ← hfy.tsum_eq]
  exact hfx.summable.tsum_le_tsum
    (fun k ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hxy k) (by positivity)) hfy.summable

/-- Positivity of `deriv (TauCeti.Probability.pgf id μ) y` for `y ∈ Ioo 0 1` when
`μ.real {0} + μ.real {1} < 1`. -/
lemma deriv_pgf_pos_of_pos (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h01 : μ.real {0} + μ.real {1} < 1) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    0 < deriv (TauCeti.Probability.pgf id μ) y := by
  obtain ⟨k₀, hk₀2, hk₀nz⟩ := exists_two_le_singleton_ne_zero_of_add_lt_one μ h01
  have hk₀_pos : 0 < μ.real {k₀} := by
    rw [measureReal_def]; exact ENNReal.toReal_pos hk₀nz (measure_ne_top μ _)
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k₀ = m + 1 := ⟨k₀ - 1, by omega⟩
  have hsum := hasSum_deriv_pgf μ (by rw [abs_of_pos hy.1]; exact hy.2)
  have hterm : 0 < ((m + 1 : ℕ) : ℝ) * μ.real {m + 1} * y ^ m :=
    mul_pos (by positivity) (pow_pos hy.1 m)
  exact hterm.trans_le (le_hasSum hsum m fun k _ ↦
    mul_nonneg (by positivity) (pow_nonneg hy.1.le k))

/-- Positivity of `gwExtinctionSlope μ` under `0 < μ {0}` and `μ.real {0} + μ.real {1} < 1`. -/
theorem gwExtinctionSlope_pos (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (h0 : 0 < μ {0}) (h01 : μ.real {0} + μ.real {1} < 1) :
    0 < gwExtinctionSlope μ := by
  obtain ⟨k₀, hk₀2, hk₀nz⟩ := exists_two_le_singleton_ne_zero_of_add_lt_one μ h01
  have hk₀_pos : 0 < μ.real {k₀} := by
    rw [measureReal_def]; exact ENNReal.toReal_pos hk₀nz (measure_ne_top μ _)
  rw [gwExtinctionSlope_def]
  split_ifs with hq1
  · exact deriv_pgf_pos_of_pos μ h01 ⟨gwExtinctionProb_pos_of_singleton_zero_pos μ h0, hq1⟩
  · have hsum : Summable (fun k : ℕ ↦ μ.real {k} * (k : ℝ)) := by
      simpa [Real.norm_of_nonneg (Nat.cast_nonneg _)] using
        summable_measureReal_mul_norm_of_integrable
          (HasFiniteOffspringMean.integrable_natCast (μ := μ))
    rw [offspringMean_def, integral_countable (HasFiniteOffspringMean.integrable_natCast (μ := μ))]
    have hterm : 0 < μ.real {k₀} * (k₀ : ℝ) := by
      have : (0 : ℝ) < (k₀ : ℝ) := by exact_mod_cast (by omega : 0 < k₀)
      positivity
    exact hterm.trans_le (le_hasSum hsum.hasSum k₀ fun k _ ↦ by positivity)

/-- Strict sub-unity `gwExtinctionSlope μ < 1` under `μ.real {0} + μ.real {1} < 1` and
`offspringMean μ ≠ 1`. -/
theorem gwExtinctionSlope_lt_one (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (h01 : μ.real {0} + μ.real {1} < 1) (hm : offspringMean μ ≠ 1) :
    gwExtinctionSlope μ < 1 := by
  have hsupp := exists_two_le_singleton_ne_zero_of_add_lt_one μ h01
  rw [gwExtinctionSlope_def]
  split_ifs with hq1
  · have hq0 : 0 ≤ gwExtinctionProb μ := (gwExtinctionProb_mem_Icc μ).1
    have hcont : ContinuousOn (TauCeti.Probability.pgf id μ) (Icc (gwExtinctionProb μ) 1) :=
      (continuousOn_pgf_Icc_unit μ).mono (Icc_subset_Icc (by linarith) le_rfl)
    have hdiff : DifferentiableOn ℝ (TauCeti.Probability.pgf id μ) (Ioo (gwExtinctionProb μ) 1) :=
      (TauCeti.Probability.analyticOnNhd_pgf μ).differentiableOn.mono
        (Ioo_subset_Ioo (by linarith) le_rfl)
    obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope (TauCeti.Probability.pgf id μ) hq1 hcont hdiff
    have hslope : deriv (TauCeti.Probability.pgf id μ) c = 1 := by
      rw [hderiv, TauCeti.Probability.pgf_one, probReal_univ, pgf_gwExtinctionProb,
        div_self (sub_ne_zero.mpr hq1.ne')]
    have hlt := strictMonoOn_deriv_pgf μ hsupp ⟨hq0, hq1⟩ ⟨hq0.trans hc.1.le, hc.2⟩ hc.1
    linarith
  · push Not at hq1
    have h1 : gwExtinctionProb μ = 1 := le_antisymm (gwExtinctionProb_mem_Icc μ).2 hq1
    rcases lt_or_gt_of_ne hm with hm_lt | hm_gt
    · exact hm_lt
    · have : IsSupercriticalOffspring μ := ⟨inferInstance, hm_gt⟩
      linarith [gwExtinctionProb_lt_one_of_isSupercriticalOffspring μ]

/-- Under `0 < μ {0}`, `μ.real {0} + μ.real {1} < 1`, `[HasFiniteOffspringMean μ]`, and
`offspringMean μ ≠ 1`, `harrisSevastyanovMeasure μ` is a subcritical finite-mean offspring law. -/
theorem isSubcriticalOffspring_harrisSevastyanovMeasure (μ : Measure ℕ)
    [HasFiniteOffspringMean μ] (h0 : 0 < μ {0}) (h01 : μ.real {0} + μ.real {1} < 1)
    (hm : offspringMean μ ≠ 1) :
    IsSubcriticalOffspring (harrisSevastyanovMeasure μ) := by
  have hq0 : 0 < gwExtinctionProb μ := gwExtinctionProb_pos_of_singleton_zero_pos μ h0
  refine ⟨hasFiniteOffspringMean_harrisSevastyanovMeasure μ hq0, ?_⟩
  rw [offspringMean_harrisSevastyanovMeasure μ hq0]
  exact gwExtinctionSlope_lt_one μ h01 hm

/-- Nonnegativity of `gwExtinctionSecondDeriv μ` for any probability measure `μ`. -/
theorem gwExtinctionSecondDeriv_nonneg (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    0 ≤ gwExtinctionSecondDeriv μ := by
  rw [gwExtinctionSecondDeriv_def]
  split_ifs with hq1
  · have hq0 : 0 ≤ gwExtinctionProb μ := (gwExtinctionProb_mem_Icc μ).1
    rw [← (hasSum_iteratedDeriv_two_pgf μ (by rwa [abs_of_nonneg hq0])).tsum_eq]
    exact tsum_nonneg fun k ↦ mul_nonneg (by positivity) (pow_nonneg hq0 k)
  · exact integral_nonneg fun k ↦ Nat.cast_nonneg _

/-- Left-hand limit of `deriv (TauCeti.Probability.pgf id μ)` at `gwExtinctionProb μ`. -/
theorem tendsto_deriv_pgf_nhdsLT_gwExtinctionProb (μ : Measure ℕ) [HasFiniteOffspringMean μ] :
    Tendsto (deriv (TauCeti.Probability.pgf id μ)) (𝓝[<] (gwExtinctionProb μ))
      (𝓝 (gwExtinctionSlope μ)) := by
  rw [gwExtinctionSlope_def]
  split_ifs with hq1
  · have hq0 : 0 ≤ gwExtinctionProb μ := (gwExtinctionProb_mem_Icc μ).1
    exact ((TauCeti.Probability.analyticOnNhd_pgf μ).deriv.continuousOn.continuousAt
      (isOpen_Ioo.mem_nhds ⟨by linarith, hq1⟩)).tendsto.mono_left nhdsWithin_le_nhds
  · push Not at hq1
    rw [le_antisymm (gwExtinctionProb_mem_Icc μ).2 hq1]
    have hdesc : Integrable (fun k : ℕ ↦ (k.descFactorial 1 : ℝ)) μ := by
      simpa [Nat.descFactorial_one] using HasFiniteOffspringMean.integrable_natCast (μ := μ)
    simpa [iteratedDeriv_one, Nat.descFactorial_one, offspringMean_def] using
      TauCeti.Probability.tendsto_iteratedDeriv_pgf_nhdsLT_one hdesc

/-- Left-hand limit of `iteratedDeriv 2 (TauCeti.Probability.pgf id μ)` at `gwExtinctionProb μ`
whenever `gwExtinctionProb μ < 1` or the second factorial moment is `μ`-integrable. -/
theorem tendsto_iteratedDeriv_two_pgf_nhdsLT_gwExtinctionProb (μ : Measure ℕ)
    [IsProbabilityMeasure μ]
    (hfin : gwExtinctionProb μ < 1 ∨ Integrable (fun k : ℕ ↦ (k.descFactorial 2 : ℝ)) μ) :
    Tendsto (iteratedDeriv 2 (TauCeti.Probability.pgf id μ)) (𝓝[<] (gwExtinctionProb μ))
      (𝓝 (gwExtinctionSecondDeriv μ)) := by
  rw [gwExtinctionSecondDeriv_def]
  split_ifs with hq1
  · have hq0 : 0 ≤ gwExtinctionProb μ := (gwExtinctionProb_mem_Icc μ).1
    have h2 : (iteratedDeriv 2 (TauCeti.Probability.pgf id μ)) =
        deriv (deriv (TauCeti.Probability.pgf id μ)) := by
      funext x; rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [h2]
    exact ((TauCeti.Probability.analyticOnNhd_pgf μ).deriv.deriv.continuousOn.continuousAt
      (isOpen_Ioo.mem_nhds ⟨by linarith, hq1⟩)).tendsto.mono_left nhdsWithin_le_nhds
  · push Not at hq1
    rw [le_antisymm (gwExtinctionProb_mem_Icc μ).2 hq1]
    rcases hfin with hlt | hint
    · exact absurd hlt (not_lt.mpr hq1)
    · exact TauCeti.Probability.tendsto_iteratedDeriv_pgf_nhdsLT_one hint

end DefinitionsAndSlopes

/-! ### 3. Uniform convergence and sub-extinction residual monotonicity -/

section SubExtinctionConvergence

/-- Monotonicity of `TauCeti.Probability.pgf id μ` on `Icc 0 1`. -/
lemma monotoneOn_pgf_Icc_unit (μ : Measure ℕ) [IsFiniteMeasure μ] :
    MonotoneOn (TauCeti.Probability.pgf id μ) (Icc (0 : ℝ) 1) := by
  intro s₁ hs₁ s₂ hs₂ hle
  rw [TauCeti.Probability.pgf_def, TauCeti.Probability.pgf_def]
  exact integral_mono
    (TauCeti.Probability.integrable_pow_of_abs_le_one aemeasurable_id
      (abs_le.mpr ⟨by linarith [hs₁.1], hs₁.2⟩))
    (TauCeti.Probability.integrable_pow_of_abs_le_one aemeasurable_id
      (abs_le.mpr ⟨by linarith [hs₂.1], hs₂.2⟩))
    fun k ↦ pow_le_pow_left₀ hs₁.1 hle k

/-- Strict monotonicity of `TauCeti.Probability.pgf id μ` on `Icc 0 1` under support at some
`k ≥ 2`. -/
lemma strictMonoOn_pgf_Icc_unit (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hsupp : ∃ k : ℕ, 2 ≤ k ∧ μ {k} ≠ 0) :
    StrictMonoOn (TauCeti.Probability.pgf id μ) (Icc (0 : ℝ) 1) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  obtain ⟨k₀, hk₀2, hk₀nz⟩ := hsupp
  have hk₀_pos : 0 < μ.real {k₀} := by
    rw [measureReal_def]; exact ENNReal.toReal_pos hk₀nz (measure_ne_top μ _)
  have hs₁_sum := TauCeti.Probability.hasSum_pgf μ (abs_le.mpr ⟨by linarith [hs₁.1], hs₁.2⟩)
  have hs₂_sum := TauCeti.Probability.hasSum_pgf μ (abs_le.mpr ⟨by linarith [hs₂.1], hs₂.2⟩)
  rw [← hs₁_sum.tsum_eq, ← hs₂_sum.tsum_eq]
  exact hs₁_sum.summable.tsum_lt_tsum (fun k ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs₁.1 hlt.le k) measureReal_nonneg)
    (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt hs₁.1 (by omega)) hk₀_pos)
    hs₂_sum.summable

/-- On `Ioo (gwExtinctionProb μ) 1`, `TauCeti.Probability.pgf id μ r < r` when `μ` is supported
at some `k ≥ 2`. -/
lemma pgf_lt_self_of_mem_Ioo (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hsupp : ∃ k : ℕ, 2 ≤ k ∧ μ {k} ≠ 0) (hq1 : gwExtinctionProb μ < 1) {r : ℝ}
    (hr : r ∈ Ioo (gwExtinctionProb μ) 1) :
    TauCeti.Probability.pgf id μ r < r := by
  set q₀ := gwExtinctionProb μ
  have hq₀0 : 0 ≤ q₀ := (gwExtinctionProb_mem_Icc μ).1
  have hr0 : 0 ≤ r := hq₀0.trans hr.1.le
  have hs1 : HasSum (fun k : ℕ ↦ μ.real {k} * (1 : ℝ) ^ k) 1 := by
    simpa [TauCeti.Probability.pgf_one] using
      TauCeti.Probability.hasSum_pgf μ (t := 1) (by norm_num)
  have hsr := TauCeti.Probability.hasSum_pgf μ (abs_le.mpr ⟨by linarith, hr.2.le⟩)
  have hsq₀ : HasSum (fun k : ℕ ↦ μ.real {k} * q₀ ^ k) q₀ := by
    have h := TauCeti.Probability.hasSum_pgf μ (abs_le.mpr ⟨by linarith, hq1.le⟩)
    rwa [pgf_gwExtinctionProb μ] at h
  have hd1 : 0 < 1 - r := sub_pos.mpr hr.2
  have hdr : 0 < r - q₀ := sub_pos.mpr hr.1
  have h1 : HasSum (fun k : ℕ ↦ μ.real {k} * ((1 - r ^ k) / (1 - r)))
      ((1 - TauCeti.Probability.pgf id μ r) / (1 - r)) :=
    ((hs1.sub hsr).div_const (1 - r)).congr_fun fun k ↦ by simp only [one_pow, mul_one]; ring
  have h2 : HasSum (fun k : ℕ ↦ μ.real {k} * ((r ^ k - q₀ ^ k) / (r - q₀)))
      ((TauCeti.Probability.pgf id μ r - q₀) / (r - q₀)) :=
    ((hsr.sub hsq₀).div_const (r - q₀)).congr_fun fun k ↦ by ring
  have hsub : HasSum
      (fun k : ℕ ↦ μ.real {k} * ((1 - r ^ k) / (1 - r) - (r ^ k - q₀ ^ k) / (r - q₀)))
      ((1 - TauCeti.Probability.pgf id μ r) / (1 - r) -
        (TauCeti.Probability.pgf id μ r - q₀) / (r - q₀)) :=
    (h1.sub h2).congr_fun fun k ↦ by ring
  have hterm : ∀ k : ℕ,
      (1 - r ^ k) / (1 - r) - (r ^ k - q₀ ^ k) / (r - q₀) =
        ∑ j ∈ Finset.range k, r ^ j * (1 - q₀ ^ (k - 1 - j)) := fun k ↦ by
    rw [div_eq_of_eq_mul hd1.ne' (geom_sum_mul_neg r k).symm,
      div_eq_of_eq_mul hdr.ne' (geom_sum₂_mul r q₀ k).symm, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hnn : ∀ k : ℕ, 0 ≤ μ.real {k} * ((1 - r ^ k) / (1 - r) - (r ^ k - q₀ ^ k) / (r - q₀)) :=
    fun k ↦ by
      rw [hterm k]
      exact mul_nonneg measureReal_nonneg (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (pow_nonneg hr0 j) (sub_nonneg.mpr (pow_le_one₀ hq₀0 hq1.le)))
  obtain ⟨k₀, hk₀2, hk₀nz⟩ := hsupp
  have hk₀pos : 0 < μ.real {k₀} *
      ((1 - r ^ k₀) / (1 - r) - (r ^ k₀ - q₀ ^ k₀) / (r - q₀)) := by
    rw [hterm k₀]
    refine mul_pos (by rw [measureReal_def]; exact ENNReal.toReal_pos hk₀nz (measure_ne_top μ _))
      (Finset.sum_pos' (fun j _ ↦ mul_nonneg (pow_nonneg hr0 j)
        (sub_nonneg.mpr (pow_le_one₀ hq₀0 hq1.le)))
        ⟨0, Finset.mem_range.mpr (by omega), by simpa using pow_lt_one₀ hq₀0 hq1 (by omega)⟩)
  have hpos : 0 < (1 - TauCeti.Probability.pgf id μ r) / (1 - r) -
      (TauCeti.Probability.pgf id μ r - q₀) / (r - q₀) :=
    hk₀pos.trans_le (le_hasSum hsub k₀ fun k _ ↦ hnn k)
  have hid : (1 - TauCeti.Probability.pgf id μ r) / (1 - r) -
      (TauCeti.Probability.pgf id μ r - q₀) / (r - q₀) =
      ((r - TauCeti.Probability.pgf id μ r) * (1 - q₀)) / ((1 - r) * (r - q₀)) := by
    field_simp [hd1.ne', hdr.ne']; ring
  rw [hid, div_pos_iff_of_pos_right (mul_pos hd1 hdr)] at hpos
  nlinarith [sub_pos.mpr hq1]

/-- Forward invariance of `Icc 0 1` under `TauCeti.Probability.pgf id μ`. -/
lemma iterate_pgf_mem_Icc_unit (μ : Measure ℕ) [IsProbabilityMeasure μ] {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    (TauCeti.Probability.pgf id μ)^[n] s ∈ Icc (0 : ℝ) 1 := by
  induction n with
  | zero => simpa using hs
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hp0 : 0 ≤ TauCeti.Probability.pgf id μ 0 := by simp [TauCeti.Probability.pgf_zero]
    have hp1 : TauCeti.Probability.pgf id μ 1 = 1 := by simp [TauCeti.Probability.pgf_one]
    exact ⟨hp0.trans (monotoneOn_pgf_Icc_unit μ ⟨le_rfl, zero_le_one⟩ ih ih.1),
      (monotoneOn_pgf_Icc_unit μ ih ⟨zero_le_one, le_rfl⟩ ih.2).trans_eq hp1⟩

/-- Monotonicity of `(TauCeti.Probability.pgf id μ)^[n]` on `Icc 0 1`. -/
lemma monotoneOn_iterate_pgf_Icc_unit (μ : Measure ℕ) [IsProbabilityMeasure μ] (n : ℕ) :
    MonotoneOn (TauCeti.Probability.pgf id μ)^[n] (Icc (0 : ℝ) 1) := by
  induction n with
  | zero => intro x _ y _ hxy; simpa using hxy
  | succ n ih =>
    intro x hx y hy hxy
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact monotoneOn_pgf_Icc_unit μ (iterate_pgf_mem_Icc_unit μ hx n)
      (iterate_pgf_mem_Icc_unit μ hy n) (ih hx hy hxy)

/-- Pointwise convergence of `(TauCeti.Probability.pgf id μ)^[n] s` to `gwExtinctionProb μ` for
every `s ∈ Ico 0 1` when `μ.real {0} + μ.real {1} < 1`. -/
theorem tendsto_iterate_pgf_of_mem_Ico (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h01 : μ.real {0} + μ.real {1} < 1) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ (TauCeti.Probability.pgf id μ)^[n] s) atTop
      (𝓝 (gwExtinctionProb μ)) := by
  set q := gwExtinctionProb μ
  have hq_mem := gwExtinctionProb_mem_Icc μ
  rcases le_or_gt s q with hsq | hqs
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_iterate_pgf_zero μ)
      tendsto_const_nhds (fun n ↦ monotoneOn_iterate_pgf_Icc_unit μ n ⟨le_rfl, zero_le_one⟩
        ⟨hs.1, hs.2.le⟩ hs.1) fun n ↦ ?_
    have hqit : (TauCeti.Probability.pgf id μ)^[n] q = q := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih]; exact pgf_gwExtinctionProb μ
    rw [← hqit]
    exact monotoneOn_iterate_pgf_Icc_unit μ n ⟨hs.1, hs.2.le⟩ hq_mem hsq
  · have hq1 : q < 1 := hqs.trans hs.2
    have hsupp := exists_two_le_singleton_ne_zero_of_add_lt_one μ h01
    have hmem : ∀ n : ℕ, (TauCeti.Probability.pgf id μ)^[n] s ∈ Ico q 1 := fun n ↦ by
      induction n with
      | zero => exact ⟨hqs.le, hs.2⟩
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        have hqle : q ≤ TauCeti.Probability.pgf id μ ((TauCeti.Probability.pgf id μ)^[n] s) := by
          conv_lhs => rw [show q = gwExtinctionProb μ from rfl, ← pgf_gwExtinctionProb μ]
          exact monotoneOn_pgf_Icc_unit μ hq_mem ⟨hq_mem.1.trans ih.1, ih.2.le⟩ ih.1
        rcases eq_or_lt_of_le ih.1 with heq | hgt
        · exact ⟨hqle, by rw [← heq]; dsimp [q]; rw [pgf_gwExtinctionProb μ]; exact hq1⟩
        · exact ⟨hqle, (pgf_lt_self_of_mem_Ioo μ hsupp hq1 ⟨hgt, ih.2⟩).trans ih.2⟩
    have hanti : Antitone (fun n : ℕ ↦ (TauCeti.Probability.pgf id μ)^[n] s) :=
      antitone_nat_of_succ_le fun n ↦ by
        rw [Function.iterate_succ_apply']
        rcases eq_or_lt_of_le (hmem n).1 with heq | hgt
        · rw [← heq]; dsimp [q]; rw [pgf_gwExtinctionProb μ]
        · exact (pgf_lt_self_of_mem_Ioo μ hsupp hq1 ⟨hgt, (hmem n).2⟩).le
    have hbdd : BddBelow (range fun n : ℕ ↦ (TauCeti.Probability.pgf id μ)^[n] s) :=
      ⟨q, by rintro _ ⟨n, rfl⟩; exact (hmem n).1⟩
    have htend := tendsto_atTop_ciInf hanti hbdd
    set p := ⨅ n : ℕ, (TauCeti.Probability.pgf id μ)^[n] s
    have hp_ge : q ≤ p := le_ciInf fun n ↦ (hmem n).1
    have hp_mem : p ∈ Ico (0 : ℝ) 1 :=
      ⟨hq_mem.1.trans hp_ge, (ciInf_le hbdd 0).trans_lt hs.2⟩
    have hcont := ((continuousOn_pgf_Icc_unit μ) p ⟨by linarith [hp_mem.1], hp_mem.2.le⟩
      ).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend
      (Eventually.of_forall fun n ↦ ⟨by linarith [hq_mem.1, (hmem n).1], (hmem n).2.le⟩))
    have hshift : Tendsto (fun n : ℕ ↦ (TauCeti.Probability.pgf id μ)^[n + 1] s) atTop (𝓝 p) :=
      (tendsto_add_atTop_iff_nat 1).mpr htend
    simp only [Function.iterate_succ_apply'] at hshift
    have hfix : TauCeti.Probability.pgf id μ p = p := tendsto_nhds_unique hcont hshift
    have heq : q = p := by
      refine le_antisymm hp_ge ?_
      by_contra! hlt
      exact (pgf_lt_self_of_mem_Ioo μ hsupp hq1 ⟨hlt, hp_mem.2⟩).ne hfix
    exact heq ▸ htend

/-- Uniform convergence of `(TauCeti.Probability.pgf id μ)^[n] s` to `gwExtinctionProb μ` on
`Icc 0 r` for every `r < 1` when `μ.real {0} + μ.real {1} < 1`. -/
theorem tendstoUniformlyOn_iterate_pgf_Icc (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h01 : μ.real {0} + μ.real {1} < 1) {r : ℝ} (hr : r < 1) :
    TendstoUniformlyOn (fun n : ℕ ↦ (TauCeti.Probability.pgf id μ)^[n])
      (fun _ ↦ gwExtinctionProb μ) atTop (Icc 0 r) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_cases hr0 : 0 ≤ r
  · obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (tendsto_iterate_pgf_zero μ) ε hε
    obtain ⟨N₁, hN₁⟩ :=
      Metric.tendsto_atTop.mp (tendsto_iterate_pgf_of_mem_Ico μ h01 ⟨hr0, hr⟩) ε hε
    refine eventually_atTop.mpr ⟨max N₀ N₁, fun n hn s hs ↦ ?_⟩
    have hle0 := monotoneOn_iterate_pgf_Icc_unit μ n ⟨le_rfl, zero_le_one⟩
      ⟨hs.1, hs.2.trans hr.le⟩ hs.1
    have hler := monotoneOn_iterate_pgf_Icc_unit μ n ⟨hs.1, hs.2.trans hr.le⟩ ⟨hr0, hr.le⟩ hs.2
    have hd0 : dist (gwExtinctionProb μ) ((TauCeti.Probability.pgf id μ)^[n] 0) < ε := by
      rw [dist_comm]; exact hN₀ n ((le_max_left _ _).trans hn)
    have hdr : dist (gwExtinctionProb μ) ((TauCeti.Probability.pgf id μ)^[n] r) < ε := by
      rw [dist_comm]; exact hN₁ n ((le_max_right _ _).trans hn)
    rw [Real.dist_eq, abs_lt] at hd0 hdr ⊢
    constructor <;> linarith
  · exact Eventually.of_forall fun _ _ hs ↦ absurd (hs.1.trans hs.2) hr0

/-- Forward invariance of `Ico 0 (gwExtinctionProb μ)` under `TauCeti.Probability.pgf id μ` and
its iterates when `μ.real {0} + μ.real {1} < 1`. -/
theorem iterate_pgf_mem_Ico (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h01 : μ.real {0} + μ.real {1} < 1) {s : ℝ} (hs : s ∈ Ico 0 (gwExtinctionProb μ)) (n : ℕ) :
    (TauCeti.Probability.pgf id μ)^[n] s ∈ Ico 0 (gwExtinctionProb μ) := by
  have hsupp := exists_two_le_singleton_ne_zero_of_add_lt_one μ h01
  have hq_mem := gwExtinctionProb_mem_Icc μ
  induction n with
  | zero => exact hs
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hp0 : 0 ≤ TauCeti.Probability.pgf id μ 0 := by simp [TauCeti.Probability.pgf_zero]
    refine ⟨hp0.trans (monotoneOn_pgf_Icc_unit μ ⟨le_rfl, zero_le_one⟩
      ⟨ih.1, ih.2.le.trans hq_mem.2⟩ ih.1), ?_⟩
    rw [← pgf_gwExtinctionProb μ]
    exact strictMonoOn_pgf_Icc_unit μ hsupp ⟨ih.1, ih.2.le.trans hq_mem.2⟩ hq_mem ih.2

/-- Positivity of `gwResidual μ n s` for `s ∈ Ico 0 (gwExtinctionProb μ)` when
`μ.real {0} + μ.real {1} < 1`. -/
theorem gwResidual_pos_of_mem_Ico (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h01 : μ.real {0} + μ.real {1} < 1) {s : ℝ} (hs : s ∈ Ico 0 (gwExtinctionProb μ)) (n : ℕ) :
    0 < gwResidual μ n s :=
  sub_pos.mpr (iterate_pgf_mem_Ico μ h01 hs n).2

/-- `HasDerivAt` for `TauCeti.Probability.pgf id μ` on `Ioo (-1) 1`. -/
lemma pgf_hasDerivAt {μ : Measure ℕ} [IsFiniteMeasure μ] {z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (TauCeti.Probability.pgf id μ) (deriv (TauCeti.Probability.pgf id μ) z) z :=
  ((TauCeti.Probability.analyticOnNhd_pgf μ z hz).differentiableAt).hasDerivAt

/-- `HasDerivAt` for `deriv (TauCeti.Probability.pgf id μ)` on `Ioo (-1) 1`. -/
lemma deriv_pgf_hasDerivAt {μ : Measure ℕ} [IsFiniteMeasure μ] {z : ℝ}
    (hz : z ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (deriv (TauCeti.Probability.pgf id μ))
      (iteratedDeriv 2 (TauCeti.Probability.pgf id μ) z) z := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact ((TauCeti.Probability.analyticOnNhd_pgf μ).deriv z hz).differentiableAt.hasDerivAt

/-- Continuity of the extended derivative on `Icc 0 (gwExtinctionProb μ)`. -/
lemma continuousOn_deriv_ext_on_q (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (hq : 0 < gwExtinctionProb μ) :
    ContinuousOn (fun z ↦ if z < gwExtinctionProb μ then deriv (TauCeti.Probability.pgf id μ) z
      else gwExtinctionSlope μ) (Icc 0 (gwExtinctionProb μ)) := by
  let d₁ : ℝ → ℝ := fun z ↦
    if z < gwExtinctionProb μ then deriv (TauCeti.Probability.pgf id μ) z else gwExtinctionSlope μ
  intro x hx
  rcases eq_or_lt_of_le hx.2 with rfl | hxq
  · change Tendsto d₁ (𝓝[Icc 0 (gwExtinctionProb μ)] (gwExtinctionProb μ))
      (𝓝 (d₁ (gwExtinctionProb μ)))
    rw [nhdsWithin_Icc_eq_nhdsLE hq]
    have hdq : d₁ (gwExtinctionProb μ) = gwExtinctionSlope μ := by simp [d₁]
    have hIic : Iic (gwExtinctionProb μ) = Iio (gwExtinctionProb μ) ∪ {gwExtinctionProb μ} := by
      ext z; simp [le_iff_lt_or_eq]
    rw [hdq, hIic, nhdsWithin_union, nhdsWithin_singleton, tendsto_sup]
    exact ⟨(tendsto_deriv_pgf_nhdsLT_gwExtinctionProb μ).congr'
      (eventually_nhdsWithin_of_forall fun z hz ↦ (ite_eq_left_iff.mpr fun h ↦ absurd hz h).symm),
      by simpa [d₁] using tendsto_pure_nhds d₁ (gwExtinctionProb μ)⟩
  · have hq_le : gwExtinctionProb μ ≤ 1 := (gwExtinctionProb_mem_Icc μ).2
    have hcont := ((TauCeti.Probability.analyticOnNhd_pgf μ).deriv.continuousOn.continuousAt
      (isOpen_Ioo.mem_nhds ⟨by linarith [hx.1], hxq.trans_le hq_le⟩))
    have heq : d₁ =ᶠ[𝓝 x] deriv (TauCeti.Probability.pgf id μ) := by
      filter_upwards [Iio_mem_nhds hxq] with z hz
      exact ite_eq_left_iff.mpr fun h ↦ absurd hz h
    exact (hcont.congr heq.symm).continuousWithinAt

/-- Mean-value upper bound `gwExtinctionProb μ - pgf id μ x ≤ gwExtinctionSlope μ * (q - x)`
on `Ico 0 (gwExtinctionProb μ)`. -/
lemma gwResidual_one_le_slope_mul (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    {x : ℝ} (hx : x ∈ Ico 0 (gwExtinctionProb μ)) :
    gwExtinctionProb μ - TauCeti.Probability.pgf id μ x ≤
      gwExtinctionSlope μ * (gwExtinctionProb μ - x) := by
  set q := gwExtinctionProb μ
  let d₁ : ℝ → ℝ := fun z ↦ if z < q then deriv (TauCeti.Probability.pgf id μ) z
    else gwExtinctionSlope μ
  have hq1 : q ≤ 1 := (gwExtinctionProb_mem_Icc μ).2
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (TauCeti.Probability.pgf id μ) d₁
    hx.2 ((continuousOn_pgf_Icc_unit μ).mono (Icc_subset_Icc (by linarith [hx.1]) hq1))
    fun z hz ↦ by
      simpa [d₁, hz.2] using pgf_hasDerivAt (μ := μ) ⟨by linarith [hx.1, hz.1], hz.2.trans_le hq1⟩
  have hcle : d₁ c ≤ gwExtinctionSlope μ := by
    rw [show d₁ c = deriv (TauCeti.Probability.pgf id μ) c from
      ite_eq_left_iff.mpr fun h ↦ absurd hc.2 h]
    rcases eq_or_lt_of_le hq1 with hqeq | hqlt
    · have h1 : gwExtinctionProb μ = 1 := hqeq
      have hlim : Tendsto (deriv (TauCeti.Probability.pgf id μ)) (𝓝[<] 1)
          (𝓝 (gwExtinctionSlope μ)) := by
        have ht := tendsto_deriv_pgf_nhdsLT_gwExtinctionProb μ
        rwa [h1] at ht
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ico_mem_nhdsLT (hc.2.trans_eq hqeq)] with z hz
      exact monotoneOn_deriv_pgf μ ⟨hx.1.trans hc.1.le, hc.2.trans_le hqeq.le⟩
        ⟨(hx.1.trans hc.1.le).trans hz.1, hz.2⟩ hz.1
    · rw [gwExtinctionSlope_def, ite_eq_left_iff.mpr fun h ↦ absurd hqlt h]
      exact monotoneOn_deriv_pgf μ ⟨hx.1.trans hc.1.le, hc.2.trans hqlt⟩
        ⟨(gwExtinctionProb_mem_Icc μ).1, hqlt⟩ hc.2.le
  rw [pgf_gwExtinctionProb μ] at hslope
  have hqx : 0 < q - x := sub_pos.mpr hx.2
  have hdiv : (q - TauCeti.Probability.pgf id μ x) / (q - x) = d₁ c := by
    dsimp [q] at hslope ⊢
    exact hslope.symm
  rw [← div_le_iff₀ hqx, hdiv]
  exact hcle

/-- Mean-value lower bound `deriv (pgf id μ) x * (q - x) ≤ q - pgf id μ x` on
`Ico 0 (gwExtinctionProb μ)`. -/
lemma deriv_mul_le_gwResidual_one (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    {x : ℝ} (hx : x ∈ Ico 0 (gwExtinctionProb μ)) :
    deriv (TauCeti.Probability.pgf id μ) x * (gwExtinctionProb μ - x) ≤
      gwExtinctionProb μ - TauCeti.Probability.pgf id μ x := by
  set q := gwExtinctionProb μ
  have hq1 : q ≤ 1 := (gwExtinctionProb_mem_Icc μ).2
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (TauCeti.Probability.pgf id μ)
    (deriv (TauCeti.Probability.pgf id μ)) hx.2
    ((continuousOn_pgf_Icc_unit μ).mono (Icc_subset_Icc (by linarith [hx.1]) hq1))
    fun z hz ↦ pgf_hasDerivAt ⟨by linarith [hx.1, hz.1], hz.2.trans_le hq1⟩
  have hcle : deriv (TauCeti.Probability.pgf id μ) x ≤ deriv (TauCeti.Probability.pgf id μ) c :=
    monotoneOn_deriv_pgf μ ⟨hx.1, hx.2.trans_le hq1⟩
      ⟨hx.1.trans hc.1.le, hc.2.trans_le hq1⟩ hc.1.le
  rw [pgf_gwExtinctionProb μ] at hslope
  have hqx : 0 < q - x := sub_pos.mpr hx.2
  have hdiv : (q - TauCeti.Probability.pgf id μ x) / (q - x) =
      deriv (TauCeti.Probability.pgf id μ) c := by
    dsimp [q] at hslope ⊢
    exact hslope.symm
  rw [← le_div_iff₀ hqx, hdiv]
  exact hcle

/-- On `s ∈ Ico 0 (gwExtinctionProb μ)`, `n ↦ gwResidual μ n s / (gwExtinctionSlope μ) ^ n` is
antitone. -/
theorem antitone_gwResidual_div_pow (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (h0 : 0 < μ {0}) (h01 : μ.real {0} + μ.real {1} < 1)
    {s : ℝ} (hs : s ∈ Ico 0 (gwExtinctionProb μ)) :
    Antitone (fun n : ℕ ↦ gwResidual μ n s / (gwExtinctionSlope μ) ^ n) := by
  have hγ0 : 0 < gwExtinctionSlope μ := gwExtinctionSlope_pos μ h0 h01
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have hle := gwResidual_one_le_slope_mul μ (iterate_pgf_mem_Ico μ h01 hs n)
  rw [gwResidual_apply, Function.iterate_succ_apply', gwResidual_apply, pow_succ', ← div_div,
    div_le_div_iff_of_pos_right (pow_pos hγ0 n), div_le_iff₀ hγ0]
  linarith

/-- Convergence of `n ↦ gwResidual μ n s / (gwExtinctionSlope μ) ^ n` to `gwKolmogorovLimit μ s`
for `s ∈ Ico 0 (gwExtinctionProb μ)`. -/
theorem tendsto_gwResidual_div_pow_of_mem_Ico (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (h0 : 0 < μ {0}) (h01 : μ.real {0} + μ.real {1} < 1)
    {s : ℝ} (hs : s ∈ Ico 0 (gwExtinctionProb μ)) :
    Tendsto (fun n : ℕ ↦ gwResidual μ n s / (gwExtinctionSlope μ) ^ n) atTop
      (𝓝 (gwKolmogorovLimit μ s)) := by
  have hγ0 : 0 < gwExtinctionSlope μ := gwExtinctionSlope_pos μ h0 h01
  have htend := tendsto_atTop_ciInf (antitone_gwResidual_div_pow μ h0 h01 hs)
    ⟨0, by
      rintro _ ⟨n, rfl⟩
      exact div_nonneg (gwResidual_pos_of_mem_Ico μ h01 hs n).le (pow_nonneg hγ0.le n)⟩
  rw [gwKolmogorovLimit_apply, htend.limUnder_eq]
  exact htend

/-- Nonnegativity of `gwKolmogorovLimit μ s` on `Ico 0 (gwExtinctionProb μ)`. -/
theorem gwKolmogorovLimit_nonneg_of_mem_Ico (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (h0 : 0 < μ {0}) (h01 : μ.real {0} + μ.real {1} < 1)
    {s : ℝ} (hs : s ∈ Ico 0 (gwExtinctionProb μ)) :
    0 ≤ gwKolmogorovLimit μ s := by
  have hγ0 : 0 < gwExtinctionSlope μ := gwExtinctionSlope_pos μ h0 h01
  exact ge_of_tendsto (tendsto_gwResidual_div_pow_of_mem_Ico μ h0 h01 hs)
    (Eventually.of_forall fun n ↦
      div_nonneg (gwResidual_pos_of_mem_Ico μ h01 hs n).le (pow_nonneg hγ0.le n))

/-- Upper bound `gwKolmogorovLimit μ s ≤ gwExtinctionProb μ - s` on `Ico 0 (gwExtinctionProb μ)`. -/
theorem gwKolmogorovLimit_le_sub (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (h0 : 0 < μ {0}) (h01 : μ.real {0} + μ.real {1} < 1)
    {s : ℝ} (hs : s ∈ Ico 0 (gwExtinctionProb μ)) :
    gwKolmogorovLimit μ s ≤ gwExtinctionProb μ - s := by
  have h0_eq : gwResidual μ 0 s / (gwExtinctionSlope μ) ^ 0 = gwExtinctionProb μ - s := by simp
  rw [← h0_eq]
  exact le_of_tendsto (tendsto_gwResidual_div_pow_of_mem_Ico μ h0 h01 hs)
    (Eventually.of_forall fun n ↦ antitone_gwResidual_div_pow μ h0 h01 hs (Nat.zero_le n))

/-- In particular, `kolmogorovConstant μ ≤ gwExtinctionProb μ`. -/
theorem kolmogorovConstant_le_gwExtinctionProb (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (h0 : 0 < μ {0}) (h01 : μ.real {0} + μ.real {1} < 1) :
    kolmogorovConstant μ ≤ gwExtinctionProb μ := by
  have hq0 : 0 < gwExtinctionProb μ := gwExtinctionProb_pos_of_singleton_zero_pos μ h0
  simpa [kolmogorovConstant_def] using gwKolmogorovLimit_le_sub μ h0 h01 ⟨le_rfl, hq0⟩

end SubExtinctionConvergence

end ProbabilityTheory
