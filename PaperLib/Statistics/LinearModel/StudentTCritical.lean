module

public import TauCeti.Probability.Distributions.Gaussian.Quantile
public import TauCeti.Probability.Distributions.StudentT.Quantile

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Student-t Critical Values, Gaussian Limits, and Tail Bounds

Two-sided critical quantile thresholds for Student's $t$-distribution (`studentTCritical`) and the
standard normal distribution (`normalCritical`), their positivity, strict anti-monotonicity in the
significance level $\alpha$, Bonferroni multiple-testing comparisons, exact two-sided rejection and
coverage probabilities, pointwise Gaussian limits as the degrees of freedom $\nu \to \infty$, and
explicit rational enclosures at the classical $\alpha = 1 / 20$ ($5\%$) significance level.

## Main declarations

- `ProbabilityTheory.studentTCritical`, `ProbabilityTheory.normalCritical`: two-sided critical
  quantiles $t^*_{\alpha, \nu} = F_{t_\nu}^{-1}(1 - \alpha / 2)$ and
  $z^*_\alpha = \Phi^{-1}(1 - \alpha / 2)$, with `_def`, `_apply`, `studentTCritical_one`, and
  `normalCritical_one` APIs.
- `ProbabilityTheory.studentTCritical_pos`, `ProbabilityTheory.normalCritical_pos`,
  `ProbabilityTheory.strictAntiOn_studentTCritical`,
  `ProbabilityTheory.strictAntiOn_normalCritical`,
  `ProbabilityTheory.studentTCritical_bonferroni_lt`,
  `ProbabilityTheory.normalCritical_bonferroni_lt`: positivity on $\alpha \in (0, 1)$, strict
  anti-monotonicity on $\alpha \in (0, 2)$, and strict Bonferroni threshold inflation for $k > 1$.
- `ProbabilityTheory.measureReal_studentTCritical_lt_abs`,
  `ProbabilityTheory.measureReal_abs_le_studentTCritical`,
  `ProbabilityTheory.HasLaw.measureReal_studentTCritical_lt_abs`,
  `ProbabilityTheory.HasLaw.measureReal_abs_le_studentTCritical`,
  `ProbabilityTheory.HasLaw.measureReal_normalCritical_lt_abs`,
  `ProbabilityTheory.HasLaw.measureReal_abs_le_normalCritical`: exact two-sided rejection
  probability $\alpha$ and central coverage probability $1 - \alpha$.
- `ProbabilityTheory.tendsto_studentTPDFReal_atTop`,
  `ProbabilityTheory.tendsto_cdf_studentTMeasure_atTop`,
  `ProbabilityTheory.tendsto_quantile_studentTMeasure_atTop`,
  `ProbabilityTheory.tendsto_studentTCritical_atTop`,
  `ProbabilityTheory.tendsto_studentTCritical_nat_sub_one`: pointwise convergence of the
  Student-$t$ density, cumulative distribution function, interior quantiles, and two-sided critical
  values to their standard Gaussian counterparts as $\nu \to \infty$.
- `ProbabilityTheory.normalCritical_one_twentieth_mem_Ioo`,
  `ProbabilityTheory.studentTCritical_one_twentieth_mem_Ioo_of_ge`,
  `ProbabilityTheory.studentTCritical_one_twentieth_nat_sub_one_mem_Ioo`: tight rational enclosures
  $z^*_{1/20} \in (1959/1000, 1961/1000)$ and, for all $\nu \ge 999$,
  $t^*_{1/20, \nu} \in (1959/1000, 1964/1000)$.

## References

* Danielle Tsao, Ronan Perry, Carlos Cinelli, *On the minimum strength of (unobserved)
  covariates to overturn an insignificant result*, arXiv:2408.13901 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped Topology NNReal

namespace ProbabilityTheory

/-! ### Part 1: Two-Sided Student-t and Standard Normal Critical Thresholds -/

section CriticalDefs

/-- Two-sided critical threshold $t^*_{\alpha, \nu} = F_{t_\nu}^{-1}(1 - \alpha / 2)$ of Student's
$t$-distribution with `ν` degrees of freedom at significance level `α`. -/
def studentTCritical (α ν : ℝ) : ℝ := (studentTMeasure ν).quantile (1 - α / 2)

lemma studentTCritical_def (α ν : ℝ) :
    studentTCritical α ν = (studentTMeasure ν).quantile (1 - α / 2) := rfl

@[simp, grind =]
theorem studentTCritical_apply (α ν : ℝ) :
    studentTCritical α ν = (studentTMeasure ν).quantile (1 - α / 2) := rfl

/-- Two-sided critical threshold $z^*_\alpha = \Phi^{-1}(1 - \alpha / 2)$ of the standard normal
distribution $\mathcal{N}(0, 1)$ at significance level `α`. -/
def normalCritical (α : ℝ) : ℝ := (gaussianReal 0 1).quantile (1 - α / 2)

lemma normalCritical_def (α : ℝ) :
    normalCritical α = (gaussianReal 0 1).quantile (1 - α / 2) := rfl

@[simp, grind =]
theorem normalCritical_apply (α : ℝ) :
    normalCritical α = (gaussianReal 0 1).quantile (1 - α / 2) := rfl

/-- At `α = 1`, `studentTCritical 1 ν` equals the median `0`. -/
theorem studentTCritical_one (ν : ℝ) : studentTCritical 1 ν = 0 := by
  rw [studentTCritical_def, show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, quantile_studentTMeasure_half]

/-- At `α = 1`, `normalCritical 1` equals the median `0`. -/
theorem normalCritical_one : normalCritical 1 = 0 := by
  rw [normalCritical_def, quantile_gaussianReal_zero_one ⟨by norm_num, by norm_num⟩,
    show (2 : ℝ) * (1 - 1 / 2) - 1 = 0 by norm_num, Real.erfInv_zero, mul_zero]

/-- For `0 < ν` and `α ∈ (0, 1)`, `studentTCritical α ν` is strictly positive. -/
theorem studentTCritical_pos {α ν : ℝ} (hν : 0 < ν) (hα : α ∈ Ioo 0 1) :
    0 < studentTCritical α ν :=
  quantile_studentTMeasure_pos hν ⟨by linarith [hα.2], by linarith [hα.1]⟩

/-- For `0 < ν` and `α ∈ (0, 1]`, `studentTCritical α ν` is nonnegative. -/
theorem studentTCritical_nonneg {α ν : ℝ} (hν : 0 < ν) (hα : α ∈ Ioc 0 1) :
    0 ≤ studentTCritical α ν := by
  rcases hα.2.lt_or_eq with hlt | rfl
  · exact (studentTCritical_pos hν ⟨hα.1, hlt⟩).le
  · rw [studentTCritical_one]

/-- For `α ∈ (0, 1)`, `normalCritical α` is strictly positive. -/
theorem normalCritical_pos {α : ℝ} (hα : α ∈ Ioo 0 1) : 0 < normalCritical α := by
  rw [normalCritical_def, quantile_gaussianReal_zero_one ⟨by linarith [hα.2], by linarith [hα.1]⟩,
    show 2 * (1 - α / 2) - 1 = 1 - α by ring]
  exact mul_pos (Real.sqrt_pos.mpr zero_lt_two)
    (Real.erfInv_pos_iff.mpr ⟨by linarith [hα.2], by linarith [hα.1]⟩)

/-- For `α ∈ (0, 1]`, `normalCritical α` is nonnegative. -/
theorem normalCritical_nonneg {α : ℝ} (hα : α ∈ Ioc 0 1) : 0 ≤ normalCritical α := by
  rcases hα.2.lt_or_eq with hlt | rfl
  · exact (normalCritical_pos ⟨hα.1, hlt⟩).le
  · rw [normalCritical_one]

/-- For `0 < ν`, the two-sided Student-$t$ critical value `α ↦ studentTCritical α ν` is strictly
decreasing on `(0, 2)`. -/
theorem strictAntiOn_studentTCritical {ν : ℝ} (hν : 0 < ν) :
    StrictAntiOn (fun α ↦ studentTCritical α ν) (Ioo 0 2) := by
  intro α₁ hα₁ α₂ hα₂ h12
  exact Measure.strictMonoOn_quantile (studentTMeasure ν) (continuous_cdf_studentTMeasure hν)
    ⟨by linarith [hα₂.2], by linarith [hα₂.1]⟩
    ⟨by linarith [hα₁.2], by linarith [hα₁.1]⟩ (by linarith)

private lemma continuous_cdf_gaussianReal_zero_one : Continuous (cdf (gaussianReal 0 1)) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt

/-- The two-sided standard normal critical value `normalCritical` is strictly decreasing on
`(0, 2)`. -/
theorem strictAntiOn_normalCritical : StrictAntiOn normalCritical (Ioo 0 2) := by
  intro α₁ hα₁ α₂ hα₂ h12
  exact Measure.strictMonoOn_quantile (gaussianReal 0 1) continuous_cdf_gaussianReal_zero_one
    ⟨by linarith [hα₂.2], by linarith [hα₂.1]⟩
    ⟨by linarith [hα₁.2], by linarith [hα₁.1]⟩ (by linarith)

/-- Bonferroni critical-value inequality for Student's $t$-distribution: for `0 < ν`,
`α ∈ (0, 1)`, and `1 < k`, `studentTCritical α ν < studentTCritical (α / k) ν`. -/
theorem studentTCritical_bonferroni_lt {α ν : ℝ} (hν : 0 < ν) (hα : α ∈ Ioo 0 1)
    {k : ℕ} (hk : 1 < k) :
    studentTCritical α ν < studentTCritical (α / (k : ℝ)) ν := by
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hdiv_lt : α / (k : ℝ) < α := div_lt_self hα.1 hk1
  exact strictAntiOn_studentTCritical hν
    ⟨div_pos hα.1 (zero_lt_one.trans hk1), hdiv_lt.trans (hα.2.trans one_lt_two)⟩
    ⟨hα.1, hα.2.trans one_lt_two⟩ hdiv_lt

/-- Bonferroni critical-value inequality for the standard normal distribution: for `α ∈ (0, 1)`
and `1 < k`, `normalCritical α < normalCritical (α / k)`. -/
theorem normalCritical_bonferroni_lt {α : ℝ} (hα : α ∈ Ioo 0 1) {k : ℕ} (hk : 1 < k) :
    normalCritical α < normalCritical (α / (k : ℝ)) := by
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hdiv_lt : α / (k : ℝ) < α := div_lt_self hα.1 hk1
  exact strictAntiOn_normalCritical
    ⟨div_pos hα.1 (zero_lt_one.trans hk1), hdiv_lt.trans (hα.2.trans one_lt_two)⟩
    ⟨hα.1, hα.2.trans one_lt_two⟩ hdiv_lt

private lemma measureReal_abs_le_quantile_one_sub_half (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [μ.IsNegInvariant] (hcont : Continuous (cdf μ)) {α : ℝ} (hα : α ∈ Ioo 0 1)
    (hq0 : 0 ≤ μ.quantile (1 - α / 2)) :
    μ.real {x : ℝ | |x| ≤ μ.quantile (1 - α / 2)} = 1 - α := by
  have hcdf_abs := Measure.cdf_map_abs_of_isNegInvariant μ hq0
  rw [Measure.cdf_map _ _ continuous_abs.measurable.aemeasurable] at hcdf_abs
  have hcdf_q := Measure.cdf_quantile μ (t := 1 - α / 2) hcont (by linarith [hα.2])
    (by linarith [hα.1])
  change μ.real ((|·|) ⁻¹' Iic (μ.quantile (1 - α / 2))) = 1 - α
  rw [hcdf_abs, hcdf_q]; ring

private lemma measureReal_lt_abs_of_abs_le (μ : Measure ℝ) [IsProbabilityMeasure μ] {c α : ℝ}
    (h : μ.real {x : ℝ | |x| ≤ c} = 1 - α) :
    μ.real {x : ℝ | c < |x|} = α := by
  have hcompl : {x : ℝ | c < |x|} = {x : ℝ | |x| ≤ c}ᶜ := by ext x; simp
  have hmeas : MeasurableSet {x : ℝ | |x| ≤ c} :=
    measurableSet_Iic.preimage continuous_abs.measurable
  rw [hcompl, probReal_compl_eq_one_sub hmeas, h]; ring

/-- Under `studentTMeasure ν` (`0 < ν`) and `α ∈ (0, 1)`, the symmetric interval
`[-studentTCritical α ν, studentTCritical α ν]` carries exact probability `1 - α`. -/
theorem measureReal_abs_le_studentTCritical {α ν : ℝ} (hν : 0 < ν) (hα : α ∈ Ioo 0 1) :
    (studentTMeasure ν).real {x : ℝ | |x| ≤ studentTCritical α ν} = 1 - α := by
  let _ := isProbabilityMeasure_studentTMeasure hν
  exact measureReal_abs_le_quantile_one_sub_half (studentTMeasure ν)
    (continuous_cdf_studentTMeasure hν) hα (studentTCritical_pos hν hα).le

/-- Under `studentTMeasure ν` (`0 < ν`) and `α ∈ (0, 1)`, the two-sided tail event
`{x | studentTCritical α ν < |x|}` carries exact probability `α`. -/
theorem measureReal_studentTCritical_lt_abs {α ν : ℝ} (hν : 0 < ν) (hα : α ∈ Ioo 0 1) :
    (studentTMeasure ν).real {x : ℝ | studentTCritical α ν < |x|} = α := by
  let _ := isProbabilityMeasure_studentTMeasure hν
  exact measureReal_lt_abs_of_abs_le (studentTMeasure ν) (measureReal_abs_le_studentTCritical hν hα)

/-- Under `gaussianReal 0 1` and `α ∈ (0, 1)`, the symmetric interval
`[-normalCritical α, normalCritical α]` carries exact probability `1 - α`. -/
theorem measureReal_abs_le_normalCritical {α : ℝ} (hα : α ∈ Ioo 0 1) :
    (gaussianReal 0 1).real {x : ℝ | |x| ≤ normalCritical α} = 1 - α := by
  have hneg : (gaussianReal 0 1).IsNegInvariant := ⟨by
    rw [Measure.neg_def]
    simpa only [neg_zero] using gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0))⟩
  exact @measureReal_abs_le_quantile_one_sub_half (gaussianReal 0 1) inferInstance hneg
    continuous_cdf_gaussianReal_zero_one α hα (normalCritical_pos hα).le

/-- Under `gaussianReal 0 1` and `α ∈ (0, 1)`, the two-sided tail event
`{x | normalCritical α < |x|}` carries exact probability `α`. -/
theorem measureReal_normalCritical_lt_abs {α : ℝ} (hα : α ∈ Ioo 0 1) :
    (gaussianReal 0 1).real {x : ℝ | normalCritical α < |x|} = α :=
  measureReal_lt_abs_of_abs_le (gaussianReal 0 1) (measureReal_abs_le_normalCritical hα)

end CriticalDefs

section CriticalHasLaw

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : Ω → ℝ}

private lemma measureReal_preimage_eq {μ : Measure ℝ} (hT : HasLaw T μ P) {s : Set ℝ}
    (hs : MeasurableSet s) : P.real (T ⁻¹' s) = μ.real s := by
  rw [← map_measureReal_apply_of_aemeasurable hT.aemeasurable hs, hT.map_eq]

/-- For a random variable `T` with Student-$t$ law `studentTMeasure ν` (`0 < ν`) and significance
level `α ∈ (0, 1)`, the two-sided rejection probability `P(|T| > studentTCritical α ν)` is `α`. -/
theorem HasLaw.measureReal_studentTCritical_lt_abs {α ν : ℝ}
    (hT : HasLaw T (studentTMeasure ν) P) (hν : 0 < ν) (hα : α ∈ Ioo 0 1) :
    P.real {ω | studentTCritical α ν < |T ω|} = α :=
  (measureReal_preimage_eq hT (s := {x : ℝ | studentTCritical α ν < |x|})
    (measurableSet_Ioi.preimage continuous_abs.measurable)).trans
    (ProbabilityTheory.measureReal_studentTCritical_lt_abs hν hα)

/-- For a random variable `T` with Student-$t$ law `studentTMeasure ν` (`0 < ν`) and significance
level `α ∈ (0, 1)`, the two-sided coverage probability `P(|T| ≤ studentTCritical α ν)` is
`1 - α`. -/
theorem HasLaw.measureReal_abs_le_studentTCritical {α ν : ℝ}
    (hT : HasLaw T (studentTMeasure ν) P) (hν : 0 < ν) (hα : α ∈ Ioo 0 1) :
    P.real {ω | |T ω| ≤ studentTCritical α ν} = 1 - α :=
  (measureReal_preimage_eq hT (s := {x : ℝ | |x| ≤ studentTCritical α ν})
    (measurableSet_Iic.preimage continuous_abs.measurable)).trans
    (ProbabilityTheory.measureReal_abs_le_studentTCritical hν hα)

/-- For a standard Gaussian random variable `T` and significance level `α ∈ (0, 1)`, the two-sided
rejection probability `P(|T| > normalCritical α)` is `α`. -/
theorem HasLaw.measureReal_normalCritical_lt_abs {α : ℝ}
    (hT : HasLaw T (gaussianReal 0 1) P) (hα : α ∈ Ioo 0 1) :
    P.real {ω | normalCritical α < |T ω|} = α :=
  (measureReal_preimage_eq hT (s := {x : ℝ | normalCritical α < |x|})
    (measurableSet_Ioi.preimage continuous_abs.measurable)).trans
    (ProbabilityTheory.measureReal_normalCritical_lt_abs hα)

/-- For a standard Gaussian random variable `T` and significance level `α ∈ (0, 1)`, the two-sided
coverage probability `P(|T| ≤ normalCritical α)` is `1 - α`. -/
theorem HasLaw.measureReal_abs_le_normalCritical {α : ℝ}
    (hT : HasLaw T (gaussianReal 0 1) P) (hα : α ∈ Ioo 0 1) :
    P.real {ω | |T ω| ≤ normalCritical α} = 1 - α :=
  (measureReal_preimage_eq hT (s := {x : ℝ | |x| ≤ normalCritical α})
    (measurableSet_Iic.preimage continuous_abs.measurable)).trans
    (ProbabilityTheory.measureReal_abs_le_normalCritical hα)

end CriticalHasLaw

/-! ### Part 2: Asymptotic Convergence of Student-t Density, CDF, and Quantiles -/

section GaussianLimit

private def studentTKernel (ν x : ℝ) : ℝ := (1 + x ^ 2 / ν) ^ (-((ν + 1) / 2))

private lemma continuous_studentTKernel {ν : ℝ} (hν : 0 < ν) : Continuous (studentTKernel ν) :=
  Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity)

private def studentTConst (ν : ℝ) : ℝ :=
  Real.Gamma ((ν + 1) / 2) / (√(ν * Real.pi) * Real.Gamma (ν / 2))

private lemma studentTPDFReal_eq_const_mul_kernel {ν : ℝ} (hν : 0 < ν) (x : ℝ) :
    studentTPDFReal ν x = studentTConst ν * studentTKernel ν x := studentTPDFReal_of_pos hν x

private lemma div_one_add_le_log_one_add {t : ℝ} (ht : 0 ≤ t) :
    t / (1 + t) ≤ Real.log (1 + t) ∧ Real.log (1 + t) ≤ t := by
  have h1t : 0 < 1 + t := by linarith
  refine ⟨?_, by linarith [Real.log_le_sub_one_of_pos h1t]⟩
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1t)
  rw [Real.log_inv, show (1 + t)⁻¹ - 1 = -(t / (1 + t)) by field_simp [h1t.ne']; ring] at hinv
  linarith

private lemma tendsto_studentTKernel_atTop (x : ℝ) :
    Tendsto (fun ν : ℝ ↦ studentTKernel ν x) atTop (𝓝 (Real.exp (-(x ^ 2 / 2)))) := by
  have hlog : Tendsto (fun ν : ℝ ↦ Real.log (1 + x ^ 2 / ν) * ((ν + 1) / 2))
      atTop (𝓝 (x ^ 2 / 2)) := by
    have hinv : Tendsto (fun ν : ℝ ↦ ν⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hnum : Tendsto (fun ν : ℝ ↦ 1 + ν⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hinv
    have hden : Tendsto (fun ν : ℝ ↦ 1 + x ^ 2 * ν⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (hinv.const_mul (x ^ 2))
    have hlo : Tendsto (fun ν : ℝ ↦ (x ^ 2 / 2) * ((1 + ν⁻¹) / (1 + x ^ 2 * ν⁻¹)))
        atTop (𝓝 (x ^ 2 / 2)) := by simpa using tendsto_const_nhds.mul (hnum.div hden one_ne_zero)
    have hhi : Tendsto (fun ν : ℝ ↦ (x ^ 2 / 2) * (1 + ν⁻¹)) atTop (𝓝 (x ^ 2 / 2)) := by
      simpa using tendsto_const_nhds.mul hnum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ν hν
      have hb := (div_one_add_le_log_one_add (div_nonneg (sq_nonneg x) hν.le)).1
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (by linarith))
      have h1 : 1 + x ^ 2 * ν⁻¹ ≠ 0 := by positivity
      have h2 : 1 + x ^ 2 / ν ≠ 0 := by positivity
      field_simp [hν.ne', h1, h2]; exact le_rfl
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ν hν
      have hb := (div_one_add_le_log_one_add (div_nonneg (sq_nonneg x) hν.le)).2
      exact (mul_le_mul_of_nonneg_right hb (by linarith)).trans_eq (by field_simp [hν.ne'])
  refine ((Real.continuous_exp.tendsto _).comp hlog.neg).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ν hν
  dsimp only [Function.comp_apply]
  simp only [studentTKernel, Real.rpow_def_of_pos (by positivity : 0 < 1 + x ^ 2 / ν)]; ring_nf

private lemma studentTKernel_le_inv_one_add_sq_div_four {ν : ℝ} (hν : 2 ≤ ν) (x : ℝ) :
    studentTKernel ν x ≤ (1 + x ^ 2 / 4) ^ (-1 : ℝ) := by
  have hν0 : 0 < ν := by linarith
  set k : ℕ := ⌊(ν + 1) / 2⌋₊
  have hk_le : (k : ℝ) ≤ (ν + 1) / 2 := Nat.floor_le (by positivity)
  have hk_gt : (ν + 1) / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one ((ν + 1) / 2)
  have hk_div : 1 / 4 ≤ (k : ℝ) / ν := (le_div_iff₀ hν0).mpr (by linarith)
  have hbase1 : 1 ≤ 1 + x ^ 2 / ν := le_add_of_nonneg_right (div_nonneg (sq_nonneg x) hν0.le)
  have hlow : 1 + x ^ 2 / 4 ≤ (1 + x ^ 2 / ν) ^ ((ν + 1) / 2) := calc
    1 + x ^ 2 / 4 = 1 + (1 / 4) * x ^ 2 := by ring
    _ ≤ 1 + ((k : ℝ) / ν) * x ^ 2 :=
      add_le_add_right (mul_le_mul_of_nonneg_right hk_div (sq_nonneg x)) 1
    _ = 1 + (k : ℝ) * (x ^ 2 / ν) := by ring
    _ ≤ (1 + x ^ 2 / ν) ^ k := one_add_mul_le_pow (by linarith [div_nonneg (sq_nonneg x) hν0.le]) k
    _ = (1 + x ^ 2 / ν) ^ (k : ℝ) := (Real.rpow_natCast _ k).symm
    _ ≤ (1 + x ^ 2 / ν) ^ ((ν + 1) / 2) := Real.rpow_le_rpow_of_exponent_le hbase1 hk_le
  rw [studentTKernel, Real.rpow_neg (by positivity), Real.rpow_neg_one]
  exact inv_anti₀ (by positivity) hlow

private lemma integrable_inv_one_add_sq_div_four :
    Integrable (fun x : ℝ ↦ (1 + x ^ 2 / 4) ^ (-1 : ℝ)) :=
  TauCeti.integrable_one_add_sq_div_rpow (by norm_num) (by norm_num)

private lemma tendsto_integral_studentTKernel_atTop :
    Tendsto (fun ν : ℝ ↦ ∫ x : ℝ, studentTKernel ν x) atTop (𝓝 √(2 * Real.pi)) := by
  have hgauss : ∫ x : ℝ, Real.exp (-(x ^ 2 / 2)) = √(2 * Real.pi) := by
    have h1 := integral_gaussian (1 / 2 : ℝ)
    have hc : (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2)) =
        fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2)) := by funext x; ring_nf
    rwa [hc, show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring] at h1
  rw [← hgauss]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    integrable_inv_one_add_sq_div_four (ae_of_all _ tendsto_studentTKernel_atTop)
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with ν hν
    exact (continuous_studentTKernel (by linarith)).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with ν hν
    refine ae_of_all _ fun x ↦ ?_
    have hν0 : 0 < ν := by linarith
    have hpos : 0 ≤ studentTKernel ν x := Real.rpow_nonneg (by positivity) _
    rw [Real.norm_of_nonneg hpos]
    exact studentTKernel_le_inv_one_add_sq_div_four hν x

private lemma studentTConst_le_inv_sqrt_two_pi {ν : ℝ} (hν : 0 < ν) :
    studentTConst ν ≤ (√(2 * Real.pi))⁻¹ := by
  have hs : 0 < ν / 2 := half_pos hν
  have hconv := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma hs (by linarith : 0 < ν / 2 + 1)
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  rw [show (1 / 2 : ℝ) * (ν / 2) + (1 / 2 : ℝ) * (ν / 2 + 1) = (ν + 1) / 2 by ring,
    Real.Gamma_add_one hs.ne', ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hconv
  have hGpos : 0 < Real.Gamma (ν / 2) := Real.Gamma_pos_of_pos hs
  rw [Real.sqrt_mul (by positivity), mul_left_comm, Real.mul_self_sqrt hGpos.le] at hconv
  rw [studentTConst, div_le_iff₀ (mul_pos (Real.sqrt_pos.mpr (by positivity)) hGpos)]
  refine hconv.trans_eq ?_
  rw [Real.sqrt_div hν.le 2, Real.sqrt_mul hν.le Real.pi, Real.sqrt_mul zero_le_two Real.pi]
  field_simp

private lemma tendsto_studentTConst_atTop :
    Tendsto studentTConst atTop (𝓝 ((√(2 * Real.pi))⁻¹)) := by
  refine (tendsto_integral_studentTKernel_atTop.inv₀
    (Real.sqrt_pos.mpr (by positivity)).ne').congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ν hν
  have hint : ∫ x : ℝ, studentTPDFReal ν x = 1 := integral_studentTPDFReal hν
  simp_rw [studentTPDFReal_eq_const_mul_kernel hν] at hint
  rw [integral_const_mul] at hint
  exact inv_eq_of_mul_eq_one_left hint

/-- Pointwise convergence of the Student-$t$ density to the standard normal density as `ν → ∞`. -/
theorem tendsto_studentTPDFReal_atTop (x : ℝ) :
    Tendsto (fun ν : ℝ ↦ studentTPDFReal ν x) atTop (𝓝 (gaussianPDFReal 0 1 x)) := by
  rw [gaussianPDFReal_zero_one]
  refine (tendsto_studentTConst_atTop.mul (tendsto_studentTKernel_atTop x)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ν hν
  exact (studentTPDFReal_eq_const_mul_kernel hν x).symm

/-- Pointwise convergence of the Student-$t$ CDF to the standard normal CDF as `ν → ∞`. -/
theorem tendsto_cdf_studentTMeasure_atTop (x : ℝ) :
    Tendsto (fun ν : ℝ ↦ cdf (studentTMeasure ν) x) atTop (𝓝 (cdf (gaussianReal 0 1) x)) := by
  rw [cdf_gaussianReal_eq 0 one_ne_zero x, ← integral_Iic_gaussianPDFReal 0 one_ne_zero x]
  have hdom : IntegrableOn (fun z : ℝ ↦ (√(2 * Real.pi))⁻¹ * (1 + z ^ 2 / 4) ^ (-1 : ℝ))
      (Iic x) := (integrable_inv_one_add_sq_div_four.const_mul _).integrableOn
  have hlim : Tendsto (fun ν : ℝ ↦ ∫ z in Iic x, studentTPDFReal ν z) atTop
      (𝓝 (∫ z in Iic x, gaussianPDFReal 0 1 z)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun ν ↦ (measurable_studentTPDFReal ν).aestronglyMeasurable) ?_ hdom
      (ae_of_all _ tendsto_studentTPDFReal_atTop)
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with ν hν
    refine ae_of_all _ fun z ↦ ?_
    have hν0 : 0 < ν := by linarith
    rw [Real.norm_of_nonneg (studentTPDFReal_nonneg ν z),
      studentTPDFReal_eq_const_mul_kernel hν0 z]
    exact mul_le_mul (studentTConst_le_inv_sqrt_two_pi hν0)
      (studentTKernel_le_inv_one_add_sq_div_four hν z)
      (Real.rpow_nonneg (by positivity) _) (by positivity)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ν hν
  let _ := isProbabilityMeasure_studentTMeasure hν
  rw [cdf_eq_real, measureReal_studentTMeasure]

/-- Pointwise convergence of the Student-$t$ quantile at `u ∈ (0, 1)` to the standard normal
quantile as `ν → ∞`. -/
theorem tendsto_quantile_studentTMeasure_atTop {u : ℝ} (hu : u ∈ Ioo 0 1) :
    Tendsto (fun ν : ℝ ↦ (studentTMeasure ν).quantile u) atTop
      (𝓝 ((gaussianReal 0 1).quantile u)) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hcdf_a := (Measure.lt_quantile_iff (gaussianReal 0 1) hu.1 hu.2).mp ha
    filter_upwards [(tendsto_cdf_studentTMeasure_atTop a).eventually (gt_mem_nhds hcdf_a)]
      with ν hν
    exact (Measure.lt_quantile_iff (studentTMeasure ν) hu.1 hu.2).mpr hν
  · obtain ⟨c, hqc, hcb⟩ := exists_between hb
    have hcdf_q := Measure.cdf_quantile (gaussianReal 0 1)
      continuous_cdf_gaussianReal_zero_one hu.1 hu.2
    have hcdf_c : u < cdf (gaussianReal 0 1) c :=
      hcdf_q ▸ strictMono_cdf_gaussianReal 0 one_ne_zero hqc
    filter_upwards [(tendsto_cdf_studentTMeasure_atTop c).eventually (lt_mem_nhds hcdf_c)]
      with ν hν
    exact ((Measure.quantile_le_iff (studentTMeasure ν) hu.1 hu.2).mpr hν.le).trans_lt hcb

/-- For `α ∈ (0, 2)`, `studentTCritical α ν` converges to `normalCritical α` as `ν → ∞`. -/
theorem tendsto_studentTCritical_atTop {α : ℝ} (hα : α ∈ Ioo 0 2) :
    Tendsto (fun ν : ℝ ↦ studentTCritical α ν) atTop (𝓝 (normalCritical α)) :=
  tendsto_quantile_studentTMeasure_atTop ⟨by linarith [hα.2], by linarith [hα.1]⟩

/-- Along `df ↦ df - 1`, `studentTCritical α (df - 1)` converges to `normalCritical α`. -/
theorem tendsto_studentTCritical_nat_sub_one {α : ℝ} (hα : α ∈ Ioo 0 2) :
    Tendsto (fun df : ℕ ↦ studentTCritical α ((df : ℝ) - 1)) atTop (𝓝 (normalCritical α)) := by
  refine (tendsto_studentTCritical_atTop hα).comp ?_
  simpa [sub_eq_add_neg] using
    tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop

end GaussianLimit

/-! ### Part 3: Sharp Numerical Enclosures for the α = 1 / 20 Critical Thresholds -/

section FivePercentBounds

private lemma ii_of_cont {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    IntervalIntegrable f volume a b := hf.intervalIntegrable a b

private def expNegTaylor (n : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (-u) ^ k / (k.factorial : ℝ)

private lemma hasDerivAt_expNegTaylor_succ (n : ℕ) (u : ℝ) :
    HasDerivAt (expNegTaylor (n + 1)) (-expNegTaylor n u) u := by
  have hsum : expNegTaylor (n + 1) = ((fun _ : ℝ ↦ (1 : ℝ)) +
      ∑ k ∈ Finset.range (n + 1), fun x : ℝ ↦ (-x) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
    funext x; rw [expNegTaylor, Finset.sum_range_succ']
    simp only [Pi.add_apply, Finset.sum_apply]; norm_num; ring
  rw [hsum]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      HasDerivAt (fun x : ℝ ↦ (-x) ^ (k + 1) / ((k + 1).factorial : ℝ))
        (-((-u) ^ k / (k.factorial : ℝ))) u := by
    intro k _
    refine ((((hasDerivAt_id' u).neg).pow (k + 1)).div_const
      ((k + 1).factorial : ℝ)).congr_deriv ?_
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    simp only [Pi.neg_apply, add_tsub_cancel_right, Nat.factorial_succ, Nat.cast_mul]
    field_simp [hk1, (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k) : (k.factorial : ℝ) ≠ 0)]
  refine ((hasDerivAt_const u (1 : ℝ)).add (HasDerivAt.sum hterm)).congr_deriv ?_
  rw [zero_add, Finset.sum_neg_distrib, expNegTaylor]

private lemma nonneg_of_deriv_nonneg_Ici {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hd : ∀ s ∈ Ici (0 : ℝ), HasDerivAt f (f' s) s) (hpos : ∀ s : ℝ, 0 ≤ s → 0 ≤ f' s)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by rw [(hd s (interior_subset hs)).deriv]; exact hpos s (interior_subset hs)
  have hle := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
  rwa [hf0] at hle

private lemma mul_expNegTaylor_sub_exp_neg_nonneg (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (-1 : ℝ) ^ n * (expNegTaylor n u - Real.exp (-u)) := by
  induction n generalizing u with
  | zero => rw [pow_zero, one_mul, expNegTaylor]; norm_num; exact hu
  | succ n ih =>
    refine nonneg_of_deriv_nonneg_Ici
      (f := fun x ↦ (-1 : ℝ) ^ (n + 1) * (expNegTaylor (n + 1) x - Real.exp (-x)))
      (f' := fun x ↦ (-1 : ℝ) ^ n * (expNegTaylor n x - Real.exp (-x)))
      (by simp [expNegTaylor, Finset.sum_range_succ']) (fun x _ ↦ ?_) (fun _ hx ↦ ih hx) hu
    have hd2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_id' x).neg.exp
    exact ((hasDerivAt_expNegTaylor_succ n x).sub hd2
      |>.const_mul ((-1 : ℝ) ^ (n + 1))).congr_deriv (by rw [pow_succ]; ring)

private lemma exp_neg_le_expNegTaylor_even (m : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ expNegTaylor (2 * m) u := by
  have h := mul_expNegTaylor_sub_exp_neg_nonneg (2 * m) hu
  rwa [Even.neg_one_pow ⟨m, by ring⟩, one_mul, sub_nonneg] at h

private lemma expNegTaylor_odd_le_exp_neg (m : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    expNegTaylor (2 * m + 1) u ≤ Real.exp (-u) := by
  have h := mul_expNegTaylor_sub_exp_neg_nonneg (2 * m + 1) hu
  rwa [Odd.neg_one_pow ⟨m, rfl⟩, neg_one_mul, neg_nonneg, sub_nonpos] at h

private def gaussTaylorIntegral (n : ℕ) (y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    (-1 / 2 : ℝ) ^ k / ((k.factorial : ℝ) * (2 * (k : ℝ) + 1)) * y ^ (2 * k + 1)

private lemma integral_expNegTaylor_half_sq (n : ℕ) (y : ℝ) :
    (∫ t in (0 : ℝ)..y, expNegTaylor n (t ^ 2 / 2)) = gaussTaylorIntegral n y := by
  unfold expNegTaylor gaussTaylorIntegral
  have hfun : (fun t : ℝ ↦ ∑ k ∈ Finset.range (n + 1), (-(t ^ 2 / 2)) ^ k / (k.factorial : ℝ)) =
      fun t : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
        ((-1 / 2 : ℝ) ^ k / (k.factorial : ℝ)) * t ^ (2 * k) := by
    funext t; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show -(t ^ 2 / 2) = (-1 / 2 : ℝ) * t ^ 2 by ring, mul_pow, ← pow_mul]; ring
  rw [hfun, intervalIntegral.integral_finsetSum (fun k _ ↦ ii_of_cont (by fun_prop) _ _)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by positivity), sub_zero]
  push_cast; field_simp [(Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k) : (k.factorial : ℝ) ≠ 0),
    (by positivity : (2 * (k : ℝ) + 1) ≠ 0)]

private lemma continuous_expNegTaylor_half_sq (n : ℕ) :
    Continuous (fun t : ℝ ↦ expNegTaylor n (t ^ 2 / 2)) := by unfold expNegTaylor; fun_prop

private lemma integral_exp_neg_half_sq_le_even (m : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    (∫ t in (0 : ℝ)..y, Real.exp (-(t ^ 2 / 2))) ≤ gaussTaylorIntegral (2 * m) y :=
  integral_expNegTaylor_half_sq (2 * m) y ▸ intervalIntegral.integral_mono_on hy
    (ii_of_cont (by fun_prop) _ _) (ii_of_cont (continuous_expNegTaylor_half_sq _) _ _)
    fun _ _ ↦ exp_neg_le_expNegTaylor_even m (by positivity)

private lemma odd_le_integral_exp_neg_half_sq (m : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    gaussTaylorIntegral (2 * m + 1) y ≤ ∫ t in (0 : ℝ)..y, Real.exp (-(t ^ 2 / 2)) :=
  integral_expNegTaylor_half_sq (2 * m + 1) y ▸ intervalIntegral.integral_mono_on hy
    (ii_of_cont (continuous_expNegTaylor_half_sq _) _ _) (ii_of_cont (by fun_prop) _ _)
    fun _ _ ↦ expNegTaylor_odd_le_exp_neg m (by positivity)

private lemma sqrt_two_pi_bounds :
    (2506628 / 1000000 : ℝ) < √(2 * Real.pi) ∧ √(2 * Real.pi) < (2506629 / 1000000 : ℝ) :=
  ⟨(Real.lt_sqrt (by norm_num)).mpr (by linarith [Real.pi_gt_d20]),
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith [Real.pi_lt_d20])⟩

private lemma cdf_gaussianReal_zero_one_eq_half_add_integral (y : ℝ) :
    cdf (gaussianReal 0 1) y =
      1 / 2 + (√(2 * Real.pi))⁻¹ * ∫ t in (0 : ℝ)..y, Real.exp (-(t ^ 2 / 2)) := by
  have hint := intervalIntegral_gaussianPDFReal 0 (v := 1) 0 y
  simp only [NNReal.coe_one, mul_one, sub_zero, zero_div, TauCeti.Real.erf_zero] at hint
  simp_rw [gaussianPDFReal_zero_one] at hint
  rw [intervalIntegral.integral_const_mul] at hint; rw [cdf_gaussianReal_zero_one]; linarith

/-- Sharp rational enclosure for the $5\%$ two-sided standard normal critical threshold:
`1.959 < normalCritical (1 / 20) < 1.961`. -/
theorem normalCritical_one_twentieth_mem_Ioo :
    normalCritical (1 / 20) ∈ Ioo (1959 / 1000) (1961 / 1000) := by
  rw [normalCritical_def, show (1 : ℝ) - (1 / 20) / 2 = 39 / 40 by norm_num]
  have hs2pi_pos : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  constructor
  · rw [Measure.lt_quantile_iff (gaussianReal 0 1) (by norm_num) (by norm_num),
      cdf_gaussianReal_zero_one_eq_half_add_integral]
    have hub := integral_exp_neg_half_sq_le_even 4 (y := 1959 / 1000) (by norm_num)
    have hpoly : gaussTaylorIntegral 8 (1959 / 1000) < (19 / 40) * (2506628 / 1000000) := by
      unfold gaussTaylorIntegral; norm_num [Finset.sum_range_succ, Nat.factorial]
    have hdiv : (√(2 * Real.pi))⁻¹ * ∫ t in (0 : ℝ)..(1959 / 1000), Real.exp (-(t ^ 2 / 2)) <
        19 / 40 := by
      rw [inv_mul_lt_iff₀ hs2pi_pos, mul_comm]
      exact hub.trans_lt (hpoly.trans (by linarith [sqrt_two_pi_bounds.1]))
    linarith
  · rw [Measure.quantile_lt_iff (gaussianReal 0 1) continuous_cdf_gaussianReal_zero_one
        ((strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn _) (by norm_num) (by norm_num),
      cdf_gaussianReal_zero_one_eq_half_add_integral]
    have hlb := odd_le_integral_exp_neg_half_sq 4 (y := 1961 / 1000) (by norm_num)
    have hpoly : (19 / 40) * (2506629 / 1000000) < gaussTaylorIntegral 9 (1961 / 1000) := by
      unfold gaussTaylorIntegral; norm_num [Finset.sum_range_succ, Nat.factorial]
    have hdiv : (19 / 40 : ℝ) <
        (√(2 * Real.pi))⁻¹ * ∫ t in (0 : ℝ)..(1961 / 1000), Real.exp (-(t ^ 2 / 2)) := by
      rw [lt_inv_mul_iff₀ hs2pi_pos, mul_comm]
      exact (by linarith [sqrt_two_pi_bounds.2] :
        (19 / 40) * √(2 * Real.pi) < (19 / 40) * (2506629 / 1000000)).trans (hpoly.trans_le hlb)
    linarith

private lemma sub_half_sq_le_log_one_add {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 2 / 2 ≤ Real.log (1 + t) := by
  have hle := nonneg_of_deriv_nonneg_Ici (f := fun s ↦ Real.log (1 + s) - (s - s ^ 2 / 2))
    (f' := fun s ↦ s ^ 2 / (1 + s)) (by simp) (fun s (hs : 0 ≤ s) ↦ by
      have h1s : 1 + s ≠ 0 := by linarith
      have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) (1 + s)⁻¹ s := by
        simpa using ((hasDerivAt_id' s).const_add 1).log h1s
      have hpoly : HasDerivAt (fun u : ℝ ↦ u - u ^ 2 / 2) (1 - s) s :=
        ((hasDerivAt_id' s).sub ((hasDerivAt_pow 2 s).div_const 2)).congr_deriv (by ring)
      exact (hlog.sub hpoly).congr_deriv (by field_simp [h1s]; ring))
    (fun s hs ↦ by positivity) ht
  linarith

private lemma exp_le_one_add_add_sq {u : ℝ} (hu : u ≤ 13 / 20) :
    Real.exp u ≤ 1 + u + u ^ 2 := by
  have hexp_bound : Real.exp (13 / 20) < 2 := calc
    Real.exp (13 / 20) < Real.exp (Real.log 2) :=
      Real.exp_lt_exp.mpr (by linarith [Real.log_two_gt_d9])
    _ = 2 := Real.exp_log zero_lt_two
  let g : ℝ → ℝ := fun s ↦ 1 + s + s ^ 2 - Real.exp s
  let g' : ℝ → ℝ := fun s ↦ 1 + 2 * s - Real.exp s
  have hg : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s ↦
    ((((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id' s)).add
      (hasDerivAt_pow 2 s)).sub (Real.hasDerivAt_exp s)).congr_deriv (by dsimp only [g']; ring)
  have hg' : ∀ s : ℝ, HasDerivAt g' (2 - Real.exp s) s := fun s ↦
    (((hasDerivAt_const s (1 : ℝ)).add ((hasDerivAt_id' s).const_mul 2)).sub
      (Real.hasDerivAt_exp s)).congr_deriv (by ring)
  have hmono_g' : MonotoneOn g' (Iic (13 / 20)) :=
    monotoneOn_of_deriv_nonneg (convex_Iic (13 / 20))
      (fun s _ ↦ (hg' s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hg' s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
        rw [(hg' s).deriv]; linarith [Real.exp_le_exp.mpr (interior_subset hs : s ≤ 13 / 20)]
  have hg0 : g 0 = 0 := by norm_num [g]
  have hg'0 : g' 0 = 0 := by norm_num [g']
  rcases le_or_gt u 0 with hu0 | hu0
  · have hanti : AntitoneOn g (Iic 0) := antitoneOn_of_deriv_nonpos (convex_Iic 0)
      (fun s _ ↦ (hg s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hg s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
        have hs0 : s ≤ 0 := interior_subset hs
        rw [(hg s).deriv, ← hg'0]; exact hmono_g' (hs0.trans (by norm_num)) (by norm_num) hs0
    have hge := hanti hu0 (le_rfl : (0 : ℝ) ∈ Iic 0) hu0
    rw [hg0] at hge; dsimp only [g] at hge; linarith
  · have hmono : MonotoneOn g (Icc 0 (13 / 20)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 (13 / 20))
        (fun s _ ↦ (hg s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hg s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
          have hm : s ∈ Icc (0 : ℝ) (13 / 20) := interior_subset hs
          rw [(hg s).deriv, ← hg'0]; exact hmono_g' (by norm_num) hm.2 hm.1
    have hge := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0.le, hu⟩ hu0.le
    rw [hg0] at hge; dsimp only [g] at hge; linarith

private lemma one_add_mul_le_rpow {t p : ℝ} (ht : 0 ≤ t) (hp : 1 ≤ p) :
    1 + p * t ≤ (1 + t) ^ p := by
  have hle := nonneg_of_deriv_nonneg_Ici (f := fun s ↦ (1 + s) ^ p - (1 + p * s))
    (f' := fun s ↦ p * ((1 + s) ^ (p - 1) - 1)) (by simp) (fun s (hs : 0 ≤ s) ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ (1 + u) ^ p) (p * (1 + s) ^ (p - 1)) s := by
        simpa [mul_comm] using
          ((hasDerivAt_id' s).const_add 1).rpow_const (p := p) (Or.inl (by dsimp; linarith))
      have h2 : HasDerivAt (fun u : ℝ ↦ 1 + p * u) p s :=
        (((hasDerivAt_id' s).const_mul p).const_add 1).congr_deriv (by ring)
      exact (h1.sub h2).congr_deriv (by ring))
    (fun s hs ↦ mul_nonneg (by linarith)
      (sub_nonneg.mpr (Real.one_le_rpow (by linarith) (by linarith)))) ht
  linarith

private lemma pow_eight_mul_exp_neg_half_sq_le (x : ℝ) :
    x ^ 8 * Real.exp (-(x ^ 2 / 2)) ≤ 76 := by
  have h1 : x ^ 2 / 8 ≤ Real.exp (x ^ 2 / 8 - 1) := by
    linarith [Real.add_one_le_exp (x ^ 2 / 8 - 1)]
  have h4 := pow_le_pow_left₀ (by positivity) h1 4
  rw [← exp_natCast_mul, show (4 : ℕ) * (x ^ 2 / 8 - 1) = x ^ 2 / 2 - 4 by push_cast; ring] at h4
  have hmul := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ 4096 * Real.exp (-(x ^ 2 / 2)))
  rw [show (x ^ 2 / 8) ^ 4 * (4096 * Real.exp (-(x ^ 2 / 2))) =
      x ^ 8 * Real.exp (-(x ^ 2 / 2)) by ring,
    mul_left_comm, ← Real.exp_add, show x ^ 2 / 2 - 4 + -(x ^ 2 / 2) = -4 by ring] at hmul
  refine hmul.trans ?_
  rw [Real.exp_neg, show (4 : ℝ) = (4 : ℕ) * (1 : ℝ) by norm_num, exp_natCast_mul,
    ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  have he4 : (271 / 100 : ℝ) ^ 4 < Real.exp 1 ^ 4 :=
    pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by norm_num)
  linarith [show (4096 : ℝ) < 76 * (271 / 100) ^ 4 by norm_num]

private lemma studentTKernel_le_exp_mul_quad {ν : ℝ} (hν : 0 < ν) (x : ℝ)
    (hu : (1 / ν) * (-x ^ 2 / 2 + x ^ 4 / 4) + (1 / ν ^ 2) * (x ^ 4 / 4) ≤ 13 / 20) :
    studentTKernel ν x ≤ Real.exp (-(x ^ 2 / 2)) *
      (1 + ((1 / ν) * (-x ^ 2 / 2 + x ^ 4 / 4) + (1 / ν ^ 2) * (x ^ 4 / 4)) +
        ((1 / ν) * (-x ^ 2 / 2 + x ^ 4 / 4) + (1 / ν ^ 2) * (x ^ 4 / 4)) ^ 2) := by
  have hlog := sub_half_sq_le_log_one_add (div_nonneg (sq_nonneg x) hν.le)
  have hmul : -((ν + 1) / 2) * Real.log (1 + x ^ 2 / ν) ≤
      -((ν + 1) / 2) * (x ^ 2 / ν - (x ^ 2 / ν) ^ 2 / 2) := by
    linarith [mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ (ν + 1) / 2)]
  have hexp : studentTKernel ν x ≤ Real.exp (-(x ^ 2 / 2)) *
      Real.exp ((1 / ν) * (-x ^ 2 / 2 + x ^ 4 / 4) + (1 / ν ^ 2) * (x ^ 4 / 4)) := by
    rw [studentTKernel, Real.rpow_def_of_pos (by positivity), mul_comm, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (hmul.trans_eq (by field_simp [hν.ne']; ring))
  exact hexp.trans (mul_le_mul_of_nonneg_left (exp_le_one_add_add_sq hu) (Real.exp_nonneg _))

private lemma integrable_exp_neg_half_sq : Integrable (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2))) :=
  (integrable_exp_neg_mul_sq (b := 1 / 2) one_half_pos).congr (ae_of_all _ fun _ ↦ by ring_nf)

private lemma integral_quartic_corr_exp_neg_half_sq (a b : ℝ) :
    (∫ x in a..b, (-x ^ 2 / 2 + x ^ 4 / 4) * Real.exp (-(x ^ 2 / 2))) =
      (1 / 4) * (∫ x in a..b, Real.exp (-(x ^ 2 / 2))) +
        (1 / 4) * ((a ^ 3 + a) * Real.exp (-(a ^ 2 / 2)) -
          (b ^ 3 + b) * Real.exp (-(b ^ 2 / 2))) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ (t ^ 3 + t) * Real.exp (-(t ^ 2 / 2)))
      ((1 + 2 * x ^ 2 - x ^ 4) * Real.exp (-(x ^ 2 / 2))) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 3 + t) (3 * x ^ 2 + 1) x :=
      ((hasDerivAt_pow 3 x).add (hasDerivAt_id' x)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t ^ 2 / 2)))
        (-x * Real.exp (-(x ^ 2 / 2))) x := by
      have hq : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 / 2)) (-x) x :=
        (((hasDerivAt_pow 2 x).div_const 2).neg).congr_deriv (by ring)
      simpa [mul_comm] using hq.exp
    exact (h1.mul h2).congr_deriv (by ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    (ii_of_cont (by fun_prop) a b)
  have hdecomp : (fun x : ℝ ↦ (-x ^ 2 / 2 + x ^ 4 / 4) * Real.exp (-(x ^ 2 / 2))) =
      fun x : ℝ ↦ (1 / 4) * Real.exp (-(x ^ 2 / 2)) -
        (1 / 4) * ((1 + 2 * x ^ 2 - x ^ 4) * Real.exp (-(x ^ 2 / 2))) := by funext x; ring
  rw [hdecomp, intervalIntegral.integral_sub (ii_of_cont (by fun_prop) a b)
    (ii_of_cont (by fun_prop) a b), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hftc]; ring

private lemma cdf_studentTMeasure_eq_half_add_integral {ν y : ℝ} (hν : 0 < ν) (hy : 0 ≤ y) :
    cdf (studentTMeasure ν) y =
      1 / 2 + studentTConst ν * ∫ x in (0 : ℝ)..y, studentTKernel ν x := by
  let _ := isProbabilityMeasure_studentTMeasure hν
  have hc := Measure.cdf_quantile (studentTMeasure ν) (continuous_cdf_studentTMeasure hν)
    (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num : (2⁻¹ : ℝ) < 1)
  rw [quantile_studentTMeasure_half] at hc
  have hsub := Measure.measureReal_Ioc_eq_cdf_sub (studentTMeasure ν) hy
  rw [hc, measureReal_studentTMeasure, ← intervalIntegral.integral_of_le hy] at hsub
  simp_rw [studentTPDFReal_eq_const_mul_kernel hν] at hsub
  rw [intervalIntegral.integral_const_mul] at hsub; linarith

private lemma one_959_lt_studentTCritical_of_ge {ν : ℝ} (hν : 999 ≤ ν) :
    (1959 / 1000 : ℝ) < studentTCritical (1 / 20) ν := by
  have hν0 : 0 < ν := by linarith
  set y : ℝ := 1959 / 1000
  have hy0 : 0 ≤ y := by norm_num [y]
  rw [studentTCritical_def, show (1 : ℝ) - (1 / 20) / 2 = 39 / 40 by norm_num,
    Measure.lt_quantile_iff (studentTMeasure ν) (by norm_num) (by norm_num),
    cdf_studentTMeasure_eq_half_add_integral hν0 hy0]
  have hpt : ∀ x ∈ Icc (0 : ℝ) y, studentTKernel ν x ≤ Real.exp (-(x ^ 2 / 2)) +
      (1 / ν) * ((-x ^ 2 / 2 + x ^ 4 / 4 + 21 / 999) * Real.exp (-(x ^ 2 / 2))) := by
    intro x hx
    have hx2 : x ^ 2 ≤ 4 := by have : x ≤ 2 := hx.2.trans (by norm_num [y]); nlinarith [hx.1]
    have hx4 : x ^ 4 ≤ 16 := by nlinarith [sq_nonneg x]
    set u : ℝ := (1 / ν) * (-x ^ 2 / 2 + x ^ 4 / 4) + (1 / ν ^ 2) * (x ^ 4 / 4)
    have hnu_inv : 1 / ν ≤ 1 / 999 := one_div_le_one_div_of_le (by norm_num) hν
    have hu_le : u ≤ 13 / 20 := by
      have h3 : (1 / ν) * (-x ^ 2 / 2 + x ^ 4 / 4) ≤ (1 / 999) * 4 := by
        rcases le_or_gt (-x ^ 2 / 2 + x ^ 4 / 4) 0 with hneg | hpos
        · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg).trans (by norm_num)
        · exact mul_le_mul hnu_inv (by nlinarith [sq_nonneg x]) hpos.le (by norm_num)
      have h4 : (1 / ν ^ 2) * (x ^ 4 / 4) ≤ (1 / 999 ^ 2) * 4 :=
        mul_le_mul (one_div_le_one_div_of_le (by norm_num) (by nlinarith))
          (by linarith : x ^ 4 / 4 ≤ 4) (by positivity) (by norm_num)
      dsimp only [u]; linarith
    have hu2 : (1 / ν ^ 2) * (x ^ 4 / 4) + u ^ 2 ≤ (1 / ν) * (21 / 999) := by
      have hhi : (1 / ν) * (x ^ 4 / 4) ≤ 4 / 999 :=
        (mul_le_mul hnu_inv (by linarith : x ^ 4 / 4 ≤ 4) (by positivity)
          (by norm_num)).trans_eq (by ring)
      have habs : |(-x ^ 2 / 2 + x ^ 4 / 4) + (1 / ν) * (x ^ 4 / 4)| ≤ 41 / 10 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg x,
          show 0 ≤ (1 / ν) * (x ^ 4 / 4) by positivity]
      have hsq_le : ((-x ^ 2 / 2 + x ^ 4 / 4) + (1 / ν) * (x ^ 4 / 4)) ^ 2 ≤ 17 := by
        have := sq_le_sq.mpr (habs.trans_eq (abs_of_pos (by norm_num : (0 : ℝ) < 41 / 10)).symm)
        linarith
      calc (1 / ν ^ 2) * (x ^ 4 / 4) + u ^ 2
          = (1 / ν ^ 2) * (x ^ 4 / 4 +
              ((-x ^ 2 / 2 + x ^ 4 / 4) + (1 / ν) * (x ^ 4 / 4)) ^ 2) := by dsimp only [u]; ring
        _ ≤ (1 / ν ^ 2) * (4 + 17) := by gcongr; linarith
        _ = (1 / ν) * ((1 / ν) * 21) := by ring
        _ ≤ (1 / ν) * (21 / 999) := by gcongr; linarith
    refine (studentTKernel_le_exp_mul_quad hν0 x hu_le).trans ?_
    have hmul := mul_le_mul_of_nonneg_left hu2 (Real.exp_nonneg (-(x ^ 2 / 2)))
    dsimp only [u] at hmul ⊢; linarith
  have hint_le : (∫ x in (0 : ℝ)..y, studentTKernel ν x) ≤
      ∫ x in (0 : ℝ)..y, Real.exp (-(x ^ 2 / 2)) := by
    have hmono := intervalIntegral.integral_mono_on hy0
      (ii_of_cont (continuous_studentTKernel hν0) _ _) (ii_of_cont (by fun_prop) _ _) hpt
    rw [intervalIntegral.integral_add (ii_of_cont (by fun_prop) _ _)
      (ii_of_cont (by fun_prop) _ _), intervalIntegral.integral_const_mul] at hmono
    have hcorr_eq : (∫ x in (0 : ℝ)..y,
        (-x ^ 2 / 2 + x ^ 4 / 4 + 21 / 999) * Real.exp (-(x ^ 2 / 2))) =
        (1 / 4 + 21 / 999) * (∫ x in (0 : ℝ)..y, Real.exp (-(x ^ 2 / 2))) -
          (1 / 4) * (y ^ 3 + y) * Real.exp (-(y ^ 2 / 2)) := by
      have hsp : (fun x : ℝ ↦ (-x ^ 2 / 2 + x ^ 4 / 4 + 21 / 999) * Real.exp (-(x ^ 2 / 2))) =
          fun x : ℝ ↦ (-x ^ 2 / 2 + x ^ 4 / 4) * Real.exp (-(x ^ 2 / 2)) +
            (21 / 999) * Real.exp (-(x ^ 2 / 2)) := by funext x; ring
      rw [hsp, intervalIntegral.integral_add (ii_of_cont (by fun_prop) _ _)
        (ii_of_cont (by fun_prop) _ _), intervalIntegral.integral_const_mul,
        integral_quartic_corr_exp_neg_half_sq]; norm_num; ring
    have hnum : (1 / 4 + 21 / 999) * gaussTaylorIntegral 8 y <
        (1 / 4) * (y ^ 3 + y) * expNegTaylor 9 (y ^ 2 / 2) := by
      unfold gaussTaylorIntegral expNegTaylor
      norm_num [y, Finset.sum_range_succ, Nat.factorial]
    have hcorr_neg : (∫ x in (0 : ℝ)..y,
        (-x ^ 2 / 2 + x ^ 4 / 4 + 21 / 999) * Real.exp (-(x ^ 2 / 2))) ≤ 0 := by
      rw [hcorr_eq]
      have h1 := mul_le_mul_of_nonneg_left (integral_exp_neg_half_sq_le_even 4 hy0)
        (by norm_num : (0 : ℝ) ≤ 1 / 4 + 21 / 999)
      have h2 := mul_le_mul_of_nonneg_left
        (expNegTaylor_odd_le_exp_neg 4 (u := y ^ 2 / 2) (by positivity))
        (by positivity : 0 ≤ (1 / 4) * (y ^ 3 + y))
      linarith
    linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 1 / ν) hcorr_neg]
  have hI_nonneg : 0 ≤ ∫ x in (0 : ℝ)..y, studentTKernel ν x :=
    intervalIntegral.integral_nonneg hy0 fun _ _ ↦ Real.rpow_nonneg (by positivity) _
  have hmul := mul_le_mul (studentTConst_le_inv_sqrt_two_pi hν0) hint_le hI_nonneg (by positivity)
  have hnorm := normalCritical_one_twentieth_mem_Ioo.1
  rw [normalCritical_def, show (1 : ℝ) - (1 / 20) / 2 = 39 / 40 by norm_num,
    Measure.lt_quantile_iff (gaussianReal 0 1) (by norm_num) (by norm_num),
    cdf_gaussianReal_zero_one_eq_half_add_integral] at hnorm
  linarith

private lemma integral_Ioi_seven_studentTKernel_le {ν : ℝ} (hν : 999 ≤ ν) :
    (∫ x in Ioi (7 : ℝ), studentTKernel ν x) ≤ (16 : ℝ) ^ 8 / (15 * (7 : ℝ) ^ 15) := by
  have hν0 : 0 < ν := by linarith
  have hint_ker : Integrable (studentTKernel ν) :=
    TauCeti.integrable_one_add_sq_div_rpow hν0 (by linarith)
  have hdom_int : IntegrableOn (fun x : ℝ ↦ (16 : ℝ) ^ 8 * x ^ (-16 : ℝ)) (Ioi (7 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)).const_mul _
  have hmono := setIntegral_mono_on hint_ker.integrableOn hdom_int measurableSet_Ioi
    fun x (hx : 7 < x) ↦ ?_
  · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)] at hmono
    exact hmono.trans_eq (by norm_num)
  · have hx0 : 0 < x := by linarith
    set p : ℝ := (ν + 1) / 16
    have hp_div : 1 / 16 ≤ p / ν := (le_div_iff₀ hν0).mpr (by dsimp only [p]; linarith)
    have hbern : x ^ 2 / 16 ≤ (1 + x ^ 2 / ν) ^ p := calc
      x ^ 2 / 16 ≤ 1 + (p / ν) * x ^ 2 := by
        linarith [mul_le_mul_of_nonneg_right hp_div (sq_nonneg x)]
      _ = 1 + p * (x ^ 2 / ν) := by ring
      _ ≤ (1 + x ^ 2 / ν) ^ p := one_add_mul_le_rpow (by positivity) (by dsimp only [p]; linarith)
    have hpow8 : (x ^ 2 / 16) ^ 8 ≤ (1 + x ^ 2 / ν) ^ ((ν + 1) / 2) := calc
      (x ^ 2 / 16) ^ 8 ≤ ((1 + x ^ 2 / ν) ^ p) ^ 8 := pow_le_pow_left₀ (by positivity) hbern 8
      _ = ((1 + x ^ 2 / ν) ^ p) ^ (8 : ℝ) := (Real.rpow_natCast _ 8).symm
      _ = (1 + x ^ 2 / ν) ^ ((ν + 1) / 2) := by
        rw [← Real.rpow_mul (by positivity)]; congr 1; dsimp only [p]; ring
    rw [studentTKernel, Real.rpow_neg (by positivity)]
    refine (inv_anti₀ (by positivity : 0 < (x ^ 2 / 16) ^ 8) hpow8).trans_eq ?_
    rw [div_pow, inv_div, ← pow_mul, show x ^ (2 * 8) = x ^ (16 : ℝ) from
      (Real.rpow_natCast x 16).symm, Real.rpow_neg hx0.le]; ring

private lemma integral_near_tail_studentTKernel_le {ν : ℝ} (hν : 999 ≤ ν) :
    (∫ x in (1964 / 1000 : ℝ)..7, studentTKernel ν x) ≤
      (∫ x in Ioi (1964 / 1000 : ℝ), Real.exp (-(x ^ 2 / 2))) +
        (1 / 999) * ((1 / 4) * (∫ x in Ioi (1964 / 1000 : ℝ), Real.exp (-(x ^ 2 / 2))) +
          (1 / 4) * ((1964 / 1000 : ℝ) ^ 3 + 1964 / 1000) *
            Real.exp (-((1964 / 1000 : ℝ) ^ 2 / 2))) +
        (7 - 1964 / 1000) * (19 / 3) / 999 ^ 2 := by
  have hν0 : 0 < ν := by linarith
  set y : ℝ := 1964 / 1000
  have hpt : ∀ x ∈ Icc y (7 : ℝ), studentTKernel ν x ≤ Real.exp (-(x ^ 2 / 2)) +
      (1 / 999) * ((-x ^ 2 / 2 + x ^ 4 / 4) * Real.exp (-(x ^ 2 / 2))) + (19 / 3) / 999 ^ 2 := by
    intro x hx
    have hx2_gt : 2 < x ^ 2 := by have : (1964 / 1000 : ℝ) ≤ x := hx.1; nlinarith
    have hx2_le : x ^ 2 ≤ 49 := by have : 0 ≤ x := le_trans (by norm_num [y]) hx.1; nlinarith [hx.2]
    have hx4_gt : 12 < x ^ 4 := by
      have h4 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ y) hx.1 4; norm_num [y] at h4; linarith
    set u : ℝ := (1 / ν) * (-x ^ 2 / 2 + x ^ 4 / 4) + (1 / ν ^ 2) * (x ^ 4 / 4)
    have hq_pos : 0 < -x ^ 2 / 2 + x ^ 4 / 4 := by nlinarith
    have hu_nonneg : 0 ≤ u := by dsimp only [u]; positivity
    have hu_le_quart : u ≤ x ^ 4 / (4 * ν) := by
      have hdiff : u - x ^ 4 / (4 * ν) = (x ^ 2 / (4 * ν)) * (-2 + x ^ 2 / ν) := by
        dsimp only [u]; field_simp [hν0.ne']; ring
      have hneg : -2 + x ^ 2 / ν ≤ 0 := by
        have : x ^ 2 / ν ≤ 2 := (div_le_iff₀ hν0).mpr (by linarith); linarith
      linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ x ^ 2 / (4 * ν)) hneg]
    have hu_le : u ≤ 13 / 20 := by
      have hdiv : x ^ 4 / (4 * ν) ≤ 2401 / (4 * 999) :=
        (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by nlinarith)
      linarith
    have hnu_inv : 1 / ν ≤ 1 / 999 := one_div_le_one_div_of_le (by norm_num) hν
    have hnu2_inv : 1 / ν ^ 2 ≤ 1 / 999 ^ 2 :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    have hu_part1 := mul_le_mul_of_nonneg_right hnu_inv hq_pos.le
    have hu_part2 : ((1 / ν ^ 2) * (x ^ 4 / 4) + u ^ 2) * Real.exp (-(x ^ 2 / 2)) ≤
        (19 / 3) / 999 ^ 2 := by
      have h1 : u ≤ (1 / 999) * (x ^ 4 / 4) := hu_le_quart.trans
        ((by ring : x ^ 4 / (4 * ν) = (1 / ν) * (x ^ 4 / 4)).trans_le
          (mul_le_mul_of_nonneg_right hnu_inv (by positivity)))
      have hu2_le : u ^ 2 ≤ (1 / 999 ^ 2) * (x ^ 8 / 16) :=
        (pow_le_pow_left₀ hu_nonneg h1 2).trans_eq (by ring)
      have hsum_x8 : (1 / ν ^ 2) * (x ^ 4 / 4) + u ^ 2 ≤ (1 / 999 ^ 2) * (x ^ 8 / 12) := by
        have ha := mul_le_mul_of_nonneg_right hnu2_inv (by positivity : 0 ≤ x ^ 4 / 4)
        have hb : x ^ 4 / 4 + x ^ 8 / 16 ≤ x ^ 8 / 12 := by nlinarith
        linarith [mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 1 / 999 ^ 2)]
      calc ((1 / ν ^ 2) * (x ^ 4 / 4) + u ^ 2) * Real.exp (-(x ^ 2 / 2))
          ≤ ((1 / 999 ^ 2) * (x ^ 8 / 12)) * Real.exp (-(x ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_right hsum_x8 (Real.exp_nonneg _)
        _ = (1 / (12 * 999 ^ 2)) * (x ^ 8 * Real.exp (-(x ^ 2 / 2))) := by ring
        _ ≤ (1 / (12 * 999 ^ 2)) * 76 :=
            mul_le_mul_of_nonneg_left (pow_eight_mul_exp_neg_half_sq_le x) (by norm_num)
        _ = (19 / 3) / 999 ^ 2 := by norm_num
    refine (studentTKernel_le_exp_mul_quad hν0 x hu_le).trans ?_
    have hmul1 := mul_le_mul_of_nonneg_right hu_part1 (Real.exp_nonneg (-(x ^ 2 / 2)))
    dsimp only [u] at hu_part2 ⊢; linarith
  have hmono := intervalIntegral.integral_mono_on (by norm_num [y] : y ≤ 7)
    (ii_of_cont (continuous_studentTKernel hν0) _ _) (ii_of_cont (by fun_prop) _ _) hpt
  rw [intervalIntegral.integral_add (ii_of_cont (by fun_prop) _ _) (ii_of_cont (by fun_prop) _ _),
    intervalIntegral.integral_add (ii_of_cont (by fun_prop) _ _) (ii_of_cont (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
    integral_quartic_corr_exp_neg_half_sq] at hmono
  have hIoc_le_Ioi : (∫ x in y..7, Real.exp (-(x ^ 2 / 2))) ≤
      ∫ x in Ioi y, Real.exp (-(x ^ 2 / 2)) := by
    rw [intervalIntegral.integral_of_le (by norm_num [y])]
    exact setIntegral_mono_set integrable_exp_neg_half_sq.integrableOn
      (ae_of_all _ fun _ ↦ Real.exp_nonneg _) (Eventually.of_forall fun _ hx ↦ hx.1)
  have hbnd7 : 0 ≤ ((7 : ℝ) ^ 3 + 7) * Real.exp (-((7 : ℝ) ^ 2 / 2)) := by positivity
  linarith

private lemma studentTCritical_lt_one_964_of_ge {ν : ℝ} (hν : 999 ≤ ν) :
    studentTCritical (1 / 20) ν < (1964 / 1000 : ℝ) := by
  have hν0 : 0 < ν := by linarith
  let _ := isProbabilityMeasure_studentTMeasure hν0
  set y : ℝ := 1964 / 1000
  have hy0 : 0 ≤ y := by norm_num [y]
  rw [studentTCritical_def, show (1 : ℝ) - (1 / 20) / 2 = 39 / 40 by norm_num,
    Measure.quantile_lt_iff (studentTMeasure ν) (continuous_cdf_studentTMeasure hν0)
      ((strictMono_cdf_studentTMeasure hν0).strictMonoOn _) (by norm_num) (by norm_num)]
  suffices htail : (studentTMeasure ν).real (Ioi y) < 1 / 40 by
    rw [Measure.measureReal_Ioi_eq_one_sub_cdf] at htail; linarith
  have htail_eq : (studentTMeasure ν).real (Ioi y) =
      studentTConst ν * ∫ x in Ioi y, studentTKernel ν x := by
    rw [measureReal_studentTMeasure]
    simp_rw [studentTPDFReal_eq_const_mul_kernel hν0]
    exact integral_const_mul _ _
  have hint_ker : Integrable (studentTKernel ν) :=
    TauCeti.integrable_one_add_sq_div_rpow hν0 (by linarith)
  have hsplit : (∫ x in Ioi y, studentTKernel ν x) =
      (∫ x in y..7, studentTKernel ν x) + ∫ x in Ioi (7 : ℝ), studentTKernel ν x := by
    rw [(Ioc_union_Ioi_eq_Ioi (by norm_num [y] : y ≤ 7)).symm,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hint_ker.integrableOn
        hint_ker.integrableOn, ← intervalIntegral.integral_of_le (by norm_num [y])]
  have hgauss_tail_eq : (∫ x in Ioi y, Real.exp (-(x ^ 2 / 2))) =
      √(2 * Real.pi) / 2 - ∫ t in (0 : ℝ)..y, Real.exp (-(t ^ 2 / 2)) := by
    have hIoi0 : (∫ x in Ioi (0 : ℝ), Real.exp (-(x ^ 2 / 2))) = √(2 * Real.pi) / 2 := by
      have h1 := integral_gaussian_Ioi (1 / 2 : ℝ)
      have hc : (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2)) =
          fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2)) := by funext x; ring_nf
      rw [hc, show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring] at h1; linarith
    rw [(Ioc_union_Ioi_eq_Ioi hy0).symm, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi integrable_exp_neg_half_sq.integrableOn
      integrable_exp_neg_half_sq.integrableOn, ← intervalIntegral.integral_of_le hy0] at hIoi0
    linarith
  have hItail_ub : (∫ x in Ioi y, Real.exp (-(x ^ 2 / 2))) ≤
      (2506629 / 1000000) / 2 - gaussTaylorIntegral 9 y := by
    rw [hgauss_tail_eq]; linarith [sqrt_two_pi_bounds.2, odd_le_integral_exp_neg_half_sq 4 hy0]
  have hexp_y_ub := exp_neg_le_expNegTaylor_even 4 (u := y ^ 2 / 2) (by positivity)
  set T_ub : ℝ := (2506629 / 1000000) / 2 - gaussTaylorIntegral 9 y
  have hnum_lt : T_ub +
      (1 / 999) * ((1 / 4) * T_ub + (1 / 4) * (y ^ 3 + y) * expNegTaylor 8 (y ^ 2 / 2)) +
      (7 - y) * (19 / 3) / 999 ^ 2 + (16 : ℝ) ^ 8 / (15 * (7 : ℝ) ^ 15) <
      (1 / 40) * (2506628 / 1000000) := by
    dsimp only [T_ub]; unfold gaussTaylorIntegral expNegTaylor
    norm_num [y, Finset.sum_range_succ, Nat.factorial]
  have htot_lt : (∫ x in Ioi y, studentTKernel ν x) < (1 / 40) * √(2 * Real.pi) := by
    have h1 := mul_le_mul_of_nonneg_left hexp_y_ub (by positivity : 0 ≤ (1 / 4) * (y ^ 3 + y))
    rw [hsplit]
    linarith [integral_near_tail_studentTKernel_le hν, integral_Ioi_seven_studentTKernel_le hν,
      hItail_ub, hnum_lt, sqrt_two_pi_bounds.1]
  have hker_nonneg : 0 ≤ ∫ x in Ioi y, studentTKernel ν x :=
    setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ Real.rpow_nonneg (by positivity) _
  rw [htail_eq]
  refine (mul_le_mul_of_nonneg_right (studentTConst_le_inv_sqrt_two_pi hν0) hker_nonneg).trans_lt ?_
  rwa [inv_mul_lt_iff₀ (Real.sqrt_pos.mpr (by positivity)), mul_comm]

/-- For every degree of freedom `ν ≥ 999`, the $5\%$ two-sided Student-$t$ critical threshold lies
strictly inside `(1.959, 1.964)`. -/
theorem studentTCritical_one_twentieth_mem_Ioo_of_ge {ν : ℝ} (hν : 999 ≤ ν) :
    studentTCritical (1 / 20) ν ∈ Ioo (1959 / 1000) (1964 / 1000) :=
  ⟨one_959_lt_studentTCritical_of_ge hν, studentTCritical_lt_one_964_of_ge hν⟩

/-- Specialization of `studentTCritical_one_twentieth_mem_Ioo_of_ge` to natural regression degrees
of freedom `df - 1` whenever `1000 ≤ df`. -/
theorem studentTCritical_one_twentieth_nat_sub_one_mem_Ioo {df : ℕ} (hdf : 1000 ≤ df) :
    studentTCritical (1 / 20) ((df : ℝ) - 1) ∈ Ioo (1959 / 1000) (1964 / 1000) :=
  studentTCritical_one_twentieth_mem_Ioo_of_ge
    (by linarith [show (1000 : ℝ) ≤ df by exact_mod_cast hdf])

end FivePercentBounds

end ProbabilityTheory
