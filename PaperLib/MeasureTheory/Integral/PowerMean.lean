module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntervalAverage

/-!
# Integral Power Means on Finite Measure Spaces and Real Intervals

This module develops the real-valued integral power (Hölder) mean `MeasureTheory.powerMean` on an
arbitrary nonzero finite measure space and its specialization `intervalIntegral.powerMean` to
bounded real intervals:

1. **General finite-measure power means (`MeasureTheory.powerMean`)**:
   definition, boundary evaluations (`α = 0, 1, -1`), invariance under a.e. equality, inversion
   symmetry, automatic integrability of $f^\alpha$, $\log f$, and $f^\alpha \log f$ under
   uniform positive bounds $0 < m \le f \le M$, differentiation under the integral sign of
   $\alpha \mapsto \int\!\!\!\!\text{-} f^\alpha$, convergence to the geometric mean as
   $\alpha \to 0$, global continuity on $\mathbb{R}$, exact log-derivative formula for
   $\alpha \neq 0$, nonnegativity and strict-monotonicity characterization across all $\mathbb{R}$,
   essential infimum/supremum bounds, and convergence to $\mathrm{ess\,sup}\,f$ and
   $\mathrm{ess\,inf}\,f$ as $\alpha \to \pm\infty$.
2. **Interval-integral power means (`intervalIntegral.powerMean`)**:
   definition, algebraic API, exact bridge to `MeasureTheory.powerMean` on
   `volume.restrict (Ioc a b)`, Mean Value Theorem attainment on $(a, b)$, continuity,
   log-derivative, global monotonicity and strict-monotonicity characterization, infimum/supremum
   bounds and $\alpha \to \pm\infty$ limits, and concrete non-vacuity and sharpness witnesses on
   $[0, 1]$ (`Real.exp` and constant `2`).

## Main declarations

- `MeasureTheory.powerMean`, `MeasureTheory.powerMean_def`, `MeasureTheory.powerMean_zero`,
  `MeasureTheory.powerMean_ne_zero`, `MeasureTheory.powerMean_one`,
  `MeasureTheory.powerMean_neg_one`, `MeasureTheory.powerMean_const`,
  `MeasureTheory.powerMean_congr_ae`, `MeasureTheory.powerMean_neg`,
  `MeasureTheory.powerMean_pos`: definition and basic algebraic API.
- `MeasureTheory.integrable_rpow_of_ae_mem_Icc`, `MeasureTheory.integrable_log_of_ae_mem_Icc`,
  `MeasureTheory.integrable_rpow_mul_log_of_ae_mem_Icc`: automatic integrability from uniform
  positive essential bounds.
- `MeasureTheory.hasDerivAt_average_rpow`, `MeasureTheory.tendsto_log_powerMean_zero`,
  `MeasureTheory.tendsto_powerMean_zero`, `MeasureTheory.continuous_powerMean`,
  `MeasureTheory.hasDerivAt_log_powerMean`, `MeasureTheory.hasDerivAt_log_powerMean_div`:
  differentiation of power moments, geometric-mean limit at `0`, global continuity, and
  logarithmic derivative formulas.
- `MeasureTheory.monotone_powerMean`, `MeasureTheory.strictMono_powerMean_iff`: monotonicity across
  all of $\mathbb{R}$ and non-constancy characterization of strict monotonicity.
- `MeasureTheory.essInf_le_powerMean`, `MeasureTheory.powerMean_le_essSup`,
  `MeasureTheory.tendsto_powerMean_atTop`, `MeasureTheory.tendsto_powerMean_atBot`: essential
  bounds and $\alpha \to \pm\infty$ limits.
- `intervalIntegral.powerMean`, `intervalIntegral.powerMean_def`,
  `intervalIntegral.powerMean_zero`, `intervalIntegral.powerMean_ne_zero`,
  `intervalIntegral.powerMean_one`, `intervalIntegral.powerMean_neg_one`,
  `intervalIntegral.powerMean_symm`, `intervalIntegral.powerMean_const`,
  `intervalIntegral.powerMean_congr_Icc`, `intervalIntegral.powerMean_eq_measurePowerMean`,
  `intervalIntegral.powerMean_pos`, `intervalIntegral.powerMean_neg`: interval-integral power mean
  API and bridge to `MeasureTheory.powerMean`.
- `intervalIntegral.exists_eq_powerMean_Ioo`, `intervalIntegral.tendsto_log_powerMean_zero`,
  `intervalIntegral.tendsto_powerMean_zero`, `intervalIntegral.continuous_powerMean`,
  `intervalIntegral.hasDerivAt_log_powerMean`, `intervalIntegral.hasDerivAt_log_powerMean_div`,
  `intervalIntegral.monotone_powerMean`, `intervalIntegral.strictMono_powerMean_iff`,
  `intervalIntegral.sInf_le_powerMean`, `intervalIntegral.powerMean_le_sSup`,
  `intervalIntegral.tendsto_powerMean_atTop`, `intervalIntegral.tendsto_powerMean_atBot`:
  Mean Value Theorem, calculus, monotonicity, and extrema limits for continuous positive functions
  on $[a, b]$.
- `intervalIntegral.powerMean_exp_01_evals`, `intervalIntegral.powerMean_exp_01_strictMono_witness`,
  `intervalIntegral.powerMean_const_two_01_not_strictMono`: concrete witnesses on $[0, 1]$.

## References

* Djemel Ziou, *Calculus of functional centrality*, arXiv:2302.06465 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal

/-! ### Part 1: General finite-measure power means -/

namespace MeasureTheory

section DefAndBasic

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The integral power (Hölder) mean of order `α : ℝ` of `f : Ω → ℝ` with respect to a measure
`μ`: `Real.exp (⨍ ω, Real.log (f ω) ∂μ)` at `α = 0`, and `(⨍ ω, (f ω) ^ α ∂μ) ^ (1 / α)` for
`α ≠ 0`. -/
noncomputable def powerMean (μ : Measure Ω) (α : ℝ) (f : Ω → ℝ) : ℝ :=
  if α = 0 then Real.exp (⨍ ω, Real.log (f ω) ∂μ)
  else (⨍ ω, (f ω) ^ α ∂μ) ^ (1 / α)

/-- Definitional unfolding of `MeasureTheory.powerMean`. -/
theorem powerMean_def (μ : Measure Ω) (α : ℝ) (f : Ω → ℝ) :
    powerMean μ α f =
      if α = 0 then Real.exp (⨍ ω, Real.log (f ω) ∂μ)
      else (⨍ ω, (f ω) ^ α ∂μ) ^ (1 / α) :=
  rfl

@[simp, grind =]
theorem powerMean_zero (μ : Measure Ω) (f : Ω → ℝ) :
    powerMean μ 0 f = Real.exp (⨍ ω, Real.log (f ω) ∂μ) := by
  simp [powerMean_def]

/-- Evaluation of `MeasureTheory.powerMean` for nonzero exponent `α ≠ 0`. -/
theorem powerMean_ne_zero (μ : Measure Ω) {α : ℝ} (hα : α ≠ 0) (f : Ω → ℝ) :
    powerMean μ α f = (⨍ ω, (f ω) ^ α ∂μ) ^ (1 / α) := by
  simp [powerMean_def, hα]

@[simp, grind =]
theorem powerMean_one (μ : Measure Ω) (f : Ω → ℝ) :
    powerMean μ 1 f = ⨍ ω, f ω ∂μ := by
  simp [powerMean_def]

/-- At `α = -1`, `MeasureTheory.powerMean` reduces to the harmonic mean `(⨍ ω, (f ω)⁻¹ ∂μ)⁻¹`. -/
theorem powerMean_neg_one (μ : Measure Ω) (f : Ω → ℝ) :
    powerMean μ (-1) f = (⨍ ω, (f ω)⁻¹ ∂μ)⁻¹ := by
  simp [powerMean_def, Real.rpow_neg_one]

/-- Invariance of `MeasureTheory.powerMean` under `μ`-almost everywhere equality. -/
theorem powerMean_congr_ae {μ : Measure Ω} {f g : Ω → ℝ} (α : ℝ) (hfg : f =ᵐ[μ] g) :
    powerMean μ α f = powerMean μ α g := by
  by_cases hα : α = 0
  · subst hα
    simp only [powerMean_zero]
    rw [average_congr (hfg.mono fun ω hω ↦ by rw [hω])]
  · simp only [powerMean_ne_zero _ hα]
    rw [average_congr (hfg.mono fun ω hω ↦ by rw [hω])]

/-- On a nonzero finite measure space, the power mean of a positive constant `c` equals `c`. -/
theorem powerMean_const {μ : Measure Ω} [IsFiniteMeasure μ] (hμ : μ Set.univ ≠ 0) (α : ℝ)
    {c : ℝ} (hc : 0 < c) :
    powerMean μ α (fun _ ↦ c) = c := by
  have hNe : NeZero μ := NeZero.mk (Measure.measure_univ_ne_zero.mp hμ)
  by_cases hα : α = 0
  · subst hα
    rw [powerMean_zero, average_const, Real.exp_log hc]
  · rw [powerMean_ne_zero _ hα, average_const, ← Real.rpow_mul hc.le,
      mul_one_div_cancel hα, Real.rpow_one]

/-- Inversion symmetry: for an a.e. nonnegative function `f`,
`powerMean μ (-α) f = (powerMean μ α (fun ω ↦ (f ω)⁻¹))⁻¹`. -/
theorem powerMean_neg (μ : Measure Ω) (α : ℝ) {f : Ω → ℝ} (hf : ∀ᵐ ω ∂μ, 0 ≤ f ω) :
    powerMean μ (-α) f = (powerMean μ α (fun ω ↦ (f ω)⁻¹))⁻¹ := by
  by_cases hα : α = 0
  · subst hα
    simp only [neg_zero, powerMean_zero, Real.log_inv, average_fun_neg, Real.exp_neg, inv_inv]
  · have hna : -α ≠ 0 := neg_ne_zero.mpr hα
    rw [powerMean_ne_zero _ hna, powerMean_ne_zero _ hα]
    have hcongr : (⨍ ω, (f ω) ^ (-α) ∂μ) = ⨍ ω, (f ω)⁻¹ ^ α ∂μ :=
      average_congr (hf.mono fun ω hω ↦ (Real.rpow_neg hω α).trans (Real.inv_rpow hω α).symm)
    have havg_nn : 0 ≤ ⨍ ω, (f ω)⁻¹ ^ α ∂μ :=
      average_nonneg_of_ae (hf.mono fun ω hω ↦ Real.rpow_nonneg (inv_nonneg.mpr hω) α)
    rw [hcongr, show (1 : ℝ) / (-α) = -(1 / α) by ring, Real.rpow_neg havg_nn]

end DefAndBasic

section IntegrabilityAndPositivity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma neZero_of_measure_univ_ne_zero (hμ : μ Set.univ ≠ 0) : NeZero μ :=
  NeZero.mk (Measure.measure_univ_ne_zero.mp hμ)

private lemma ae_neBot_of_measure_univ_ne_zero (hμ : μ Set.univ ≠ 0) : (ae μ).NeBot :=
  ae_neBot.mpr (Measure.measure_univ_ne_zero.mp hμ)

private lemma isProbabilityMeasure_avg_smul [IsFiniteMeasure μ] (hμ : μ Set.univ ≠ 0) :
    IsProbabilityMeasure ((μ Set.univ)⁻¹ • μ) :=
  ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hμ (measure_ne_top μ _)]⟩

private lemma ae_avg_smul_eq [IsFiniteMeasure μ] :
    ae ((μ Set.univ)⁻¹ • μ) = ae μ :=
  Measure.ae_ennreal_smul_measure_eq (ENNReal.inv_ne_zero.2 (measure_ne_top μ _)) μ

private lemma average_mono_ae {g₁ g₂ : Ω → ℝ} (hg₁ : Integrable g₁ μ) (hg₂ : Integrable g₂ μ)
    (hle : ∀ᵐ ω ∂μ, g₁ ω ≤ g₂ ω) :
    ⨍ ω, g₁ ω ∂μ ≤ ⨍ ω, g₂ ω ∂μ := by
  simp only [average_eq']
  exact integral_mono_ae hg₁.to_average hg₂.to_average
    (hle.filter_mono (Measure.ae_smul_measure_le _))

private lemma le_M_of_ae_mem_Icc (hμ : μ Set.univ ≠ 0) {f : Ω → ℝ} {m M : ℝ}
    (hf : ∀ᵐ ω ∂μ, f ω ∈ Set.Icc m M) : m ≤ M := by
  have hnb : (ae μ).NeBot := ae_neBot_of_measure_univ_ne_zero hμ
  obtain ⟨ω, hω⟩ := hf.exists
  exact hω.1.trans hω.2

/-- If `f` is a.e. strongly measurable on a finite measure space and takes values a.e. in
`[m, M]` with `0 < m`, then `ω ↦ (f ω) ^ α` is integrable for every `α : ℝ`. -/
theorem integrable_rpow_of_ae_mem_Icc [IsFiniteMeasure μ] {f : Ω → ℝ} {m M : ℝ}
    (hm : 0 < m) (hfm : AEStronglyMeasurable f μ) (hf : ∀ᵐ ω ∂μ, f ω ∈ Set.Icc m M) (α : ℝ) :
    Integrable (fun ω ↦ (f ω) ^ α) μ := by
  refine Integrable.of_mem_Icc (min (m ^ α) (M ^ α)) (max (m ^ α) (M ^ α))
    (hfm.aemeasurable.pow_const α) ?_
  filter_upwards [hf] with ω hω
  by_cases hα : 0 ≤ α
  · exact ⟨(min_le_left _ _).trans (Real.rpow_le_rpow hm.le hω.1 hα),
      (Real.rpow_le_rpow (hm.le.trans hω.1) hω.2 hα).trans (le_max_right _ _)⟩
  · have hα' : α ≤ 0 := le_of_not_ge hα
    exact ⟨(min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (hm.trans_le hω.1) hω.2 hα'),
      (Real.rpow_le_rpow_of_nonpos hm hω.1 hα').trans (le_max_left _ _)⟩

/-- If `f` is a.e. strongly measurable on a finite measure space and takes values a.e. in
`[m, M]` with `0 < m`, then `ω ↦ Real.log (f ω)` is integrable. -/
theorem integrable_log_of_ae_mem_Icc [IsFiniteMeasure μ] {f : Ω → ℝ} {m M : ℝ}
    (hm : 0 < m) (hfm : AEStronglyMeasurable f μ) (hf : ∀ᵐ ω ∂μ, f ω ∈ Set.Icc m M) :
    Integrable (fun ω ↦ Real.log (f ω)) μ := by
  refine Integrable.of_mem_Icc (Real.log m) (Real.log M) hfm.aemeasurable.log ?_
  filter_upwards [hf] with ω hω
  exact ⟨Real.log_le_log hm hω.1, Real.log_le_log (hm.trans_le hω.1) hω.2⟩

/-- If `f` is a.e. strongly measurable on a finite measure space and takes values a.e. in
`[m, M]` with `0 < m`, then `ω ↦ (f ω) ^ α * Real.log (f ω)` is integrable for every `α : ℝ`. -/
theorem integrable_rpow_mul_log_of_ae_mem_Icc [IsFiniteMeasure μ] {f : Ω → ℝ} {m M : ℝ}
    (hm : 0 < m) (hfm : AEStronglyMeasurable f μ) (hf : ∀ᵐ ω ∂μ, f ω ∈ Set.Icc m M) (α : ℝ) :
    Integrable (fun ω ↦ (f ω) ^ α * Real.log (f ω)) μ := by
  let B : ℝ := max (m ^ α) (M ^ α) * max |Real.log m| |Real.log M|
  refine (integrable_const B).mono'
    ((hfm.aemeasurable.pow_const α).mul hfm.aemeasurable.log).aestronglyMeasurable ?_
  filter_upwards [hf] with ω hω
  have hpos : 0 < f ω := hm.trans_le hω.1
  have hrpow_nn : 0 ≤ (f ω) ^ α := Real.rpow_nonneg hpos.le α
  have hrpow_le : (f ω) ^ α ≤ max (m ^ α) (M ^ α) := by
    by_cases hα : 0 ≤ α
    · exact (Real.rpow_le_rpow hpos.le hω.2 hα).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos hm hω.1 (le_of_not_ge hα)).trans (le_max_left _ _)
  have hlog_abs : |Real.log (f ω)| ≤ max |Real.log m| |Real.log M| := by
    rw [abs_le]
    have h1 : Real.log m ≤ Real.log (f ω) := Real.log_le_log hm hω.1
    have h2 : Real.log (f ω) ≤ Real.log M := Real.log_le_log hpos hω.2
    exact ⟨by linarith [neg_abs_le (Real.log m), le_max_left |Real.log m| |Real.log M|],
      h2.trans ((le_abs_self (Real.log M)).trans (le_max_right _ _))⟩
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hrpow_nn]
  exact mul_le_mul hrpow_le hlog_abs (abs_nonneg _) (le_trans hrpow_nn hrpow_le)

private lemma average_rpow_pos_of_ae_mem_Icc [IsFiniteMeasure μ] (hμ : μ Set.univ ≠ 0)
    {f : Ω → ℝ} {m M : ℝ} (hm : 0 < m) (hfm : AEStronglyMeasurable f μ)
    (hf : ∀ᵐ ω ∂μ, f ω ∈ Set.Icc m M) (α : ℝ) :
    0 < ⨍ ω, (f ω) ^ α ∂μ := by
  have hNe : NeZero μ := neZero_of_measure_univ_ne_zero hμ
  have hM : 0 < M := hm.trans_le (le_M_of_ae_mem_Icc hμ hf)
  set c : ℝ := min (m ^ α) (M ^ α)
  have hc : 0 < c := lt_min (Real.rpow_pos_of_pos hm α) (Real.rpow_pos_of_pos hM α)
  have hle : ∀ᵐ ω ∂μ, c ≤ (f ω) ^ α := by
    filter_upwards [hf] with ω hω
    by_cases hα : 0 ≤ α
    · exact (min_le_left _ _).trans (Real.rpow_le_rpow hm.le hω.1 hα)
    · exact (min_le_right _ _).trans
        (Real.rpow_le_rpow_of_nonpos (hm.trans_le hω.1) hω.2 (le_of_not_ge hα))
  calc
    0 < c := hc
    _ = ⨍ _ω, c ∂μ := (average_const μ c).symm
    _ ≤ ⨍ ω, (f ω) ^ α ∂μ :=
      average_mono_ae (integrable_const c) (integrable_rpow_of_ae_mem_Icc hm hfm hf α) hle

/-- On a nonzero finite measure space, the power mean of a uniformly positively bounded function
is strictly positive for every exponent `α : ℝ`. -/
theorem powerMean_pos [IsFiniteMeasure μ] (hμ : μ Set.univ ≠ 0) (α : ℝ) {f : Ω → ℝ} {m M : ℝ}
    (hm : 0 < m) (hfm : AEStronglyMeasurable f μ) (hf : ∀ᵐ ω ∂μ, f ω ∈ Set.Icc m M) :
    0 < powerMean μ α f := by
  by_cases hα : α = 0
  · subst hα
    rw [powerMean_zero]
    exact Real.exp_pos _
  · rw [powerMean_ne_zero _ hα]
    exact Real.rpow_pos_of_pos (average_rpow_pos_of_ae_mem_Icc hμ hm hfm hf α) _

end IntegrabilityAndPositivity

section CalculusAndContinuity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Differentiation under the integral sign for the `α`-th power average:
`HasDerivAt (fun t ↦ ⨍ ω, (f ω) ^ t ∂μ) (⨍ ω, (f ω) ^ α * Real.log (f ω) ∂μ) α` at every
`α : ℝ`. -/
theorem hasDerivAt_average_rpow [IsFiniteMeasure μ] (hμ : μ Set.univ ≠ 0) {f : Ω → ℝ} {m M : ℝ}
    (hm : 0 < m) (hfm : AEStronglyMeasurable f μ) (hf : ∀ᵐ ω ∂μ, f ω ∈ Set.Icc m M) (α : ℝ) :
    HasDerivAt (fun t ↦ ⨍ ω, (f ω) ^ t ∂μ) (⨍ ω, (f ω) ^ α * Real.log (f ω) ∂μ) α := by
  let ν : Measure Ω := (μ Set.univ)⁻¹ • μ
  have hν_prob : IsProbabilityMeasure ν := isProbabilityMeasure_avg_smul hμ
  have hfm_ν : AEStronglyMeasurable f ν := hfm.smul_measure _
  have hf_ν : ∀ᵐ ω ∂ν, f ω ∈ Set.Icc m M := hf.filter_mono (Measure.ae_smul_measure_le _)
  let L : ℝ := max |Real.log m| |Real.log M|
  let B : ℝ := Real.exp (L * (|α| + 1)) * L
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν)
    (F := fun t ω ↦ (f ω) ^ t) (F' := fun t ω ↦ (f ω) ^ t * Real.log (f ω))
    (bound := fun _ ↦ B) (Metric.ball_mem_nhds α zero_lt_one)
    (Eventually.of_forall fun t ↦ (hfm_ν.aemeasurable.pow_const t).aestronglyMeasurable)
    (integrable_rpow_of_ae_mem_Icc hm hfm hf α).to_average
    ((hfm_ν.aemeasurable.pow_const α).mul hfm_ν.aemeasurable.log).aestronglyMeasurable
    ?_ (integrable_const B) ?_
  · simpa only [average_eq'] using hmain.2
  · filter_upwards [hf_ν] with ω hω t ht
    have hpos : 0 < f ω := hm.trans_le hω.1
    have hlog_le : |Real.log (f ω)| ≤ L := by
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le (Real.log m), le_max_left |Real.log m| |Real.log M|,
          Real.log_le_log hm hω.1],
        (Real.log_le_log hpos hω.2).trans ((le_abs_self _).trans (le_max_right _ _))⟩
    have ht_abs : |t| ≤ |α| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at ht
      linarith [abs_sub_abs_le_abs_sub t α]
    have hexp_arg : Real.log (f ω) * t ≤ L * (|α| + 1) := by
      calc
        Real.log (f ω) * t ≤ |Real.log (f ω) * t| := le_abs_self _
        _ = |Real.log (f ω)| * |t| := abs_mul _ _
        _ ≤ L * (|α| + 1) :=
          mul_le_mul hlog_le ht_abs (abs_nonneg t) (le_trans (abs_nonneg _) hlog_le)
    have hrpow_le : (f ω) ^ t ≤ Real.exp (L * (|α| + 1)) := by
      rw [Real.rpow_def_of_pos hpos]
      exact Real.exp_le_exp.mpr hexp_arg
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hpos.le t)]
    exact mul_le_mul hrpow_le hlog_le (abs_nonneg _) (Real.exp_nonneg _)
  · filter_upwards [hf_ν] with ω hω t _
    exact (Real.hasStrictDerivAt_const_rpow (hm.trans_le hω.1) t).hasDerivAt

/-- Logarithmic convergence to the geometric mean: as `α → 0` (`α ≠ 0`),
`Real.log (powerMean μ α f) → ⨍ ω, Real.log (f ω) ∂μ`. -/
theorem tendsto_log_powerMean_zero [IsFiniteMeasure μ] (hμ : μ Set.univ ≠ 0) {f : Ω → ℝ} {m M : ℝ}
    (hm : 0 < m) (hfm : AEStronglyMeasurable f μ) (hf : ∀ᵐ ω ∂μ, f ω ∈ Set.Icc m M) :
    Tendsto (fun α ↦ Real.log (powerMean μ α f)) (𝓝[≠] 0) (𝓝 (⨍ ω, Real.log (f ω) ∂μ)) := by
  have hNe : NeZero μ := neZero_of_measure_univ_ne_zero hμ
  let g : ℝ → ℝ := fun t ↦ ⨍ ω, (f ω) ^ t ∂μ
  have hg0 : g 0 = 1 := by
    simp only [g, Real.rpow_zero]
    exact average_const μ 1
  have hderiv_g : HasDerivAt g (⨍ ω, Real.log (f ω) ∂μ) 0 := by
    simpa [Real.rpow_zero, one_mul] using hasDerivAt_average_rpow hμ hm hfm hf 0
  have hderiv_log : HasDerivAt (fun t ↦ Real.log (g t)) (⨍ ω, Real.log (f ω) ∂μ) 0 := by
    simpa [hg0, div_one] using hderiv_g.log (by simp [hg0])
  have hslope : Tendsto (fun α ↦ (Real.log (g α) - Real.log (g 0)) / α) (𝓝[≠] 0)
      (𝓝 (⨍ ω, Real.log (f ω) ∂μ)) := by
    simpa [sub_zero, smul_eq_mul, div_eq_inv_mul] using hderiv_log.tendsto_slope_zero
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α hα
  have hα' : α ≠ 0 := hα
  have hg_pos : 0 < g α := average_rpow_pos_of_ae_mem_Icc hμ hm hfm hf α
  rw [powerMean_ne_zero _ hα', Real.log_rpow hg_pos, hg0, Real.log_one, sub_zero,
    one_div, div_eq_inv_mul]

/-- Convergence of the integral power mean to the geometric mean as `α → 0`. -/
theorem tendsto_powerMean_zero [IsFiniteMeasure μ] (hμ : μ Set.univ ≠ 0) {f : Ω → ℝ} {m M : ℝ}
    (hm : 0 < m) (hfm : AEStronglyMeasurable f μ) (hf : ∀ᵐ ω ∂μ, f ω ∈ Set.Icc m M) :
    Tendsto (fun α ↦ powerMean μ α f) (𝓝 0) (𝓝 (powerMean μ 0 f)) := by
  have h_exp : Tendsto (fun α ↦ Real.exp (Real.log (powerMean μ α f))) (𝓝[≠] 0)
      (𝓝 (Real.exp (⨍ ω, Real.log (f ω) ∂μ))) :=
    (Real.continuous_exp.tendsto _).comp (tendsto_log_powerMean_zero hμ hm hfm hf)
  have h_ne : Tendsto (fun α ↦ powerMean μ α f) (𝓝[≠] 0) (𝓝 (powerMean μ 0 f)) := by
    rw [powerMean_zero]
    refine h_exp.congr fun α ↦ ?_
    exact Real.exp_log (powerMean_pos hμ α hm hfm hf)
  rw [← pure_sup_nhdsNE 0]
  exact tendsto_sup.mpr ⟨tendsto_pure_nhds _ _, h_ne⟩

/-- Global continuity of `α ↦ MeasureTheory.powerMean μ α f` on `ℝ`. -/
theorem continuous_powerMean [IsFiniteMeasure μ] (hμ : μ Set.univ ≠ 0) {f : Ω → ℝ} {m M : ℝ}
    (hm : 0 < m) (hfm : AEStronglyMeasurable f μ) (hf : ∀ᵐ ω ∂μ, f ω ∈ Set.Icc m M) :
    Continuous (fun α ↦ powerMean μ α f) := by
  rw [continuous_iff_continuousAt]
  intro α₀
  by_cases hα₀ : α₀ = 0
  · subst hα₀
    exact tendsto_powerMean_zero hμ hm hfm hf
  · have hg_cont : ContinuousAt (fun t ↦ ⨍ ω, (f ω) ^ t ∂μ) α₀ :=
      (hasDerivAt_average_rpow hμ hm hfm hf α₀).continuousAt
    have hg_pos : 0 < ⨍ ω, (f ω) ^ α₀ ∂μ := average_rpow_pos_of_ae_mem_Icc hμ hm hfm hf α₀
    have hinv_cont : ContinuousAt (fun t : ℝ ↦ 1 / t) α₀ :=
      continuousAt_const.div continuousAt_id hα₀
    have hrpow_cont : ContinuousAt (fun t ↦ (⨍ ω, (f ω) ^ t ∂μ) ^ (1 / t)) α₀ :=
      hg_cont.rpow hinv_cont (Or.inl hg_pos.ne')
    refine hrpow_cont.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hα₀] with t ht
    exact (powerMean_ne_zero _ ht f).symm

/-- Exact derivative of `t ↦ Real.log (MeasureTheory.powerMean μ t f)` at `α ≠ 0` in difference
form. -/
theorem hasDerivAt_log_powerMean [IsFiniteMeasure μ] (hμ : μ Set.univ ≠ 0) {f : Ω → ℝ} {m M : ℝ}
    (hm : 0 < m) (hfm : AEStronglyMeasurable f μ) (hf : ∀ᵐ ω ∂μ, f ω ∈ Set.Icc m M)
    {α : ℝ} (hα : α ≠ 0) :
    HasDerivAt (fun t ↦ Real.log (powerMean μ t f))
      ((1 / α ^ 2) * (⨍ ω, (f ω) ^ α *
        (Real.log ((f ω) ^ α) - Real.log (⨍ ω', (f ω') ^ α ∂μ)) ∂μ) /
        (⨍ ω, (f ω) ^ α ∂μ)) α := by
  let g : ℝ → ℝ := fun t ↦ ⨍ ω, (f ω) ^ t ∂μ
  let g' : ℝ := ⨍ ω, (f ω) ^ α * Real.log (f ω) ∂μ
  have hg_pos : 0 < g α := average_rpow_pos_of_ae_mem_Icc hμ hm hfm hf α
  have hg_deriv : HasDerivAt g g' α := hasDerivAt_average_rpow hμ hm hfm hf α
  have hlog_g : HasDerivAt (fun t ↦ Real.log (g t)) (g' / g α) α := hg_deriv.log hg_pos.ne'
  have hinv : HasDerivAt (fun t : ℝ ↦ 1 / t) (-1 / α ^ 2) α := by
    simpa only [one_div, neg_div] using hasDerivAt_inv hα
  have hprod : HasDerivAt (fun t ↦ (1 / t) * Real.log (g t))
      ((-1 / α ^ 2) * Real.log (g α) + (1 / α) * (g' / g α)) α :=
    hinv.mul hlog_g
  have hcongr : (fun t ↦ Real.log (powerMean μ t f)) =ᶠ[𝓝 α]
      (fun t ↦ (1 / t) * Real.log (g t)) := by
    filter_upwards [isOpen_ne.mem_nhds hα] with t ht
    rw [powerMean_ne_zero _ ht, Real.log_rpow (average_rpow_pos_of_ae_mem_Icc hμ hm hfm hf t)]
  refine (hprod.congr_of_eventuallyEq hcongr).congr_deriv ?_
  have hint1 : Integrable (fun ω ↦ (f ω) ^ α * Real.log ((f ω) ^ α)) μ := by
    have heq : (fun ω ↦ (f ω) ^ α * Real.log ((f ω) ^ α)) =ᵐ[μ]
        (fun ω ↦ α * ((f ω) ^ α * Real.log (f ω))) := by
      filter_upwards [hf] with ω hω
      rw [Real.log_rpow (hm.trans_le hω.1)]
      ring
    exact ((integrable_rpow_mul_log_of_ae_mem_Icc hm hfm hf α).const_mul α).congr heq.symm
  have hint2 : Integrable (fun ω ↦ (f ω) ^ α * Real.log (g α)) μ :=
    (integrable_rpow_of_ae_mem_Icc hm hfm hf α).mul_const _
  have hnum : ⨍ ω, (f ω) ^ α * (Real.log ((f ω) ^ α) - Real.log (g α)) ∂μ =
      α * g' - g α * Real.log (g α) := by
    have hsplit : (fun ω ↦ (f ω) ^ α * (Real.log ((f ω) ^ α) - Real.log (g α))) =
        (fun ω ↦ (f ω) ^ α * Real.log ((f ω) ^ α) - (f ω) ^ α * Real.log (g α)) := by
      ext ω; ring
    have havg1 : ⨍ ω, (f ω) ^ α * Real.log ((f ω) ^ α) ∂μ = α * g' := by
      have heq : (fun ω ↦ (f ω) ^ α * Real.log ((f ω) ^ α)) =ᵐ[μ]
          (fun ω ↦ α * ((f ω) ^ α * Real.log (f ω))) := by
        filter_upwards [hf] with ω hω
        rw [Real.log_rpow (hm.trans_le hω.1)]
        ring
      rw [average_congr heq, average_const_mul]
    have havg2 : ⨍ ω, (f ω) ^ α * Real.log (g α) ∂μ = g α * Real.log (g α) :=
      average_mul_const _ _ _
    rw [hsplit, average_fun_sub hint1 hint2, havg1, havg2]
  dsimp only [g] at hnum hg_pos ⊢
  rw [hnum]
  field_simp [hα, hg_pos.ne']
  ring

/-- Exact derivative of `t ↦ Real.log (MeasureTheory.powerMean μ t f)` at `α ≠ 0` in quotient
form. -/
theorem hasDerivAt_log_powerMean_div [IsFiniteMeasure μ] (hμ : μ Set.univ ≠ 0) {f : Ω → ℝ}
    {m M : ℝ} (hm : 0 < m) (hfm : AEStronglyMeasurable f μ) (hf : ∀ᵐ ω ∂μ, f ω ∈ Set.Icc m M)
    {α : ℝ} (hα : α ≠ 0) :
    HasDerivAt (fun t ↦ Real.log (powerMean μ t f))
      ((1 / α ^ 2) * (⨍ ω, (f ω) ^ α *
        Real.log ((f ω) ^ α / ⨍ ω', (f ω') ^ α ∂μ) ∂μ) /
        (⨍ ω, (f ω) ^ α ∂μ)) α := by
  have hg_pos : 0 < ⨍ ω', (f ω') ^ α ∂μ := average_rpow_pos_of_ae_mem_Icc hμ hm hfm hf α
  have hcongr : ⨍ ω, (f ω) ^ α * Real.log ((f ω) ^ α / ⨍ ω', (f ω') ^ α ∂μ) ∂μ =
      ⨍ ω, (f ω) ^ α * (Real.log ((f ω) ^ α) - Real.log (⨍ ω', (f ω') ^ α ∂μ)) ∂μ := by
    refine average_congr ?_
    filter_upwards [hf] with ω hω
    have hpow_pos : 0 < (f ω) ^ α := Real.rpow_pos_of_pos (hm.trans_le hω.1) α
    rw [Real.log_div hpow_pos.ne' hg_pos.ne']
  rw [hcongr]
  exact hasDerivAt_log_powerMean hμ hm hfm hf hα

end CalculusAndContinuity

section Monotonicity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma log_powerMean_deriv_nonneg [IsFiniteMeasure μ] (hμ : μ Set.univ ≠ 0) {f : Ω → ℝ}
    {m M : ℝ} (hm : 0 < m) (hfm : AEStronglyMeasurable f μ) (hf : ∀ᵐ ω ∂μ, f ω ∈ Set.Icc m M)
    (α : ℝ) :
    0 ≤ (1 / α ^ 2) * (⨍ ω, (f ω) ^ α *
      Real.log ((f ω) ^ α / ⨍ ω', (f ω') ^ α ∂μ) ∂μ) / (⨍ ω, (f ω) ^ α ∂μ) := by
  have hNe : NeZero μ := neZero_of_measure_univ_ne_zero hμ
  let gα : ℝ := ⨍ ω', (f ω') ^ α ∂μ
  have hg_pos : 0 < gα := average_rpow_pos_of_ae_mem_Icc hμ hm hfm hf α
  have hint_u : Integrable (fun ω ↦ (f ω) ^ α) μ := integrable_rpow_of_ae_mem_Icc hm hfm hf α
  have hint_log : Integrable (fun ω ↦ (f ω) ^ α * Real.log ((f ω) ^ α / gα)) μ := by
    have heq : (fun ω ↦ (f ω) ^ α * Real.log ((f ω) ^ α / gα)) =ᵐ[μ]
        (fun ω ↦ α * ((f ω) ^ α * Real.log (f ω)) - (f ω) ^ α * Real.log gα) := by
      filter_upwards [hf] with ω hω
      have hpos : 0 < f ω := hm.trans_le hω.1
      rw [Real.log_div (Real.rpow_pos_of_pos hpos α).ne' hg_pos.ne', Real.log_rpow hpos]
      ring
    exact (((integrable_rpow_mul_log_of_ae_mem_Icc hm hfm hf α).const_mul α).sub
      (hint_u.mul_const _)).congr heq.symm
  have hle : ∀ᵐ ω ∂μ, (f ω) ^ α - gα ≤ (f ω) ^ α * Real.log ((f ω) ^ α / gα) := by
    filter_upwards [hf] with ω hω
    have hpow_pos : 0 < (f ω) ^ α := Real.rpow_pos_of_pos (hm.trans_le hω.1) α
    have hr_pos : 0 < (f ω) ^ α / gα := div_pos hpow_pos hg_pos
    have hlog := Real.one_sub_inv_le_log_of_pos hr_pos
    have hmul := mul_le_mul_of_nonneg_left hlog hpow_pos.le
    have hident : (f ω) ^ α * (1 - ((f ω) ^ α / gα)⁻¹) = (f ω) ^ α - gα := by
      field_simp [hpow_pos.ne', hg_pos.ne']
    linarith
  have havg_sub : ⨍ ω, ((f ω) ^ α - gα) ∂μ = 0 := by
    rw [average_fun_sub hint_u (integrable_const gα), average_const]
    exact sub_self gα
  have havg_nonneg : 0 ≤ ⨍ ω, (f ω) ^ α * Real.log ((f ω) ^ α / gα) ∂μ := by
    rw [← havg_sub]
    exact average_mono_ae (hint_u.sub (integrable_const gα)) hint_log hle
  exact div_nonneg (mul_nonneg (one_div_nonneg.mpr (sq_nonneg α)) havg_nonneg) hg_pos.le

private lemma log_powerMean_deriv_pos_of_not_ae_const [IsFiniteMeasure μ] (hμ : μ Set.univ ≠ 0)
    {f : Ω → ℝ} {m M : ℝ} (hm : 0 < m) (hfm : AEStronglyMeasurable f μ)
    (hf : ∀ᵐ ω ∂μ, f ω ∈ Set.Icc m M) (hnc : ¬ ∃ c : ℝ, f =ᵐ[μ] fun _ ↦ c)
    {α : ℝ} (hα : α ≠ 0) :
    0 < (1 / α ^ 2) * (⨍ ω, (f ω) ^ α *
      Real.log ((f ω) ^ α / ⨍ ω', (f ω') ^ α ∂μ) ∂μ) / (⨍ ω, (f ω) ^ α ∂μ) := by
  have hNe : NeZero μ := neZero_of_measure_univ_ne_zero hμ
  let gα : ℝ := ⨍ ω', (f ω') ^ α ∂μ
  have hg_pos : 0 < gα := average_rpow_pos_of_ae_mem_Icc hμ hm hfm hf α
  have hint_u : Integrable (fun ω ↦ (f ω) ^ α) μ := integrable_rpow_of_ae_mem_Icc hm hfm hf α
  have hint_log : Integrable (fun ω ↦ (f ω) ^ α * Real.log ((f ω) ^ α / gα)) μ := by
    have heq : (fun ω ↦ (f ω) ^ α * Real.log ((f ω) ^ α / gα)) =ᵐ[μ]
        (fun ω ↦ α * ((f ω) ^ α * Real.log (f ω)) - (f ω) ^ α * Real.log gα) := by
      filter_upwards [hf] with ω hω
      have hpos : 0 < f ω := hm.trans_le hω.1
      rw [Real.log_div (Real.rpow_pos_of_pos hpos α).ne' hg_pos.ne', Real.log_rpow hpos]
      ring
    exact (((integrable_rpow_mul_log_of_ae_mem_Icc hm hfm hf α).const_mul α).sub
      (hint_u.mul_const _)).congr heq.symm
  let diff : Ω → ℝ := fun ω ↦ (f ω) ^ α * Real.log ((f ω) ^ α / gα) - ((f ω) ^ α - gα)
  have hdiff_nn : ∀ᵐ ω ∂μ, 0 ≤ diff ω := by
    filter_upwards [hf] with ω hω
    have hpow_pos : 0 < (f ω) ^ α := Real.rpow_pos_of_pos (hm.trans_le hω.1) α
    have hr_pos : 0 < (f ω) ^ α / gα := div_pos hpow_pos hg_pos
    have hmul := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hr_pos) hpow_pos.le
    have hident : (f ω) ^ α * (1 - ((f ω) ^ α / gα)⁻¹) = (f ω) ^ α - gα := by
      field_simp [hpow_pos.ne', hg_pos.ne']
    linarith [show diff ω = (f ω) ^ α * Real.log ((f ω) ^ α / gα) - ((f ω) ^ α - gα) from rfl]
  have hint_diff : Integrable diff μ := hint_log.sub (hint_u.sub (integrable_const gα))
  have hdiff_avg_nn : 0 ≤ ⨍ ω, diff ω ∂μ := average_nonneg_of_ae hdiff_nn
  have hdiff_avg_ne : ⨍ ω, diff ω ∂μ ≠ 0 := by
    intro h0
    rw [average_eq'] at h0
    have h_ae_zero : diff =ᵐ[(μ Set.univ)⁻¹ • μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (hdiff_nn.filter_mono (Measure.ae_smul_measure_le _)) hint_diff.to_average).1 h0
    rw [ae_avg_smul_eq] at h_ae_zero
    refine hnc ⟨gα ^ (1 / α), ?_⟩
    filter_upwards [hf, h_ae_zero] with ω hω hdiff0
    have hpos : 0 < f ω := hm.trans_le hω.1
    have hpow_pos : 0 < (f ω) ^ α := Real.rpow_pos_of_pos hpos α
    have hr_pos : 0 < (f ω) ^ α / gα := div_pos hpow_pos hg_pos
    have hpow_eq : (f ω) ^ α = gα := by
      by_contra hne
      have hr_ne : (f ω) ^ α / gα ≠ 1 := fun h1 ↦ hne ((div_eq_one_iff_eq hg_pos.ne').1 h1)
      have hlt := Real.log_lt_sub_one_of_pos (inv_pos.mpr hr_pos)
        (fun h1 ↦ hr_ne (inv_injective (by simpa using h1)))
      rw [Real.log_inv] at hlt
      have hlt' : 1 - ((f ω) ^ α / gα)⁻¹ < Real.log ((f ω) ^ α / gα) := by linarith
      have hmul := mul_lt_mul_of_pos_left hlt' hpow_pos
      have hident : (f ω) ^ α * (1 - ((f ω) ^ α / gα)⁻¹) = (f ω) ^ α - gα := by
        field_simp [hpow_pos.ne', hg_pos.ne']
      linarith [show diff ω = 0 from hdiff0]
    calc
      f ω = ((f ω) ^ α) ^ (1 / α) := by
        rw [← Real.rpow_mul hpos.le, mul_one_div_cancel hα, Real.rpow_one]
      _ = gα ^ (1 / α) := by rw [hpow_eq]
  have hdiff_avg_pos : 0 < ⨍ ω, diff ω ∂μ := lt_of_le_of_ne hdiff_avg_nn (Ne.symm hdiff_avg_ne)
  have havg_eq : ⨍ ω, diff ω ∂μ = ⨍ ω, (f ω) ^ α * Real.log ((f ω) ^ α / gα) ∂μ := by
    have hsplit : ⨍ ω, diff ω ∂μ =
        (⨍ ω, (f ω) ^ α * Real.log ((f ω) ^ α / gα) ∂μ) - ⨍ ω, ((f ω) ^ α - gα) ∂μ :=
      average_fun_sub hint_log (hint_u.sub (integrable_const gα))
    have hsub : ⨍ ω, ((f ω) ^ α - gα) ∂μ = 0 := by
      rw [average_fun_sub hint_u (integrable_const gα), average_const, sub_self]
    rw [hsplit, hsub, sub_zero]
  have hnum_pos : 0 < ⨍ ω, (f ω) ^ α * Real.log ((f ω) ^ α / gα) ∂μ := havg_eq ▸ hdiff_avg_pos
  exact div_pos (mul_pos (one_div_pos.mpr (sq_pos_iff.mpr hα)) hnum_pos) hg_pos

/-- **Monotonicity of integral power means** across all `α ∈ ℝ`: if `0 < m ≤ f ≤ M` a.e. on a
nonzero finite measure space, then `α ↦ MeasureTheory.powerMean μ α f` is monotone on `ℝ`. -/
theorem monotone_powerMean [IsFiniteMeasure μ] (hμ : μ Set.univ ≠ 0) {f : Ω → ℝ} {m M : ℝ}
    (hm : 0 < m) (hfm : AEStronglyMeasurable f μ) (hf : ∀ᵐ ω ∂μ, f ω ∈ Set.Icc m M) :
    Monotone (fun α ↦ powerMean μ α f) := by
  let L : ℝ → ℝ := fun α ↦ Real.log (powerMean μ α f)
  have hL_cont : Continuous L :=
    (continuous_powerMean hμ hm hfm hf).log fun α ↦ (powerMean_pos hμ α hm hfm hf).ne'
  have hL_pos : MonotoneOn L (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hL_cont.continuousOn
      (fun α hα ↦ ?_) (fun α hα ↦ ?_)
    · rw [interior_Ici] at hα
      exact (hasDerivAt_log_powerMean_div hμ hm hfm hf
        hα.ne').differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at hα
      rw [(hasDerivAt_log_powerMean_div hμ hm hfm hf hα.ne').deriv]
      exact log_powerMean_deriv_nonneg hμ hm hfm hf α
  have hL_neg : MonotoneOn L (Set.Iic 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic 0) hL_cont.continuousOn
      (fun α hα ↦ ?_) (fun α hα ↦ ?_)
    · rw [interior_Iic] at hα
      exact (hasDerivAt_log_powerMean_div hμ hm hfm hf
        hα.ne).differentiableAt.differentiableWithinAt
    · rw [interior_Iic] at hα
      rw [(hasDerivAt_log_powerMean_div hμ hm hfm hf hα.ne).deriv]
      exact log_powerMean_deriv_nonneg hμ hm hfm hf α
  intro α₁ α₂ hα
  have hL_le : L α₁ ≤ L α₂ := by
    rcases le_total α₂ 0 with h2 | h2
    · exact hL_neg (show α₁ ≤ 0 from hα.trans h2) h2 hα
    · rcases le_total 0 α₁ with h1 | h1
      · exact hL_pos h1 h2 hα
      · exact (hL_neg h1 le_rfl h1).trans (hL_pos le_rfl h2 h2)
  simpa [L, Real.exp_log (powerMean_pos hμ _ hm hfm hf)] using Real.exp_le_exp.mpr hL_le

/-- **Strict monotonicity characterization**: under uniform positive bounds `0 < m ≤ f ≤ M` a.e.
on a nonzero finite measure space, `α ↦ MeasureTheory.powerMean μ α f` is strictly monotone on
`ℝ` if and only if `f` is not almost everywhere constant. -/
theorem strictMono_powerMean_iff [IsFiniteMeasure μ] (hμ : μ Set.univ ≠ 0) {f : Ω → ℝ} {m M : ℝ}
    (hm : 0 < m) (hfm : AEStronglyMeasurable f μ) (hf : ∀ᵐ ω ∂μ, f ω ∈ Set.Icc m M) :
    StrictMono (fun α ↦ powerMean μ α f) ↔ ¬ (∃ c : ℝ, f =ᵐ[μ] fun _ ↦ c) := by
  constructor
  · intro hstrict ⟨c, hfc⟩
    have hnb : (ae μ).NeBot := ae_neBot_of_measure_univ_ne_zero hμ
    obtain ⟨ω, hω, hωc⟩ := (hf.and hfc).exists
    have hc_pos : 0 < c := by
      have : f ω = c := hωc
      linarith [hω.1]
    have h01 : powerMean μ 0 f < powerMean μ 1 f := hstrict zero_lt_one
    rw [powerMean_congr_ae 0 hfc, powerMean_congr_ae 1 hfc,
      powerMean_const hμ 0 hc_pos, powerMean_const hμ 1 hc_pos] at h01
    exact lt_irrefl c h01
  · intro hnc
    let L : ℝ → ℝ := fun α ↦ Real.log (powerMean μ α f)
    have hL_cont : Continuous L :=
      (continuous_powerMean hμ hm hfm hf).log fun α ↦ (powerMean_pos hμ α hm hfm hf).ne'
    have hL_pos : StrictMonoOn L (Set.Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0) hL_cont.continuousOn fun α hα ↦ ?_
      rw [interior_Ici] at hα
      rw [(hasDerivAt_log_powerMean_div hμ hm hfm hf hα.ne').deriv]
      exact log_powerMean_deriv_pos_of_not_ae_const hμ hm hfm hf hnc hα.ne'
    have hL_neg : StrictMonoOn L (Set.Iic 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Iic 0) hL_cont.continuousOn fun α hα ↦ ?_
      rw [interior_Iic] at hα
      rw [(hasDerivAt_log_powerMean_div hμ hm hfm hf hα.ne).deriv]
      exact log_powerMean_deriv_pos_of_not_ae_const hμ hm hfm hf hnc hα.ne
    intro α₁ α₂ hα
    have hL_lt : L α₁ < L α₂ := by
      rcases le_total α₂ 0 with h2 | h2
      · exact hL_neg (show α₁ ≤ 0 from hα.le.trans h2) h2 hα
      · rcases le_total 0 α₁ with h1 | h1
        · exact hL_pos h1 h2 hα
        · rcases eq_or_lt_of_le h1 with rfl | h1'
          · exact hL_pos le_rfl h2 hα
          · rcases eq_or_lt_of_le h2 with rfl | h2'
            · exact hL_neg h1 le_rfl hα
            · exact (hL_neg h1 le_rfl h1').trans (hL_pos le_rfl h2 h2')
    simpa [L, Real.exp_log (powerMean_pos hμ _ hm hfm hf)] using Real.exp_lt_exp.mpr hL_lt

end Monotonicity

section EssentialBoundsAndLimits

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma essInf_pos_of_ae_mem_Icc (hμ : μ Set.univ ≠ 0) {f : Ω → ℝ} {m M : ℝ}
    (hm : 0 < m) (hf : ∀ᵐ ω ∂μ, f ω ∈ Set.Icc m M) :
    0 < essInf f μ := by
  have hnb : (ae μ).NeBot := ae_neBot_of_measure_univ_ne_zero hμ
  have hcob : IsCoboundedUnder (· ≥ ·) (ae μ) f :=
    Filter.isCoboundedUnder_ge_of_eventually_le _ (hf.mono fun _ hx ↦ hx.2)
  exact hm.trans_le (le_essInf_of_ae_le m (hf.mono fun _ hx ↦ hx.1) hcob)

private lemma ae_essInf_le_of_mem_Icc {f : Ω → ℝ} {m M : ℝ}
    (hf : ∀ᵐ ω ∂μ, f ω ∈ Set.Icc m M) :
    ∀ᵐ ω ∂μ, essInf f μ ≤ f ω :=
  ae_essInf_le (Filter.isBoundedUnder_of_eventually_ge (hf.mono fun _ hx ↦ hx.1))

private lemma ae_le_essSup_of_mem_Icc {f : Ω → ℝ} {m M : ℝ}
    (hf : ∀ᵐ ω ∂μ, f ω ∈ Set.Icc m M) :
    ∀ᵐ ω ∂μ, f ω ≤ essSup f μ :=
  ae_le_essSup (Filter.isBoundedUnder_of_eventually_le (hf.mono fun _ hx ↦ hx.2))

private lemma essInf_le_essSup_of_mem_Icc (hμ : μ Set.univ ≠ 0) {f : Ω → ℝ} {m M : ℝ}
    (hf : ∀ᵐ ω ∂μ, f ω ∈ Set.Icc m M) :
    essInf f μ ≤ essSup f μ := by
  have hnb : (ae μ).NeBot := ae_neBot_of_measure_univ_ne_zero hμ
  exact Filter.liminf_le_limsup
    (Filter.isBoundedUnder_of_eventually_le (hf.mono fun _ hx ↦ hx.2))
    (Filter.isBoundedUnder_of_eventually_ge (hf.mono fun _ hx ↦ hx.1))

/-- Essential-infimum lower bound: `essInf f μ ≤ MeasureTheory.powerMean μ α f` for all `α : ℝ`.
-/
theorem essInf_le_powerMean [IsFiniteMeasure μ] (hμ : μ Set.univ ≠ 0) (α : ℝ) {f : Ω → ℝ}
    {m M : ℝ} (hm : 0 < m) (hfm : AEStronglyMeasurable f μ) (hf : ∀ᵐ ω ∂μ, f ω ∈ Set.Icc m M) :
    essInf f μ ≤ powerMean μ α f := by
  have hNe : NeZero μ := neZero_of_measure_univ_ne_zero hμ
  have hinf_pos : 0 < essInf f μ := essInf_pos_of_ae_mem_Icc hμ hm hf
  have hae : ∀ᵐ ω ∂μ, essInf f μ ≤ f ω := ae_essInf_le_of_mem_Icc hf
  by_cases hα : α = 0
  · subst hα
    rw [powerMean_zero, ← Real.exp_log hinf_pos]
    apply Real.exp_le_exp.mpr
    rw [← average_const μ (Real.log (essInf f μ))]
    exact average_mono_ae (integrable_const _) (integrable_log_of_ae_mem_Icc hm hfm hf)
      (hae.mono fun ω hω ↦ Real.log_le_log hinf_pos hω)
  · rw [powerMean_ne_zero _ hα]
    have havg_pos : 0 < ⨍ ω, (f ω) ^ α ∂μ := average_rpow_pos_of_ae_mem_Icc hμ hm hfm hf α
    rcases lt_or_gt_of_ne hα with hα_neg | hα_pos
    · rw [one_div, Real.le_rpow_inv_iff_of_neg hinf_pos havg_pos hα_neg,
        ← average_const μ ((essInf f μ) ^ α)]
      exact average_mono_ae (integrable_rpow_of_ae_mem_Icc hm hfm hf α) (integrable_const _)
        (hae.mono fun ω hω ↦ Real.rpow_le_rpow_of_nonpos hinf_pos hω hα_neg.le)
    · rw [one_div, Real.le_rpow_inv_iff_of_pos hinf_pos.le havg_pos.le hα_pos,
        ← average_const μ ((essInf f μ) ^ α)]
      exact average_mono_ae (integrable_const _) (integrable_rpow_of_ae_mem_Icc hm hfm hf α)
        (hae.mono fun ω hω ↦ Real.rpow_le_rpow hinf_pos.le hω hα_pos.le)

/-- Essential-supremum upper bound: `MeasureTheory.powerMean μ α f ≤ essSup f μ` for all `α : ℝ`.
-/
theorem powerMean_le_essSup [IsFiniteMeasure μ] (hμ : μ Set.univ ≠ 0) (α : ℝ) {f : Ω → ℝ}
    {m M : ℝ} (hm : 0 < m) (hfm : AEStronglyMeasurable f μ) (hf : ∀ᵐ ω ∂μ, f ω ∈ Set.Icc m M) :
    powerMean μ α f ≤ essSup f μ := by
  have hNe : NeZero μ := neZero_of_measure_univ_ne_zero hμ
  have hsup_pos : 0 < essSup f μ :=
    (essInf_pos_of_ae_mem_Icc hμ hm hf).trans_le (essInf_le_essSup_of_mem_Icc hμ hf)
  have hae : ∀ᵐ ω ∂μ, f ω ≤ essSup f μ := ae_le_essSup_of_mem_Icc hf
  by_cases hα : α = 0
  · subst hα
    rw [powerMean_zero, ← Real.exp_log hsup_pos]
    apply Real.exp_le_exp.mpr
    rw [← average_const μ (Real.log (essSup f μ))]
    exact average_mono_ae (integrable_log_of_ae_mem_Icc hm hfm hf) (integrable_const _)
      ((hf.and hae).mono fun ω ⟨hω, hωs⟩ ↦ Real.log_le_log (hm.trans_le hω.1) hωs)
  · rw [powerMean_ne_zero _ hα]
    have havg_pos : 0 < ⨍ ω, (f ω) ^ α ∂μ := average_rpow_pos_of_ae_mem_Icc hμ hm hfm hf α
    rcases lt_or_gt_of_ne hα with hα_neg | hα_pos
    · rw [one_div, Real.rpow_inv_le_iff_of_neg havg_pos hsup_pos hα_neg,
        ← average_const μ ((essSup f μ) ^ α)]
      exact average_mono_ae (integrable_const _) (integrable_rpow_of_ae_mem_Icc hm hfm hf α)
        ((hf.and hae).mono fun ω ⟨hω, hωs⟩ ↦
          Real.rpow_le_rpow_of_nonpos (hm.trans_le hω.1) hωs hα_neg.le)
    · rw [one_div, Real.rpow_inv_le_iff_of_pos havg_pos.le hsup_pos.le hα_pos,
        ← average_const μ ((essSup f μ) ^ α)]
      exact average_mono_ae (integrable_rpow_of_ae_mem_Icc hm hfm hf α) (integrable_const _)
        ((hf.and hae).mono fun ω ⟨hω, hωs⟩ ↦
          Real.rpow_le_rpow (hm.le.trans hω.1) hωs hα_pos.le)

/-- Upper endpoint limit: as `α → +∞`, `MeasureTheory.powerMean μ α f → essSup f μ`. -/
theorem tendsto_powerMean_atTop [IsFiniteMeasure μ] (hμ : μ Set.univ ≠ 0) {f : Ω → ℝ} {m M : ℝ}
    (hm : 0 < m) (hfm : AEStronglyMeasurable f μ) (hf : ∀ᵐ ω ∂μ, f ω ∈ Set.Icc m M) :
    Tendsto (fun α ↦ powerMean μ α f) atTop (𝓝 (essSup f μ)) := by
  let S : ℝ := essSup f μ
  have hS_pos : 0 < S :=
    (essInf_pos_of_ae_mem_Icc hμ hm hf).trans_le (essInf_le_essSup_of_mem_Icc hμ hf)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let b : ℝ := max (S - ε / 2) (S / 2)
  have hb_pos : 0 < b := lt_max_of_lt_right (half_pos hS_pos)
  have hb_lt : b < S := max_lt (by linarith) (half_lt_self hS_pos)
  obtain ⟨d, hbd, hdS⟩ := exists_between hb_lt
  have hd_pos : 0 < d := hb_pos.trans hbd
  let g : Ω → ℝ := hfm.mk f
  have hfg : f =ᵐ[μ] g := hfm.ae_eq_mk
  have hg_meas : Measurable g := hfm.stronglyMeasurable_mk.measurable
  have hSg : essSup g μ = S := essSup_congr_ae hfg.symm
  let E : Set Ω := {ω | d < g ω}
  have hE_meas : MeasurableSet E := measurableSet_lt measurable_const hg_meas
  have hE_ne : μ E ≠ 0 := by
    intro h0
    have hnb : (ae μ).NeBot := ae_neBot_of_measure_univ_ne_zero hμ
    have hae_le : ∀ᵐ ω ∂μ, g ω ≤ d := by
      rw [ae_iff]
      simpa [E, not_le] using h0
    exact hdS.not_ge (hSg ▸ essSup_le_of_ae_le d hae_le
      (Filter.isCoboundedUnder_le_of_eventually_le _
        ((hf.and hfg).mono fun ω ⟨hω, hfgω⟩ ↦ hfgω ▸ hω.1)))
  let ν : Measure Ω := (μ Set.univ)⁻¹ • μ
  have hν_prob : IsProbabilityMeasure ν := isProbabilityMeasure_avg_smul hμ
  have hp_pos : 0 < (ν E).toReal := by
    refine ENNReal.toReal_pos ?_ (measure_ne_top ν E)
    simp only [ν, smul_apply, smul_eq_mul, Ne, mul_eq_zero, ENNReal.inv_eq_zero]
    exact not_or.mpr ⟨measure_ne_top μ _, hE_ne⟩
  have hlim_p : Tendsto (fun α : ℝ ↦ (ν E).toReal ^ (1 / α) * d) atTop (𝓝 (1 * d)) := by
    have ht1 : Tendsto (fun α : ℝ ↦ (1 : ℝ) / α) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have ht2 : Tendsto (fun α : ℝ ↦ (ν E).toReal ^ (1 / α)) atTop (𝓝 ((ν E).toReal ^ (0 : ℝ))) :=
      (Real.continuous_const_rpow hp_pos.ne').tendsto 0 |>.comp ht1
    rw [Real.rpow_zero] at ht2
    exact ht2.mul_const d
  rw [one_mul] at hlim_p
  obtain ⟨A, hA⟩ := eventually_atTop.mp (hlim_p.eventually (le_mem_nhds hbd))
  refine ⟨max A 1, fun α hα ↦ ?_⟩
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one ((le_max_right A 1).trans hα)
  have h_lower_p : b ≤ (ν E).toReal ^ (1 / α) * d := hA α ((le_max_left A 1).trans hα)
  have hind_le : ∀ᵐ ω ∂ν, E.indicator (fun _ ↦ d ^ α) ω ≤ (g ω) ^ α := by
    filter_upwards [(hf.and hfg).filter_mono (Measure.ae_smul_measure_le _)] with ω ⟨hω, hfgω⟩
    have hg_pos : 0 < g ω := hfgω ▸ hm.trans_le hω.1
    by_cases hωE : ω ∈ E
    · rw [Set.indicator_of_mem hωE]
      exact Real.rpow_le_rpow hd_pos.le (le_of_lt hωE) hα_pos.le
    · rw [Set.indicator_of_notMem hωE]
      exact Real.rpow_nonneg hg_pos.le α
  have hint_ind : Integrable (E.indicator fun _ ↦ d ^ α) ν :=
    (integrable_const (d ^ α)).indicator hE_meas
  have hint_g : Integrable (fun ω ↦ (g ω) ^ α) ν :=
    ((integrable_rpow_of_ae_mem_Icc hm hfm hf α).congr
      (hfg.mono fun ω hω ↦ congrArg (· ^ α) hω)).to_average
  have h_int_le : (ν E).toReal * d ^ α ≤ ⨍ ω, (g ω) ^ α ∂μ := by
    have h1 := integral_mono_ae hint_ind hint_g hind_le
    rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul, measureReal_def] at h1
    simpa only [average_eq', ν] using h1
  have h_pow_le : (ν E).toReal ^ (1 / α) * d ≤ powerMean μ α f := by
    rw [powerMean_congr_ae α hfg, powerMean_ne_zero _ hα_pos.ne']
    calc
      (ν E).toReal ^ (1 / α) * d = (ν E).toReal ^ (1 / α) * (d ^ α) ^ (1 / α) := by
        rw [← Real.rpow_mul hd_pos.le, mul_one_div_cancel hα_pos.ne', Real.rpow_one]
      _ = ((ν E).toReal * d ^ α) ^ (1 / α) :=
        (Real.mul_rpow hp_pos.le (Real.rpow_nonneg hd_pos.le α)).symm
      _ ≤ (⨍ ω, (g ω) ^ α ∂μ) ^ (1 / α) :=
        Real.rpow_le_rpow (mul_nonneg hp_pos.le (Real.rpow_nonneg hd_pos.le α))
          h_int_le (one_div_nonneg.mpr hα_pos.le)
  have h_upper : powerMean μ α f ≤ S := powerMean_le_essSup hμ α hm hfm hf
  have hb_ge : S - ε / 2 ≤ b := le_max_left _ _
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h_upper), neg_sub]
  linarith

private lemma essSup_inv_eq_inv_essInf (hμ : μ Set.univ ≠ 0) {f : Ω → ℝ} {m M : ℝ}
    (hm : 0 < m) (hf : ∀ᵐ ω ∂μ, f ω ∈ Set.Icc m M) :
    essSup (fun ω ↦ (f ω)⁻¹) μ = (essInf f μ)⁻¹ := by
  have hnb : (ae μ).NeBot := ae_neBot_of_measure_univ_ne_zero hμ
  have hM : 0 < M := hm.trans_le (le_M_of_ae_mem_Icc hμ hf)
  have hinf_pos : 0 < essInf f μ := essInf_pos_of_ae_mem_Icc hμ hm hf
  have hf_inv : ∀ᵐ ω ∂μ, (f ω)⁻¹ ∈ Set.Icc M⁻¹ m⁻¹ := by
    filter_upwards [hf] with ω hω
    exact ⟨inv_anti₀ (hm.trans_le hω.1) hω.2, inv_anti₀ hm hω.1⟩
  have hcob : IsCoboundedUnder (· ≤ ·) (ae μ) (fun ω ↦ (f ω)⁻¹) :=
    Filter.isCoboundedUnder_le_of_eventually_le _ (hf_inv.mono fun _ h ↦ h.1)
  have hsup_pos : 0 < essSup (fun ω ↦ (f ω)⁻¹) μ :=
    (essInf_pos_of_ae_mem_Icc hμ (inv_pos.mpr hM) hf_inv).trans_le
      (essInf_le_essSup_of_mem_Icc hμ hf_inv)
  refine le_antisymm ?_ ?_
  · refine essSup_le_of_ae_le _ ?_ hcob
    filter_upwards [ae_essInf_le_of_mem_Icc hf] with ω hω
    exact inv_anti₀ hinf_pos hω
  · rw [inv_le_comm₀ hinf_pos hsup_pos]
    refine le_essInf_of_ae_le _ ?_
      (Filter.isCoboundedUnder_ge_of_eventually_le _ (hf.mono fun _ h ↦ h.2))
    filter_upwards [hf, ae_le_essSup_of_mem_Icc hf_inv] with ω hω hωs
    exact (inv_le_comm₀ hsup_pos (hm.trans_le hω.1)).mpr hωs

/-- Lower endpoint limit: as `α → -∞`, `MeasureTheory.powerMean μ α f → essInf f μ`. -/
theorem tendsto_powerMean_atBot [IsFiniteMeasure μ] (hμ : μ Set.univ ≠ 0) {f : Ω → ℝ} {m M : ℝ}
    (hm : 0 < m) (hfm : AEStronglyMeasurable f μ) (hf : ∀ᵐ ω ∂μ, f ω ∈ Set.Icc m M) :
    Tendsto (fun α ↦ powerMean μ α f) atBot (𝓝 (essInf f μ)) := by
  have hM : 0 < M := hm.trans_le (le_M_of_ae_mem_Icc hμ hf)
  have hinf_pos : 0 < essInf f μ := essInf_pos_of_ae_mem_Icc hμ hm hf
  have hf_inv : ∀ᵐ ω ∂μ, (f ω)⁻¹ ∈ Set.Icc M⁻¹ m⁻¹ := by
    filter_upwards [hf] with ω hω
    exact ⟨inv_anti₀ (hm.trans_le hω.1) hω.2, inv_anti₀ hm hω.1⟩
  have hlim_top : Tendsto (fun β ↦ powerMean μ β (fun ω ↦ (f ω)⁻¹)) atTop
      (𝓝 ((essInf f μ)⁻¹)) := by
    rw [← essSup_inv_eq_inv_essInf hμ hm hf]
    exact tendsto_powerMean_atTop hμ (inv_pos.mpr hM)
      hfm.aemeasurable.inv.aestronglyMeasurable hf_inv
  have hlim_neg : Tendsto (fun α ↦ (powerMean μ (-α) (fun ω ↦ (f ω)⁻¹))⁻¹) atBot
      (𝓝 (((essInf f μ)⁻¹)⁻¹)) :=
    (tendsto_inv₀ (inv_ne_zero hinf_pos.ne')).comp
      (hlim_top.comp tendsto_neg_atBot_atTop)
  rw [inv_inv] at hlim_neg
  refine hlim_neg.congr fun α ↦ ?_
  have hnn : ∀ᵐ ω ∂μ, 0 ≤ f ω := hf.mono fun ω hω ↦ hm.le.trans hω.1
  simpa only [neg_neg] using (powerMean_neg μ (-α) hnn).symm

end EssentialBoundsAndLimits

end MeasureTheory

/-! ### Part 2: Interval-integral specialization and witnesses -/

namespace intervalIntegral

open MeasureTheory

section IntervalDefAndBridge

/-- The interval-integral power mean of order `α : ℝ` of `f : ℝ → ℝ` on `[a, b]`:
`Real.exp ((b - a)⁻¹ * ∫ x in a..b, Real.log (f x))` at `α = 0`, and
`((b - a)⁻¹ * ∫ x in a..b, (f x) ^ α) ^ (1 / α)` for `α ≠ 0`. -/
noncomputable def powerMean (a b α : ℝ) (f : ℝ → ℝ) : ℝ :=
  if α = 0 then Real.exp ((b - a)⁻¹ * ∫ x in a..b, Real.log (f x))
  else ((b - a)⁻¹ * ∫ x in a..b, (f x) ^ α) ^ (1 / α)

/-- Definitional unfolding of `intervalIntegral.powerMean`. -/
theorem powerMean_def (a b α : ℝ) (f : ℝ → ℝ) :
    powerMean a b α f =
      if α = 0 then Real.exp ((b - a)⁻¹ * ∫ x in a..b, Real.log (f x))
      else ((b - a)⁻¹ * ∫ x in a..b, (f x) ^ α) ^ (1 / α) :=
  rfl

@[simp, grind =]
theorem powerMean_zero (a b : ℝ) (f : ℝ → ℝ) :
    powerMean a b 0 f = Real.exp ((b - a)⁻¹ * ∫ x in a..b, Real.log (f x)) := by
  simp [powerMean_def]

/-- Evaluation of `intervalIntegral.powerMean` for nonzero exponent `α ≠ 0`. -/
theorem powerMean_ne_zero (a b : ℝ) {α : ℝ} (hα : α ≠ 0) (f : ℝ → ℝ) :
    powerMean a b α f = ((b - a)⁻¹ * ∫ x in a..b, (f x) ^ α) ^ (1 / α) := by
  simp [powerMean_def, hα]

@[simp, grind =]
theorem powerMean_one (a b : ℝ) (f : ℝ → ℝ) :
    powerMean a b 1 f = (b - a)⁻¹ * ∫ x in a..b, f x := by
  simp [powerMean_def]

/-- At `α = -1`, `intervalIntegral.powerMean` reduces to the interval harmonic mean. -/
theorem powerMean_neg_one (a b : ℝ) (f : ℝ → ℝ) :
    powerMean a b (-1) f = ((b - a)⁻¹ * ∫ x in a..b, (f x)⁻¹)⁻¹ := by
  simp [powerMean_def, Real.rpow_neg_one]

/-- Endpoint symmetry of `intervalIntegral.powerMean`. -/
theorem powerMean_symm (a b α : ℝ) (f : ℝ → ℝ) :
    powerMean b a α f = powerMean a b α f := by
  have havg : ∀ g : ℝ → ℝ, (a - b)⁻¹ * ∫ x in b..a, g x = (b - a)⁻¹ * ∫ x in a..b, g x := fun g ↦ by
    rw [integral_symm, ← neg_sub b a, inv_neg, neg_mul_neg]
  by_cases hα : α = 0
  · subst hα
    simp only [powerMean_zero, havg]
  · simp only [powerMean_ne_zero _ _ hα, havg]

/-- On any nondegenerate interval `a ≠ b`, the interval power mean of a positive constant `c`
equals `c`. -/
theorem powerMean_const {a b : ℝ} (hab : a ≠ b) (α : ℝ) {c : ℝ} (hc : 0 < c) :
    powerMean a b α (fun _ ↦ c) = c := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  by_cases hα : α = 0
  · subst hα
    rw [powerMean_zero, integral_const, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hba, one_mul,
      Real.exp_log hc]
  · rw [powerMean_ne_zero _ _ hα, integral_const, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hba,
      one_mul, ← Real.rpow_mul hc.le, mul_one_div_cancel hα, Real.rpow_one]

/-- Congruence of `intervalIntegral.powerMean` under pointwise equality on `[a, b]`. -/
theorem powerMean_congr_Icc {a b : ℝ} (hab : a ≤ b) (α : ℝ) {f g : ℝ → ℝ}
    (hfg : Set.EqOn f g (Set.Icc a b)) :
    powerMean a b α f = powerMean a b α g := by
  have hu : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  by_cases hα : α = 0
  · subst hα
    simp only [powerMean_zero]
    rw [integral_congr fun x hx ↦ by rw [hfg (hu ▸ hx)]]
  · simp only [powerMean_ne_zero _ _ hα]
    rw [integral_congr fun x hx ↦ by rw [hfg (hu ▸ hx)]]

/-- Bridge identity identifying `intervalIntegral.powerMean a b α f` for `a < b` with the
measure-theoretic `MeasureTheory.powerMean` on `volume.restrict (Set.Ioc a b)`. -/
theorem powerMean_eq_measurePowerMean {a b : ℝ} (hab : a < b) (α : ℝ) (f : ℝ → ℝ) :
    powerMean a b α f = MeasureTheory.powerMean (volume.restrict (Set.Ioc a b)) α f := by
  have havg : ∀ g : ℝ → ℝ, (b - a)⁻¹ * ∫ x in a..b, g x =
      ⨍ x, g x ∂(volume.restrict (Set.Ioc a b)) := fun g ↦ by
    rw [← smul_eq_mul, ← interval_average_eq, Set.uIoc_of_le hab.le]
  by_cases hα : α = 0
  · subst hα
    simp only [powerMean_zero, MeasureTheory.powerMean_zero, havg]
  · simp only [powerMean_ne_zero _ _ hα, MeasureTheory.powerMean_ne_zero _ hα, havg]

private lemma restrict_Ioc_avg_eq {a b : ℝ} (hab : a < b) (g : ℝ → ℝ) :
    ⨍ x, g x ∂(volume.restrict (Set.Ioc a b)) = (b - a)⁻¹ * ∫ x in a..b, g x := by
  rw [← smul_eq_mul, ← interval_average_eq, Set.uIoc_of_le hab.le]

private lemma with_restrict_Ioc_bounds {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hf_pos : ∀ x ∈ Set.Icc a b, 0 < f x) {P : Prop}
    (hP : ∀ m M : ℝ, [IsFiniteMeasure (volume.restrict (Set.Ioc a b))] →
      (volume.restrict (Set.Ioc a b)) Set.univ ≠ 0 →
      AEStronglyMeasurable f (volume.restrict (Set.Ioc a b)) →
      0 < m → (∀ᵐ x ∂(volume.restrict (Set.Ioc a b)), f x ∈ Set.Icc m M) → P) : P := by
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hμ : (volume.restrict (Set.Ioc a b)) Set.univ ≠ 0 := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc, ne_eq, ENNReal.ofReal_eq_zero]
    exact not_le.mpr (sub_pos.mpr hab)
  have hfm : AEStronglyMeasurable f (volume.restrict (Set.Ioc a b)) :=
    (hf.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hne : (Set.Icc a b).Nonempty := Set.nonempty_Icc.mpr hab.le
  obtain ⟨x_min, hx_min, hmin⟩ := isCompact_Icc.exists_isMinOn hne hf
  obtain ⟨x_max, hx_max, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hf
  have hmem : ∀ᵐ x ∂(volume.restrict (Set.Ioc a b)), f x ∈ Set.Icc (f x_min) (f x_max) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_
    have hx' : x ∈ Set.Icc a b := Set.Ioc_subset_Icc_self hx
    exact ⟨hmin hx', hmax hx'⟩
  exact hP (f x_min) (f x_max) hμ hfm (hf_pos x_min hx_min) hmem

private lemma essSup_restrict_Ioc_eq_sSup {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    essSup f (volume.restrict (Set.Ioc a b)) = sSup (f '' Set.Icc a b) := by
  let ν : Measure ℝ := volume.restrict (Set.Ioc a b)
  have hν : ν Set.univ ≠ 0 := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc, ne_eq, ENNReal.ofReal_eq_zero]
    exact not_le.mpr (sub_pos.mpr hab)
  have hnb : (ae ν).NeBot := ae_neBot.mpr (Measure.measure_univ_ne_zero.mp hν)
  have hne : (Set.Icc a b).Nonempty := Set.nonempty_Icc.mpr hab.le
  obtain ⟨x_min, _, hmin⟩ := isCompact_Icc.exists_isMinOn hne hf
  obtain ⟨x_max, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hf
  have hbdd : IsBoundedUnder (· ≤ ·) (ae ν) f :=
    Filter.isBoundedUnder_of_eventually_le
      (ae_restrict_of_forall_mem measurableSet_Ioc fun _ hx ↦ hmax (Set.Ioc_subset_Icc_self hx))
  have hcob : IsCoboundedUnder (· ≤ ·) (ae ν) f :=
    Filter.isCoboundedUnder_le_of_eventually_le _
      (ae_restrict_of_forall_mem measurableSet_Ioc fun _ hx ↦ hmin (Set.Ioc_subset_Icc_self hx))
  refine le_antisymm ?_ ?_
  · refine essSup_le_of_ae_le _ ?_ hcob
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_
    exact le_csSup (isCompact_Icc.bddAbove_image hf)
      (Set.mem_image_of_mem f (Set.Ioc_subset_Icc_self hx))
  · refine csSup_le (hne.image f) ?_
    rintro _ ⟨y, hy, rfl⟩
    by_contra! hlt
    have hnhds : f ⁻¹' Set.Ioi (essSup f ν) ∈ 𝓝[Set.Icc a b] y := hf y hy (Ioi_mem_nhds hlt)
    rw [Metric.mem_nhdsWithin_iff] at hnhds
    obtain ⟨δ, hδ, hsub⟩ := hnhds
    have hy_clos : y ∈ closure (Set.Ioo a b) := by
      rw [closure_Ioo hab.ne]
      exact hy
    obtain ⟨z, hz_Ioo, hz_dist⟩ := Metric.mem_closure_iff.mp hy_clos δ hδ
    have hopen : IsOpen (Metric.ball y δ ∩ Set.Ioo a b) :=
      Metric.isOpen_ball.inter isOpen_Ioo
    have hpos : 0 < volume (Metric.ball y δ ∩ Set.Ioo a b) :=
      hopen.measure_pos volume ⟨z, Metric.mem_ball.mpr (dist_comm y z ▸ hz_dist), hz_Ioo⟩
    have hsub_set : Metric.ball y δ ∩ Set.Ioo a b ⊆
        Set.Ioc a b ∩ {x | essSup f ν < f x} := fun x ⟨hx1, hx2⟩ ↦
      ⟨Set.Ioo_subset_Ioc_self hx2, hsub ⟨hx1, Set.Ioo_subset_Icc_self hx2⟩⟩
    have hν_pos : 0 < ν {x | essSup f ν < f x} := by
      rw [Measure.restrict_apply₀' measurableSet_Ioc.nullMeasurableSet, Set.inter_comm]
      exact hpos.trans_le (measure_mono hsub_set)
    exact hν_pos.ne' (meas_essSup_lt hbdd)

private lemma essInf_restrict_Ioc_eq_sInf {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    essInf f (volume.restrict (Set.Ioc a b)) = sInf (f '' Set.Icc a b) := by
  let ν : Measure ℝ := volume.restrict (Set.Ioc a b)
  have hν : ν Set.univ ≠ 0 := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc, ne_eq, ENNReal.ofReal_eq_zero]
    exact not_le.mpr (sub_pos.mpr hab)
  have hnb : (ae ν).NeBot := ae_neBot.mpr (Measure.measure_univ_ne_zero.mp hν)
  have hne : (Set.Icc a b).Nonempty := Set.nonempty_Icc.mpr hab.le
  obtain ⟨x_min, _, hmin⟩ := isCompact_Icc.exists_isMinOn hne hf
  obtain ⟨x_max, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hf
  have hbdd : IsBoundedUnder (· ≥ ·) (ae ν) f :=
    Filter.isBoundedUnder_of_eventually_ge
      (ae_restrict_of_forall_mem measurableSet_Ioc fun _ hx ↦ hmin (Set.Ioc_subset_Icc_self hx))
  have hcob : IsCoboundedUnder (· ≥ ·) (ae ν) f :=
    Filter.isCoboundedUnder_ge_of_eventually_le _
      (ae_restrict_of_forall_mem measurableSet_Ioc fun _ hx ↦ hmax (Set.Ioc_subset_Icc_self hx))
  refine le_antisymm ?_ ?_
  · refine le_csInf (hne.image f) ?_
    rintro _ ⟨y, hy, rfl⟩
    by_contra! hlt
    have hnhds : f ⁻¹' Set.Iio (essInf f ν) ∈ 𝓝[Set.Icc a b] y := hf y hy (Iio_mem_nhds hlt)
    rw [Metric.mem_nhdsWithin_iff] at hnhds
    obtain ⟨δ, hδ, hsub⟩ := hnhds
    have hy_clos : y ∈ closure (Set.Ioo a b) := by
      rw [closure_Ioo hab.ne]
      exact hy
    obtain ⟨z, hz_Ioo, hz_dist⟩ := Metric.mem_closure_iff.mp hy_clos δ hδ
    have hopen : IsOpen (Metric.ball y δ ∩ Set.Ioo a b) :=
      Metric.isOpen_ball.inter isOpen_Ioo
    have hpos : 0 < volume (Metric.ball y δ ∩ Set.Ioo a b) :=
      hopen.measure_pos volume ⟨z, Metric.mem_ball.mpr (dist_comm y z ▸ hz_dist), hz_Ioo⟩
    have hsub_set : Metric.ball y δ ∩ Set.Ioo a b ⊆
        Set.Ioc a b ∩ {x | f x < essInf f ν} := fun x ⟨hx1, hx2⟩ ↦
      ⟨Set.Ioo_subset_Ioc_self hx2, hsub ⟨hx1, Set.Ioo_subset_Icc_self hx2⟩⟩
    have hν_pos : 0 < ν {x | f x < essInf f ν} := by
      rw [Measure.restrict_apply₀' measurableSet_Ioc.nullMeasurableSet, Set.inter_comm]
      exact hpos.trans_le (measure_mono hsub_set)
    exact hν_pos.ne' (meas_lt_essInf hbdd)
  · refine le_essInf_of_ae_le _ ?_ hcob
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_
    exact csInf_le (isCompact_Icc.bddBelow_image hf)
      (Set.mem_image_of_mem f (Set.Ioc_subset_Icc_self hx))

/-- Strict positivity of `intervalIntegral.powerMean` for a continuous positive function on `[a, b]`
(`a < b`). -/
theorem powerMean_pos {a b : ℝ} (hab : a < b) (α : ℝ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hf_pos : ∀ x ∈ Set.Icc a b, 0 < f x) :
    0 < powerMean a b α f :=
  with_restrict_Ioc_bounds hab hf hf_pos fun _ _ _ hμ hfm hm hmem ↦ by
    rw [powerMean_eq_measurePowerMean hab]
    exact MeasureTheory.powerMean_pos hμ α hm hfm hmem

/-- Inversion symmetry for `intervalIntegral.powerMean` on `[a, b]` (`a ≤ b`) for nonnegative
functions. -/
theorem powerMean_neg {a b : ℝ} (hab : a ≤ b) (α : ℝ) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc a b, 0 ≤ f x) :
    powerMean a b (-α) f = (powerMean a b α (fun x ↦ (f x)⁻¹))⁻¹ := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · by_cases hα : α = 0
    · subst hα; simp [powerMean_zero]
    · have hna : -α ≠ 0 := neg_ne_zero.mpr hα
      simp [powerMean_ne_zero _ _ hα, powerMean_ne_zero _ _ hna,
        Real.zero_rpow (inv_ne_zero hα), Real.zero_rpow (neg_ne_zero.mpr (inv_ne_zero hα))]
  · rw [powerMean_eq_measurePowerMean hlt, powerMean_eq_measurePowerMean hlt]
    exact MeasureTheory.powerMean_neg _ α
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ hf x (Set.Ioc_subset_Icc_self hx))

end IntervalDefAndBridge

section IntervalTheorems

open MeasureTheory

/-- **Mean Value Theorem for integral power means**: for `a < b` and a continuous strictly positive
function `f` on `[a, b]`, `intervalIntegral.powerMean a b α f` is attained at some interior point
`η ∈ (a, b)`. -/
theorem exists_eq_powerMean_Ioo {a b : ℝ} (hab : a < b) (α : ℝ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hf_pos : ∀ x ∈ Set.Icc a b, 0 < f x) :
    ∃ η ∈ Set.Ioo a b, f η = powerMean a b α f := by
  have hu : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab.le
  have hoo : Set.uIoo a b = Set.Ioo a b := Set.uIoo_of_lt hab
  by_cases hα : α = 0
  · subst hα
    have hlog_cont : ContinuousOn (fun x ↦ Real.log (f x)) (Set.uIcc a b) := by
      rw [hu]
      exact hf.log fun x hx ↦ (hf_pos x hx).ne'
    obtain ⟨η, hη, hη_eq⟩ := exists_eq_interval_average hab.ne hlog_cont
    rw [hoo] at hη
    refine ⟨η, hη, ?_⟩
    rw [powerMean_zero, ← smul_eq_mul, ← interval_average_eq, ← hη_eq,
      Real.exp_log (hf_pos η (Set.Ioo_subset_Icc_self hη))]
  · have hrpow_cont : ContinuousOn (fun x ↦ (f x) ^ α) (Set.uIcc a b) := by
      rw [hu]
      exact hf.rpow_const fun x hx ↦ Or.inl (hf_pos x hx).ne'
    obtain ⟨η, hη, hη_eq⟩ := exists_eq_interval_average hab.ne hrpow_cont
    rw [hoo] at hη
    refine ⟨η, hη, ?_⟩
    rw [powerMean_ne_zero _ _ hα, ← smul_eq_mul, ← interval_average_eq, ← hη_eq,
      ← Real.rpow_mul (hf_pos η (Set.Ioo_subset_Icc_self hη)).le,
      mul_one_div_cancel hα, Real.rpow_one]

/-- Logarithmic convergence of `intervalIntegral.powerMean` to the geometric mean as `α → 0`
(`α ≠ 0`). -/
theorem tendsto_log_powerMean_zero {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hf_pos : ∀ x ∈ Set.Icc a b, 0 < f x) :
    Tendsto (fun α ↦ Real.log (powerMean a b α f)) (𝓝[≠] 0)
      (𝓝 ((b - a)⁻¹ * ∫ x in a..b, Real.log (f x))) :=
  with_restrict_Ioc_bounds hab hf hf_pos fun _ _ _ hμ hfm hm hmem ↦ by
    simpa only [powerMean_eq_measurePowerMean hab, restrict_Ioc_avg_eq hab] using
      MeasureTheory.tendsto_log_powerMean_zero hμ hm hfm hmem

/-- Convergence of `intervalIntegral.powerMean` to the geometric mean as `α → 0`. -/
theorem tendsto_powerMean_zero {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hf_pos : ∀ x ∈ Set.Icc a b, 0 < f x) :
    Tendsto (fun α ↦ powerMean a b α f) (𝓝 0) (𝓝 (powerMean a b 0 f)) :=
  with_restrict_Ioc_bounds hab hf hf_pos fun _ _ _ hμ hfm hm hmem ↦ by
    simpa only [powerMean_eq_measurePowerMean hab] using
      MeasureTheory.tendsto_powerMean_zero hμ hm hfm hmem

/-- Global continuity of `α ↦ intervalIntegral.powerMean a b α f` on `ℝ`. -/
theorem continuous_powerMean {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hf_pos : ∀ x ∈ Set.Icc a b, 0 < f x) :
    Continuous (fun α ↦ powerMean a b α f) :=
  with_restrict_Ioc_bounds hab hf hf_pos fun _ _ _ hμ hfm hm hmem ↦ by
    simpa only [powerMean_eq_measurePowerMean hab] using
      MeasureTheory.continuous_powerMean hμ hm hfm hmem

/-- Exact derivative of `t ↦ Real.log (intervalIntegral.powerMean a b t f)` at `α ≠ 0` in
difference form. -/
theorem hasDerivAt_log_powerMean {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hf_pos : ∀ x ∈ Set.Icc a b, 0 < f x)
    {α : ℝ} (hα : α ≠ 0) :
    HasDerivAt (fun t ↦ Real.log (powerMean a b t f))
      ((1 / α ^ 2) * ((b - a)⁻¹ * ∫ x in a..b, (f x) ^ α *
        (Real.log ((f x) ^ α) - Real.log ((b - a)⁻¹ * ∫ y in a..b, (f y) ^ α))) /
        ((b - a)⁻¹ * ∫ x in a..b, (f x) ^ α)) α :=
  with_restrict_Ioc_bounds hab hf hf_pos fun _ _ _ hμ hfm hm hmem ↦ by
    simpa only [powerMean_eq_measurePowerMean hab, restrict_Ioc_avg_eq hab] using
      MeasureTheory.hasDerivAt_log_powerMean hμ hm hfm hmem hα

/-- Exact derivative of `t ↦ Real.log (intervalIntegral.powerMean a b t f)` at `α ≠ 0` in
quotient form. -/
theorem hasDerivAt_log_powerMean_div {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hf_pos : ∀ x ∈ Set.Icc a b, 0 < f x)
    {α : ℝ} (hα : α ≠ 0) :
    HasDerivAt (fun t ↦ Real.log (powerMean a b t f))
      ((1 / α ^ 2) * ((b - a)⁻¹ * ∫ x in a..b, (f x) ^ α *
        Real.log ((f x) ^ α / ((b - a)⁻¹ * ∫ y in a..b, (f y) ^ α))) /
        ((b - a)⁻¹ * ∫ x in a..b, (f x) ^ α)) α :=
  with_restrict_Ioc_bounds hab hf hf_pos fun _ _ _ hμ hfm hm hmem ↦ by
    simpa only [powerMean_eq_measurePowerMean hab, restrict_Ioc_avg_eq hab] using
      MeasureTheory.hasDerivAt_log_powerMean_div hμ hm hfm hmem hα

/-- **Monotonicity of interval power means**: for `a < b` and continuous positive `f` on `[a, b]`,
`α ↦ intervalIntegral.powerMean a b α f` is monotone on `ℝ`. -/
theorem monotone_powerMean {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hf_pos : ∀ x ∈ Set.Icc a b, 0 < f x) :
    Monotone (fun α ↦ powerMean a b α f) :=
  with_restrict_Ioc_bounds hab hf hf_pos fun _ _ _ hμ hfm hm hmem ↦ by
    simpa only [powerMean_eq_measurePowerMean hab] using
      MeasureTheory.monotone_powerMean hμ hm hfm hmem

/-- **Strict monotonicity characterization for interval power means**: for `a < b` and continuous
positive `f` on `[a, b]`, `α ↦ intervalIntegral.powerMean a b α f` is strictly monotone on `ℝ` if
and only if `f` is not constant on `[a, b]`. -/
theorem strictMono_powerMean_iff {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hf_pos : ∀ x ∈ Set.Icc a b, 0 < f x) :
    StrictMono (fun α ↦ powerMean a b α f) ↔ ¬ (∃ c : ℝ, ∀ x ∈ Set.Icc a b, f x = c) :=
  with_restrict_Ioc_bounds hab hf hf_pos fun _ _ _ hμ hfm hm hmem ↦ by
    have hiff : (∃ c : ℝ, f =ᵐ[volume.restrict (Set.Ioc a b)] fun _ ↦ c) ↔
        (∃ c : ℝ, ∀ x ∈ Set.Icc a b, f x = c) := by
      constructor
      · rintro ⟨c, hfc⟩
        refine ⟨c, fun x hx ↦ ?_⟩
        have hinf : sInf (f '' Set.Icc a b) = c := by
          rw [← essInf_restrict_Ioc_eq_sInf hab hf, essInf_congr_ae hfc,
            essInf_const _ (Measure.measure_univ_ne_zero.mp hμ)]
        have hsup : sSup (f '' Set.Icc a b) = c := by
          rw [← essSup_restrict_Ioc_eq_sSup hab hf, essSup_congr_ae hfc,
            essSup_const _ (Measure.measure_univ_ne_zero.mp hμ)]
        have h1 : c ≤ f x := hinf ▸ csInf_le (isCompact_Icc.bddBelow_image hf) ⟨x, hx, rfl⟩
        have h2 : f x ≤ c := hsup ▸ le_csSup (isCompact_Icc.bddAbove_image hf) ⟨x, hx, rfl⟩
        exact le_antisymm h2 h1
      · rintro ⟨c, hfc⟩
        exact ⟨c, ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦
          hfc x (Set.Ioc_subset_Icc_self hx)⟩
    simpa only [powerMean_eq_measurePowerMean hab, not_congr hiff] using
      MeasureTheory.strictMono_powerMean_iff hμ hm hfm hmem

/-- Infimum lower bound for interval power means: `sInf (f '' Set.Icc a b) ≤ powerMean a b α f`.
-/
theorem sInf_le_powerMean {a b : ℝ} (hab : a < b) (α : ℝ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hf_pos : ∀ x ∈ Set.Icc a b, 0 < f x) :
    sInf (f '' Set.Icc a b) ≤ powerMean a b α f :=
  with_restrict_Ioc_bounds hab hf hf_pos fun _ _ _ hμ hfm hm hmem ↦ by
    rw [powerMean_eq_measurePowerMean hab, ← essInf_restrict_Ioc_eq_sInf hab hf]
    exact MeasureTheory.essInf_le_powerMean hμ α hm hfm hmem

/-- Supremum upper bound for interval power means: `powerMean a b α f ≤ sSup (f '' Set.Icc a b)`.
-/
theorem powerMean_le_sSup {a b : ℝ} (hab : a < b) (α : ℝ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hf_pos : ∀ x ∈ Set.Icc a b, 0 < f x) :
    powerMean a b α f ≤ sSup (f '' Set.Icc a b) :=
  with_restrict_Ioc_bounds hab hf hf_pos fun _ _ _ hμ hfm hm hmem ↦ by
    rw [powerMean_eq_measurePowerMean hab, ← essSup_restrict_Ioc_eq_sSup hab hf]
    exact MeasureTheory.powerMean_le_essSup hμ α hm hfm hmem

/-- Upper endpoint limit on `[a, b]`: `intervalIntegral.powerMean a b α f → sSup (f '' Set.Icc a b)`
as `α → +∞`. -/
theorem tendsto_powerMean_atTop {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hf_pos : ∀ x ∈ Set.Icc a b, 0 < f x) :
    Tendsto (fun α ↦ powerMean a b α f) atTop (𝓝 (sSup (f '' Set.Icc a b))) :=
  with_restrict_Ioc_bounds hab hf hf_pos fun _ _ _ hμ hfm hm hmem ↦ by
    simpa only [powerMean_eq_measurePowerMean hab, essSup_restrict_Ioc_eq_sSup hab hf] using
      MeasureTheory.tendsto_powerMean_atTop hμ hm hfm hmem

/-- Lower endpoint limit on `[a, b]`: `intervalIntegral.powerMean a b α f → sInf (f '' Set.Icc a b)`
as `α → -∞`. -/
theorem tendsto_powerMean_atBot {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hf_pos : ∀ x ∈ Set.Icc a b, 0 < f x) :
    Tendsto (fun α ↦ powerMean a b α f) atBot (𝓝 (sInf (f '' Set.Icc a b))) :=
  with_restrict_Ioc_bounds hab hf hf_pos fun _ _ _ hμ hfm hm hmem ↦ by
    simpa only [powerMean_eq_measurePowerMean hab, essInf_restrict_Ioc_eq_sInf hab hf] using
      MeasureTheory.tendsto_powerMean_atBot hμ hm hfm hmem

end IntervalTheorems

section Witnesses

/-- Closed-form evaluations of `intervalIntegral.powerMean` for `f x = Real.exp x` on `[0, 1]` at
orders `-1`, `0`, `1`, and `2`. -/
theorem powerMean_exp_01_evals :
    powerMean 0 1 (-1) Real.exp = Real.exp 1 / (Real.exp 1 - 1) ∧
    powerMean 0 1 0 Real.exp = Real.exp (1 / 2) ∧
    powerMean 0 1 1 Real.exp = Real.exp 1 - 1 ∧
    powerMean 0 1 2 Real.exp = √((Real.exp 2 - 1) / 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [powerMean_neg_one]
    have hcongr : ∫ x in (0 : ℝ)..1, (Real.exp x)⁻¹ =
        ∫ x in (0 : ℝ)..1, Real.exp ((-1 : ℝ) * x) :=
      integral_congr fun x _ ↦ by rw [← Real.exp_neg, neg_one_mul]
    have hval : (-1 : ℝ)⁻¹ * (Real.exp (-1 * 1) - Real.exp (-1 * 0)) =
        (Real.exp 1 - 1) / Real.exp 1 := by
      rw [mul_one, mul_zero, Real.exp_zero, Real.exp_neg]
      field_simp [(Real.exp_pos 1).ne']
      ring
    rw [hcongr, sub_zero, inv_one, one_mul,
      integral_comp_mul_left Real.exp (by norm_num : (-1 : ℝ) ≠ 0),
      integral_exp, smul_eq_mul, hval, inv_div]
  · rw [powerMean_zero]
    have hcongr : ∫ x in (0 : ℝ)..1, Real.log (Real.exp x) = ∫ x in (0 : ℝ)..1, x :=
      integral_congr fun x _ ↦ Real.log_exp x
    rw [hcongr, integral_id]
    norm_num
  · rw [powerMean_one, sub_zero, inv_one, one_mul, integral_exp, Real.exp_zero]
  · rw [powerMean_ne_zero _ _ (by norm_num : (2 : ℝ) ≠ 0)]
    have hcongr : ∫ x in (0 : ℝ)..1, (Real.exp x) ^ (2 : ℝ) =
        ∫ x in (0 : ℝ)..1, Real.exp (2 * x) :=
      integral_congr fun x _ ↦ by rw [← Real.exp_mul, mul_comm]
    rw [hcongr, sub_zero, inv_one, one_mul,
      integral_comp_mul_left Real.exp (by norm_num : (2 : ℝ) ≠ 0), integral_exp,
      mul_zero, mul_one, Real.exp_zero, smul_eq_mul, inv_mul_eq_div, ← Real.sqrt_eq_rpow]

/-- Non-vacuity and strict-monotonicity witness on `[0, 1]` with `f x = Real.exp x`:
`α ↦ intervalIntegral.powerMean 0 1 α Real.exp` is strictly monotone across `ℝ`, satisfies
`M(-1) < M(0) < M(1) < M(2)`, and converges to `1` as `α → -∞` and `Real.exp 1` as `α → +∞`. -/
theorem powerMean_exp_01_strictMono_witness :
    StrictMono (fun α ↦ powerMean 0 1 α Real.exp) ∧
    powerMean 0 1 (-1) Real.exp < powerMean 0 1 0 Real.exp ∧
    powerMean 0 1 0 Real.exp < powerMean 0 1 1 Real.exp ∧
    powerMean 0 1 1 Real.exp < powerMean 0 1 2 Real.exp ∧
    Tendsto (fun α ↦ powerMean 0 1 α Real.exp) atBot (𝓝 1) ∧
    Tendsto (fun α ↦ powerMean 0 1 α Real.exp) atTop (𝓝 (Real.exp 1)) := by
  have hcont : ContinuousOn Real.exp (Set.Icc 0 1) := Real.continuous_exp.continuousOn
  have hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < Real.exp x := fun x _ ↦ Real.exp_pos x
  have hnc : ¬ ∃ c : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, Real.exp x = c := by
    rintro ⟨c, hc⟩
    have h0 := hc 0 (Set.left_mem_Icc.mpr zero_le_one)
    have h1 := hc 1 (Set.right_mem_Icc.mpr zero_le_one)
    rw [Real.exp_zero] at h0
    linarith [Real.one_lt_exp_iff.mpr zero_lt_one]
  have hsm : StrictMono (fun α ↦ powerMean 0 1 α Real.exp) :=
    (strictMono_powerMean_iff zero_lt_one hcont hpos).mpr hnc
  have himage : Real.exp '' Set.Icc 0 1 = Set.Icc 1 (Real.exp 1) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨Real.one_le_exp hx.1, Real.exp_le_exp.mpr hx.2⟩
    · intro hy
      refine ⟨Real.log y, ⟨Real.log_nonneg hy.1, ?_⟩,
        Real.exp_log (lt_of_lt_of_le zero_lt_one hy.1)⟩
      simpa using Real.log_le_log (lt_of_lt_of_le zero_lt_one hy.1) hy.2
  have hinf : sInf (Real.exp '' Set.Icc 0 1) = 1 := by
    rw [himage, csInf_Icc (Real.one_le_exp zero_le_one)]
  have hsup : sSup (Real.exp '' Set.Icc 0 1) = Real.exp 1 := by
    rw [himage, csSup_Icc (Real.one_le_exp zero_le_one)]
  refine ⟨hsm, hsm (by norm_num), hsm zero_lt_one, hsm one_lt_two, ?_, ?_⟩
  · simpa only [hinf] using tendsto_powerMean_atBot zero_lt_one hcont hpos
  · simpa only [hsup] using tendsto_powerMean_atTop zero_lt_one hcont hpos

/-- Sharpness witness for non-constancy in `intervalIntegral.strictMono_powerMean_iff`: on
`[0, 1]`, the constant function `f x = 2` has `powerMean 0 1 α (fun _ ↦ 2) = 2` for every
`α : ℝ` and fails to be strictly monotone. -/
theorem powerMean_const_two_01_not_strictMono :
    (∀ α : ℝ, powerMean 0 1 α (fun _ ↦ 2) = 2) ∧
    ¬ StrictMono (fun α ↦ powerMean 0 1 α (fun _ ↦ 2)) := by
  have hval : ∀ α : ℝ, powerMean 0 1 α (fun _ ↦ 2) = 2 := fun α ↦
    powerMean_const zero_ne_one α two_pos
  refine ⟨hval, fun hsm ↦ ?_⟩
  have hlt := hsm zero_lt_one
  dsimp only at hlt
  rw [hval 0, hval 1] at hlt
  exact lt_irrefl 2 hlt

end Witnesses

end intervalIntegral
