/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Cdf
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Density
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf

/-!
# Exponential-Gamma Distributions on the Unit Interval

This module develops the two-parameter Exponential-Gamma (log-gamma) probability distribution
`ProbabilityTheory.expGammaMeasure α β` on `ℝ`, supported on `[0, 1]`, with rate parameter
`α > 0` and shape parameter `β > 0`.

On `(0, 1)` for `α > 0` and `β > 0`, its Lebesgue density is
`expGammaPDFReal α β x = α ^ β / Real.Gamma β * (-Real.log x) ^ (β - 1) * x ^ (α - 1)`,
and it is totalized to `0` outside `(0, 1)` or when `α ≤ 0` or `β ≤ 0`. Under the negative
exponential diffeomorphism `t ↦ Real.exp (-t)` mapping `(0, ∞)` onto `(0, 1)`, `expGammaMeasure α β`
is the pushforward of `ProbabilityTheory.gammaMeasure β α` (shape `β`, rate `α`), while the
negative logarithm `x ↦ -Real.log x` pushes `expGammaMeasure α β` back to `gammaMeasure β α`.

## Main declarations

* `ProbabilityTheory.expGammaPDFReal`, `ProbabilityTheory.expGammaPDF`,
  `ProbabilityTheory.expGammaMeasure`: real and `ℝ≥0∞`-valued densities and Borel measure on `ℝ`,
  with `_def` and `@[simp]` API (`expGammaPDFReal_def`, `expGammaPDF_def`, `expGammaMeasure_def`,
  `expGammaPDFReal_of_mem_Ioo`, `expGammaPDFReal_of_notMem_Ioo`,
  `expGammaPDFReal_of_nonpos_left`, `expGammaPDFReal_of_nonpos_right`, `expGammaPDFReal_nonneg`,
  `expGammaPDFReal_pos`, `measurable_expGammaPDFReal`, `measurable_expGammaPDF`,
  `expGammaMeasure_eq_zero_of_invalid`), atomlessness, concentration on `(0, 1)`, and
  integrability/integral transfer (`integrable_expGammaMeasure_iff`, `integral_expGammaMeasure_eq`).
* `ProbabilityTheory.expGammaMeasure_eq_map_exp_neg`,
  `ProbabilityTheory.map_neg_log_expGammaMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_expGammaMeasure`,
  `ProbabilityTheory.integral_expGammaPDFReal_eq_one`,
  `ProbabilityTheory.integrable_expGammaPDFReal`,
  `ProbabilityTheory.support_expGammaMeasure`,
  `ProbabilityTheory.cdf_expGammaMeasure_eq`,
  `ProbabilityTheory.map_rpow_expGammaMeasure`: pushforward bridge with `gammaMeasure β α`,
  normalization, `[0, 1]` topological support, closed-form regularized incomplete gamma CDF,
  and power-scaling closure `X ^ c ∼ ExpGamma(α / c, β)`.
* `ProbabilityTheory.integrable_rpow_expGammaMeasure_iff`,
  `ProbabilityTheory.integrable_rpow_expGammaMeasure`,
  `ProbabilityTheory.integral_rpow_expGammaMeasure`,
  `ProbabilityTheory.integral_pow_expGammaMeasure`,
  `ProbabilityTheory.integral_id_expGammaMeasure`,
  `ProbabilityTheory.variance_id_expGammaMeasure`: exact real-power moment threshold `0 < α + q`,
  moment formula `(α / (α + q)) ^ β`, mean `(α / (α + 1)) ^ β`, and strictly positive variance
  `(α / (α + 2)) ^ β - (α / (α + 1)) ^ (2 * β)`.
* `ProbabilityTheory.tendsto_expGammaPDFReal_zero_of_lt_one`,
  `ProbabilityTheory.tendsto_expGammaPDFReal_zero_of_one_lt`,
  `ProbabilityTheory.tendsto_expGammaPDFReal_one_of_lt_one`,
  `ProbabilityTheory.tendsto_expGammaPDFReal_one_of_one_lt`,
  `ProbabilityTheory.strictMonoOn_expGammaPDFReal_of_one_lt_of_lt_one`,
  `ProbabilityTheory.strictAntiOn_expGammaPDFReal_of_lt_one_of_one_lt`,
  `ProbabilityTheory.expGammaMode`, `ProbabilityTheory.expGammaPDFReal_lt_mode`,
  `ProbabilityTheory.mode_lt_expGammaPDFReal`,
  `ProbabilityTheory.tendsto_expGammaPDFReal_div_betaPDFReal_one`: endpoint limits at `0⁺` and `1⁻`,
  complete classification of the four interior shape regimes (monotone J, reverse J, unimodal,
  U-shaped), and boundary ratio limit `α ^ β * Real.Gamma α / Real.Gamma (α + β)` against
  `betaPDFReal α β` at `1⁻` (which equals `1` when `β = 1` and `1 / 2 ≠ 1` at `(1, 2)`).
* Concrete non-degenerate probability witnesses for `(1, 1)` (uniform on `(0, 1)`, mean `1 / 2`,
  variance `1 / 12`) and across all four parameter regimes `(1 / 2, 1 / 2)`, `(2, 1 / 2)`,
  `(1 / 2, 2)`, and `(2, 2)`.

## References

* Francisco J. Perez-Reche, *Impact of heterogeneity on infection probability: Insights from
  single-hit dose-response models*, arXiv:2404.00822 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {α β x : ℝ}

/-! ### 1. Density, measurability, and measure definition -/

/-- The real-valued probability density function of the Exponential-Gamma distribution
`ExpGamma(α, β)` with rate `α > 0` and shape `β > 0`.

It takes the value `α ^ β / Real.Gamma β * (-Real.log x) ^ (β - 1) * x ^ (α - 1)` for
`x ∈ Set.Ioo 0 1` when `0 < α` and `0 < β`, and `0` otherwise. -/
@[expose]
def expGammaPDFReal (α β x : ℝ) : ℝ :=
  if 0 < α ∧ 0 < β ∧ x ∈ Set.Ioo (0 : ℝ) 1 then
    α ^ β / Real.Gamma β * (-Real.log x) ^ (β - 1) * x ^ (α - 1)
  else 0

/-- Defining equation for `expGammaPDFReal`. -/
theorem expGammaPDFReal_def (α β x : ℝ) :
    expGammaPDFReal α β x =
      if 0 < α ∧ 0 < β ∧ x ∈ Set.Ioo (0 : ℝ) 1 then
        α ^ β / Real.Gamma β * (-Real.log x) ^ (β - 1) * x ^ (α - 1)
      else 0 := rfl

/-- The `ℝ≥0∞`-valued probability density function of `ExpGamma(α, β)`. -/
@[expose]
def expGammaPDF (α β x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (expGammaPDFReal α β x)

/-- Defining equation for `expGammaPDF`. -/
theorem expGammaPDF_def (α β x : ℝ) :
    expGammaPDF α β x = ENNReal.ofReal (expGammaPDFReal α β x) := rfl

/-- The Exponential-Gamma measure `ExpGamma(α, β)` on `ℝ` with rate `α > 0` and shape `β > 0`,
defined as Lebesgue measure weighted by `expGammaPDF α β`.

When `α ≤ 0` or `β ≤ 0`, this equals the zero measure. -/
@[expose]
def expGammaMeasure (α β : ℝ) : Measure ℝ :=
  MeasureTheory.volume.withDensity (expGammaPDF α β)

/-- Defining equation for `expGammaMeasure`. -/
theorem expGammaMeasure_def (α β : ℝ) :
    expGammaMeasure α β = MeasureTheory.volume.withDensity (expGammaPDF α β) := rfl

/-- At positive parameters and inside `(0, 1)`, `expGammaPDFReal` has its closed formula. -/
@[simp, grind =]
theorem expGammaPDFReal_of_mem_Ioo (hα : 0 < α) (hβ : 0 < β) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    expGammaPDFReal α β x =
      α ^ β / Real.Gamma β * (-Real.log x) ^ (β - 1) * x ^ (α - 1) := by
  rw [expGammaPDFReal_def, ite_eq_left ⟨hα, hβ, hx⟩]

/-- Outside the open unit interval `(0, 1)`, `expGammaPDFReal` vanishes. -/
@[simp, grind =]
theorem expGammaPDFReal_of_notMem_Ioo (hx : x ∉ Set.Ioo (0 : ℝ) 1) (α β : ℝ) :
    expGammaPDFReal α β x = 0 := by
  rw [expGammaPDFReal_def, ite_eq_right fun h ↦ hx h.2.2]

/-- When the rate parameter `α` is nonpositive, `expGammaPDFReal` vanishes identically. -/
@[simp, grind =]
theorem expGammaPDFReal_of_nonpos_left (hα : α ≤ 0) (β x : ℝ) :
    expGammaPDFReal α β x = 0 := by
  rw [expGammaPDFReal_def, ite_eq_right fun h ↦ not_lt.mpr hα h.1]

/-- When the shape parameter `β` is nonpositive, `expGammaPDFReal` vanishes identically. -/
@[simp, grind =]
theorem expGammaPDFReal_of_nonpos_right (hβ : β ≤ 0) (α x : ℝ) :
    expGammaPDFReal α β x = 0 := by
  rw [expGammaPDFReal_def, ite_eq_right fun h ↦ not_lt.mpr hβ h.2.1]

/-- The real Exponential-Gamma density is strictly positive on `(0, 1)` for `α > 0, β > 0`. -/
theorem expGammaPDFReal_pos (hα : 0 < α) (hβ : 0 < β) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 < expGammaPDFReal α β x := by
  rw [expGammaPDFReal_of_mem_Ioo hα hβ hx]
  have hlog : 0 < -Real.log x := neg_pos.mpr (Real.log_neg hx.1 hx.2)
  exact mul_pos
    (mul_pos (div_pos (Real.rpow_pos_of_pos hα β) (Real.Gamma_pos_of_pos hβ))
      (Real.rpow_pos_of_pos hlog _))
    (Real.rpow_pos_of_pos hx.1 _)

/-- For `α > 0` and `β > 0`, `expGammaPDFReal α β x` is strictly positive iff `x ∈ Set.Ioo 0 1`. -/
theorem expGammaPDFReal_pos_iff (hα : 0 < α) (hβ : 0 < β) :
    0 < expGammaPDFReal α β x ↔ x ∈ Set.Ioo (0 : ℝ) 1 := by
  refine ⟨fun h ↦ ?_, expGammaPDFReal_pos hα hβ⟩
  by_contra hx
  rw [expGammaPDFReal_of_notMem_Ioo hx] at h
  exact lt_irrefl 0 h

/-- The real Exponential-Gamma density is nonnegative everywhere. -/
theorem expGammaPDFReal_nonneg (α β x : ℝ) : 0 ≤ expGammaPDFReal α β x := by
  by_cases h : 0 < α ∧ 0 < β ∧ x ∈ Set.Ioo (0 : ℝ) 1
  · exact (expGammaPDFReal_pos h.1 h.2.1 h.2.2).le
  · rw [expGammaPDFReal_def, ite_eq_right h]

/-- Converting `expGammaPDF` back to `ℝ` recovers `expGammaPDFReal`. -/
@[simp]
theorem toReal_expGammaPDF (α β x : ℝ) :
    (expGammaPDF α β x).toReal = expGammaPDFReal α β x :=
  ENNReal.toReal_ofReal (expGammaPDFReal_nonneg α β x)

/-- At positive parameters and inside `(0, 1)`, `expGammaPDF` takes its explicit formula. -/
@[simp, grind =]
theorem expGammaPDF_of_mem_Ioo (hα : 0 < α) (hβ : 0 < β) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    expGammaPDF α β x =
      ENNReal.ofReal (α ^ β / Real.Gamma β * (-Real.log x) ^ (β - 1) * x ^ (α - 1)) := by
  rw [expGammaPDF_def, expGammaPDFReal_of_mem_Ioo hα hβ hx]

/-- Outside `(0, 1)`, `expGammaPDF` vanishes. -/
@[simp, grind =]
theorem expGammaPDF_of_notMem_Ioo (hx : x ∉ Set.Ioo (0 : ℝ) 1) (α β : ℝ) :
    expGammaPDF α β x = 0 := by
  rw [expGammaPDF_def, expGammaPDFReal_of_notMem_Ioo hx, ENNReal.ofReal_zero]

/-- When `α ≤ 0`, `expGammaPDF` vanishes identically. -/
@[simp, grind =]
theorem expGammaPDF_of_nonpos_left (hα : α ≤ 0) (β x : ℝ) :
    expGammaPDF α β x = 0 := by
  rw [expGammaPDF_def, expGammaPDFReal_of_nonpos_left hα, ENNReal.ofReal_zero]

/-- When `β ≤ 0`, `expGammaPDF` vanishes identically. -/
@[simp, grind =]
theorem expGammaPDF_of_nonpos_right (hβ : β ≤ 0) (α x : ℝ) :
    expGammaPDF α β x = 0 := by
  rw [expGammaPDF_def, expGammaPDFReal_of_nonpos_right hβ, ENNReal.ofReal_zero]

/-- The real Exponential-Gamma density is continuous on `(0, 1)` for all parameters. -/
@[fun_prop]
theorem continuousOn_expGammaPDFReal (α β : ℝ) :
    ContinuousOn (expGammaPDFReal α β) (Set.Ioo (0 : ℝ) 1) := by
  by_cases h : 0 < α ∧ 0 < β
  · refine ContinuousOn.congr (f := fun x ↦
      α ^ β / Real.Gamma β * (-Real.log x) ^ (β - 1) * x ^ (α - 1)) ?_ ?_
    · have hlog : ContinuousOn (fun x : ℝ ↦ -Real.log x) (Set.Ioo 0 1) :=
        (continuousOn_log.mono fun x (hx : x ∈ Set.Ioo (0 : ℝ) 1) ↦ hx.1.ne').neg
      have hrpow1 : ContinuousOn (fun x : ℝ ↦ (-Real.log x) ^ (β - 1)) (Set.Ioo 0 1) :=
        hlog.rpow_const fun x (hx : x ∈ Set.Ioo (0 : ℝ) 1) ↦
          Or.inl (neg_pos.mpr (Real.log_neg hx.1 hx.2)).ne'
      have hrpow2 : ContinuousOn (fun x : ℝ ↦ x ^ (α - 1)) (Set.Ioo 0 1) :=
        continuousOn_id.rpow_const fun x (hx : x ∈ Set.Ioo (0 : ℝ) 1) ↦ Or.inl hx.1.ne'
      exact (continuousOn_const.mul hrpow1).mul hrpow2
    · intro x hx
      exact expGammaPDFReal_of_mem_Ioo h.1 h.2 hx
  · refine (continuousOn_const (c := (0 : ℝ))).congr fun x _ ↦ ?_
    rw [expGammaPDFReal_def, ite_eq_right fun hx ↦ h ⟨hx.1, hx.2.1⟩]

/-- The real Exponential-Gamma density is jointly measurable in `(α, β)` and `x`. -/
@[fun_prop]
theorem measurable_uncurry_expGammaPDFReal :
    Measurable fun q : (ℝ × ℝ) × ℝ ↦ expGammaPDFReal q.1.1 q.1.2 q.2 := by
  simp_rw [expGammaPDFReal_def]
  refine Measurable.ite ?_ (by fun_prop) measurable_const
  exact (measurableSet_lt measurable_const measurable_fst.fst).inter
    ((measurableSet_lt measurable_const measurable_fst.snd).inter
      (measurableSet_Ioo.preimage measurable_snd))

/-- The `ℝ≥0∞`-valued Exponential-Gamma density is jointly measurable in `(α, β)` and `x`. -/
@[fun_prop]
theorem measurable_uncurry_expGammaPDF :
    Measurable fun q : (ℝ × ℝ) × ℝ ↦ expGammaPDF q.1.1 q.1.2 q.2 :=
  measurable_uncurry_expGammaPDFReal.ennreal_ofReal

/-- The real Exponential-Gamma density is Borel measurable in the sample point. -/
@[fun_prop]
theorem measurable_expGammaPDFReal (α β : ℝ) : Measurable (expGammaPDFReal α β) :=
  measurable_uncurry_expGammaPDFReal.comp (measurable_prodMk_left (x := (α, β)))

/-- The `ℝ≥0∞`-valued Exponential-Gamma density is Borel measurable in the sample point. -/
@[fun_prop]
theorem measurable_expGammaPDF (α β : ℝ) : Measurable (expGammaPDF α β) :=
  (measurable_expGammaPDFReal α β).ennreal_ofReal

/-- The Exponential-Gamma measure family is measurable in its parameter pair `(α, β)`. -/
@[fun_prop]
theorem measurable_expGammaMeasure :
    Measurable fun p : ℝ × ℝ ↦ expGammaMeasure p.1 p.2 := by
  simpa only [expGammaMeasure_def] using
    measurable_withDensity (μ := volume) measurable_uncurry_expGammaPDF

/-- At invalid parameters (`¬ (0 < α ∧ 0 < β)`), `expGammaMeasure α β` is the zero measure. -/
@[simp]
theorem expGammaMeasure_eq_zero_of_invalid (h : ¬ (0 < α ∧ 0 < β)) :
    expGammaMeasure α β = 0 := by
  have hpdf : expGammaPDF α β = 0 := by
    funext x
    simp only [expGammaPDF_def, expGammaPDFReal_def]
    rw [ite_eq_right fun hx ↦ h ⟨hx.1, hx.2.1⟩, ENNReal.ofReal_zero]
    rfl
  rw [expGammaMeasure_def, hpdf, withDensity_zero]

/-- When `α ≤ 0`, `expGammaMeasure α β` is the zero measure. -/
theorem expGammaMeasure_of_nonpos_left (hα : α ≤ 0) (β : ℝ) :
    expGammaMeasure α β = 0 :=
  expGammaMeasure_eq_zero_of_invalid fun h ↦ not_lt.mpr hα h.1

/-- When `β ≤ 0`, `expGammaMeasure α β` is the zero measure. -/
theorem expGammaMeasure_of_nonpos_right (hβ : β ≤ 0) (α : ℝ) :
    expGammaMeasure α β = 0 :=
  expGammaMeasure_eq_zero_of_invalid fun h ↦ not_lt.mpr hβ h.2

/-- Every Exponential-Gamma measure assigns zero mass to singletons (is atomless). -/
instance nullSingletonClass_expGammaMeasure (α β : ℝ) :
    NullSingletonClass (expGammaMeasure α β) := by
  rw [expGammaMeasure_def]
  infer_instance

/-- Presentation of `expGammaMeasure α β` via the real-valued density `expGammaPDFReal`. -/
theorem expGammaMeasure_eq_withDensity_ofReal (α β : ℝ) :
    expGammaMeasure α β = volume.withDensity fun x ↦ ENNReal.ofReal (expGammaPDFReal α β x) :=
  rfl

/-- `expGammaMeasure α β` coincides with Lebesgue measure on `(0, 1)` weighted by
`expGammaPDF α β`. -/
theorem expGammaMeasure_eq_withDensity_restrict_Ioo (α β : ℝ) :
    expGammaMeasure α β = (volume.restrict (Set.Ioo 0 1)).withDensity (expGammaPDF α β) := by
  rw [← withDensity_indicator measurableSet_Ioo, expGammaMeasure_def]
  congr 1
  funext x
  by_cases hx : x ∈ Set.Ioo 0 1
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx, expGammaPDF_of_notMem_Ioo hx]

/-- Every Exponential-Gamma measure is concentrated almost everywhere on `(0, 1)`. -/
theorem ae_mem_Ioo_expGammaMeasure (α β : ℝ) :
    ∀ᵐ x ∂expGammaMeasure α β, x ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [expGammaMeasure_eq_withDensity_restrict_Ioo]
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)

/-- Every Exponential-Gamma measure is carried almost everywhere by `[0, 1]`. -/
theorem ae_mem_Icc_expGammaMeasure (α β : ℝ) :
    ∀ᵐ x ∂expGammaMeasure α β, x ∈ Set.Icc (0 : ℝ) 1 := by
  filter_upwards [ae_mem_Ioo_expGammaMeasure α β] with x hx
  exact Ioo_subset_Icc_self hx

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Integrability transfer.** A function is Bochner integrable against `expGammaMeasure α β`
if and only if its density-weighted product `x ↦ expGammaPDFReal α β x • g x` is Lebesgue
integrable on `ℝ`. -/
theorem integrable_expGammaMeasure_iff (α β : ℝ) {g : ℝ → E} :
    Integrable g (expGammaMeasure α β) ↔
      Integrable (fun x ↦ expGammaPDFReal α β x • g x) := by
  rw [expGammaMeasure_eq_withDensity_ofReal]
  exact TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff
    (measurable_expGammaPDFReal α β).aemeasurable
    (ae_of_all _ (expGammaPDFReal_nonneg α β))

/-- **Integral transfer.** The Bochner integral of `g` against `expGammaMeasure α β` equals the
Lebesgue integral of `x ↦ expGammaPDFReal α β x • g x`. -/
theorem integral_expGammaMeasure_eq (α β : ℝ) (g : ℝ → E) :
    ∫ x, g x ∂expGammaMeasure α β = ∫ x, expGammaPDFReal α β x • g x := by
  rw [expGammaMeasure_eq_withDensity_ofReal]
  exact TauCeti.MeasureTheory.integral_withDensity_ofReal
    (measurable_expGammaPDFReal α β).aemeasurable
    (ae_of_all _ (expGammaPDFReal_nonneg α β)) g

end Transfer

/-! ### 2. Pushforward bridge with the Gamma distribution, normalization, support, and CDF -/

private lemma exp_neg_mem_Ioo_of_pos {t : ℝ} (ht : 0 < t) :
    Real.exp (-t) ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨Real.exp_pos (-t), Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)⟩

private lemma image_exp_neg_Ioi :
    (fun t : ℝ ↦ Real.exp (-t)) '' Set.Ioi 0 = Set.Ioo 0 1 := by
  ext x
  refine ⟨fun ⟨t, ht, htx⟩ ↦ htx ▸ exp_neg_mem_Ioo_of_pos ht, fun hx ↦ ?_⟩
  refine ⟨-Real.log x, neg_pos.mpr (Real.log_neg hx.1 hx.2), ?_⟩
  dsimp only
  rw [neg_neg, Real.exp_log hx.1]

private lemma gammaPDF_eq_jacobian_mul_expGammaPDF (hα : 0 < α) (hβ : 0 < β)
    {t : ℝ} (ht : t ∈ Set.Ioi (0 : ℝ)) :
    gammaPDF β α t =
      ENNReal.ofReal |-(Real.exp (-t))| * expGammaPDF α β (Real.exp (-t)) := by
  have hx : Real.exp (-t) ∈ Set.Ioo (0 : ℝ) 1 := exp_neg_mem_Ioo_of_pos ht
  have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  rw [gammaPDF_of_nonneg (le_of_lt ht), expGammaPDF_of_mem_Ioo hα hβ hx,
    abs_of_neg (neg_lt_zero.mpr hexp_pos), neg_neg, ← ENNReal.ofReal_mul hexp_pos.le]
  congr 1
  rw [Real.log_exp (-t), neg_neg, ← Real.exp_mul]
  calc
    α ^ β / Real.Gamma β * t ^ (β - 1) * Real.exp (-(α * t))
        = α ^ β / Real.Gamma β * t ^ (β - 1) *
            (Real.exp (-t) * Real.exp (-t * (α - 1))) := by
          rw [← Real.exp_add]
          congr 2
          ring
    _ = Real.exp (-t) * (α ^ β / Real.Gamma β * t ^ (β - 1) * Real.exp (-t * (α - 1))) := by
          ring

/-- **Pushforward bridge from Gamma.** For `α > 0` and `β > 0`, `expGammaMeasure α β` is the
pushforward of `gammaMeasure β α` (shape `β`, rate `α`) under `t ↦ Real.exp (-t)`. -/
theorem expGammaMeasure_eq_map_exp_neg (hα : 0 < α) (hβ : 0 < β) :
    expGammaMeasure α β = (gammaMeasure β α).map (fun t ↦ Real.exp (-t)) := by
  have hweight : gammaPDF β α =ᵐ[volume.restrict (Set.Ioi 0)]
      fun t ↦ ENNReal.ofReal |-(Real.exp (-t))| * expGammaPDF α β (Real.exp (-t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact gammaPDF_eq_jacobian_mul_expGammaPDF hα hβ ht
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun u : ℝ ↦ Real.exp (-u)) (-(Real.exp (-t))) (Set.Ioi 0) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (Real.exp (-t) * (-1)) t :=
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    exact (h1.congr_deriv (by ring)).hasDerivWithinAt
  have hinj : InjOn (fun t : ℝ ↦ Real.exp (-t)) (Set.Ioi 0) :=
    fun _ _ _ _ hab ↦ neg_inj.mp (Real.exp_injective hab)
  rw [gammaMeasure_eq_withDensity_restrict_Ioi β α, withDensity_congr_ae hweight,
    TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul measurableSet_Ioi hderiv hinj,
    image_exp_neg_Ioi, ← expGammaMeasure_eq_withDensity_restrict_Ioo]

/-- **Inverse pushforward bridge to Gamma.** Pushing `expGammaMeasure α β` forward along
`x ↦ -Real.log x` recovers `gammaMeasure β α` for `α > 0` and `β > 0`. -/
theorem map_neg_log_expGammaMeasure (hα : 0 < α) (hβ : 0 < β) :
    (expGammaMeasure α β).map (fun x ↦ -Real.log x) = gammaMeasure β α := by
  rw [expGammaMeasure_eq_map_exp_neg hα hβ,
    Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp : (fun x ↦ -Real.log x) ∘ (fun t : ℝ ↦ Real.exp (-t)) = id := by
    funext t
    simp
  rw [hcomp, Measure.map_id]

/-- If `T` has law `gammaMeasure β α`, then `Real.exp (-T)` has law `expGammaMeasure α β`. -/
theorem hasLaw_exp_neg_of_hasLaw_gammaMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : Ω → ℝ} (hα : 0 < α) (hβ : 0 < β) (hT : HasLaw T (gammaMeasure β α) P) :
    HasLaw (fun ω ↦ Real.exp (-T ω)) (expGammaMeasure α β) P :=
  HasLaw.fun_comp (Y := fun t : ℝ ↦ Real.exp (-t))
    ⟨by fun_prop, (expGammaMeasure_eq_map_exp_neg hα hβ).symm⟩ hT

/-- If `X` has law `expGammaMeasure α β`, then `-Real.log X` has law `gammaMeasure β α`. -/
theorem hasLaw_neg_log_of_hasLaw_expGammaMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hα : 0 < α) (hβ : 0 < β) (hX : HasLaw X (expGammaMeasure α β) P) :
    HasLaw (fun ω ↦ -Real.log (X ω)) (gammaMeasure β α) P :=
  HasLaw.fun_comp (Y := fun x : ℝ ↦ -Real.log x)
    ⟨by fun_prop, map_neg_log_expGammaMeasure hα hβ⟩ hX

/-- For `α > 0` and `β > 0`, `expGammaMeasure α β` is a probability measure. -/
theorem isProbabilityMeasure_expGammaMeasure (hα : 0 < α) (hβ : 0 < β) :
    IsProbabilityMeasure (expGammaMeasure α β) := by
  have hprob : IsProbabilityMeasure (gammaMeasure β α) := isProbabilityMeasure_gammaMeasure hβ hα
  have hmeas : Measurable fun t : ℝ ↦ Real.exp (-t) := by fun_prop
  constructor
  rw [expGammaMeasure_eq_map_exp_neg hα hβ, ← Set.preimage_univ (f := fun t : ℝ ↦ Real.exp (-t)),
    ← Measure.map_apply hmeas .univ, measure_univ]

/-- `expGammaMeasure α β` is a probability measure if and only if `0 < α` and `0 < β`. -/
@[simp]
theorem isProbabilityMeasure_expGammaMeasure_iff :
    IsProbabilityMeasure (expGammaMeasure α β) ↔ 0 < α ∧ 0 < β := by
  refine ⟨fun h ↦ ?_, fun h ↦ isProbabilityMeasure_expGammaMeasure h.1 h.2⟩
  by_contra hab
  rw [expGammaMeasure_eq_zero_of_invalid hab] at h
  have h1 : (0 : Measure ℝ) Set.univ = 1 := h.measure_univ
  simp at h1

/-- The `ℝ≥0∞`-valued density `expGammaPDF α β` has total Lebesgue integral `1`. -/
theorem lintegral_expGammaPDF_eq_one (hα : 0 < α) (hβ : 0 < β) :
    ∫⁻ x, expGammaPDF α β x = 1 := by
  have hprob : IsProbabilityMeasure (expGammaMeasure α β) :=
    isProbabilityMeasure_expGammaMeasure hα hβ
  rw [← setLIntegral_univ, ← withDensity_apply _ .univ, ← expGammaMeasure_def, measure_univ]

/-- The real Exponential-Gamma density integrates to `1` on `ℝ` for `α > 0` and `β > 0`. -/
theorem integral_expGammaPDFReal_eq_one (hα : 0 < α) (hβ : 0 < β) :
    ∫ x, expGammaPDFReal α β x = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (expGammaPDFReal_nonneg α β))
    (measurable_expGammaPDFReal α β).aestronglyMeasurable]
  simp only [← expGammaPDF_def, lintegral_expGammaPDF_eq_one hα hβ, ENNReal.toReal_one]

/-- The real Exponential-Gamma density is Lebesgue integrable for `α > 0` and `β > 0`. -/
theorem integrable_expGammaPDFReal (hα : 0 < α) (hβ : 0 < β) :
    Integrable (expGammaPDFReal α β) := by
  have hprob : IsProbabilityMeasure (expGammaMeasure α β) :=
    isProbabilityMeasure_expGammaMeasure hα hβ
  exact TauCeti.MeasureTheory.integrable_of_eq_withDensity
    (expGammaMeasure_eq_withDensity_ofReal α β)
    (measurable_expGammaPDFReal α β).aemeasurable
    (ae_of_all _ (expGammaPDFReal_nonneg α β))

/-- At positive parameters `α > 0` and `β > 0`, the topological support of `expGammaMeasure α β`
is the closed unit interval `Set.Icc 0 1`. -/
@[simp]
theorem support_expGammaMeasure (hα : 0 < α) (hβ : 0 < β) :
    (expGammaMeasure α β).support = Set.Icc (0 : ℝ) 1 := by
  have hsupp : Function.support (expGammaPDF α β) = Set.Ioo (0 : ℝ) 1 := by
    ext x
    rw [Function.mem_support]
    constructor
    · intro hx
      by_contra h
      exact hx (expGammaPDF_of_notMem_Ioo h α β)
    · intro hx
      rw [expGammaPDF_def, ENNReal.ofReal_ne_zero_iff]
      exact expGammaPDFReal_pos hα hβ hx
  rw [expGammaMeasure_def,
    Measure.support_withDensity_eq_closure (measurable_expGammaPDF α β) isOpen_Ioo hsupp,
    closure_Ioo zero_ne_one]

section RandomVariables

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}

/-- A random variable with law `expGammaMeasure α β` has a Lebesgue density. -/
theorem hasPDF_of_hasLaw_expGammaMeasure (hX : HasLaw X (expGammaMeasure α β) P) :
    HasPDF X P volume :=
  HasLaw.hasPDF (by simpa only [expGammaMeasure_def] using hX)
    (measurable_expGammaPDF α β).aemeasurable

/-- The Lebesgue density of a random variable with law `expGammaMeasure α β` is
`expGammaPDF α β`. -/
theorem pdf_eq_expGammaPDF_of_hasLaw_expGammaMeasure (hX : HasLaw X (expGammaMeasure α β) P) :
    pdf X P volume =ᵐ[volume] expGammaPDF α β :=
  HasLaw.pdf_eq (by simpa only [expGammaMeasure_def] using hX)
    (measurable_expGammaPDF α β).aemeasurable

end RandomVariables

/-- The Radon-Nikodym derivative of `expGammaMeasure α β` with respect to Lebesgue measure. -/
theorem rnDeriv_expGammaMeasure (α β : ℝ) :
    (expGammaMeasure α β).rnDeriv volume =ᵐ[volume] expGammaPDF α β :=
  Measure.rnDeriv_withDensity volume (measurable_expGammaPDF α β)

/-- Closed-form cumulative distribution function of `expGammaMeasure α β` for `α > 0, β > 0`:
it vanishes on `(-∞, 0]`, equals `1 - TauCeti.regularizedGamma β (-(α * Real.log x))` on
`(0, 1)`, and equals `1` on `[1, ∞)`. -/
theorem cdf_expGammaMeasure_eq (hα : 0 < α) (hβ : 0 < β) (x : ℝ) :
    cdf (expGammaMeasure α β) x =
      if x ≤ 0 then 0 else
        if x < 1 then 1 - TauCeti.regularizedGamma β (-(α * Real.log x)) else 1 := by
  have hprob : IsProbabilityMeasure (expGammaMeasure α β) :=
    isProbabilityMeasure_expGammaMeasure hα hβ
  have hprobG : IsProbabilityMeasure (gammaMeasure β α) := isProbabilityMeasure_gammaMeasure hβ hα
  rw [cdf_eq_real]
  split_ifs with hx0 hx1
  · rw [measureReal_def]
    have hzero : expGammaMeasure α β (Set.Iic x) = 0 := by
      refine measure_mono_null (fun y hy ↦ ?_) (ae_iff.mp (ae_mem_Ioo_expGammaMeasure α β))
      intro hy_mem
      exact not_lt.mpr (le_trans hy hx0) hy_mem.1
    simp [hzero]
  · have hx_pos : 0 < x := lt_of_not_ge hx0
    rw [expGammaMeasure_eq_map_exp_neg hα hβ, measureReal_def,
      Measure.map_apply (by fun_prop) measurableSet_Iic]
    have hpre : (fun t : ℝ ↦ Real.exp (-t)) ⁻¹' Set.Iic x = Set.Ici (-Real.log x) := by
      ext t
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici]
      rw [← Real.log_le_log_iff (Real.exp_pos (-t)) hx_pos, Real.log_exp, neg_le]
    have hae : (Set.Ici (-Real.log x) : Set ℝ) =ᵐ[gammaMeasure β α] Set.Ioi (-Real.log x) :=
      Ioi_ae_eq_Ici.symm
    rw [hpre, measure_congr hae, ← measureReal_def, measureReal_Ioi_gammaMeasure hβ hα, mul_neg]
  · rw [measureReal_def]
    have hcompl : expGammaMeasure α β (Set.Iic x)ᶜ = 0 := by
      refine measure_mono_null (fun y hy ↦ ?_) (ae_iff.mp (ae_mem_Ioo_expGammaMeasure α β))
      intro hy_mem
      exact hy (le_trans hy_mem.2.le (le_of_not_gt hx1))
    have h1 := measure_add_measure_compl (measurableSet_Iic : MeasurableSet (Set.Iic x))
      (μ := expGammaMeasure α β)
    rw [hcompl, add_zero, measure_univ] at h1
    simp [h1]

/-- On `(-∞, 0]`, the cumulative distribution function of `expGammaMeasure α β` vanishes. -/
@[simp]
theorem cdf_expGammaMeasure_of_nonpos (hα : 0 < α) (hβ : 0 < β) (hx : x ≤ 0) :
    cdf (expGammaMeasure α β) x = 0 := by
  rw [cdf_expGammaMeasure_eq hα hβ x, ite_eq_left hx]

/-- On `(0, 1)`, the cumulative distribution function of `expGammaMeasure α β` equals
`1 - TauCeti.regularizedGamma β (-(α * Real.log x))`. -/
@[simp]
theorem cdf_expGammaMeasure_of_mem_Ioo (hα : 0 < α) (hβ : 0 < β) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    cdf (expGammaMeasure α β) x = 1 - TauCeti.regularizedGamma β (-(α * Real.log x)) := by
  rw [cdf_expGammaMeasure_eq hα hβ x, ite_eq_right (not_le.mpr hx.1), ite_eq_left hx.2]

/-- On `[1, ∞)`, the cumulative distribution function of `expGammaMeasure α β` equals `1`. -/
@[simp]
theorem cdf_expGammaMeasure_of_one_le (hα : 0 < α) (hβ : 0 < β) (hx : 1 ≤ x) :
    cdf (expGammaMeasure α β) x = 1 := by
  rw [cdf_expGammaMeasure_eq hα hβ x, ite_eq_right (not_le.mpr (zero_lt_one.trans_le hx)),
    ite_eq_right (not_lt.mpr hx)]

/-- The cumulative distribution function of `expGammaMeasure α β` is continuous on `ℝ`. -/
theorem continuous_cdf_expGammaMeasure (hα : 0 < α) (hβ : 0 < β) :
    Continuous (cdf (expGammaMeasure α β)) := by
  have hprob : IsProbabilityMeasure (expGammaMeasure α β) :=
    isProbabilityMeasure_expGammaMeasure hα hβ
  exact Measure.continuous_cdf_of_noAtoms (expGammaMeasure α β)

/-- **Power-scaling closure.** Pushing `expGammaMeasure α β` forward under `x ↦ x ^ c` for `c > 0`
yields `expGammaMeasure (α / c) β`. -/
theorem map_rpow_expGammaMeasure (hα : 0 < α) (hβ : 0 < β) {c : ℝ} (hc : 0 < c) :
    (expGammaMeasure α β).map (fun x : ℝ ↦ x ^ c) = expGammaMeasure (α / c) β := by
  rw [expGammaMeasure_eq_map_exp_neg hα hβ, expGammaMeasure_eq_map_exp_neg (div_pos hα hc) hβ,
    ← gammaMeasure_map_const_mul hc,
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext t
  simp only [Function.comp_apply, ← Real.exp_mul]
  ring_nf

/-! ### 3. Raw moments, mean, variance, and exponential moments -/

private lemma rpow_comp_exp_neg (q t : ℝ) :
    (Real.exp (-t)) ^ q = Real.exp ((-q) * t) := by
  rw [← Real.exp_mul]
  ring_nf

/-- Sharp integrability threshold for real powers under `expGammaMeasure α β`: `x ↦ x ^ q` is
integrable if and only if `0 < α + q`. -/
@[simp]
theorem integrable_rpow_expGammaMeasure_iff (hα : 0 < α) (hβ : 0 < β) (q : ℝ) :
    Integrable (fun x : ℝ ↦ x ^ q) (expGammaMeasure α β) ↔ 0 < α + q := by
  have hmeas : Measurable fun t : ℝ ↦ Real.exp (-t) := by fun_prop
  rw [expGammaMeasure_eq_map_exp_neg hα hβ,
    integrable_map_measure (g := fun x : ℝ ↦ x ^ q)
      (measurable_id.pow_const q).aestronglyMeasurable hmeas.aemeasurable]
  have hcomp : (fun x : ℝ ↦ x ^ q) ∘ (fun t : ℝ ↦ Real.exp (-t)) =
      fun t : ℝ ↦ Real.exp ((-q) * t) := by
    funext t
    exact rpow_comp_exp_neg q t
  rw [hcomp]
  have hexp : Integrable (fun t : ℝ ↦ Real.exp ((-q) * t)) (gammaMeasure β α) ↔
      -q ∈ integrableExpSet id (gammaMeasure β α) := by
    simp [integrableExpSet]
  rw [hexp, integrableExpSet_id_gammaMeasure hβ hα, Set.mem_Iio]
  constructor <;> intro h <;> linarith

/-- For `0 < α + q`, the real power `x ↦ x ^ q` is integrable against `expGammaMeasure α β`. -/
theorem integrable_rpow_expGammaMeasure (hα : 0 < α) (hβ : 0 < β) {q : ℝ} (hq : 0 < α + q) :
    Integrable (fun x : ℝ ↦ x ^ q) (expGammaMeasure α β) :=
  (integrable_rpow_expGammaMeasure_iff hα hβ q).mpr hq

/-- For `α > 0`, `β > 0`, and `0 < α + q`, the `q`-th real-power moment of `expGammaMeasure α β`
equals `(α / (α + q)) ^ β`. -/
theorem integral_rpow_expGammaMeasure (hα : 0 < α) (hβ : 0 < β) {q : ℝ} (hq : 0 < α + q) :
    ∫ x : ℝ, x ^ q ∂expGammaMeasure α β = (α / (α + q)) ^ β := by
  have hmeas : Measurable fun t : ℝ ↦ Real.exp (-t) := by fun_prop
  rw [expGammaMeasure_eq_map_exp_neg hα hβ,
    integral_map (f := fun x : ℝ ↦ x ^ q) hmeas.aemeasurable
      (measurable_id.pow_const q).aestronglyMeasurable]
  simp_rw [rpow_comp_exp_neg q]
  have hmgf : ∫ t : ℝ, Real.exp ((-q) * t) ∂gammaMeasure β α = mgf id (gammaMeasure β α) (-q) := by
    simp [mgf]
  rw [hmgf, mgf_id_gammaMeasure hβ hα (by linarith : -q < α)]
  have hbase : 1 - (-q) / α = (α + q) / α := by
    field_simp
    ring
  rw [hbase, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]

/-- Every natural power `x ↦ x ^ k` (`k : ℕ`) is integrable against `expGammaMeasure α β`. -/
theorem integrable_pow_expGammaMeasure (α β : ℝ) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (expGammaMeasure α β) := by
  by_cases hab : 0 < α ∧ 0 < β
  · simpa only [Real.rpow_natCast] using
      integrable_rpow_expGammaMeasure hab.1 hab.2 (q := (k : ℝ))
        (add_pos_of_pos_of_nonneg hab.1 (Nat.cast_nonneg k))
  · simp [expGammaMeasure_eq_zero_of_invalid hab]

/-- For `α > 0` and `β > 0`, the `k`-th natural moment (`k : ℕ`) of `expGammaMeasure α β` equals
`(α / (α + k)) ^ β`. -/
@[simp]
theorem integral_pow_expGammaMeasure (hα : 0 < α) (hβ : 0 < β) (k : ℕ) :
    ∫ x : ℝ, x ^ k ∂expGammaMeasure α β = (α / (α + k)) ^ β := by
  simpa only [Real.rpow_natCast] using
    integral_rpow_expGammaMeasure hα hβ (q := (k : ℝ))
      (add_pos_of_pos_of_nonneg hα (Nat.cast_nonneg k))

/-- For `α > 0` and `β > 0`, the mean of `expGammaMeasure α β` equals `(α / (α + 1)) ^ β`. -/
@[simp]
theorem integral_id_expGammaMeasure (hα : 0 < α) (hβ : 0 < β) :
    ∫ x : ℝ, x ∂expGammaMeasure α β = (α / (α + 1)) ^ β := by
  simpa using integral_pow_expGammaMeasure hα hβ 1

/-- For `α > 0` and `β > 0`, the variance of `expGammaMeasure α β` equals
`(α / (α + 2)) ^ β - (α / (α + 1)) ^ (2 * β)`. -/
@[simp]
theorem variance_id_expGammaMeasure (hα : 0 < α) (hβ : 0 < β) :
    variance id (expGammaMeasure α β) = (α / (α + 2)) ^ β - (α / (α + 1)) ^ (2 * β) := by
  have hprob : IsProbabilityMeasure (expGammaMeasure α β) :=
    isProbabilityMeasure_expGammaMeasure hα hβ
  have hmem : MemLp id 2 (expGammaMeasure α β) :=
    memLp_of_bounded (ae_mem_Icc_expGammaMeasure α β) measurable_id.aestronglyMeasurable 2
  rw [variance_eq_sub hmem]
  simp only [Pi.pow_apply, id_eq, integral_pow_expGammaMeasure hα hβ 2,
    integral_id_expGammaMeasure hα hβ, Nat.cast_ofNat]
  rw [← Real.rpow_natCast ((α / (α + 1)) ^ β) 2,
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ α / (α + 1))]
  simp [mul_comm]

/-- The variance of `expGammaMeasure α β` is strictly positive for all `α > 0` and `β > 0`. -/
theorem variance_id_expGammaMeasure_pos (hα : 0 < α) (hβ : 0 < β) :
    0 < variance id (expGammaMeasure α β) := by
  rw [variance_id_expGammaMeasure hα hβ, sub_pos]
  have hsq : (α / (α + 1)) ^ (2 * β) = (α ^ 2 / (α + 1) ^ 2) ^ β := by
    rw [← div_pow, ← Real.rpow_natCast (α / (α + 1)) 2, ← Real.rpow_mul (by positivity)]
    simp [mul_comm]
  rw [hsq]
  refine Real.rpow_lt_rpow (by positivity) ?_ hβ
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg α]

/-- Every real exponential moment of `expGammaMeasure α β` exists. -/
@[simp]
theorem integrableExpSet_id_expGammaMeasure (α β : ℝ) :
    integrableExpSet id (expGammaMeasure α β) = Set.univ := by
  by_cases hab : 0 < α ∧ 0 < β
  · have hprob : IsProbabilityMeasure (expGammaMeasure α β) :=
      isProbabilityMeasure_expGammaMeasure hab.1 hab.2
    ext t
    simp only [Set.mem_univ, iff_true, integrableExpSet, Set.mem_ofPred_eq, id_eq]
    exact integrable_exp_mul_of_mem_Icc measurable_id.aemeasurable
      (ae_mem_Icc_expGammaMeasure α β)
  · simp [expGammaMeasure_eq_zero_of_invalid hab, integrableExpSet]

/-- For every `t : ℝ`, `x ↦ Real.exp (t * x)` is integrable against `expGammaMeasure α β`. -/
theorem integrable_exp_mul_id_expGammaMeasure (α β t : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (t * x)) (expGammaMeasure α β) := by
  have ht : t ∈ integrableExpSet id (expGammaMeasure α β) := by
    rw [integrableExpSet_id_expGammaMeasure]
    exact Set.mem_univ t
  simpa [integrableExpSet] using ht

/-! ### 4. Endpoint limits at `0⁺` and `1⁻` -/

private lemma eventually_mem_Ioo_nhdsGT_zero :
    ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ Set.Ioo (0 : ℝ) 1 := by
  have h1 : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), (0 : ℝ) < x := self_mem_nhdsWithin
  have h2 : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), x < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  exact h1.and h2

private lemma eventually_mem_Ioo_nhdsLT_one :
    ∀ᶠ x : ℝ in 𝓝[<] 1, x ∈ Set.Ioo (0 : ℝ) 1 := by
  have h1 : ∀ᶠ x : ℝ in 𝓝[<] (1 : ℝ), (0 : ℝ) < x :=
    nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
  have h2 : ∀ᶠ x : ℝ in 𝓝[<] (1 : ℝ), x < 1 := self_mem_nhdsWithin
  exact h1.and h2

private lemma tendsto_neg_log_nhdsGT_zero :
    Tendsto (fun x : ℝ ↦ -Real.log x) (𝓝[>] 0) atTop :=
  tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero

private lemma tendsto_neg_log_nhdsLT_one :
    Tendsto (fun x : ℝ ↦ -Real.log x) (𝓝[<] 1) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hcont : ContinuousAt (fun x : ℝ ↦ -Real.log x) 1 :=
      (Real.continuousAt_log one_ne_zero).neg
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [eventually_mem_Ioo_nhdsLT_one] with x hx
    exact neg_pos.mpr (Real.log_neg hx.1 hx.2)

/-- When `0 < α < 1` and `0 < β`, `expGammaPDFReal α β x → +∞` as `x → 0⁺`. -/
theorem tendsto_expGammaPDFReal_zero_of_lt_one (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) :
    Tendsto (expGammaPDFReal α β) (𝓝[>] 0) atTop := by
  have hC : 0 < α ^ β / Real.Gamma β :=
    div_pos (Real.rpow_pos_of_pos hα0 β) (Real.Gamma_pos_of_pos hβ)
  have hlim : Tendsto (fun t : ℝ ↦ Real.exp ((1 - α) * t) / t ^ (1 - β)) atTop atTop :=
    tendsto_exp_mul_div_rpow_atTop (1 - β) (1 - α) (sub_pos.mpr hα1)
  have hcomp : Tendsto
      (fun x : ℝ ↦ (α ^ β / Real.Gamma β) *
        (Real.exp ((1 - α) * (-Real.log x)) / (-Real.log x) ^ (1 - β)))
      (𝓝[>] 0) atTop :=
    (hlim.comp tendsto_neg_log_nhdsGT_zero).const_mul_atTop hC
  refine hcomp.congr' ?_
  filter_upwards [eventually_mem_Ioo_nhdsGT_zero] with x hx
  rw [expGammaPDFReal_of_mem_Ioo hα0 hβ hx]
  have hlog : 0 < -Real.log x := neg_pos.mpr (Real.log_neg hx.1 hx.2)
  have hxpow : x ^ (α - 1) = Real.exp ((1 - α) * (-Real.log x)) := by
    rw [Real.rpow_def_of_pos hx.1]
    congr 1
    ring
  have htpow : (-Real.log x) ^ (β - 1) = ((-Real.log x) ^ (1 - β))⁻¹ := by
    rw [← Real.rpow_neg hlog.le]
    congr 1
    ring
  rw [hxpow, htpow, div_eq_mul_inv]
  ring

/-- When `1 < α` and `0 < β`, `expGammaPDFReal α β x → 0` as `x → 0⁺`. -/
theorem tendsto_expGammaPDFReal_zero_of_one_lt (hα : 1 < α) (hβ : 0 < β) :
    Tendsto (expGammaPDFReal α β) (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun t : ℝ ↦ t ^ (β - 1) * Real.exp (-(α - 1) * t)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (β - 1) (α - 1) (sub_pos.mpr hα)
  have hcomp : Tendsto
      (fun x : ℝ ↦ (α ^ β / Real.Gamma β) *
        ((-Real.log x) ^ (β - 1) * Real.exp (-(α - 1) * (-Real.log x))))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (hlim.comp tendsto_neg_log_nhdsGT_zero).const_mul (α ^ β / Real.Gamma β)
  refine hcomp.congr' ?_
  filter_upwards [eventually_mem_Ioo_nhdsGT_zero] with x hx
  rw [expGammaPDFReal_of_mem_Ioo (zero_lt_one.trans hα) hβ hx]
  have hxpow : x ^ (α - 1) = Real.exp (-(α - 1) * (-Real.log x)) := by
    rw [Real.rpow_def_of_pos hx.1]
    congr 1
    ring
  rw [hxpow, mul_assoc]

/-- When `0 < α` and `0 < β < 1`, `expGammaPDFReal α β x → +∞` as `x → 1⁻`. -/
theorem tendsto_expGammaPDFReal_one_of_lt_one (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) :
    Tendsto (expGammaPDFReal α β) (𝓝[<] 1) atTop := by
  have hC : 0 < α ^ β / Real.Gamma β :=
    div_pos (Real.rpow_pos_of_pos hα β) (Real.Gamma_pos_of_pos hβ0)
  have hlogpow : Tendsto (fun x : ℝ ↦ (-Real.log x) ^ (β - 1)) (𝓝[<] 1) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hβ1)).comp tendsto_neg_log_nhdsLT_one
  have hxpow : Tendsto (fun x : ℝ ↦ x ^ (α - 1)) (𝓝[<] 1) (𝓝 1) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (α - 1)) 1 :=
      continuousAt_id.rpow_const (Or.inl one_ne_zero)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hprod : Tendsto
      (fun x : ℝ ↦ (α ^ β / Real.Gamma β) * ((-Real.log x) ^ (β - 1) * x ^ (α - 1)))
      (𝓝[<] 1) atTop :=
    (hlogpow.atTop_mul_pos zero_lt_one hxpow).const_mul_atTop hC
  refine hprod.congr' ?_
  filter_upwards [eventually_mem_Ioo_nhdsLT_one] with x hx
  rw [expGammaPDFReal_of_mem_Ioo hα hβ0 hx, mul_assoc]

/-- When `0 < α` and `1 < β`, `expGammaPDFReal α β x → 0` as `x → 1⁻`. -/
theorem tendsto_expGammaPDFReal_one_of_one_lt (hα : 0 < α) (hβ : 1 < β) :
    Tendsto (expGammaPDFReal α β) (𝓝[<] 1) (𝓝 0) := by
  have hβ_pos : 0 < β := zero_lt_one.trans hβ
  have hlogpow : Tendsto (fun x : ℝ ↦ (-Real.log x) ^ (β - 1)) (𝓝[<] 1) (𝓝 0) := by
    have hcont : ContinuousAt (fun u : ℝ ↦ u ^ (β - 1)) 0 :=
      continuousAt_id.rpow_const (Or.inr (sub_pos.mpr hβ).le)
    have htend : Tendsto (fun u : ℝ ↦ u ^ (β - 1)) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow (sub_pos.mpr hβ).ne'] using hcont.tendsto
    exact htend.comp (tendsto_neg_log_nhdsLT_one.mono_right nhdsWithin_le_nhds)
  have hxpow : Tendsto (fun x : ℝ ↦ x ^ (α - 1)) (𝓝[<] 1) (𝓝 1) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (α - 1)) 1 :=
      continuousAt_id.rpow_const (Or.inl one_ne_zero)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hprod : Tendsto
      (fun x : ℝ ↦ α ^ β / Real.Gamma β * (-Real.log x) ^ (β - 1) * x ^ (α - 1))
      (𝓝[<] 1) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := α ^ β / Real.Gamma β)).mul hlogpow).mul hxpow
  refine hprod.congr' ?_
  filter_upwards [eventually_mem_Ioo_nhdsLT_one] with x hx
  exact (expGammaPDFReal_of_mem_Ioo hα hβ_pos hx).symm

/-! ### 5. Monotonicity, unimodality, and U-shape regimes on `(0, 1)` -/

/-- When `1 < α` and `0 < β < 1`, `expGammaPDFReal α β` is strictly increasing on `(0, 1)`. -/
theorem strictMonoOn_expGammaPDFReal_of_one_lt_of_lt_one
    (hα : 1 < α) (hβ0 : 0 < β) (hβ1 : β < 1) :
    StrictMonoOn (expGammaPDFReal α β) (Set.Ioo 0 1) := by
  intro x hx y hy hxy
  have hα0 : 0 < α := zero_lt_one.trans hα
  rw [expGammaPDFReal_of_mem_Ioo hα0 hβ0 hx, expGammaPDFReal_of_mem_Ioo hα0 hβ0 hy]
  have hC : 0 < α ^ β / Real.Gamma β :=
    div_pos (Real.rpow_pos_of_pos hα0 β) (Real.Gamma_pos_of_pos hβ0)
  have hlogy : 0 < -Real.log y := neg_pos.mpr (Real.log_neg hy.1 hy.2)
  have hlogxy : -Real.log y < -Real.log x := neg_lt_neg (Real.log_lt_log hx.1 hxy)
  have h1 : (-Real.log x) ^ (β - 1) < (-Real.log y) ^ (β - 1) :=
    Real.rpow_lt_rpow_of_neg hlogy hlogxy (sub_neg.mpr hβ1)
  have h2 : x ^ (α - 1) < y ^ (α - 1) :=
    Real.rpow_lt_rpow hx.1.le hxy (sub_pos.mpr hα)
  have h1_pos : 0 < (-Real.log x) ^ (β - 1) := Real.rpow_pos_of_pos (hlogy.trans hlogxy) _
  have h2_pos : 0 < x ^ (α - 1) := Real.rpow_pos_of_pos hx.1 _
  rw [mul_assoc, mul_assoc]
  exact mul_lt_mul_of_pos_left (mul_lt_mul'' h1 h2 h1_pos.le h2_pos.le) hC

/-- When `0 < α < 1` and `1 < β`, `expGammaPDFReal α β` is strictly decreasing on `(0, 1)`. -/
theorem strictAntiOn_expGammaPDFReal_of_lt_one_of_one_lt
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 1 < β) :
    StrictAntiOn (expGammaPDFReal α β) (Set.Ioo 0 1) := by
  intro x hx y hy hxy
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  rw [expGammaPDFReal_of_mem_Ioo hα0 hβ0 hx, expGammaPDFReal_of_mem_Ioo hα0 hβ0 hy]
  have hC : 0 < α ^ β / Real.Gamma β :=
    div_pos (Real.rpow_pos_of_pos hα0 β) (Real.Gamma_pos_of_pos hβ0)
  have hlogy : 0 < -Real.log y := neg_pos.mpr (Real.log_neg hy.1 hy.2)
  have hlogxy : -Real.log y < -Real.log x := neg_lt_neg (Real.log_lt_log hx.1 hxy)
  have h1 : (-Real.log y) ^ (β - 1) < (-Real.log x) ^ (β - 1) :=
    Real.rpow_lt_rpow hlogy.le hlogxy (sub_pos.mpr hβ)
  have h2 : y ^ (α - 1) < x ^ (α - 1) :=
    Real.rpow_lt_rpow_of_neg hx.1 hxy (sub_neg.mpr hα1)
  have h1_pos : 0 < (-Real.log y) ^ (β - 1) := Real.rpow_pos_of_pos hlogy _
  have h2_pos : 0 < y ^ (α - 1) := Real.rpow_pos_of_pos hy.1 _
  rw [mul_assoc, mul_assoc]
  exact mul_lt_mul_of_pos_left (mul_lt_mul'' h1 h2 h1_pos.le h2_pos.le) hC

/-- Interior critical point `exp (-(β - 1) / (α - 1))` of the Exponential-Gamma density,
serving as the unique global mode when `1 < α, 1 < β` and the unique global minimum when
`0 < α < 1, 0 < β < 1`. -/
@[expose]
def expGammaMode (α β : ℝ) : ℝ :=
  Real.exp (-((β - 1) / (α - 1)))

/-- Defining equation for `expGammaMode`. -/
theorem expGammaMode_def (α β : ℝ) :
    expGammaMode α β = Real.exp (-((β - 1) / (α - 1))) := rfl

/-- When `(β - 1) / (α - 1) > 0`, `expGammaMode α β` lies in `(0, 1)`. -/
theorem expGammaMode_mem_Ioo (h : 0 < (β - 1) / (α - 1)) :
    expGammaMode α β ∈ Set.Ioo (0 : ℝ) 1 :=
  exp_neg_mem_Ioo_of_pos h

private def expGammaLogKernel (α β x : ℝ) : ℝ :=
  (β - 1) * Real.log (-Real.log x) + (α - 1) * Real.log x

private lemma expGammaPDFReal_eq_const_mul_exp_logKernel (hα : 0 < α) (hβ : 0 < β)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    expGammaPDFReal α β x = α ^ β / Real.Gamma β * Real.exp (expGammaLogKernel α β x) := by
  have hlog : 0 < -Real.log x := neg_pos.mpr (Real.log_neg hx.1 hx.2)
  rw [expGammaPDFReal_of_mem_Ioo hα hβ hx, expGammaLogKernel, Real.exp_add,
    Real.rpow_def_of_pos hlog, Real.rpow_def_of_pos hx.1, mul_comm (β - 1), mul_comm (α - 1),
    mul_assoc]

private lemma hasDerivAt_expGammaLogKernel (α β : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (expGammaLogKernel α β)
      (((α - 1) * (-Real.log x) - (β - 1)) / (x * (-Real.log x))) x := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have hlog_pos : 0 < -Real.log x := neg_pos.mpr (Real.log_neg hx.1 hx.2)
  have hlog0 : -Real.log x ≠ 0 := hlog_pos.ne'
  have hlogx0 : Real.log x ≠ 0 := neg_ne_zero.mp hlog0
  have h1 : HasDerivAt (fun y : ℝ ↦ Real.log (-Real.log y)) ((-x⁻¹) / (-Real.log x)) x :=
    (Real.hasDerivAt_log hx0).neg.log hlog0
  have h2 : HasDerivAt (fun y : ℝ ↦ Real.log y) x⁻¹ x := Real.hasDerivAt_log hx0
  have hcomb : HasDerivAt (expGammaLogKernel α β)
      ((β - 1) * ((-x⁻¹) / (-Real.log x)) + (α - 1) * x⁻¹) x :=
    (h1.const_mul (β - 1)).add (h2.const_mul (α - 1))
  refine hcomb.congr_deriv ?_
  field_simp
  ring

private lemma continuousOn_expGammaLogKernel (α β : ℝ) :
    ContinuousOn (expGammaLogKernel α β) (Set.Ioo (0 : ℝ) 1) := by
  refine ContinuousOn.add ?_ ?_
  · refine continuousOn_const.mul (ContinuousOn.comp continuousOn_log
      (continuousOn_log.mono fun x (hx : x ∈ Set.Ioo (0 : ℝ) 1) ↦ hx.1.ne').neg ?_)
    intro x hx
    exact (neg_pos.mpr (Real.log_neg hx.1 hx.2)).ne'
  · exact continuousOn_const.mul
      (continuousOn_log.mono fun x (hx : x ∈ Set.Ioo (0 : ℝ) 1) ↦ hx.1.ne')

private lemma neg_log_expGammaMode (α β : ℝ) :
    -Real.log (expGammaMode α β) = (β - 1) / (α - 1) := by
  rw [expGammaMode_def, Real.log_exp, neg_neg]

private lemma expGammaPDFReal_lt_of_logKernel_lt (hα : 0 < α) (hβ : 0 < β)
    {x y : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (hlog : expGammaLogKernel α β x < expGammaLogKernel α β y) :
    expGammaPDFReal α β x < expGammaPDFReal α β y := by
  rw [expGammaPDFReal_eq_const_mul_exp_logKernel hα hβ hx,
    expGammaPDFReal_eq_const_mul_exp_logKernel hα hβ hy]
  have hC : 0 < α ^ β / Real.Gamma β :=
    div_pos (Real.rpow_pos_of_pos hα β) (Real.Gamma_pos_of_pos hβ)
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hlog) hC

/-- When `1 < α` and `1 < β`, `expGammaPDFReal α β` is strictly increasing on
`(0, expGammaMode α β]`. -/
theorem strictMonoOn_expGammaPDFReal_Ioc_mode (hα : 1 < α) (hβ : 1 < β) :
    StrictMonoOn (expGammaPDFReal α β) (Set.Ioc 0 (expGammaMode α β)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hm : expGammaMode α β ∈ Set.Ioo (0 : ℝ) 1 :=
    expGammaMode_mem_Ioo (div_pos (sub_pos.mpr hβ) (sub_pos.mpr hα))
  have hsub : Set.Ioc (0 : ℝ) (expGammaMode α β) ⊆ Set.Ioo 0 1 :=
    fun x hx ↦ ⟨hx.1, hx.2.trans_lt hm.2⟩
  have hlogMono : StrictMonoOn (expGammaLogKernel α β) (Set.Ioc 0 (expGammaMode α β)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 (expGammaMode α β))
      ((continuousOn_expGammaLogKernel α β).mono hsub) fun x hx ↦ ?_
    rw [interior_Ioc] at hx
    have hx_Ioo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hm.2⟩
    rw [(hasDerivAt_expGammaLogKernel α β hx_Ioo).deriv]
    have hlog_pos : 0 < -Real.log x := neg_pos.mpr (Real.log_neg hx_Ioo.1 hx_Ioo.2)
    have hlog_gt : (β - 1) / (α - 1) < -Real.log x := by
      rw [← neg_log_expGammaMode α β]
      exact neg_lt_neg (Real.log_lt_log hx.1 hx.2)
    have hnum : 0 < (α - 1) * (-Real.log x) - (β - 1) := by
      have := (div_lt_iff₀' (sub_pos.mpr hα)).mp hlog_gt
      linarith
    exact div_pos hnum (mul_pos hx.1 hlog_pos)
  exact fun _ hx _ hy hxy ↦
    expGammaPDFReal_lt_of_logKernel_lt hα0 hβ0 (hsub hx) (hsub hy) (hlogMono hx hy hxy)

/-- When `1 < α` and `1 < β`, `expGammaPDFReal α β` is strictly decreasing on
`[expGammaMode α β, 1)`. -/
theorem strictAntiOn_expGammaPDFReal_Ico_mode (hα : 1 < α) (hβ : 1 < β) :
    StrictAntiOn (expGammaPDFReal α β) (Set.Ico (expGammaMode α β) 1) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hm : expGammaMode α β ∈ Set.Ioo (0 : ℝ) 1 :=
    expGammaMode_mem_Ioo (div_pos (sub_pos.mpr hβ) (sub_pos.mpr hα))
  have hsub : Set.Ico (expGammaMode α β) 1 ⊆ Set.Ioo 0 1 :=
    fun x hx ↦ ⟨hm.1.trans_le hx.1, hx.2⟩
  have hlogAnti : StrictAntiOn (expGammaLogKernel α β) (Set.Ico (expGammaMode α β) 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico (expGammaMode α β) 1)
      ((continuousOn_expGammaLogKernel α β).mono hsub) fun x hx ↦ ?_
    rw [interior_Ico] at hx
    have hx_Ioo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hm.1.trans hx.1, hx.2⟩
    rw [(hasDerivAt_expGammaLogKernel α β hx_Ioo).deriv]
    have hlog_pos : 0 < -Real.log x := neg_pos.mpr (Real.log_neg hx_Ioo.1 hx_Ioo.2)
    have hlog_lt : -Real.log x < (β - 1) / (α - 1) := by
      rw [← neg_log_expGammaMode α β]
      exact neg_lt_neg (Real.log_lt_log hm.1 hx.1)
    have hnum : (α - 1) * (-Real.log x) - (β - 1) < 0 := by
      have := (lt_div_iff₀' (sub_pos.mpr hα)).mp hlog_lt
      linarith
    exact div_neg_of_neg_of_pos hnum (mul_pos hx_Ioo.1 hlog_pos)
  exact fun _ hx _ hy hxy ↦
    expGammaPDFReal_lt_of_logKernel_lt hα0 hβ0 (hsub hy) (hsub hx) (hlogAnti hx hy hxy)

/-- When `1 < α` and `1 < β`, `expGammaPDFReal α β` attains a unique strict global maximum on
`(0, 1)` at `expGammaMode α β`. -/
theorem expGammaPDFReal_lt_mode (hα : 1 < α) (hβ : 1 < β)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hne : x ≠ expGammaMode α β) :
    expGammaPDFReal α β x < expGammaPDFReal α β (expGammaMode α β) := by
  have hm : expGammaMode α β ∈ Set.Ioo (0 : ℝ) 1 :=
    expGammaMode_mem_Ioo (div_pos (sub_pos.mpr hβ) (sub_pos.mpr hα))
  rcases lt_trichotomy x (expGammaMode α β) with hlt | heq | hgt
  · exact strictMonoOn_expGammaPDFReal_Ioc_mode hα hβ
      ⟨hx.1, hlt.le⟩ ⟨hm.1, le_rfl⟩ hlt
  · exact absurd heq hne
  · exact strictAntiOn_expGammaPDFReal_Ico_mode hα hβ
      ⟨le_rfl, hm.2⟩ ⟨hgt.le, hx.2⟩ hgt

/-- When `0 < α < 1` and `0 < β < 1`, `expGammaPDFReal α β` is strictly decreasing on
`(0, expGammaMode α β]`. -/
theorem strictAntiOn_expGammaPDFReal_Ioc_antimode
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    StrictAntiOn (expGammaPDFReal α β) (Set.Ioc 0 (expGammaMode α β)) := by
  have hm : expGammaMode α β ∈ Set.Ioo (0 : ℝ) 1 :=
    expGammaMode_mem_Ioo (div_pos_of_neg_of_neg (sub_neg.mpr hβ1) (sub_neg.mpr hα1))
  have hsub : Set.Ioc (0 : ℝ) (expGammaMode α β) ⊆ Set.Ioo 0 1 :=
    fun x hx ↦ ⟨hx.1, hx.2.trans_lt hm.2⟩
  have hlogAnti : StrictAntiOn (expGammaLogKernel α β) (Set.Ioc 0 (expGammaMode α β)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 (expGammaMode α β))
      ((continuousOn_expGammaLogKernel α β).mono hsub) fun x hx ↦ ?_
    rw [interior_Ioc] at hx
    have hx_Ioo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hm.2⟩
    rw [(hasDerivAt_expGammaLogKernel α β hx_Ioo).deriv]
    have hlog_pos : 0 < -Real.log x := neg_pos.mpr (Real.log_neg hx_Ioo.1 hx_Ioo.2)
    have hlog_gt : (β - 1) / (α - 1) < -Real.log x := by
      rw [← neg_log_expGammaMode α β]
      exact neg_lt_neg (Real.log_lt_log hx.1 hx.2)
    have hnum : (α - 1) * (-Real.log x) - (β - 1) < 0 := by
      have := (div_lt_iff_of_neg' (sub_neg.mpr hα1)).mp hlog_gt
      linarith
    exact div_neg_of_neg_of_pos hnum (mul_pos hx.1 hlog_pos)
  exact fun _ hx _ hy hxy ↦
    expGammaPDFReal_lt_of_logKernel_lt hα0 hβ0 (hsub hy) (hsub hx) (hlogAnti hx hy hxy)

/-- When `0 < α < 1` and `0 < β < 1`, `expGammaPDFReal α β` is strictly increasing on
`[expGammaMode α β, 1)`. -/
theorem strictMonoOn_expGammaPDFReal_Ico_antimode
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    StrictMonoOn (expGammaPDFReal α β) (Set.Ico (expGammaMode α β) 1) := by
  have hm : expGammaMode α β ∈ Set.Ioo (0 : ℝ) 1 :=
    expGammaMode_mem_Ioo (div_pos_of_neg_of_neg (sub_neg.mpr hβ1) (sub_neg.mpr hα1))
  have hsub : Set.Ico (expGammaMode α β) 1 ⊆ Set.Ioo 0 1 :=
    fun x hx ↦ ⟨hm.1.trans_le hx.1, hx.2⟩
  have hlogMono : StrictMonoOn (expGammaLogKernel α β) (Set.Ico (expGammaMode α β) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico (expGammaMode α β) 1)
      ((continuousOn_expGammaLogKernel α β).mono hsub) fun x hx ↦ ?_
    rw [interior_Ico] at hx
    have hx_Ioo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hm.1.trans hx.1, hx.2⟩
    rw [(hasDerivAt_expGammaLogKernel α β hx_Ioo).deriv]
    have hlog_pos : 0 < -Real.log x := neg_pos.mpr (Real.log_neg hx_Ioo.1 hx_Ioo.2)
    have hlog_lt : -Real.log x < (β - 1) / (α - 1) := by
      rw [← neg_log_expGammaMode α β]
      exact neg_lt_neg (Real.log_lt_log hm.1 hx.1)
    have hnum : 0 < (α - 1) * (-Real.log x) - (β - 1) := by
      have := (lt_div_iff_of_neg' (sub_neg.mpr hα1)).mp hlog_lt
      linarith
    exact div_pos hnum (mul_pos hx_Ioo.1 hlog_pos)
  exact fun _ hx _ hy hxy ↦
    expGammaPDFReal_lt_of_logKernel_lt hα0 hβ0 (hsub hx) (hsub hy) (hlogMono hx hy hxy)

/-- When `0 < α < 1` and `0 < β < 1`, `expGammaPDFReal α β` is U-shaped on `(0, 1)` with a
unique strict global minimum at `expGammaMode α β`. -/
theorem mode_lt_expGammaPDFReal
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hne : x ≠ expGammaMode α β) :
    expGammaPDFReal α β (expGammaMode α β) < expGammaPDFReal α β x := by
  have hm : expGammaMode α β ∈ Set.Ioo (0 : ℝ) 1 :=
    expGammaMode_mem_Ioo (div_pos_of_neg_of_neg (sub_neg.mpr hβ1) (sub_neg.mpr hα1))
  rcases lt_trichotomy x (expGammaMode α β) with hlt | heq | hgt
  · exact strictAntiOn_expGammaPDFReal_Ioc_antimode hα0 hα1 hβ0 hβ1
      ⟨hx.1, hlt.le⟩ ⟨hm.1, le_rfl⟩ hlt
  · exact absurd heq hne
  · exact strictMonoOn_expGammaPDFReal_Ico_antimode hα0 hα1 hβ0 hβ1
      ⟨le_rfl, hm.2⟩ ⟨hgt.le, hx.2⟩ hgt

/-! ### 6. Boundary ratio comparison with the Beta density at `1⁻` -/

private lemma tendsto_neg_log_div_one_sub_nhdsLT_one :
    Tendsto (fun x : ℝ ↦ -Real.log x / (1 - x)) (𝓝[<] 1) (𝓝 1) := by
  have hderiv : Tendsto (slope Real.log 1) (𝓝[≠] 1) (𝓝 (1 : ℝ)⁻¹) :=
    hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_log one_ne_zero)
  rw [inv_one] at hderiv
  have hlt : Tendsto (slope Real.log 1) (𝓝[<] 1) (𝓝 1) :=
    hderiv.mono_left (nhdsLT_le_nhdsNE 1)
  refine hlt.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : x < 1)
  have hne : x - 1 ≠ 0 := sub_ne_zero.mpr hx.ne
  have hne1 : 1 - x ≠ 0 := sub_ne_zero.mpr hx.ne'
  rw [slope_def_field, Real.log_one, sub_zero]
  field_simp
  ring

/-- **Boundary comparison with the Beta density at `1⁻`.** For `α > 0` and `β > 0`, as `x → 1⁻`,
the ratio `expGammaPDFReal α β x / betaPDFReal α β x` converges to
`α ^ β * Real.Gamma α / Real.Gamma (α + β)`. -/
theorem tendsto_expGammaPDFReal_div_betaPDFReal_one (hα : 0 < α) (hβ : 0 < β) :
    Tendsto (fun x ↦ expGammaPDFReal α β x / betaPDFReal α β x) (𝓝[<] 1)
      (𝓝 (α ^ β * Real.Gamma α / Real.Gamma (α + β))) := by
  have hrpow : Tendsto (fun x : ℝ ↦ (-Real.log x / (1 - x)) ^ (β - 1)) (𝓝[<] 1) (𝓝 1) := by
    have hcont : ContinuousAt (fun u : ℝ ↦ u ^ (β - 1)) 1 :=
      continuousAt_id.rpow_const (Or.inl one_ne_zero)
    have htend : Tendsto (fun u : ℝ ↦ u ^ (β - 1)) (𝓝 1) (𝓝 1) := by
      simpa [Real.one_rpow] using hcont.tendsto
    exact htend.comp tendsto_neg_log_div_one_sub_nhdsLT_one
  have hlim : Tendsto
      (fun x : ℝ ↦ (α ^ β * Real.Gamma α / Real.Gamma (α + β)) *
        (-Real.log x / (1 - x)) ^ (β - 1))
      (𝓝[<] 1) (𝓝 (α ^ β * Real.Gamma α / Real.Gamma (α + β))) := by
    simpa using (tendsto_const_nhds (x := α ^ β * Real.Gamma α / Real.Gamma (α + β))).mul hrpow
  refine hlim.congr' ?_
  filter_upwards [eventually_mem_Ioo_nhdsLT_one] with x hx
  rw [expGammaPDFReal_of_mem_Ioo hα hβ hx, betaPDFReal, ite_eq_left ⟨hx.1, hx.2⟩,
    beta, Real.div_rpow (neg_pos.mpr (Real.log_neg hx.1 hx.2)).le (sub_pos.mpr hx.2).le]
  have hGa : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hGb : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have hGab : Real.Gamma (α + β) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos hα hβ)).ne'
  have hxpow : x ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos hx.1 (α - 1)).ne'
  have h1xpow : (1 - x) ^ (β - 1) ≠ 0 := (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) (β - 1)).ne'
  field_simp

/-- At `β = 1` and `α > 0`, `expGammaPDFReal α 1` agrees pointwise with `betaPDFReal α 1`. -/
theorem expGammaPDFReal_one_right (hα : 0 < α) (x : ℝ) :
    expGammaPDFReal α 1 x = betaPDFReal α 1 x := by
  by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
  · rw [expGammaPDFReal_of_mem_Ioo hα one_pos hx, betaPDFReal, ite_eq_left ⟨hx.1, hx.2⟩,
      beta, Real.Gamma_one, Real.Gamma_add_one hα.ne']
    simp only [Real.rpow_one, sub_self, Real.rpow_zero, mul_one, div_one]
    have hGa : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
    field_simp
  · rw [expGammaPDFReal_of_notMem_Ioo hx, betaPDFReal,
      ite_eq_right (by simpa [Set.mem_Ioo] using hx)]

/-- At `β = 1` and `α > 0`, `expGammaMeasure α 1` equals `betaMeasure α 1`. -/
@[simp]
theorem expGammaMeasure_one_right (hα : 0 < α) :
    expGammaMeasure α 1 = betaMeasure α 1 := by
  rw [expGammaMeasure_def, betaMeasure]
  congr 1
  funext x
  rw [expGammaPDF_def, betaPDF, expGammaPDFReal_one_right hα x]

/-- When `β = 1`, the ratio `expGammaPDFReal α 1 x / betaPDFReal α 1 x` converges to `1` as
`x → 1⁻`. -/
theorem tendsto_expGammaPDFReal_div_betaPDFReal_one_of_beta_eq_one (hα : 0 < α) :
    Tendsto (fun x ↦ expGammaPDFReal α 1 x / betaPDFReal α 1 x) (𝓝[<] 1) (𝓝 1) := by
  have h := tendsto_expGammaPDFReal_div_betaPDFReal_one hα one_pos
  have hconst : α ^ (1 : ℝ) * Real.Gamma α / Real.Gamma (α + 1) = 1 := by
    rw [Real.rpow_one, Real.Gamma_add_one hα.ne']
    have hGa : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
    field_simp
  rwa [hconst] at h

/-- For `(α, β) = (1, 2)`, the limit of `expGammaPDFReal 1 2 x / betaPDFReal 1 2 x` as `x → 1⁻`
is `1 / 2`, hence does not equal `1`. -/
theorem not_tendsto_expGammaPDFReal_div_betaPDFReal_one_nhds_one :
    ¬ Tendsto (fun x ↦ expGammaPDFReal 1 2 x / betaPDFReal 1 2 x) (𝓝[<] 1) (𝓝 1) := by
  intro h1
  have hhalf := tendsto_expGammaPDFReal_div_betaPDFReal_one one_pos zero_lt_two
  have hval : (1 : ℝ) ^ (2 : ℝ) * Real.Gamma 1 / Real.Gamma (1 + 2) = 1 / 2 := by
    have hG3 : Real.Gamma (1 + 2 : ℝ) = 2 := by
      have h21 : (1 + 2 : ℝ) = (2 : ℕ) + 1 := by norm_num
      rw [h21, Real.Gamma_nat_eq_factorial]
      norm_num
    rw [Real.one_rpow, Real.Gamma_one, hG3]
    norm_num
  rw [hval] at hhalf
  have heq : (1 / 2 : ℝ) = 1 := tendsto_nhds_unique hhalf h1
  norm_num at heq

/-! ### 7. Concrete non-degenerate positive witnesses across all parameter regimes -/

section Witnesses

/-- At `(α, β) = (1, 1)`, `expGammaPDFReal 1 1` is the indicator of `(0, 1)`. -/
theorem expGammaPDFReal_one_one (x : ℝ) :
    expGammaPDFReal 1 1 x = if x ∈ Set.Ioo (0 : ℝ) 1 then 1 else 0 := by
  by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
  · simp [hx]
  · simp [hx]

/-- At `(α, β) = (1, 1)` and `x ∈ (0, 1)`, `expGammaPDFReal 1 1 x = 1`. -/
theorem expGammaPDFReal_one_one_of_mem_Ioo (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    expGammaPDFReal 1 1 x = 1 := by
  rw [expGammaPDFReal_one_one, ite_eq_left hx]

/-- At `(α, β) = (1, 1)`, `expGammaMeasure 1 1` coincides with `uniformMeasure 0 1`. -/
theorem expGammaMeasure_one_one :
    expGammaMeasure 1 1 = uniformMeasure 0 1 := by
  rw [expGammaMeasure_one_right one_pos, betaMeasure_one_one]

/-- The mean of `expGammaMeasure 1 1` is `1 / 2`. -/
theorem integral_id_expGammaMeasure_one_one :
    ∫ x : ℝ, x ∂expGammaMeasure 1 1 = 1 / 2 := by
  rw [integral_id_expGammaMeasure one_pos one_pos]
  norm_num

/-- The variance of `expGammaMeasure 1 1` is `1 / 12`. -/
theorem variance_id_expGammaMeasure_one_one :
    variance id (expGammaMeasure 1 1) = 1 / 12 := by
  rw [variance_id_expGammaMeasure one_pos one_pos]
  norm_num

/-- Regime `(0 < α < 1, 0 < β < 1)` witness: `(1 / 2, 1 / 2)` is a probability measure. -/
theorem isProbabilityMeasure_expGammaMeasure_half_half :
    IsProbabilityMeasure (expGammaMeasure (1 / 2) (1 / 2)) :=
  isProbabilityMeasure_expGammaMeasure (by norm_num) (by norm_num)

/-- Regime `(0 < α < 1, 0 < β < 1)` witness: `(1 / 2, 1 / 2)` blows up at `0⁺`. -/
theorem tendsto_expGammaPDFReal_half_half_zero :
    Tendsto (expGammaPDFReal (1 / 2) (1 / 2)) (𝓝[>] 0) atTop :=
  tendsto_expGammaPDFReal_zero_of_lt_one (by norm_num) (by norm_num) (by norm_num)

/-- Regime `(0 < α < 1, 0 < β < 1)` witness: `(1 / 2, 1 / 2)` blows up at `1⁻`. -/
theorem tendsto_expGammaPDFReal_half_half_one :
    Tendsto (expGammaPDFReal (1 / 2) (1 / 2)) (𝓝[<] 1) atTop :=
  tendsto_expGammaPDFReal_one_of_lt_one (by norm_num) (by norm_num) (by norm_num)

/-- Regime `(0 < α < 1, 0 < β < 1)` witness: mean of `ExpGamma(1 / 2, 1 / 2)`. -/
theorem integral_id_expGammaMeasure_half_half :
    ∫ x : ℝ, x ∂expGammaMeasure (1 / 2) (1 / 2) = (1 / 3 : ℝ) ^ (1 / 2 : ℝ) := by
  rw [integral_id_expGammaMeasure (by norm_num) (by norm_num)]
  norm_num

/-- Regime `(0 < α < 1, 0 < β < 1)` witness: variance of `ExpGamma(1 / 2, 1 / 2)`. -/
theorem variance_id_expGammaMeasure_half_half :
    variance id (expGammaMeasure (1 / 2) (1 / 2)) = (1 / 5 : ℝ) ^ (1 / 2 : ℝ) - 1 / 3 := by
  rw [variance_id_expGammaMeasure (by norm_num) (by norm_num)]
  norm_num

/-- Regime `(1 < α, 0 < β < 1)` witness: `(2, 1 / 2)` is a probability measure. -/
theorem isProbabilityMeasure_expGammaMeasure_two_half :
    IsProbabilityMeasure (expGammaMeasure 2 (1 / 2)) :=
  isProbabilityMeasure_expGammaMeasure (by norm_num) (by norm_num)

/-- Regime `(1 < α, 0 < β < 1)` witness: `expGammaPDFReal 2 (1 / 2)` is strictly increasing on
`(0, 1)`. -/
theorem strictMonoOn_expGammaPDFReal_two_half :
    StrictMonoOn (expGammaPDFReal 2 (1 / 2)) (Set.Ioo 0 1) :=
  strictMonoOn_expGammaPDFReal_of_one_lt_of_lt_one (by norm_num) (by norm_num) (by norm_num)

/-- Regime `(1 < α, 0 < β < 1)` witness: `(2, 1 / 2)` vanishes at `0⁺`. -/
theorem tendsto_expGammaPDFReal_two_half_zero :
    Tendsto (expGammaPDFReal 2 (1 / 2)) (𝓝[>] 0) (𝓝 0) :=
  tendsto_expGammaPDFReal_zero_of_one_lt (by norm_num) (by norm_num)

/-- Regime `(1 < α, 0 < β < 1)` witness: `(2, 1 / 2)` blows up at `1⁻`. -/
theorem tendsto_expGammaPDFReal_two_half_one :
    Tendsto (expGammaPDFReal 2 (1 / 2)) (𝓝[<] 1) atTop :=
  tendsto_expGammaPDFReal_one_of_lt_one (by norm_num) (by norm_num) (by norm_num)

/-- Regime `(1 < α, 0 < β < 1)` witness: mean of `ExpGamma(2, 1 / 2)`. -/
theorem integral_id_expGammaMeasure_two_half :
    ∫ x : ℝ, x ∂expGammaMeasure 2 (1 / 2) = (2 / 3 : ℝ) ^ (1 / 2 : ℝ) := by
  rw [integral_id_expGammaMeasure (by norm_num) (by norm_num)]
  norm_num

/-- Regime `(1 < α, 0 < β < 1)` witness: variance of `ExpGamma(2, 1 / 2)`. -/
theorem variance_id_expGammaMeasure_two_half :
    variance id (expGammaMeasure 2 (1 / 2)) = (1 / 2 : ℝ) ^ (1 / 2 : ℝ) - 2 / 3 := by
  rw [variance_id_expGammaMeasure (by norm_num) (by norm_num)]
  norm_num

/-- Regime `(0 < α < 1, 1 < β)` witness: `(1 / 2, 2)` is a probability measure. -/
theorem isProbabilityMeasure_expGammaMeasure_half_two :
    IsProbabilityMeasure (expGammaMeasure (1 / 2) 2) :=
  isProbabilityMeasure_expGammaMeasure (by norm_num) (by norm_num)

/-- Regime `(0 < α < 1, 1 < β)` witness: `expGammaPDFReal (1 / 2) 2` is strictly decreasing on
`(0, 1)`. -/
theorem strictAntiOn_expGammaPDFReal_half_two :
    StrictAntiOn (expGammaPDFReal (1 / 2) 2) (Set.Ioo 0 1) :=
  strictAntiOn_expGammaPDFReal_of_lt_one_of_one_lt (by norm_num) (by norm_num) (by norm_num)

/-- Regime `(0 < α < 1, 1 < β)` witness: `(1 / 2, 2)` blows up at `0⁺`. -/
theorem tendsto_expGammaPDFReal_half_two_zero :
    Tendsto (expGammaPDFReal (1 / 2) 2) (𝓝[>] 0) atTop :=
  tendsto_expGammaPDFReal_zero_of_lt_one (by norm_num) (by norm_num) (by norm_num)

/-- Regime `(0 < α < 1, 1 < β)` witness: `(1 / 2, 2)` vanishes at `1⁻`. -/
theorem tendsto_expGammaPDFReal_half_two_one :
    Tendsto (expGammaPDFReal (1 / 2) 2) (𝓝[<] 1) (𝓝 0) :=
  tendsto_expGammaPDFReal_one_of_one_lt (by norm_num) (by norm_num)

/-- Regime `(0 < α < 1, 1 < β)` witness: mean of `ExpGamma(1 / 2, 2)` is `1 / 9`. -/
theorem integral_id_expGammaMeasure_half_two :
    ∫ x : ℝ, x ∂expGammaMeasure (1 / 2) 2 = 1 / 9 := by
  rw [integral_id_expGammaMeasure (by norm_num) (by norm_num)]
  norm_num

/-- Regime `(0 < α < 1, 1 < β)` witness: variance of `ExpGamma(1 / 2, 2)` is `56 / 2025`. -/
theorem variance_id_expGammaMeasure_half_two :
    variance id (expGammaMeasure (1 / 2) 2) = 56 / 2025 := by
  rw [variance_id_expGammaMeasure (by norm_num) (by norm_num)]
  norm_num

/-- Regime `(1 < α, 1 < β)` witness: `(2, 2)` is a probability measure. -/
theorem isProbabilityMeasure_expGammaMeasure_two_two :
    IsProbabilityMeasure (expGammaMeasure 2 2) :=
  isProbabilityMeasure_expGammaMeasure (by norm_num) (by norm_num)

/-- Regime `(1 < α, 1 < β)` witness: closed-form density `4 * (-Real.log x) * x` on `(0, 1)`. -/
theorem expGammaPDFReal_two_two_of_mem_Ioo (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    expGammaPDFReal 2 2 x = 4 * (-Real.log x) * x := by
  rw [expGammaPDFReal_of_mem_Ioo (by norm_num) (by norm_num) hx, Real.Gamma_two]
  norm_num

/-- Regime `(1 < α, 1 < β)` witness: `(2, 2)` vanishes at `0⁺`. -/
theorem tendsto_expGammaPDFReal_two_two_zero :
    Tendsto (expGammaPDFReal 2 2) (𝓝[>] 0) (𝓝 0) :=
  tendsto_expGammaPDFReal_zero_of_one_lt (by norm_num) (by norm_num)

/-- Regime `(1 < α, 1 < β)` witness: `(2, 2)` vanishes at `1⁻`. -/
theorem tendsto_expGammaPDFReal_two_two_one :
    Tendsto (expGammaPDFReal 2 2) (𝓝[<] 1) (𝓝 0) :=
  tendsto_expGammaPDFReal_one_of_one_lt (by norm_num) (by norm_num)

/-- Regime `(1 < α, 1 < β)` witness: `expGammaPDFReal 2 2` attains its strict global maximum at
`Real.exp (-1)`. -/
theorem expGammaPDFReal_two_two_lt_exp_neg_one
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hne : x ≠ Real.exp (-1)) :
    expGammaPDFReal 2 2 x < expGammaPDFReal 2 2 (Real.exp (-1)) := by
  have hmode : expGammaMode 2 2 = Real.exp (-1) := by
    rw [expGammaMode_def]
    norm_num
  rw [← hmode]
  exact expGammaPDFReal_lt_mode (by norm_num) (by norm_num) hx (hmode ▸ hne)

/-- Regime `(1 < α, 1 < β)` witness: mean of `ExpGamma(2, 2)` is `4 / 9`. -/
theorem integral_id_expGammaMeasure_two_two :
    ∫ x : ℝ, x ∂expGammaMeasure 2 2 = 4 / 9 := by
  rw [integral_id_expGammaMeasure (by norm_num) (by norm_num)]
  norm_num

/-- Regime `(1 < α, 1 < β)` witness: variance of `ExpGamma(2, 2)` is `17 / 324`. -/
theorem variance_id_expGammaMeasure_two_two :
    variance id (expGammaMeasure 2 2) = 17 / 324 := by
  rw [variance_id_expGammaMeasure (by norm_num) (by norm_num)]
  norm_num

end Witnesses

end ProbabilityTheory
