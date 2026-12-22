/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.LogSobolev.Entropy
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Moments.Variance

import PaperLib.Probability.Concentration.Cantelli
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Density Entropy, Density Varentropy, and Salez's Reverse Pinsker Inequality

Entropy, extended and real-valued varentropy, and total variation distance of a probability density
$f : E \to \mathbb{R}$ with respect to a reference measure $\mu$ on a general measurable space $E$,
together with second-moment variance representations, Salez's reverse Pinsker inequality for general
densities, and Bernoulli sharpness witnesses.

## Main declarations

- `densityEntropy`, `densityEVarentropy`, `densityVarentropy`, `densityTV`, and basic APIs
  (`_def`, `_zero_measure`, `_zero`, `_one`, `_const`, `_congr_ae`, `_nonneg`, `klDiv` bridges).
- Second-moment variance: `integral_log_withDensity_eq_densityEntropy`,
  `densityEVarentropy_ne_top`, `densityVarentropy_eq_integral_sub_sq`.
- Total variation: `densityTV_eq_half_integral_abs`, `densityTV_le_one`, `densityTV_eq_iSup_abs`,
  `abs_measureReal_withDensity_sub_le_densityTV`, `measureReal_withDensity_sub_le_densityTV`,
  `densityTV_eq_integral_pos_sub`, `densityTV_eq_integral_sub_pos`.
- Salez bounds: `densityEntropy_le_log_add_sqrt_varentropy`,
  `densityEntropy_le_one_add_sqrt_varentropy_div_one_sub_tv`,
  `densityEntropy_le_one_add_sqrt_varentropy_div`, `*_klDiv_*`.
- `Bool` witnesses: `exists_bool_density_pos_entropy_and_varentropy`,
  `exists_bool_density_sharp_tv_near_one`, `forall_lt_exists_bool_density_entropy_gt`,
  `exists_bool_density_varentropy_div_one_sub_tv_sharp`.

## References

* Justin Salez, *Cutoff for non-negatively curved diffusions*, arXiv:2501.01304 (2025) (source
  licensed under CC BY 4.0).
-/

public noncomputable section

open scoped BigOperators ENNReal NNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Set
open InformationTheory

namespace PaperLib.InformationTheory

/-! ### 1. Density entropy and density varentropy definitions and basic API -/

section DefinitionsAndBasicAPI

variable {E : Type*} [MeasurableSpace E]

/-- Relative entropy $\int_E f \log f\, d\mu$ of a density $f : E \to \mathbb{R}$ w.r.t. $\mu$. -/
@[expose] def densityEntropy (μ : Measure E) (f : E → ℝ) : ℝ := ∫ x, f x * Real.log (f x) ∂μ

/-- Definitional unfolding of `densityEntropy`. -/
lemma densityEntropy_def (μ : Measure E) (f : E → ℝ) :
    densityEntropy μ f = ∫ x, f x * Real.log (f x) ∂μ := rfl

/-- Density entropy with respect to the zero measure vanishes. -/
@[simp, grind =] theorem densityEntropy_zero_measure (f : E → ℝ) :
    densityEntropy (0 : Measure E) f = 0 := by simp [densityEntropy_def]

/-- Density entropy of the zero density vanishes. -/
@[simp, grind =] theorem densityEntropy_zero (μ : Measure E) :
    densityEntropy μ (fun _ ↦ 0) = 0 := by simp [densityEntropy_def]

/-- Density entropy of the unit density vanishes. -/
@[simp, grind =] theorem densityEntropy_one (μ : Measure E) :
    densityEntropy μ (fun _ ↦ 1) = 0 := by simp [densityEntropy_def]

/-- Density entropy of a constant function under an arbitrary measure. -/
theorem densityEntropy_const (μ : Measure E) (c : ℝ) :
    densityEntropy μ (fun _ ↦ c) = μ.real Set.univ * (c * Real.log c) := by
  simp [densityEntropy_def, smul_eq_mul]

/-- Density entropy of a constant function under a probability measure. -/
theorem densityEntropy_const_of_isProbabilityMeasure (μ : Measure E) [IsProbabilityMeasure μ]
    (c : ℝ) : densityEntropy μ (fun _ ↦ c) = c * Real.log c := by simp [densityEntropy_const]

/-- Density entropy respects `μ`-almost-everywhere equality of densities. -/
theorem densityEntropy_congr_ae {μ : Measure E} {f g : E → ℝ} (h : f =ᵐ[μ] g) :
    densityEntropy μ f = densityEntropy μ g :=
  integral_congr_ae (h.mono fun _ hx ↦ by dsimp only; rw [hx])

/-- When $\int_E f\, d\mu = 1$, `densityEntropy μ f` coincides with `μ.entropy f`. -/
theorem densityEntropy_eq_entropy_of_integral_eq_one {μ : Measure E} {f : E → ℝ}
    (hf1 : ∫ x, f x ∂μ = 1) : densityEntropy μ f = μ.entropy f := by
  rw [densityEntropy_def, Measure.entropy_def, hf1, Real.log_one, mul_zero, sub_zero]

/-- On a probability space, a unit-mean nonnegative density with integrable $f \log f$ has
nonnegative `densityEntropy`. -/
theorem densityEntropy_nonneg {μ : Measure E} [IsProbabilityMeasure μ] {f : E → ℝ}
    (hf0 : 0 ≤ᵐ[μ] f) (hf : Integrable f μ) (hf1 : ∫ x, f x ∂μ = 1)
    (hflog : Integrable (fun x ↦ f x * Real.log (f x)) μ) : 0 ≤ densityEntropy μ f :=
  densityEntropy_eq_entropy_of_integral_eq_one hf1 ▸ Measure.entropy_nonneg μ hf0 hf hflog

/-- Bridge to Kullback–Leibler divergence: `klDiv (μ.withDensity (ENNReal.ofReal ∘ f)) μ` equals
`ENNReal.ofReal (densityEntropy μ f)` on a probability space. -/
theorem klDiv_withDensity_eq_ofReal_densityEntropy {μ : Measure E} [IsProbabilityMeasure μ]
    {f : E → ℝ} (hf0 : 0 ≤ᵐ[μ] f) (hf : Integrable f μ)
    (hflog : Integrable (fun x ↦ f x * Real.log (f x)) μ) (hf1 : ∫ x, f x ∂μ = 1) :
    klDiv (μ.withDensity fun x ↦ ENNReal.ofReal (f x)) μ = ENNReal.ofReal (densityEntropy μ f) :=
  densityEntropy_eq_entropy_of_integral_eq_one hf1 ▸
    Measure.klDiv_withDensity_eq_ofReal_entropy hf0 hf hflog hf1

/-- Real-valued Kullback–Leibler divergence of `μ.withDensity (ENNReal.ofReal ∘ f)` with respect
to a probability measure `μ` equals `densityEntropy μ f`. -/
theorem toReal_klDiv_withDensity_eq_densityEntropy {μ : Measure E} [IsProbabilityMeasure μ]
    {f : E → ℝ} (hf0 : 0 ≤ᵐ[μ] f) (hf : Integrable f μ)
    (hflog : Integrable (fun x ↦ f x * Real.log (f x)) μ) (hf1 : ∫ x, f x ∂μ = 1) :
    (klDiv (μ.withDensity fun x ↦ ENNReal.ofReal (f x)) μ).toReal = densityEntropy μ f := by
  rw [klDiv_withDensity_eq_ofReal_densityEntropy hf0 hf hflog hf1,
    ENNReal.toReal_ofReal (densityEntropy_nonneg hf0 hf hf1 hflog)]

/-- Extended nonnegative varentropy $\mathrm{eVar}_{f\, d\mu}(\log f) \in [0, \infty]$. -/
@[expose] def densityEVarentropy (μ : Measure E) (f : E → ℝ) : ℝ≥0∞ :=
  eVar[Real.log ∘ f; μ.withDensity (fun x ↦ ENNReal.ofReal (f x))]

/-- Definitional unfolding of `densityEVarentropy`. -/
lemma densityEVarentropy_def (μ : Measure E) (f : E → ℝ) :
    densityEVarentropy μ f =
      eVar[Real.log ∘ f; μ.withDensity (fun x ↦ ENNReal.ofReal (f x))] := rfl

/-- Extended density varentropy with respect to the zero measure vanishes. -/
@[simp, grind =] theorem densityEVarentropy_zero_measure (f : E → ℝ) :
    densityEVarentropy (0 : Measure E) f = 0 := by simp [densityEVarentropy_def]

/-- Extended density varentropy of the zero density vanishes. -/
@[simp, grind =] theorem densityEVarentropy_zero (μ : Measure E) :
    densityEVarentropy μ (fun _ ↦ 0) = 0 := by simp [densityEVarentropy_def]

/-- Extended density varentropy of the unit density vanishes. -/
@[simp, grind =] theorem densityEVarentropy_one (μ : Measure E) :
    densityEVarentropy μ (fun _ ↦ 1) = 0 := by
  rw [densityEVarentropy_def, show (Real.log ∘ fun _ : E ↦ (1 : ℝ)) = 0 by ext _; simp,
    evariance_zero]

/-- Extended density varentropy of any nonpositive constant vanishes. -/
theorem densityEVarentropy_const_of_nonpos (μ : Measure E) {c : ℝ} (hc : c ≤ 0) :
    densityEVarentropy μ (fun _ ↦ c) = 0 := by
  rw [densityEVarentropy_def, show (fun _ : E ↦ ENNReal.ofReal c) = 0 by
    ext _; simp [ENNReal.ofReal_eq_zero.2 hc], withDensity_zero, evariance_zero_measure]

/-- Extended density varentropy of a constant density inducing a probability measure vanishes. -/
theorem densityEVarentropy_const_of_isProbabilityMeasure (μ : Measure E) (c : ℝ)
    [IsProbabilityMeasure (μ.withDensity fun _ ↦ ENNReal.ofReal c)] :
    densityEVarentropy μ (fun _ ↦ c) = 0 := by
  change eVar[fun _ : E ↦ Real.log c; μ.withDensity fun _ ↦ ENNReal.ofReal c] = 0
  rw [evariance_eq_zero_iff aemeasurable_const]
  exact ae_of_all _ fun _ ↦ by rw [integral_const, probReal_univ, one_smul]

/-- Extended density varentropy respects `μ`-almost-everywhere equality of densities. -/
theorem densityEVarentropy_congr_ae {μ : Measure E} {f g : E → ℝ} (h : f =ᵐ[μ] g) :
    densityEVarentropy μ f = densityEVarentropy μ g := by
  have hwd := withDensity_congr_ae (h.mono fun _ hx ↦ congrArg ENNReal.ofReal hx)
  have hlog : (Real.log ∘ f) =ᵐ[μ.withDensity fun x ↦ ENNReal.ofReal (f x)] (Real.log ∘ g) :=
    (withDensity_absolutelyContinuous μ _).ae_eq (h.mono fun x hx ↦ by simp [hx])
  rw [densityEVarentropy_def, densityEVarentropy_def, ← hwd]; exact evariance_congr hlog

/-- Real-valued varentropy $\mathrm{Var}_{f\, d\mu}(\log f) \in [0, \infty)$ (0 if infinite). -/
@[expose] def densityVarentropy (μ : Measure E) (f : E → ℝ) : ℝ :=
  Var[Real.log ∘ f; μ.withDensity (fun x ↦ ENNReal.ofReal (f x))]

/-- Definitional unfolding of `densityVarentropy`. -/
lemma densityVarentropy_def (μ : Measure E) (f : E → ℝ) :
    densityVarentropy μ f =
      Var[Real.log ∘ f; μ.withDensity (fun x ↦ ENNReal.ofReal (f x))] := rfl

/-- `densityVarentropy μ f` is `(densityEVarentropy μ f).toReal`. -/
lemma densityVarentropy_eq_toReal_densityEVarentropy (μ : Measure E) (f : E → ℝ) :
    densityVarentropy μ f = (densityEVarentropy μ f).toReal := rfl

/-- Real-valued density varentropy is nonnegative. -/
@[simp] theorem densityVarentropy_nonneg (μ : Measure E) (f : E → ℝ) :
    0 ≤ densityVarentropy μ f := variance_nonneg _ _

/-- Real-valued density varentropy with respect to the zero measure vanishes. -/
@[simp, grind =] theorem densityVarentropy_zero_measure (f : E → ℝ) :
    densityVarentropy (0 : Measure E) f = 0 := by simp [densityVarentropy_def]

/-- Real-valued density varentropy of the zero density vanishes. -/
@[simp, grind =] theorem densityVarentropy_zero (μ : Measure E) :
    densityVarentropy μ (fun _ ↦ 0) = 0 := by simp [densityVarentropy_def]

/-- Real-valued density varentropy of the unit density vanishes. -/
@[simp, grind =] theorem densityVarentropy_one (μ : Measure E) :
    densityVarentropy μ (fun _ ↦ 1) = 0 := by simp [densityVarentropy_eq_toReal_densityEVarentropy]

/-- Real-valued density varentropy of any nonpositive constant vanishes. -/
theorem densityVarentropy_const_of_nonpos (μ : Measure E) {c : ℝ} (hc : c ≤ 0) :
    densityVarentropy μ (fun _ ↦ c) = 0 := by
  simp [densityVarentropy_eq_toReal_densityEVarentropy, densityEVarentropy_const_of_nonpos μ hc]

/-- Real-valued density varentropy of a constant density inducing a probability measure vanishes. -/
theorem densityVarentropy_const_of_isProbabilityMeasure (μ : Measure E) (c : ℝ)
    [IsProbabilityMeasure (μ.withDensity fun _ ↦ ENNReal.ofReal c)] :
    densityVarentropy μ (fun _ ↦ c) = 0 := by
  simp [densityVarentropy_eq_toReal_densityEVarentropy,
    densityEVarentropy_const_of_isProbabilityMeasure]

/-- Real-valued density varentropy respects `μ`-almost-everywhere equality of densities. -/
theorem densityVarentropy_congr_ae {μ : Measure E} {f g : E → ℝ} (h : f =ᵐ[μ] g) :
    densityVarentropy μ f = densityVarentropy μ g := by
  rw [densityVarentropy_eq_toReal_densityEVarentropy, densityEVarentropy_congr_ae h]; rfl

end DefinitionsAndBasicAPI

/-! ### 2. Second-moment variance representation for `densityVarentropy` -/

section SecondMoment

variable {E : Type*} [MeasurableSpace E]

private lemma integrable_ennreal_ofReal {μ : Measure E} {f : E → ℝ} (hf : Integrable f μ) :
    Integrable (fun x ↦ ENNReal.ofReal (f x)) μ := by
  refine hf.mono_eNorm hf.aemeasurable.ennreal_ofReal.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  change ENNReal.ofReal (f x) ≤ ‖f x‖ₑ; rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

private lemma integrable_withDensity_ofReal_iff {μ : Measure E} {f g : E → ℝ}
    (hf0 : 0 ≤ᵐ[μ] f) (hf : Integrable f μ) :
    Integrable g (μ.withDensity fun x ↦ ENNReal.ofReal (f x)) ↔
      Integrable (fun x ↦ f x * g x) μ := by
  have hcoe : (fun x ↦ ((f x).toNNReal : ℝ≥0∞)) = fun x ↦ ENNReal.ofReal (f x) := rfl
  rw [← hcoe, integrable_withDensity_iff_integrable_coe_smul₀ hf.aemeasurable.real_toNNReal]
  exact integrable_congr (hf0.mono fun _ hx ↦ by simp [smul_eq_mul, Real.coe_toNNReal _ hx])

private lemma isProbabilityMeasure_withDensity_ofReal {μ : Measure E} {f : E → ℝ}
    (hf0 : 0 ≤ᵐ[μ] f) (hf : Integrable f μ) (hf1 : ∫ x, f x ∂μ = 1) :
    IsProbabilityMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (f x)) := ⟨by
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf hf0, hf1, ENNReal.ofReal_one]⟩

/-- Expectation of `Real.log ∘ f` under `μ.withDensity (ENNReal.ofReal ∘ f)` equals
`densityEntropy μ f`. -/
theorem integral_log_withDensity_eq_densityEntropy {μ : Measure E} {f : E → ℝ}
    (hf0 : 0 ≤ᵐ[μ] f) (hf : Integrable f μ) :
    ∫ x, Real.log (f x) ∂(μ.withDensity fun x ↦ ENNReal.ofReal (f x)) = densityEntropy μ f := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ hf.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), densityEntropy_def]
  exact integral_congr_ae (hf0.mono fun _ hx ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal hx, smul_eq_mul])

private lemma memLp_log_withDensity {μ : Measure E} {f : E → ℝ}
    (hf0 : 0 ≤ᵐ[μ] f) (hf : Integrable f μ)
    (hflog2 : Integrable (fun x ↦ f x * Real.log (f x) ^ 2) μ) :
    MemLp (Real.log ∘ f) 2 (μ.withDensity fun x ↦ ENNReal.ofReal (f x)) := by
  have hm : AEStronglyMeasurable (Real.log ∘ f) (μ.withDensity fun x ↦ ENNReal.ofReal (f x)) :=
    (Real.measurable_log.comp_aemeasurable hf.aemeasurable).aestronglyMeasurable.mono_ac
      (withDensity_absolutelyContinuous μ _)
  exact (memLp_two_iff_integrable_sq hm).2 ((integrable_withDensity_ofReal_iff hf0 hf).2 hflog2)

private lemma integrable_mul_log_of_integrable_mul_log_sq {μ : Measure E} {f : E → ℝ}
    (hf0 : 0 ≤ᵐ[μ] f) (hf : Integrable f μ)
    (hflog2 : Integrable (fun x ↦ f x * Real.log (f x) ^ 2) μ) :
    Integrable (fun x ↦ f x * Real.log (f x)) μ := by
  have hm : AEStronglyMeasurable (fun x ↦ f x * Real.log (f x)) μ :=
    hf.aestronglyMeasurable.mul
      (Real.measurable_log.comp_aemeasurable hf.aemeasurable).aestronglyMeasurable
  have hdom : Integrable (fun x ↦ (1 / 2 : ℝ) * (f x + f x * Real.log (f x) ^ 2)) μ :=
    (hf.add hflog2).const_mul (1 / 2 : ℝ)
  refine hdom.mono' hm (hf0.mono fun x hx ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx]
  have h1 : |Real.log (f x)| ≤ (1 + Real.log (f x) ^ 2) / 2 := by
    nlinarith [sq_nonneg (1 - |Real.log (f x)|), sq_abs (Real.log (f x))]
  exact (mul_le_mul_of_nonneg_left h1 hx).trans_eq (by ring)

/-- Finiteness of extended density varentropy under integrable $f (\log f)^2$. -/
theorem densityEVarentropy_ne_top {μ : Measure E} {f : E → ℝ}
    (hf0 : 0 ≤ᵐ[μ] f) (hf : Integrable f μ) (hf1 : ∫ x, f x ∂μ = 1)
    (hflog2 : Integrable (fun x ↦ f x * Real.log (f x) ^ 2) μ) :
    densityEVarentropy μ f ≠ ⊤ := by
  have _ := isProbabilityMeasure_withDensity_ofReal hf0 hf hf1
  exact evariance_ne_top (memLp_log_withDensity hf0 hf hflog2)

/-- **Second-moment expansion for density varentropy**:
$\mathrm{Var}_{f\, d\mu}(\log f) = \int f (\log f)^2\, d\mu - (\int f \log f\, d\mu)^2$. -/
theorem densityVarentropy_eq_integral_sub_sq {μ : Measure E} {f : E → ℝ}
    (hf0 : 0 ≤ᵐ[μ] f) (hf : Integrable f μ) (hf1 : ∫ x, f x ∂μ = 1)
    (hflog2 : Integrable (fun x ↦ f x * Real.log (f x) ^ 2) μ) :
    densityVarentropy μ f = ∫ x, f x * Real.log (f x) ^ 2 ∂μ - (densityEntropy μ f) ^ 2 := by
  let ν : Measure E := μ.withDensity fun x ↦ ENNReal.ofReal (f x)
  have _ := isProbabilityMeasure_withDensity_ofReal hf0 hf hf1
  rw [densityVarentropy_def, variance_eq_sub (memLp_log_withDensity hf0 hf hflog2),
    show ∫ x, (Real.log ∘ f) x ∂ν = densityEntropy μ f from
      integral_log_withDensity_eq_densityEntropy hf0 hf]
  congr 1; change ∫ x, (Real.log (f x)) ^ 2 ∂ν = ∫ x, f x * Real.log (f x) ^ 2 ∂μ
  rw [integral_withDensity_eq_integral_toReal_smul₀ hf.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (hf0.mono fun _ hx ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal hx, smul_eq_mul])

end SecondMoment

/-! ### 3. Density total variation distance and event/integral representations -/

section DensityTV

variable {E : Type*} [MeasurableSpace E]

/-- Normalized total variation distance $\frac{1}{2} \|f\, d\mu - d\mu\|_{\mathrm{TV}}$. -/
@[expose] def densityTV (μ : Measure E) (f : E → ℝ) : ℝ :=
  (1 / 2 : ℝ) * tvDist (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) μ

/-- Definitional unfolding of `densityTV`. -/
lemma densityTV_def (μ : Measure E) (f : E → ℝ) :
    densityTV μ f = (1 / 2 : ℝ) * tvDist (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) μ := rfl

/-- Density total variation distance is nonnegative. -/
@[simp] theorem densityTV_nonneg (μ : Measure E) (f : E → ℝ) : 0 ≤ densityTV μ f :=
  mul_nonneg (by positivity) tvDist_nonneg

/-- Density total variation with respect to the zero measure vanishes. -/
@[simp, grind =] theorem densityTV_zero_measure (f : E → ℝ) :
    densityTV (0 : Measure E) f = 0 := by simp [densityTV_def]

/-- Density total variation of the unit density vanishes. -/
@[simp, grind =] theorem densityTV_one (μ : Measure E) : densityTV μ (fun _ ↦ 1) = 0 := by
  rw [densityTV_def, show (fun _ : E ↦ ENNReal.ofReal (1 : ℝ)) = 1 by ext _; simp,
    withDensity_one, tvDist_self, mul_zero]

/-- Density total variation of the zero density is $\frac{1}{2}\mu(E)$. -/
theorem densityTV_zero (μ : Measure E) :
    densityTV μ (fun _ ↦ 0) = (1 / 2 : ℝ) * μ.real Set.univ := by
  rw [densityTV_def, show (fun _ : E ↦ ENNReal.ofReal (0 : ℝ)) = 0 by ext _; simp,
    withDensity_zero, tvDist_zero_left]

/-- Density total variation of a constant density under a finite measure. -/
theorem densityTV_const (μ : Measure E) [IsFiniteMeasure μ] (c : ℝ) :
    densityTV μ (fun _ ↦ c) = (1 / 2 : ℝ) * μ.real Set.univ * |1 - max c 0| := by
  rw [densityTV_def, tvDist_withDensity_self_eq_integral
    (integrable_ennreal_ofReal (integrable_const c))]
  have htoReal : (ENNReal.ofReal c).toReal = max c 0 := by
    rcases le_total c 0 with hc | hc
    · simp [ENNReal.ofReal_eq_zero.2 hc, max_eq_right hc]
    · simp [ENNReal.toReal_ofReal hc, max_eq_left hc]
  simp_rw [htoReal, integral_const, smul_eq_mul]; ring

/-- Density total variation respects `μ`-almost-everywhere equality of densities. -/
theorem densityTV_congr_ae {μ : Measure E} {f g : E → ℝ} (h : f =ᵐ[μ] g) :
    densityTV μ f = densityTV μ g := by
  rw [densityTV_def, densityTV_def, withDensity_congr_ae (h.mono fun _ hx ↦ congrArg _ hx)]

/-- **Scheffé $L^1$ formula for density total variation**:
`densityTV μ f = (1 / 2 : ℝ) * ∫ x, |f x - 1| ∂μ`. -/
theorem densityTV_eq_half_integral_abs {μ : Measure E} [IsFiniteMeasure μ] {f : E → ℝ}
    (hf0 : 0 ≤ᵐ[μ] f) (hf : Integrable f μ) :
    densityTV μ f = (1 / 2 : ℝ) * ∫ x, |f x - 1| ∂μ := by
  rw [densityTV_def, tvDist_withDensity_self_eq_integral (integrable_ennreal_ofReal hf)]
  exact congrArg _ (integral_congr_ae (hf0.mono fun _ hx ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal hx, abs_sub_comm]))

/-- For a unit-mean nonnegative density on a probability space, `densityTV μ f ≤ 1`. -/
theorem densityTV_le_one {μ : Measure E} [IsProbabilityMeasure μ] {f : E → ℝ}
    (hf0 : 0 ≤ᵐ[μ] f) (hf : Integrable f μ) (hf1 : ∫ x, f x ∂μ = 1) :
    densityTV μ f ≤ 1 := by
  have _ := isProbabilityMeasure_withDensity_ofReal hf0 hf hf1
  have hle := tvDist_le_add (μ := μ.withDensity fun x ↦ ENNReal.ofReal (f x)) (ν := μ)
  rw [probReal_univ, probReal_univ] at hle; rw [densityTV_def]; linarith

/-- Every measurable event satisfies `|(μ.withDensity (ENNReal.ofReal ∘ f)).real A - μ.real A| ≤
densityTV μ f` on a probability space. -/
theorem abs_measureReal_withDensity_sub_le_densityTV {μ : Measure E} [IsProbabilityMeasure μ]
    {f : E → ℝ} (hf0 : 0 ≤ᵐ[μ] f) (hf : Integrable f μ) (hf1 : ∫ x, f x ∂μ = 1)
    {A : Set E} (hA : MeasurableSet A) :
    |(μ.withDensity fun x ↦ ENNReal.ofReal (f x)).real A - μ.real A| ≤ densityTV μ f := by
  let ν : Measure E := μ.withDensity fun x ↦ ENNReal.ofReal (f x)
  have _ : IsProbabilityMeasure ν := isProbabilityMeasure_withDensity_ofReal hf0 hf hf1
  have hetv := etvDist_eq_two_mul_iSup_sub (μ := ν) (ν := μ) (by simp)
  have hsub_le : ∀ {B : Set E}, MeasurableSet B → ν.real B - μ.real B ≤ densityTV μ f := by
    intro B hB
    by_cases hle : ν B ≤ μ B
    · exact (sub_nonpos.2 (ENNReal.toReal_mono (measure_ne_top _ _) hle)).trans
        (densityTV_nonneg μ f)
    · have hlt : μ B ≤ ν B := (lt_of_not_ge hle).le
      have h2 : 2 * ENNReal.ofReal (ν.real B - μ.real B) ≤ etvDist ν μ := by
        rw [hetv, Measure.real, Measure.real, ← ENNReal.toReal_sub_of_le hlt (measure_ne_top _ _),
          ENNReal.ofReal_toReal (ENNReal.sub_ne_top (measure_ne_top _ _))]
        exact mul_le_mul_of_nonneg_left
          (le_iSup₂ (f := fun (S : Set E) (_ : MeasurableSet S) ↦ ν S - μ S) B hB) zero_le
      have hr2 := ENNReal.toReal_mono (etvDist_ne_top ν μ) h2
      have hsub_nn : 0 ≤ ν.real B - μ.real B := by
        rw [Measure.real, Measure.real]
        exact sub_nonneg.2 (ENNReal.toReal_mono (measure_ne_top _ _) hlt)
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hsub_nn] at hr2
      change 2 * (ν.real B - μ.real B) ≤ tvDist ν μ at hr2
      rw [densityTV_def]; linarith
  refine abs_le.2 ⟨?_, hsub_le hA⟩
  have hνc : ν.real A + ν.real Aᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right hA.compl, Set.union_compl_self, probReal_univ]
  have hμc : μ.real A + μ.real Aᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right hA.compl, Set.union_compl_self, probReal_univ]
  linarith [hsub_le hA.compl]

/-- Eventwise excess bound: `(μ.withDensity (ENNReal.ofReal ∘ f)).real A - μ.real A ≤
densityTV μ f` for every measurable set `A`. -/
theorem measureReal_withDensity_sub_le_densityTV {μ : Measure E} [IsProbabilityMeasure μ]
    {f : E → ℝ} (hf0 : 0 ≤ᵐ[μ] f) (hf : Integrable f μ) (hf1 : ∫ x, f x ∂μ = 1)
    {A : Set E} (hA : MeasurableSet A) :
    (μ.withDensity fun x ↦ ENNReal.ofReal (f x)).real A - μ.real A ≤ densityTV μ f :=
  (le_abs_self _).trans (abs_measureReal_withDensity_sub_le_densityTV hf0 hf hf1 hA)

/-- **Variational characterization of density total variation**: on a probability space, for a
unit-mean nonnegative density $f$, `densityTV μ f` equals the supremum of
`|(μ.withDensity (ENNReal.ofReal ∘ f)).real A - μ.real A|` over measurable sets `A`. -/
theorem densityTV_eq_iSup_abs {μ : Measure E} [IsProbabilityMeasure μ] {f : E → ℝ}
    (hf0 : 0 ≤ᵐ[μ] f) (hf : Integrable f μ) (hf1 : ∫ x, f x ∂μ = 1) :
    densityTV μ f = ⨆ (A : Set E) (_ : MeasurableSet A),
      |(μ.withDensity fun x ↦ ENNReal.ofReal (f x)).real A - μ.real A| := by
  let ν : Measure E := μ.withDensity fun x ↦ ENNReal.ofReal (f x)
  have _ : IsProbabilityMeasure ν := isProbabilityMeasure_withDensity_ofReal hf0 hf hf1
  let S : ℝ := ⨆ (A : Set E) (_ : MeasurableSet A), |ν.real A - μ.real A|
  have hinner_le : ∀ A : Set E,
      (⨆ (_ : MeasurableSet A), |ν.real A - μ.real A|) ≤ densityTV μ f := fun A ↦ by
    by_cases hA : MeasurableSet A
    · rw [@ciSup_const _ (MeasurableSet A) _ ⟨hA⟩ _]
      exact abs_measureReal_withDensity_sub_le_densityTV hf0 hf hf1 hA
    · simp [hA, densityTV_nonneg]
  have hbdd : BddAbove (range fun A : Set E ↦ ⨆ (_ : MeasurableSet A), |ν.real A - μ.real A|) :=
    ⟨densityTV μ f, by rintro _ ⟨A, rfl⟩; exact hinner_le A⟩
  have hS_ge_zero : 0 ≤ S := (abs_nonneg _).trans
    ((@ciSup_const _ (MeasurableSet (Set.univ : Set E)) _ ⟨MeasurableSet.univ⟩ _).symm.trans_le
      (le_ciSup hbdd Set.univ))
  have hiSup_le : (⨆ (A : Set E) (_ : MeasurableSet A), ν A - μ A) ≤ ENNReal.ofReal S := by
    refine iSup₂_le fun A hA ↦ ?_
    have hA_le : |ν.real A - μ.real A| ≤ S :=
      (@ciSup_const _ (MeasurableSet A) _ ⟨hA⟩ |ν.real A - μ.real A|) ▸ le_ciSup hbdd A
    by_cases hle : ν A ≤ μ A
    · simp [tsub_eq_zero_of_le hle]
    · have hlt : μ A ≤ ν A := (lt_of_not_ge hle).le
      rw [show ν A - μ A = ENNReal.ofReal (ν.real A - μ.real A) by
        rw [Measure.real, Measure.real, ← ENNReal.toReal_sub_of_le hlt (measure_ne_top _ _),
          ENNReal.ofReal_toReal (ENNReal.sub_ne_top (measure_ne_top _ _))]]
      exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans hA_le)
  have hr2 := ENNReal.toReal_mono (by finiteness)
    ((etvDist_eq_two_mul_iSup_sub (μ := ν) (ν := μ) (by simp)) ▸
      mul_le_mul_of_nonneg_left hiSup_le zero_le : etvDist ν μ ≤ 2 * ENNReal.ofReal S)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hS_ge_zero] at hr2
  change tvDist ν μ ≤ 2 * S at hr2
  exact le_antisymm (by rw [densityTV_def]; linarith) (ciSup_le hinner_le)

private lemma integral_max_sub_eq_integral_sub_max {μ : Measure E} [IsProbabilityMeasure μ]
    {f : E → ℝ} (hf : Integrable f μ) (hf1 : ∫ x, f x ∂μ = 1) :
    ∫ x, max (f x - 1) 0 ∂μ = ∫ x, max (1 - f x) 0 ∂μ := by
  have hdecomp : (fun x ↦ f x - 1) = fun x ↦ max (f x - 1) 0 - max (1 - f x) 0 := by
    ext x; rcases le_total (f x) 1 with h | h
    · rw [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]; ring
    · rw [max_eq_left (sub_nonneg.2 h), max_eq_right (sub_nonpos.2 h)]; ring
  have hint0 : ∫ x, (f x - 1) ∂μ = 0 := by
    rw [integral_sub hf (integrable_const 1), hf1, integral_const, probReal_univ, smul_eq_mul,
      mul_one, sub_self]
  have hsplit : ∫ x, (f x - 1) ∂μ = ∫ x, max (f x - 1) 0 ∂μ - ∫ x, max (1 - f x) 0 ∂μ := by
    conv_lhs => rw [hdecomp]
    exact integral_sub (hf.sub (integrable_const 1)).pos_part
      ((integrable_const 1).sub hf).pos_part
  linarith

/-- Positive-excess Scheffé integral formula: `densityTV μ f = ∫ x, max (f x - 1) 0 ∂μ`. -/
theorem densityTV_eq_integral_pos_sub {μ : Measure E} [IsProbabilityMeasure μ] {f : E → ℝ}
    (hf0 : 0 ≤ᵐ[μ] f) (hf : Integrable f μ) (hf1 : ∫ x, f x ∂μ = 1) :
    densityTV μ f = ∫ x, max (f x - 1) 0 ∂μ := by
  have hpos : Integrable (fun x ↦ max (f x - 1) 0) μ := (hf.sub (integrable_const 1)).pos_part
  have hneg : Integrable (fun x ↦ max (1 - f x) 0) μ := ((integrable_const 1).sub hf).pos_part
  have habs : (fun x ↦ |f x - 1|) = fun x ↦ max (f x - 1) 0 + max (1 - f x) 0 := by
    ext x; rcases le_total (f x) 1 with h | h
    · rw [abs_of_nonpos (sub_nonpos.2 h), max_eq_right (sub_nonpos.2 h),
        max_eq_left (sub_nonneg.2 h)]; ring
    · rw [abs_of_nonneg (sub_nonneg.2 h), max_eq_left (sub_nonneg.2 h),
        max_eq_right (sub_nonpos.2 h)]; ring
  rw [densityTV_eq_half_integral_abs hf0 hf, habs, integral_add hpos hneg,
    ← integral_max_sub_eq_integral_sub_max hf hf1]; ring

/-- Negative-excess Scheffé integral formula: `densityTV μ f = ∫ x, max (1 - f x) 0 ∂μ`. -/
theorem densityTV_eq_integral_sub_pos {μ : Measure E} [IsProbabilityMeasure μ] {f : E → ℝ}
    (hf0 : 0 ≤ᵐ[μ] f) (hf : Integrable f μ) (hf1 : ∫ x, f x ∂μ = 1) :
    densityTV μ f = ∫ x, max (1 - f x) 0 ∂μ := by
  rw [densityTV_eq_integral_pos_sub hf0 hf hf1, integral_max_sub_eq_integral_sub_max hf hf1]

end DensityTV

/-! ### 4. Salez's reverse Pinsker inequality -/

section ReversePinsker

variable {E : Type*} [MeasurableSpace E]

private lemma probReal_le_variance_div_of_ae_le {ν : Measure E} [IsProbabilityMeasure ν]
    {Z : E → ℝ} (hZ : MemLp Z 2 ν) {S : Set E} (hS : MeasurableSet S) {t : ℝ} (ht : 0 < t)
    (hbound : ∀ᵐ x ∂(ν.restrict S), Z x ≤ ν[Z] - t) :
    ν.real S ≤ Var[Z; ν] / (Var[Z; ν] + t ^ 2) := by
  have hae : S ≤ᵐ[ν] {x | Z x ≤ ν[Z] - t} := by
    rw [ae_restrict_iff' hS] at hbound
    exact hbound
  have hmono : ν.real S ≤ ν.real {x | Z x ≤ ν[Z] - t} := by
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono_ae hae)
  exact hmono.trans (ProbabilityTheory.measureReal_le_integral_sub_le_variance_div hZ ht)

/-- **Salez's Chebyshev/Cantelli reverse Pinsker inequality for general densities**:
if $\mu$ is a probability measure and $f \ge 0$ satisfies $\int_E f\, d\mu = 1$,
$f (\log f)^2 \in L^1(\mu)$, and $d_{\mathrm{TV}}(f\, d\mu, \mu) < 1$, then
$$D(f\, d\mu \Vert \mu) \le \log\!\left(\frac{2}{1 - d_{\mathrm{TV}}}\right) +
  \sqrt{\frac{\mathrm{Var}_{f\, d\mu}(\log f)\,(1 + d_{\mathrm{TV}})}{1 - d_{\mathrm{TV}}}}.$$ -/
theorem densityEntropy_le_log_add_sqrt_varentropy {μ : Measure E} [IsProbabilityMeasure μ]
    {f : E → ℝ} (hf0 : 0 ≤ᵐ[μ] f) (hf : Integrable f μ) (hf1 : ∫ x, f x ∂μ = 1)
    (hflog2 : Integrable (fun x ↦ f x * Real.log (f x) ^ 2) μ)
    (htv : densityTV μ f < 1) :
    densityEntropy μ f ≤ Real.log (2 / (1 - densityTV μ f)) +
      Real.sqrt (densityVarentropy μ f * (1 + densityTV μ f) / (1 - densityTV μ f)) := by
  set tv : ℝ := densityTV μ f; set K : ℝ := densityEntropy μ f
  set V : ℝ := densityVarentropy μ f; set ε : ℝ := 1 - tv
  have hε_pos : 0 < ε := sub_pos.2 htv
  set M : ℝ := 2 / ε
  have hM_gt1 : 1 < M := by
    rw [lt_div_iff₀ hε_pos]; linarith [sub_le_self 1 (densityTV_nonneg μ f)]
  have hlogM_pos : 0 < Real.log M := Real.log_pos hM_gt1
  by_cases hK : K ≤ Real.log M
  · exact hK.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  · push Not at hK
    set t : ℝ := K - Real.log M; have ht_pos : 0 < t := sub_pos.2 hK
    let ν : Measure E := μ.withDensity fun x ↦ ENNReal.ofReal (f x)
    have _ : IsProbabilityMeasure ν := isProbabilityMeasure_withDensity_ofReal hf0 hf hf1
    have hZ_mean : ν[Real.log ∘ f] = K := integral_log_withDensity_eq_densityEntropy hf0 hf
    let f' : E → ℝ := hf.aemeasurable.mk f; let A : Set E := {x : E | M < f' x}; let B := Aᶜ
    have hA_meas : MeasurableSet A :=
      measurableSet_lt measurable_const hf.aemeasurable.measurable_mk
    have hB_meas : MeasurableSet B := hA_meas.compl
    have hM_le_fA : ∀ᵐ x ∂(μ.restrict A), M ≤ f x := by
      filter_upwards [ae_restrict_mem hA_meas, ae_restrict_of_ae hf.aemeasurable.ae_eq_mk]
        with x hxA hxeq; rw [Set.mem_ofPred_eq] at hxA; linarith
    have hMμA : M * μ.real A ≤ 1 := by
      calc M * μ.real A = ∫ _ in A, M ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ x in A, f x ∂μ :=
            setIntegral_mono_ae_restrict integrableOn_const hf.integrableOn hM_le_fA
        _ ≤ ∫ x, f x ∂μ := setIntegral_le_integral hf hf0
        _ = 1 := hf1
    have hμA_le : μ.real A ≤ ε / 2 := by
      have h1 : μ.real A ≤ 1 / M := (le_div_iff₀' (by linarith)).2 hMμA
      have h3 : 1 / M = ε / 2 := by dsimp only [M]; field_simp [hε_pos.ne']
      linarith
    have htv_bound := measureReal_withDensity_sub_le_densityTV hf0 hf hf1 hA_meas
    have hνB_ge : ε / 2 ≤ ν.real B := by
      have hc : ν.real A + ν.real B = 1 := by
        rw [← measureReal_union disjoint_compl_right hB_meas, Set.union_compl_self, probReal_univ]
      linarith [show (1 + tv) / 2 = ε / 2 + tv by dsimp only [ε]; ring]
    have hνB_pos : 0 < ν.real B := by linarith
    have hf'_le_on_B : ∀ᵐ x ∂(ν.restrict B), (Real.log ∘ f) x ≤ ν[Real.log ∘ f] - t := by
      have h3ν : ∀ᵐ x ∂ν, 0 ≤ f x :=
        ae_iff.2 (withDensity_absolutelyContinuous μ _ (ae_iff.1 hf0))
      filter_upwards [ae_restrict_mem hB_meas,
        ae_restrict_of_ae ((withDensity_absolutelyContinuous μ _).ae_eq
          hf.aemeasurable.ae_eq_mk), ae_restrict_of_ae h3ν] with x hxB hxeq hx0
      rw [Set.mem_ofPred_eq] at hxB
      have hfx_le : f x ≤ M := by change ¬ (M < f' x) at hxB; linarith
      rw [hZ_mean]; change Real.log (f x) ≤ K - t
      rw [show K - t = Real.log M by dsimp only [t]; ring]
      rcases eq_or_lt_of_le hx0 with hfx0 | hfx_pos
      · rw [← hfx0, Real.log_zero]; exact hlogM_pos.le
      · exact Real.log_le_log hfx_pos hfx_le
    have hcant := probReal_le_variance_div_of_ae_le
      (memLp_log_withDensity hf0 hf hflog2) hB_meas ht_pos hf'_le_on_B
    have hV_eq : Var[Real.log ∘ f; ν] = V := rfl
    rw [hV_eq, le_div_iff₀ (by linarith [densityVarentropy_nonneg μ f, sq_pos_of_pos ht_pos])]
      at hcant
    have hratio : (1 - ν.real B) / ν.real B ≤ (1 + tv) / ε := by
      rw [show (1 - ν.real B) / ν.real B = (ν.real B)⁻¹ - 1 by field_simp [hνB_pos.ne'],
        show (1 + tv) / ε = (ε / 2)⁻¹ - 1 by dsimp only [ε]; field_simp [hε_pos.ne']; ring]
      gcongr
    have ht_sq_le : t ^ 2 ≤ V * (1 + tv) / ε := by
      have hdiv : t ^ 2 ≤ V * ((1 - ν.real B) / ν.real B) := by
        rw [← mul_div_assoc, le_div_iff₀ hνB_pos]; linarith
      linarith [mul_le_mul_of_nonneg_left hratio (densityVarentropy_nonneg μ f),
        show V * ((1 + tv) / ε) = V * (1 + tv) / ε by ring]
    have ht_le : t ≤ Real.sqrt (V * (1 + tv) / ε) := Real.le_sqrt_of_sq_le ht_sq_le
    dsimp only [t] at ht_le; linarith

/-- **Polynomial-denominator form of Salez's reverse Pinsker inequality**:
$$D(f\, d\mu \Vert \mu) \le
\frac{1 + \sqrt{\mathrm{Var}_{f\, d\mu}(\log f)}}{1 - d_{\mathrm{TV}}(f\, d\mu, \mu)}.$$ -/
theorem densityEntropy_le_one_add_sqrt_varentropy_div_one_sub_tv {μ : Measure E}
    [IsProbabilityMeasure μ] {f : E → ℝ} (hf0 : 0 ≤ᵐ[μ] f) (hf : Integrable f μ)
    (hf1 : ∫ x, f x ∂μ = 1) (hflog2 : Integrable (fun x ↦ f x * Real.log (f x) ^ 2) μ)
    (htv : densityTV μ f < 1) :
    densityEntropy μ f ≤ (1 + Real.sqrt (densityVarentropy μ f)) / (1 - densityTV μ f) := by
  set tv : ℝ := densityTV μ f
  set V : ℝ := densityVarentropy μ f
  set ε : ℝ := 1 - tv
  have hε_pos : 0 < ε := sub_pos.2 htv
  have hlog_le : Real.log (2 / ε) ≤ 1 / ε := by
    rw [Real.log_div two_ne_zero hε_pos.ne']
    have hinv : -Real.log ε ≤ 1 / ε - 1 := by
      rw [← Real.log_inv, one_div]; exact Real.log_le_sub_one_of_pos (inv_pos.2 hε_pos)
    linarith [Real.log_le_sub_one_of_pos zero_lt_two]
  have hsqrt_le : Real.sqrt (V * (1 + tv) / ε) ≤ Real.sqrt V / ε := by
    have hcoef : (1 + tv) / ε ≤ 1 / ε ^ 2 := by
      rw [div_le_div_iff₀ hε_pos (sq_pos_of_pos hε_pos)]
      nlinarith [sq_nonneg (1 - ε), show 1 * ε - (1 + tv) * ε ^ 2 = ε * (1 - ε) ^ 2 by
        dsimp only [ε]; ring]
    have hrad : V * (1 + tv) / ε ≤ V / ε ^ 2 := by
      calc V * (1 + tv) / ε = V * ((1 + tv) / ε) := by ring
        _ ≤ V * (1 / ε ^ 2) := mul_le_mul_of_nonneg_left hcoef (densityVarentropy_nonneg μ f)
        _ = V / ε ^ 2 := by ring
    calc Real.sqrt (V * (1 + tv) / ε) ≤ Real.sqrt (V / ε ^ 2) := Real.sqrt_le_sqrt hrad
      _ = Real.sqrt V / ε := by rw [Real.sqrt_div (densityVarentropy_nonneg μ f), Real.sqrt_sq
        hε_pos.le]
  have hmain := densityEntropy_le_log_add_sqrt_varentropy hf0 hf hf1 hflog2 htv
  linarith [show 1 / ε + Real.sqrt V / ε = (1 + Real.sqrt V) / ε by ring]

/-- Parametric margin version of Salez's reverse Pinsker inequality: if
`densityTV μ f ≤ 1 - ε` with `0 < ε`, then
`densityEntropy μ f ≤ (1 + Real.sqrt (densityVarentropy μ f)) / ε`. -/
theorem densityEntropy_le_one_add_sqrt_varentropy_div {μ : Measure E} [IsProbabilityMeasure μ]
    {f : E → ℝ} {ε : ℝ} (hf0 : 0 ≤ᵐ[μ] f) (hf : Integrable f μ) (hf1 : ∫ x, f x ∂μ = 1)
    (hflog2 : Integrable (fun x ↦ f x * Real.log (f x) ^ 2) μ)
    (hε : 0 < ε) (htv : densityTV μ f ≤ 1 - ε) :
    densityEntropy μ f ≤ (1 + Real.sqrt (densityVarentropy μ f)) / ε :=
  (densityEntropy_le_one_add_sqrt_varentropy_div_one_sub_tv hf0 hf hf1 hflog2 (by linarith)).trans
    (div_le_div_of_nonneg_left (by positivity) hε (by linarith))

/-- Kullback–Leibler form of Salez's reverse Pinsker inequality. -/
theorem toReal_klDiv_withDensity_le_log_add_sqrt_varentropy {μ : Measure E} [IsProbabilityMeasure μ]
    {f : E → ℝ} (hf0 : 0 ≤ᵐ[μ] f) (hf : Integrable f μ) (hf1 : ∫ x, f x ∂μ = 1)
    (hflog2 : Integrable (fun x ↦ f x * Real.log (f x) ^ 2) μ)
    (htv : densityTV μ f < 1) :
    (klDiv (μ.withDensity fun x ↦ ENNReal.ofReal (f x)) μ).toReal ≤
      Real.log (2 / (1 - densityTV μ f)) +
        Real.sqrt (densityVarentropy μ f * (1 + densityTV μ f) / (1 - densityTV μ f)) := by
  rw [toReal_klDiv_withDensity_eq_densityEntropy hf0 hf
    (integrable_mul_log_of_integrable_mul_log_sq hf0 hf hflog2) hf1]
  exact densityEntropy_le_log_add_sqrt_varentropy hf0 hf hf1 hflog2 htv

/-- `ℝ≥0∞`-valued Kullback–Leibler form of Salez's polynomial reverse Pinsker bound. -/
theorem klDiv_withDensity_le_ofReal_one_add_sqrt_varentropy_div {μ : Measure E}
    [IsProbabilityMeasure μ] {f : E → ℝ} {ε : ℝ} (hf0 : 0 ≤ᵐ[μ] f) (hf : Integrable f μ)
    (hf1 : ∫ x, f x ∂μ = 1) (hflog2 : Integrable (fun x ↦ f x * Real.log (f x) ^ 2) μ)
    (hε : 0 < ε) (htv : densityTV μ f ≤ 1 - ε) :
    klDiv (μ.withDensity fun x ↦ ENNReal.ofReal (f x)) μ ≤
      ENNReal.ofReal ((1 + Real.sqrt (densityVarentropy μ f)) / ε) := by
  rw [klDiv_withDensity_eq_ofReal_densityEntropy hf0 hf
    (integrable_mul_log_of_integrable_mul_log_sq hf0 hf hflog2) hf1]
  exact ENNReal.ofReal_le_ofReal
    (densityEntropy_le_one_add_sqrt_varentropy_div hf0 hf hf1 hflog2 hε htv)

end ReversePinsker

/-! ### 5. Non-vacuity and sharpness witnesses on `Bool` -/

section Witnesses

private lemma bernoulli_density_setup {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    let pI : unitInterval := ⟨p, hp0.le, hp1.le⟩
    let μ : Measure Bool := Ber(true, false, pI)
    let f : Bool → ℝ := fun b ↦ if b then q / p else (1 - q) / (1 - p)
    (∀ b, 0 ≤ f b) ∧ Integrable f μ ∧ ∫ b, f b ∂μ = 1 ∧
      Integrable (fun b ↦ f b * Real.log (f b) ^ 2) μ ∧
      densityEntropy μ f = q * Real.log (q / p) + (1 - q) * Real.log ((1 - q) / (1 - p)) ∧
      densityVarentropy μ f =
        q * (1 - q) * (Real.log (q / p) - Real.log ((1 - q) / (1 - p))) ^ 2 ∧
      densityTV μ f = |q - p| := by
  intro pI μ f
  have h1mp : 0 < 1 - p := sub_pos.2 hp1
  have hnn : ∀ b, 0 ≤ f b := fun b ↦ by
    cases b <;> dsimp [f]
    · exact div_nonneg (sub_nonneg.2 hq1) h1mp.le
    · exact div_nonneg hq0 hp0.le
  have hf_int := integrable_bernoulliMeasure true false pI f
  have hf_one : ∫ b, f b ∂μ = 1 := by
    rw [integral_bernoulliMeasure]; simp only [f, pI, Bool.false_eq_true, ↓reduceIte, smul_eq_mul]
    field_simp [hp0.ne', h1mp.ne']; ring
  have hflog2_int := integrable_bernoulliMeasure true false pI (fun b ↦ f b * Real.log (f b) ^ 2)
  have hent : densityEntropy μ f =
      q * Real.log (q / p) + (1 - q) * Real.log ((1 - q) / (1 - p)) := by
    rw [densityEntropy_def, integral_bernoulliMeasure]
    simp only [f, pI, Bool.false_eq_true, ↓reduceIte, smul_eq_mul]; field_simp [hp0.ne', h1mp.ne']
  have hvar : densityVarentropy μ f =
      q * (1 - q) * (Real.log (q / p) - Real.log ((1 - q) / (1 - p))) ^ 2 := by
    rw [densityVarentropy_eq_integral_sub_sq (ae_of_all _ hnn) hf_int hf_one hflog2_int,
      integral_bernoulliMeasure, hent]
    simp only [f, pI, Bool.false_eq_true, ↓reduceIte, smul_eq_mul]
    rw [show p * ((q / p) * Real.log (q / p) ^ 2) +
        (1 - p) * (((1 - q) / (1 - p)) * Real.log ((1 - q) / (1 - p)) ^ 2) =
        q * Real.log (q / p) ^ 2 + (1 - q) * Real.log ((1 - q) / (1 - p)) ^ 2 by
      field_simp [hp0.ne', h1mp.ne']]; ring
  have htv : densityTV μ f = |q - p| := by
    rw [densityTV_eq_half_integral_abs (ae_of_all _ hnn) hf_int, integral_bernoulliMeasure]
    simp only [f, pI, Bool.false_eq_true, ↓reduceIte, smul_eq_mul]
    rw [show p * |q / p - 1| = |q - p| by
      rw [← abs_of_pos hp0, ← abs_mul, abs_of_pos hp0]; congr 1; field_simp [hp0.ne'],
      show (1 - p) * |(1 - q) / (1 - p) - 1| = |q - p| by
      rw [← abs_of_pos h1mp, ← abs_mul, abs_of_pos h1mp, abs_sub_comm]
      congr 1; field_simp [h1mp.ne']; ring]; ring
  exact ⟨hnn, hf_int, hf_one, hflog2_int, hent, hvar, htv⟩

/-- **Non-vacuity witness on `Bool`**: under the uniform Bernoulli measure $\mu$ on `Bool`, the
tilted density $f(\mathrm{true}) = 1/2$, $f(\mathrm{false}) = 3/2$ has strictly positive finite
entropy, strictly positive finite varentropy, and nontrivial total variation $1/4 \in (0, 1)$. -/
theorem exists_bool_density_pos_entropy_and_varentropy :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (f : Bool → ℝ),
      0 ≤ᵐ[μ] f ∧ Integrable f μ ∧ ∫ b, f b ∂μ = 1 ∧
      Integrable (fun b ↦ f b * Real.log (f b) ^ 2) μ ∧
      0 < densityEntropy μ f ∧ densityEVarentropy μ f ≠ ⊤ ∧
      0 < densityVarentropy μ f ∧ 0 < densityTV μ f ∧ densityTV μ f < 1 := by
  obtain ⟨hnn, hf_int, hf_one, hflog2_int, hent, hvar, htv⟩ :=
    bernoulli_density_setup (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
  let μ : Measure Bool := Ber(true, false, ⟨1 / 2, by norm_num, by norm_num⟩)
  let f : Bool → ℝ := fun b ↦ if b then (1 / 4) / (1 / 2) else (1 - 1 / 4) / (1 - 1 / 2)
  have hent_pos : 0 < densityEntropy μ f := by
    rw [hent, show (1 / 4 : ℝ) * Real.log ((1 / 4) / (1 / 2)) +
        (1 - 1 / 4) * Real.log ((1 - 1 / 4) / (1 - 1 / 2)) = (1 / 4 : ℝ) * Real.log (27 / 16) by
      rw [show (1 / 4 : ℝ) / (1 / 2) = 2⁻¹ by norm_num, Real.log_inv,
        show (1 - (1 / 4 : ℝ)) / (1 - 1 / 2) = 3 / 2 by norm_num,
        Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
        show (27 : ℝ) = 3 ^ 3 by norm_num, Real.log_pow,
        show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; push_cast; ring]
    exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hvar_pos : 0 < densityVarentropy μ f := by
    rw [hvar, show Real.log ((1 / 4 : ℝ) / (1 / 2)) - Real.log ((1 - 1 / 4) / (1 - 1 / 2)) =
        -Real.log 3 by
      rw [← Real.log_div (by norm_num) (by norm_num),
        show ((1 / 4 : ℝ) / (1 / 2)) / ((1 - 1 / 4) / (1 - 1 / 2)) = 3⁻¹ by norm_num,
        Real.log_inv], neg_sq]
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num); positivity
  refine ⟨μ, inferInstance, f, ae_of_all _ hnn, hf_int, hf_one, hflog2_int, hent_pos,
    densityEVarentropy_ne_top (ae_of_all _ hnn) hf_int hf_one hflog2_int, hvar_pos,
    by rw [htv]; norm_num, by rw [htv]; norm_num⟩

/-- **Exact logarithmic sharpness as $d_{\mathrm{TV}} \to 1$**: for every $p \in (0, 1)$, the
point-mass density $f(\mathrm{true}) = 1/p$, $f(\mathrm{false}) = 0$ against
$\mathrm{Ber}(p)$ on `Bool` satisfies $d_{\mathrm{TV}} = 1 - p$, $\mathrm{Var} = 0$,
$D = \log(1/p)$, and attains Salez's upper bound up to the additive constant $\log 2$. -/
theorem exists_bool_density_sharp_tv_near_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (f : Bool → ℝ),
      0 ≤ᵐ[μ] f ∧ Integrable f μ ∧ ∫ b, f b ∂μ = 1 ∧
      Integrable (fun b ↦ f b * Real.log (f b) ^ 2) μ ∧
      densityTV μ f = 1 - p ∧ densityVarentropy μ f = 0 ∧
      densityEntropy μ f = Real.log (1 / p) ∧
      Real.log (2 / (1 - densityTV μ f)) +
          Real.sqrt (densityVarentropy μ f * (1 + densityTV μ f) / (1 - densityTV μ f)) -
        densityEntropy μ f = Real.log 2 := by
  obtain ⟨hnn, hf_int, hf_one, hflog2_int, hent, hvar, htv⟩ :=
    bernoulli_density_setup hp0 hp1 zero_le_one le_rfl
  let μ : Measure Bool := Ber(true, false, ⟨p, hp0.le, hp1.le⟩)
  let f : Bool → ℝ := fun b ↦ if b then 1 / p else (1 - 1) / (1 - p)
  have hent_val : densityEntropy μ f = Real.log (1 / p) := by simpa [f] using hent
  have hvar_val : densityVarentropy μ f = 0 := by simpa [f] using hvar
  have htv_val : densityTV μ f = 1 - p := by simpa [f, abs_of_pos (sub_pos.2 hp1)] using htv
  refine ⟨μ, inferInstance, f, ae_of_all _ hnn, hf_int, hf_one, hflog2_int, htv_val, hvar_val,
    hent_val, ?_⟩
  rw [htv_val, hvar_val, hent_val]
  simp only [zero_mul, zero_div, Real.sqrt_zero, add_zero, sub_sub_cancel]
  rw [Real.log_div two_ne_zero hp0.ne', Real.log_div one_ne_zero hp0.ne', Real.log_one]; ring

/-- Unboundedness of `densityEntropy` under `densityTV < 1`: for every $C \in \mathbb{R}$, there
exist a probability measure $\mu$ and density $f$ on `Bool` with $d_{\mathrm{TV}} < 1$ and
$C < D(f\, d\mu \Vert \mu)$. -/
theorem forall_lt_exists_bool_density_entropy_gt (C : ℝ) :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (f : Bool → ℝ),
      0 ≤ᵐ[μ] f ∧ Integrable f μ ∧ ∫ b, f b ∂μ = 1 ∧
      Integrable (fun b ↦ f b * Real.log (f b) ^ 2) μ ∧
      densityTV μ f < 1 ∧ C < densityEntropy μ f := by
  let p : ℝ := min (1 / 2) (Real.exp (-max C 0 - 1))
  have hp0 : 0 < p := lt_min (by norm_num) (Real.exp_pos _)
  obtain ⟨μ, hprob, f, hf0, hf_int, hf1, hflog2, htv, _, hent, _⟩ :=
    exists_bool_density_sharp_tv_near_one hp0 ((min_le_left _ _).trans_lt (by norm_num))
  refine ⟨μ, hprob, f, hf0, hf_int, hf1, hflog2, by linarith, ?_⟩
  rw [hent, one_div, Real.log_inv]
  linarith [le_max_left C 0,
    (Real.log_le_log hp0 (min_le_right _ _)).trans_eq (Real.log_exp (-max C 0 - 1))]

private lemma bool_density_sharp_of_params {M K₀ ε R δ : ℝ}
    (hK₀ : 4 ≤ K₀) (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 64) (hε_def : ε = 1 / (4 * K₀ ^ 2))
    (hR_def : R = 4 / ε ^ 2) (hδ0 : 0 < δ) (hδ_def : δ = Real.exp (-R)) (hδ_lt_ε : δ < ε)
    (hM_lt : M ≤ K₀ / 2) :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (f : Bool → ℝ),
      0 ≤ᵐ[μ] f ∧ Integrable f μ ∧ ∫ b, f b ∂μ = 1 ∧
      Integrable (fun b ↦ f b * Real.log (f b) ^ 2) μ ∧
      densityTV μ f < 1 ∧ 1 ≤ densityVarentropy μ f ∧
      M * (1 + Real.sqrt (densityVarentropy μ f)) < densityEntropy μ f := by
  have hK₀_pos : 0 < K₀ := by linarith
  have hR_ge : 16384 ≤ R := by
    have hsq := pow_le_pow_left₀ hε0.le hε_le 2
    rw [hR_def, le_div_iff₀ (sq_pos_of_pos hε0)]; linarith
  have hδ_lt1 : δ < 1 := hδ_lt_ε.trans (hε_le.trans_lt (by norm_num))
  obtain ⟨hnn, hf_int, hf_one, hflog2_int, hent, hvar, htv⟩ :=
    bernoulli_density_setup hδ0 hδ_lt1 (by linarith : 0 ≤ 1 - ε) (by linarith : 1 - ε ≤ 1)
  let μ : Measure Bool := Ber(true, false, ⟨δ, hδ0.le, hδ_lt1.le⟩)
  let f : Bool → ℝ := fun b ↦ if b then (1 - ε) / δ else (1 - (1 - ε)) / (1 - δ)
  have h1mδ_pos : 0 < 1 - δ := sub_pos.2 hδ_lt1; have h1mε_pos : 0 < 1 - ε := by linarith
  have htv_lt : densityTV μ f < 1 := by
    change densityTV μ f = |(1 - ε) - δ| at htv; rw [htv, abs_of_pos (by linarith)]; linarith
  have hlogR : -Real.log δ = R := by simp [hδ_def]
  obtain ⟨L, hL_def⟩ : ∃ L : ℝ, L = Real.log ((1 - ε) * (1 - δ) / (ε * δ)) := ⟨_, rfl⟩
  have hL_split : L = Real.log ((1 - ε) * (1 - δ) / ε) - Real.log δ := by
    rw [hL_def, show (1 - ε) * (1 - δ) / (ε * δ) = ((1 - ε) * (1 - δ) / ε) / δ by ring,
      Real.log_div (by positivity) hδ0.ne']
  have hL_ub : L ≤ R + 1 / ε := by
    have hprod_le1 : (1 - ε) * (1 - δ) ≤ 1 :=
      (mul_le_mul (by linarith) (by linarith) (by linarith) zero_le_one).trans_eq (one_mul 1)
    linarith [(Real.log_le_sub_one_of_pos (by positivity : 0 < (1 - ε) * (1 - δ) / ε)).trans
      (sub_le_self _ zero_le_one |>.trans (div_le_div_of_nonneg_right hprod_le1 hε0.le))]
  have hL_ge_R : R ≤ L := by
    have hprod_ge : (1 / 2 : ℝ) ≤ (1 - ε) * (1 - δ) := (by norm_num : (1 / 2 : ℝ) ≤ (3 / 4) *
      (3 / 4)).trans (mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith))
    linarith [Real.log_nonneg ((le_div_iff₀ hε0).2 (by linarith) : 1 ≤ (1 - ε) * (1 - δ) / ε)]
  have hdiff_eq : Real.log ((1 - ε) / δ) - Real.log ((1 - (1 - ε)) / (1 - δ)) = L := by
    rw [show (1 - (1 - ε)) = ε by ring, ← Real.log_div (by positivity) (by positivity), hL_def]
    congr 1; field_simp [hδ0.ne', h1mδ_pos.ne', hε0.ne']
  have hvar_eq : densityVarentropy μ f = (1 - ε) * ε * L ^ 2 := by
    change densityVarentropy μ f = (1 - ε) * (1 - (1 - ε)) *
      (Real.log ((1 - ε) / δ) - Real.log ((1 - (1 - ε)) / (1 - δ))) ^ 2 at hvar
    rw [hvar, hdiff_eq]; ring
  have hvar_ge1 : 1 ≤ densityVarentropy μ f := by
    rw [hvar_eq]
    have hR2 : ε * R ^ 2 = 16 / ε ^ 3 := by rw [hR_def]; field_simp [hε0.ne']; ring
    have hε3 := pow_le_pow_left₀ hε0.le hε_le 3
    have h16 : 4 ≤ 16 / ε ^ 3 := by rw [le_div_iff₀ (pow_pos hε0 3)]; linarith
    have h1 : 2 ≤ (1 - ε) * (ε * R ^ 2) :=
      calc (2 : ℝ) = (1 / 2) * 4 := by norm_num
        _ ≤ (1 - ε) * (16 / ε ^ 3) := mul_le_mul (by linarith) h16 (by norm_num) (by linarith)
        _ = (1 - ε) * (ε * R ^ 2) := by rw [hR2]
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hL_ge_R 2)
      (mul_nonneg (by linarith : 0 ≤ 1 - ε) hε0.le)
    linarith [show (1 - ε) * (ε * R ^ 2) = (1 - ε) * ε * R ^ 2 by ring]
  have h1_sqrt_V : 1 + Real.sqrt (densityVarentropy μ f) ≤ R / K₀ := by
    have hle_rad : (1 - ε) * ε * L ^ 2 ≤ ((R + 1 / ε) / (2 * K₀)) ^ 2 := by
      rw [show ((R + 1 / ε) / (2 * K₀)) ^ 2 = (1 * ε) * (R + 1 / ε) ^ 2 by rw [hε_def]; ring]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hε0.le)
        (pow_le_pow_left₀ (by linarith) hL_ub 2) (sq_nonneg _) (by positivity)
    have hsqrt_V := hvar_eq ▸ Real.sqrt_le_iff.2 ⟨by positivity, hle_rad⟩
    have h2K0_le : 2 * K₀ ≤ 1 / ε := by
      rw [hε_def, one_div_div]; linarith [le_self_pow₀ (by linarith : 1 ≤ K₀) two_ne_zero]
    have h1ε_le : 1 / ε ≤ R / 4 := by
      rw [show R / 4 = 1 / ε ^ 2 by rw [hR_def]; ring]
      exact one_div_le_one_div_of_le (sq_pos_of_pos hε0)
        (by rw [sq]; exact mul_le_of_le_one_right hε0.le (by linarith))
    have hdiv : (2 * K₀ + R + 1 / ε) / (2 * K₀) ≤ R / K₀ := by
      rw [div_le_div_iff₀ (by positivity) hK₀_pos]
      linarith [mul_le_mul_of_nonneg_right (by linarith : 2 * K₀ + R + 1 / ε ≤ 2 * R) hK₀_pos.le]
    linarith [show 1 + (R + 1 / ε) / (2 * K₀) = (2 * K₀ + R + 1 / ε) / (2 * K₀) by
      field_simp [hK₀_pos.ne']; ring]
  have hent_gt : R / 2 < densityEntropy μ f := by
    change densityEntropy μ f = (1 - ε) * Real.log ((1 - ε) / δ) +
      (1 - (1 - ε)) * Real.log ((1 - (1 - ε)) / (1 - δ)) at hent
    rw [hent, show (1 - (1 - ε)) = ε by ring, Real.log_div h1mε_pos.ne' hδ0.ne',
      Real.log_div hε0.ne' h1mδ_pos.ne']
    have hlog_1mε : -1 ≤ Real.log (1 - ε) := by
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.2 h1mε_pos); rw [Real.log_inv] at hinv
      linarith [show (1 - ε)⁻¹ - 1 ≤ 1 by
        rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ h1mε_pos]; linarith]
    have hε_log_ε : -1 ≤ ε * Real.log ε := by
      have hlog_ε : -Real.log ε ≤ 1 / ε := by
        rw [← Real.log_inv, one_div]; linarith [Real.log_le_sub_one_of_pos (inv_pos.2 hε0)]
      have := mul_le_mul_of_nonneg_left hlog_ε hε0.le; rw [mul_one_div_cancel hε0.ne'] at this
      linarith
    have hterm1 := (mul_le_mul_of_nonneg_right (by linarith : (63 / 64 : ℝ) ≤ 1 - ε)
      (by linarith : 0 ≤ R - 1)).trans (mul_le_mul_of_nonneg_left
      (by linarith : R - 1 ≤ Real.log (1 - ε) - Real.log δ) h1mε_pos.le)
    have hneg : 0 ≤ -(ε * Real.log (1 - δ)) := neg_nonneg.2
      (mul_nonpos_of_nonneg_of_nonpos hε0.le (Real.log_nonpos h1mδ_pos.le (by linarith)))
    linarith [show ε * (Real.log ε - Real.log (1 - δ)) =
      ε * Real.log ε + -(ε * Real.log (1 - δ)) by ring]
  have hM_bound : M * (1 + Real.sqrt (densityVarentropy μ f)) ≤ R / 2 := by
    rcases le_or_gt M 0 with hM0 | hMpos
    · exact (mul_nonpos_of_nonpos_of_nonneg hM0 (by positivity)).trans (by linarith)
    · calc M * (1 + Real.sqrt (densityVarentropy μ f)) ≤ M * (R / K₀) :=
            mul_le_mul_of_nonneg_left h1_sqrt_V hMpos.le
        _ ≤ R / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ hK₀_pos zero_lt_two]
          linarith [mul_le_mul_of_nonneg_right (by linarith : 2 * M ≤ K₀) (by linarith : 0 ≤ R)]
  exact ⟨μ, inferInstance, f, ae_of_all _ hnn, hf_int, hf_one, hflog2_int, htv_lt, hvar_ge1,
    lt_of_le_of_lt hM_bound hent_gt⟩

/-- **Sharpness of the $(1 - d_{\mathrm{TV}})^{-1}$ factor for positive varentropy**: for every
$M \in \mathbb{R}$, there exist a probability measure $\mu$ and density $f$ on `Bool` with
$d_{\mathrm{TV}} < 1$, $1 \le \mathrm{Var}_{f\, d\mu}(\log f)$, and
$M \bigl(1 + \sqrt{\mathrm{Var}_{f\, d\mu}(\log f)}\bigr) < D(f\, d\mu \Vert \mu)$. -/
theorem exists_bool_density_varentropy_div_one_sub_tv_sharp (M : ℝ) :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (f : Bool → ℝ),
      0 ≤ᵐ[μ] f ∧ Integrable f μ ∧ ∫ b, f b ∂μ = 1 ∧
      Integrable (fun b ↦ f b * Real.log (f b) ^ 2) μ ∧
      densityTV μ f < 1 ∧ 1 ≤ densityVarentropy μ f ∧
      M * (1 + Real.sqrt (densityVarentropy μ f)) < densityEntropy μ f := by
  let K₀ : ℝ := 2 * max M 1 + 2; have hK₀ : 4 ≤ K₀ := by dsimp [K₀]; linarith [le_max_right M 1]
  let ε : ℝ := 1 / (4 * K₀ ^ 2); have hε0 : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 64 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hK₀ 2
    dsimp only [ε]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  let R : ℝ := 4 / ε ^ 2
  have hδ_lt_ε : Real.exp (-R) < ε := by
    have hR_eq : 1 / ε = (ε / 4) * R := by dsimp only [R]; field_simp [hε0.ne']
    have hR_pos : 0 < R := by dsimp only [R]; positivity
    have h1ε_lt_R : 1 / ε < R := by rw [hR_eq]; nlinarith
    rw [Real.exp_neg, inv_eq_one_div, one_div_lt (Real.exp_pos R) hε0]
    exact h1ε_lt_R.trans_le (by linarith [Real.add_one_le_exp R] : R ≤ Real.exp R)
  exact bool_density_sharp_of_params hK₀ hε0 hε_le rfl rfl (Real.exp_pos _) rfl hδ_lt_ε
    (by dsimp [K₀]; linarith [le_max_left M 1])

end Witnesses

end PaperLib.InformationTheory

end
