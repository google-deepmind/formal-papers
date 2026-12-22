/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.LogarithmicPotential.Subharmonic

import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Mutual Logarithmic Energy and Strict Positive Definiteness

Mutual logarithmic energy $I(\mu, \nu) = \int_{\mathbb{R}} U^\nu(x)\, d\mu(x)$ and logarithmic
self-energy $I(\mu) = I(\mu, \mu)$ for Borel measures on $\mathbb{R}$, joint product integrability
and symmetry $I(\mu, \nu) = I(\nu, \mu)$ under Lebesgue domination
$\mu, \nu \le c\,\mu_{\mathrm{unif}}$, and strict positive definiteness
$I(\mu) + I(\nu) - 2 I(\mu, \nu) > 0$ whenever $\mu \neq \nu$ have equal total mass, together
with a concrete witness.

## Main declarations

* `MeasureTheory.logMutualEnergy`, `MeasureTheory.logEnergy`: mutual logarithmic energy
  $I(\mu, \nu)$ and self-energy $I(\mu)$.
* `MeasureTheory.integrable_logPotential_of_le_smul_uniformMeasure`,
  `MeasureTheory.integrable_neg_log_abs_sub_prod`,
  `MeasureTheory.logMutualEnergy_eq_integral_prod`,
  `MeasureTheory.logMutualEnergy_comm`: Fubini representation and symmetry of $I(\mu, \nu)$ under
  domination by scalar multiples of `uniformMeasure (-1) 1`.
* `MeasureTheory.logEnergy_add_sub_two_mul_pos`: strict positive definiteness
  `0 < logEnergy μ + logEnergy ν - 2 * logMutualEnergy μ ν` for distinct equal-mass dominated
  measures.
* `MeasureTheory.logEnergy_strictPos_witness`: concrete witness comparing `uniformMeasure (-1) 1`
  and `uniformMeasure (-1 / 2) (1 / 2)`.

## References

* Arno B. J. Kuijlaars, *Extremal polynomials on the $n$-grid*, arXiv:2301.01591 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped BigOperators ENNReal NNReal Real

namespace MeasureTheory

/-! ### Part 1: Mutual logarithmic energy, linearity, and product symmetry -/

/-- The mutual logarithmic energy $I(\mu, \nu) = \int_{\mathbb{R}} U^\nu(x)\, d\mu(x)$. -/
noncomputable def logMutualEnergy (μ ν : Measure ℝ) : ℝ :=
  ∫ x : ℝ, logPotential ν (x : ℂ) ∂μ

/-- Definitional unfolding of `MeasureTheory.logMutualEnergy`. -/
theorem logMutualEnergy_def (μ ν : Measure ℝ) :
    logMutualEnergy μ ν = ∫ x : ℝ, logPotential ν (x : ℂ) ∂μ := rfl

/-- The logarithmic self-energy $I(\mu) = I(\mu, \mu)$. -/
noncomputable def logEnergy (μ : Measure ℝ) : ℝ := logMutualEnergy μ μ

/-- Definitional unfolding of `MeasureTheory.logEnergy`. -/
theorem logEnergy_def (μ : Measure ℝ) : logEnergy μ = logMutualEnergy μ μ := rfl

/-- Mutual logarithmic energy with zero left measure vanishes. -/
@[simp, grind =]
theorem logMutualEnergy_zero_left (ν : Measure ℝ) : logMutualEnergy 0 ν = 0 := by
  simp [logMutualEnergy_def]

/-- Mutual logarithmic energy with zero right measure vanishes. -/
@[simp, grind =]
theorem logMutualEnergy_zero_right (μ : Measure ℝ) : logMutualEnergy μ 0 = 0 := by
  simp [logMutualEnergy_def]

/-- Logarithmic self-energy of the zero measure vanishes. -/
@[simp, grind =]
theorem logEnergy_zero : logEnergy 0 = 0 := by
  simp [logEnergy_def]

/-- For measures dominated by scalar multiples of `uniformMeasure (-1) 1`,
`x ↦ logPotential ν (x : ℂ)` is `μ`-integrable. -/
theorem integrable_logPotential_of_le_smul_uniformMeasure {μ ν : Measure ℝ} {c₁ c₂ : ℝ≥0}
    (hμ : μ ≤ (c₁ : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1)
    (hν : ν ≤ (c₂ : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1) :
    Integrable (fun x : ℝ ↦ logPotential ν (x : ℂ)) μ := by
  have : IsFiniteMeasure μ := isFiniteMeasure_of_le_smul_uniformMeasure hμ
  have hsupp : μ (Icc (-1 : ℝ) 1)ᶜ = 0 := compl_Icc_eq_zero_of_le_smul_uniformMeasure hμ
  have hcont : Continuous fun x : ℝ ↦ logPotential ν (x : ℂ) :=
    (continuous_logPotential_of_le_smul_uniformMeasure hν).comp Complex.continuous_ofReal
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  refine Integrable.of_bound hcont.aestronglyMeasurable M ?_
  filter_upwards [mem_ae_iff.mpr hsupp] with x hx using hM x hx

/-- Homogeneity of `logMutualEnergy` in the left measure. -/
theorem logMutualEnergy_smul_left (a : ℝ≥0) (μ ν : Measure ℝ) :
    logMutualEnergy ((a : ℝ≥0∞) • μ) ν = (a : ℝ) * logMutualEnergy μ ν := by
  rw [logMutualEnergy_def, logMutualEnergy_def, integral_smul_measure]
  simp [smul_eq_mul]

/-- Homogeneity of `logMutualEnergy` in the right measure. -/
theorem logMutualEnergy_smul_right (a : ℝ≥0) (μ ν : Measure ℝ) :
    logMutualEnergy μ ((a : ℝ≥0∞) • ν) = (a : ℝ) * logMutualEnergy μ ν := by
  rw [logMutualEnergy_def, logMutualEnergy_def, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [logPotential_def, logPotential_def, integral_smul_measure]
  simp [smul_eq_mul]

/-- Additivity of `logMutualEnergy` in the left measure under Lebesgue domination. -/
theorem logMutualEnergy_add_left {μ₁ μ₂ ν : Measure ℝ} {c₁ c₂ c₃ : ℝ≥0}
    (hμ₁ : μ₁ ≤ (c₁ : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1)
    (hμ₂ : μ₂ ≤ (c₂ : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1)
    (hν : ν ≤ (c₃ : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1) :
    logMutualEnergy (μ₁ + μ₂) ν = logMutualEnergy μ₁ ν + logMutualEnergy μ₂ ν := by
  rw [logMutualEnergy_def, logMutualEnergy_def, logMutualEnergy_def, integral_add_measure
    (integrable_logPotential_of_le_smul_uniformMeasure hμ₁ hν)
    (integrable_logPotential_of_le_smul_uniformMeasure hμ₂ hν)]

/-- Additivity of `logMutualEnergy` in the right measure under Lebesgue domination. -/
theorem logMutualEnergy_add_right {μ ν₁ ν₂ : Measure ℝ} {c₁ c₂ c₃ : ℝ≥0}
    (hμ : μ ≤ (c₁ : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1)
    (hν₁ : ν₁ ≤ (c₂ : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1)
    (hν₂ : ν₂ ≤ (c₃ : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1) :
    logMutualEnergy μ (ν₁ + ν₂) = logMutualEnergy μ ν₁ + logMutualEnergy μ ν₂ := by
  have hint : ∀ x : ℝ, logPotential (ν₁ + ν₂) (x : ℂ) =
      logPotential ν₁ (x : ℂ) + logPotential ν₂ (x : ℂ) := fun x ↦ by
    rw [logPotential_def, logPotential_def, logPotential_def]
    exact integral_add_measure
      (integrable_neg_log_norm_sub_of_le_smul_uniformMeasure hν₁ (x : ℂ))
      (integrable_neg_log_norm_sub_of_le_smul_uniformMeasure hν₂ (x : ℂ))
  rw [logMutualEnergy_def, logMutualEnergy_def, logMutualEnergy_def,
    integral_congr_ae (Eventually.of_forall hint),
    integral_add (integrable_logPotential_of_le_smul_uniformMeasure hμ hν₁)
      (integrable_logPotential_of_le_smul_uniformMeasure hμ hν₂)]

private lemma integral_abs_log_sub_Icc_le {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ∫ y in Icc (-1 : ℝ) 1, |Real.log (x - y)| ∂volume ≤
      ∫ u in Icc (-2 : ℝ) 2, |Real.log u| ∂volume := by
  have hii_sub : IntervalIntegrable (fun y : ℝ ↦ |Real.log (x - y)|) volume (-1 : ℝ) 1 := by
    have h := (intervalIntegral.intervalIntegrable_log' (a := x - 1) (b := x + 1)).abs
    have hcomp := (h.comp_sub_left x).symm
    simpa [sub_sub_cancel] using hcomp
  have hii_big : IntervalIntegrable (fun u : ℝ ↦ |Real.log u|) volume (-2 : ℝ) 2 :=
    (intervalIntegral.intervalIntegrable_log' (a := -2) (b := 2)).abs
  have hon_big : IntegrableOn (fun u : ℝ ↦ |Real.log u|) (Icc (-2 : ℝ) 2) volume := by
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-2 : ℝ) ≤ 2)).mp hii_big
  have hshift : ∫ y in Icc (-1 : ℝ) 1, |Real.log (x - y)| ∂volume =
      ∫ u in Icc (x - 1) (x + 1), |Real.log u| ∂volume := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← intervalIntegral.integral_of_le (by linarith : x - 1 ≤ x + 1),
      intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ |Real.log u|) x]
    rw [show x - (-1 : ℝ) = x + 1 by ring, intervalIntegral.integral_symm]
  rw [hshift]
  refine setIntegral_mono_set hon_big (Eventually.of_forall fun _ ↦ abs_nonneg _)
    (Eventually.of_forall fun u hu ↦ ?_)
  exact ⟨by linarith [hx.1, hu.1], by linarith [hx.2, hu.2]⟩

/-- Joint integrability of `(x, y) ↦ -Real.log |x - y|` against `μ.prod ν` under domination
(`(i)`). -/
theorem integrable_neg_log_abs_sub_prod {μ ν : Measure ℝ} {c₁ c₂ : ℝ≥0}
    (hμ : μ ≤ (c₁ : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1)
    (hν : ν ≤ (c₂ : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1) :
    Integrable (fun p : ℝ × ℝ ↦ -Real.log |p.1 - p.2|) (μ.prod ν) := by
  have : IsFiniteMeasure μ := isFiniteMeasure_of_le_smul_uniformMeasure hμ
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le_smul_uniformMeasure hν
  have hsupp_μ : μ (Icc (-1 : ℝ) 1)ᶜ = 0 := compl_Icc_eq_zero_of_le_smul_uniformMeasure hμ
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ -Real.log |p.1 - p.2|) (μ.prod ν) :=
    (by fun_prop : Measurable fun p : ℝ × ℝ ↦ -Real.log |p.1 - p.2|).aestronglyMeasurable
  rw [integrable_prod_iff hmeas]
  refine ⟨?_, ?_⟩
  · filter_upwards with x
    refine (integrable_neg_log_norm_sub_of_le_smul_uniformMeasure hν (x : ℂ)).congr
      (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  · let M_u : ℝ := (2 : ℝ)⁻¹ * ∫ u in Icc (-2 : ℝ) 2, |Real.log u| ∂volume
    let M : ℝ := (c₂ : ℝ) * M_u
    refine Integrable.of_bound hmeas.norm.integral_prod_right' M ?_
    filter_upwards [mem_ae_iff.mpr hsupp_μ] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hnorm_u : Integrable (fun y : ℝ ↦ ‖-Real.log |x - y|‖) (uniformMeasure (-1 : ℝ) 1) := by
      refine (integrable_neg_log_norm_sub_uniformMeasure (x : ℂ)).norm.congr
        (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      simp only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hle_u : ∫ y : ℝ, ‖-Real.log |x - y|‖ ∂ν ≤
        (c₂ : ℝ) * ∫ y : ℝ, ‖-Real.log |x - y|‖ ∂(uniformMeasure (-1 : ℝ) 1) := by
      calc ∫ y : ℝ, ‖-Real.log |x - y|‖ ∂ν
          ≤ ∫ y : ℝ, ‖-Real.log |x - y|‖ ∂((c₂ : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1) :=
            integral_mono_measure hν (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (hnorm_u.smul_measure ENNReal.coe_ne_top)
        _ = (c₂ : ℝ) * ∫ y : ℝ, ‖-Real.log |x - y|‖ ∂(uniformMeasure (-1 : ℝ) 1) := by
            rw [integral_smul_measure]; simp [smul_eq_mul]
    have hu_eq : ∫ y : ℝ, ‖-Real.log |x - y|‖ ∂(uniformMeasure (-1 : ℝ) 1) =
        (2 : ℝ)⁻¹ * ∫ y in Icc (-1 : ℝ) 1, |Real.log (x - y)| ∂volume := by
      rw [uniformMeasure_neg_one_one_eq_smul_Icc, integral_smul_measure]
      simp only [smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat, Real.norm_eq_abs,
        abs_neg, Real.log_abs]
    exact hle_u.trans (mul_le_mul_of_nonneg_left
      (hu_eq.symm ▸ mul_le_mul_of_nonneg_left (integral_abs_log_sub_Icc_le hx) (by positivity))
      c₂.coe_nonneg)

/-- Product-integral representation of mutual logarithmic energy under Lebesgue domination. -/
theorem logMutualEnergy_eq_integral_prod {μ ν : Measure ℝ} {c₁ c₂ : ℝ≥0}
    (hμ : μ ≤ (c₁ : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1)
    (hν : ν ≤ (c₂ : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1) :
    logMutualEnergy μ ν = ∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(μ.prod ν) := by
  have : IsFiniteMeasure μ := isFiniteMeasure_of_le_smul_uniformMeasure hμ
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le_smul_uniformMeasure hν
  rw [logMutualEnergy_def, integral_prod (fun p : ℝ × ℝ ↦ -Real.log |p.1 - p.2|)
    (integrable_neg_log_abs_sub_prod hμ hν)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [logPotential_def]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- **Symmetry of mutual logarithmic energy** (`(i)`):
$I(\mu, \nu) = I(\nu, \mu)$ for measures dominated by scalar multiples of
`uniformMeasure (-1) 1`. -/
theorem logMutualEnergy_comm {μ ν : Measure ℝ} {c₁ c₂ : ℝ≥0}
    (hμ : μ ≤ (c₁ : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1)
    (hν : ν ≤ (c₂ : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1) :
    logMutualEnergy μ ν = logMutualEnergy ν μ := by
  have : IsFiniteMeasure μ := isFiniteMeasure_of_le_smul_uniformMeasure hμ
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le_smul_uniformMeasure hν
  rw [logMutualEnergy_eq_integral_prod hμ hν, logMutualEnergy_eq_integral_prod hν hμ,
    integral_prod_symm _ (integrable_neg_log_abs_sub_prod hμ hν),
    integral_prod _ (integrable_neg_log_abs_sub_prod hν hμ)]
  refine integral_congr_ae (Eventually.of_forall fun y ↦
    integral_congr_ae (Eventually.of_forall fun x ↦ ?_))
  dsimp only
  rw [abs_sub_comm]

/-! ### Part 2: Frullani–Gaussian representation and strict positive definiteness -/

private lemma prod_real_univ (ρ₁ ρ₂ : Measure ℝ) [SFinite ρ₂] :
    (ρ₁.prod ρ₂).real Set.univ = ρ₁.real Set.univ * ρ₂.real Set.univ := by
  rw [measureReal_def, measureReal_def, measureReal_def, ← Set.univ_prod_univ,
    Measure.prod_prod, ENNReal.toReal_mul]

private lemma ae_prod_mem_Icc {ρ₁ ρ₂ : Measure ℝ} [SFinite ρ₂]
    (hsupp₁ : ρ₁ (Icc (-1 : ℝ) 1)ᶜ = 0) (hsupp₂ : ρ₂ (Icc (-1 : ℝ) 1)ᶜ = 0) :
    ∀ᵐ p : ℝ × ℝ ∂(ρ₁.prod ρ₂), p.1 ∈ Icc (-1 : ℝ) 1 ∧ p.2 ∈ Icc (-1 : ℝ) 1 := by
  have h1 : ∀ᵐ p : ℝ × ℝ ∂(ρ₁.prod ρ₂), p.1 ∈ Icc (-1 : ℝ) 1 := by
    rw [ae_iff]
    have hset : {p : ℝ × ℝ | p.1 ∉ Icc (-1 : ℝ) 1} = (Icc (-1 : ℝ) 1)ᶜ ×ˢ Set.univ := by
      ext p; simp
    rw [hset, Measure.prod_prod, hsupp₁, zero_mul]
  have h2 : ∀ᵐ p : ℝ × ℝ ∂(ρ₁.prod ρ₂), p.2 ∈ Icc (-1 : ℝ) 1 := by
    rw [ae_iff]
    have hset : {p : ℝ × ℝ | p.2 ∉ Icc (-1 : ℝ) 1} = Set.univ ×ˢ (Icc (-1 : ℝ) 1)ᶜ := by
      ext p; simp
    rw [hset, Measure.prod_prod, hsupp₂, mul_zero]
  exact h1.and h2

private lemma ae_fst_ne_snd_of_nullSingletonClass {μ ν : Measure ℝ}
    [SFinite ν] [NullSingletonClass ν] :
    ∀ᵐ p : ℝ × ℝ ∂(μ.prod ν), p.1 ≠ p.2 := by
  rw [ae_iff]
  have hD : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  have hset : {p : ℝ × ℝ | ¬ p.1 ≠ p.2} = {p : ℝ × ℝ | p.1 = p.2} := by
    ext p; simp
  rw [hset, Measure.prod_apply hD]
  have heq : ∀ x : ℝ, ν (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := by
    intro x
    have hfib : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by
      ext y; simp [eq_comm]
    rw [hfib, measure_singleton]
  simp_rw [heq]
  exact lintegral_zero

private lemma integrableOn_frullaniKernel_Ioi {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    IntegrableOn (fun t : ℝ ↦ t⁻¹ * (Real.exp (-a * t) - Real.exp (-t))) (Ioi (0 : ℝ)) := by
  have hsub : Ioi (0 : ℝ) ⊆ Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) := fun t ht ↦ by
    rcases le_or_gt t 1 with h | h
    · exact Or.inl ⟨ht, h⟩
    · exact Or.inr h
  refine IntegrableOn.mono_set ?_ hsub
  refine IntegrableOn.union ?_ ?_
  · have hmeas : AEStronglyMeasurable
        (fun t : ℝ ↦ t⁻¹ * (Real.exp (-a * t) - Real.exp (-t))) (volume.restrict (Ioc 0 1)) :=
      (by fun_prop : Measurable fun t : ℝ ↦
        t⁻¹ * (Real.exp (-a * t) - Real.exp (-t))).aestronglyMeasurable
    refine Integrable.of_bound hmeas 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := ht.1
    have hnn : 0 ≤ Real.exp (-a * t) - Real.exp (-t) := by
      have : -t ≤ -a * t := by nlinarith
      linarith [Real.exp_le_exp.mpr this]
    have hup : Real.exp (-a * t) - Real.exp (-t) ≤ t := by
      have h1 : Real.exp (-a * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have h2 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr ht0.le) hnn),
      mul_comm, ← div_eq_mul_inv]
    exact (div_le_one ht0).mpr hup
  · have hint_exp : IntegrableOn (fun t : ℝ ↦ Real.exp (-a * t)) (Ioi (1 : ℝ)) :=
      integrableOn_exp_mul_Ioi (by linarith) 1
    refine hint_exp.mono' (by fun_prop : Measurable fun t : ℝ ↦
      t⁻¹ * (Real.exp (-a * t) - Real.exp (-t))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 < t := ht
    have ht0 : 0 < t := zero_lt_one.trans ht1
    have hinv1 : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1.le
    have hnn : 0 ≤ Real.exp (-a * t) - Real.exp (-t) := by
      have : -t ≤ -a * t := by nlinarith
      linarith [Real.exp_le_exp.mpr this]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr ht0.le) hnn)]
    calc t⁻¹ * (Real.exp (-a * t) - Real.exp (-t))
        ≤ 1 * (Real.exp (-a * t) - Real.exp (-t)) := mul_le_mul_of_nonneg_right hinv1 hnn
      _ ≤ Real.exp (-a * t) := by linarith [Real.exp_pos (-t)]

private lemma integral_frullaniKernel_Ioi {x y : ℝ} (hxy : x ≠ y)
    (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    ∫ t in Ioi (0 : ℝ), t⁻¹ * (Real.exp (-t * ((x - y) / 4) ^ 2) - Real.exp (-t)) ∂volume =
      Real.log 16 + 2 * (-Real.log |x - y|) := by
  let a : ℝ := ((x - y) / 4) ^ 2
  have ha_pos : 0 < a := sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.mpr hxy) (by norm_num))
  have hxy_abs : |x - y| ≤ 2 := by
    rw [abs_le]; exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  have ha1 : a ≤ 1 := by
    dsimp only [a]
    nlinarith [sq_abs (x - y), abs_nonneg (x - y)]
  have hint := integrableOn_frullaniKernel_Ioi ha_pos ha1
  have hloc : LocallyIntegrableOn (fun u : ℝ ↦ Real.exp (-u)) (Ioi (0 : ℝ)) :=
    (Continuous.continuousOn (by fun_prop : Continuous fun u : ℝ ↦
      Real.exp (-u))).locallyIntegrableOn measurableSet_Ioi
  have hL : Tendsto (fun u : ℝ ↦ Real.exp (-u)) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    have hcont : ContinuousAt (fun u : ℝ ↦ Real.exp (-u)) 0 :=
      (by fun_prop : Continuous _).continuousAt
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hR : Tendsto (fun u : ℝ ↦ Real.exp (-u)) atTop (𝓝 (0 : ℝ)) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hint_smul : IntegrableOn (fun t : ℝ ↦ t⁻¹ • (Real.exp (-(a * t)) - Real.exp (-(1 * t))))
      (Ioi (0 : ℝ)) := by
    refine hint.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [smul_eq_mul, neg_mul, one_mul]
  have hfrull := Frullani.integral_Ioi_eq hloc ha_pos zero_lt_one hL hR hint_smul
  simp only [smul_eq_mul, sub_zero, mul_one, one_div, Real.log_inv] at hfrull
  have hswap : ∫ t in Ioi (0 : ℝ),
      t⁻¹ * (Real.exp (-t * ((x - y) / 4) ^ 2) - Real.exp (-t)) ∂volume =
      ∫ t in Ioi (0 : ℝ), t⁻¹ * (Real.exp (-(a * t)) - Real.exp (-(1 * t))) ∂volume := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp only [a]
    rw [show -t * ((x - y) / 4) ^ 2 = -(((x - y) / 4) ^ 2 * t) by ring, one_mul]
  rw [hswap, hfrull]
  dsimp only [a]
  rw [← sq_abs ((x - y) / 4), abs_div, show |(4 : ℝ)| = 4 by norm_num, Real.log_pow,
    Nat.cast_ofNat, Real.log_div (abs_pos.mpr (sub_ne_zero.mpr hxy)).ne' (by norm_num),
    show (16 : ℝ) = 4 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
  ring

private noncomputable def energyFrullaniKernel (x y t : ℝ) : ℝ :=
  t⁻¹ * (Real.exp (-t * ((x - y) / 4) ^ 2) - Real.exp (-t))

private lemma integrable_energyFrullaniKernel_prod {ρ₁ ρ₂ : Measure ℝ} {c₁ c₂ : ℝ≥0}
    (hρ₁ : ρ₁ ≤ (c₁ : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1)
    (hρ₂ : ρ₂ ≤ (c₂ : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1) :
    Integrable (Function.uncurry fun p : ℝ × ℝ ↦ fun t : ℝ ↦ energyFrullaniKernel p.1 p.2 t)
      ((ρ₁.prod ρ₂).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have : IsFiniteMeasure ρ₁ := isFiniteMeasure_of_le_smul_uniformMeasure hρ₁
  have : IsFiniteMeasure ρ₂ := isFiniteMeasure_of_le_smul_uniformMeasure hρ₂
  have _ : NullSingletonClass ρ₂ := nullSingletonClass_of_le_smul_uniformMeasure hρ₂
  have hae_supp := ae_prod_mem_Icc (compl_Icc_eq_zero_of_le_smul_uniformMeasure hρ₁)
    (compl_Icc_eq_zero_of_le_smul_uniformMeasure hρ₂)
  have hae_ne : ∀ᵐ p : ℝ × ℝ ∂(ρ₁.prod ρ₂), p.1 ≠ p.2 :=
    ae_fst_ne_snd_of_nullSingletonClass
  have hmeas_fn : Measurable fun q : (ℝ × ℝ) × ℝ ↦
      q.2⁻¹ * (Real.exp (-q.2 * ((q.1.1 - q.1.2) / 4) ^ 2) - Real.exp (-q.2)) := by
    fun_prop
  have hmeas : AEStronglyMeasurable
      (Function.uncurry fun p : ℝ × ℝ ↦ fun t : ℝ ↦ energyFrullaniKernel p.1 p.2 t)
      ((ρ₁.prod ρ₂).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    hmeas_fn.aestronglyMeasurable
  rw [integrable_prod_iff hmeas]
  refine ⟨?_, ?_⟩
  · filter_upwards [hae_supp, hae_ne] with p ⟨hx, hy⟩ hxy
    let a : ℝ := ((p.1 - p.2) / 4) ^ 2
    have ha_pos : 0 < a := sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.mpr hxy) (by norm_num))
    have hxy_abs : |p.1 - p.2| ≤ 2 := by
      rw [abs_le]; exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
    have ha1 : a ≤ 1 := by
      dsimp only [a]; nlinarith [sq_abs (p.1 - p.2), abs_nonneg (p.1 - p.2)]
    refine (integrableOn_frullaniKernel_Ioi ha_pos ha1).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only [Function.uncurry, energyFrullaniKernel, a]
    rw [show -((p.1 - p.2) / 4) ^ 2 * t = -t * ((p.1 - p.2) / 4) ^ 2 by ring]
  · have hint_target : Integrable (fun p : ℝ × ℝ ↦ Real.log 16 + 2 * (-Real.log |p.1 - p.2|))
        (ρ₁.prod ρ₂) :=
      (integrable_const (Real.log 16)).add ((integrable_neg_log_abs_sub_prod hρ₁ hρ₂).const_mul 2)
    refine hint_target.congr ?_
    filter_upwards [hae_supp, hae_ne] with p ⟨hx, hy⟩ hxy
    have hnonneg : ∀ᵐ t : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
        0 ≤ energyFrullaniKernel p.1 p.2 t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := ht
      have hxy_abs : |p.1 - p.2| ≤ 2 := by
        rw [abs_le]; exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
      have ha1 : ((p.1 - p.2) / 4) ^ 2 ≤ 1 := by
        nlinarith [sq_abs (p.1 - p.2), abs_nonneg (p.1 - p.2)]
      have hle : -t ≤ -t * ((p.1 - p.2) / 4) ^ 2 := by nlinarith
      exact mul_nonneg (inv_nonneg.mpr ht0.le) (sub_nonneg.mpr (Real.exp_le_exp.mpr hle))
    have hnorm_eq : ∫ t : ℝ, ‖energyFrullaniKernel p.1 p.2 t‖ ∂(volume.restrict (Ioi 0)) =
        ∫ t in Ioi (0 : ℝ), energyFrullaniKernel p.1 p.2 t ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [hnonneg] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg ht]
    dsimp only [Function.uncurry]
    rw [hnorm_eq]
    exact (integral_frullaniKernel_Ioi hxy hx hy).symm

private lemma integral_energyFrullaniKernel_eq {ρ₁ ρ₂ : Measure ℝ} {c₁ c₂ : ℝ≥0}
    (hρ₁ : ρ₁ ≤ (c₁ : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1)
    (hρ₂ : ρ₂ ≤ (c₂ : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1) :
    ∫ t in Ioi (0 : ℝ), (∫ p : ℝ × ℝ, energyFrullaniKernel p.1 p.2 t ∂(ρ₁.prod ρ₂)) ∂volume =
      Real.log 16 * (ρ₁.real Set.univ * ρ₂.real Set.univ) + 2 * logMutualEnergy ρ₁ ρ₂ := by
  have : IsFiniteMeasure ρ₁ := isFiniteMeasure_of_le_smul_uniformMeasure hρ₁
  have : IsFiniteMeasure ρ₂ := isFiniteMeasure_of_le_smul_uniformMeasure hρ₂
  have _ : NullSingletonClass ρ₂ := nullSingletonClass_of_le_smul_uniformMeasure hρ₂
  have hae_supp := ae_prod_mem_Icc (compl_Icc_eq_zero_of_le_smul_uniformMeasure hρ₁)
    (compl_Icc_eq_zero_of_le_smul_uniformMeasure hρ₂)
  have hint_prod := integrable_energyFrullaniKernel_prod hρ₁ hρ₂
  have hswap := integral_integral_swap hint_prod
  change ∫ t in Ioi (0 : ℝ),
      (∫ p : ℝ × ℝ, energyFrullaniKernel p.1 p.2 t ∂(ρ₁.prod ρ₂)) ∂volume =
    Real.log 16 * (ρ₁.real Set.univ * ρ₂.real Set.univ) + 2 * logMutualEnergy ρ₁ ρ₂
  rw [← hswap]
  have hcongr :
      ∫ p : ℝ × ℝ, (∫ t in Ioi (0 : ℝ), energyFrullaniKernel p.1 p.2 t ∂volume) ∂(ρ₁.prod ρ₂) =
      ∫ p : ℝ × ℝ, (Real.log 16 + 2 * (-Real.log |p.1 - p.2|)) ∂(ρ₁.prod ρ₂) := by
    refine integral_congr_ae ?_
    filter_upwards [hae_supp, ae_fst_ne_snd_of_nullSingletonClass] with p ⟨hx, hy⟩ hxy
    exact integral_frullaniKernel_Ioi hxy hx hy
  rw [hcongr,
    integral_add (integrable_const _) ((integrable_neg_log_abs_sub_prod hρ₁ hρ₂).const_mul 2),
    integral_const, smul_eq_mul, prod_real_univ, integral_const_mul,
    ← logMutualEnergy_eq_integral_prod hρ₁ hρ₂]
  ring

private lemma integral_exp_neg_sub_sq_prod_eq_charFun {ρ₁ ρ₂ : Measure ℝ}
    [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] {t : ℝ} (ht : 0 < t) :
    ∫ p : ℝ × ℝ, Real.exp (-t * ((p.1 - p.2) / 4) ^ 2) ∂(ρ₁.prod ρ₂) =
      ∫ ξ : ℝ, (charFun ρ₁ ξ * starRingEnd ℂ (charFun ρ₂ ξ)).re
        ∂(gaussianReal 0 ⟨t / 8, by positivity⟩) := by
  let v : ℝ≥0 := ⟨t / 8, by positivity⟩
  let γ : Measure ℝ := gaussianReal 0 v
  have hv0 : (v : ℝ) = t / 8 := rfl
  have hv : ((v : ℝ) : ℂ) = (t : ℂ) / 8 := by rw [hv0]; push_cast; rfl
  have hker (p : ℝ × ℝ) : (Real.exp (-t * ((p.1 - p.2) / 4) ^ 2) : ℂ) = charFun γ (p.1 - p.2) := by
    rw [charFun_gaussianReal]
    have hre : ((p.1 - p.2 : ℝ) : ℂ) * (0 : ℝ) * Complex.I -
        (v : ℂ) * ((p.1 - p.2 : ℝ) : ℂ) ^ 2 / 2 =
        ((-t * ((p.1 - p.2) / 4) ^ 2 : ℝ) : ℂ) := by
      rw [hv]
      push_cast
      ring
    rw [hre, Complex.ofReal_exp]
  have hre_ker (p : ℝ × ℝ) : Real.exp (-t * ((p.1 - p.2) / 4) ^ 2) =
      (charFun γ (p.1 - p.2)).re := by
    rw [← hker p, Complex.ofReal_re]
  let Φ : (ℝ × ℝ) → ℝ → ℂ := fun p ξ ↦ Complex.exp (((p.1 : ℂ) - (p.2 : ℂ)) * (ξ : ℂ) * Complex.I)
  have hmeas_prod : AEStronglyMeasurable (Function.uncurry Φ) ((ρ₁.prod ρ₂).prod γ) :=
    (by fun_prop : Measurable fun q : (ℝ × ℝ) × ℝ ↦ Φ q.1 q.2).aestronglyMeasurable
  have hint_prod : Integrable (Function.uncurry Φ) ((ρ₁.prod ρ₂).prod γ) := by
    refine Integrable.of_bound hmeas_prod 1 (Eventually.of_forall fun q ↦ ?_)
    dsimp only [Function.uncurry, Φ]
    rw [← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have hint_char_conj : Integrable (fun ξ : ℝ ↦ charFun ρ₁ ξ * starRingEnd ℂ (charFun ρ₂ ξ)) γ := by
    have hcont : Continuous fun ξ : ℝ ↦ charFun ρ₁ ξ * starRingEnd ℂ (charFun ρ₂ ξ) :=
      continuous_charFun.mul (Complex.continuous_conj.comp continuous_charFun)
    refine Integrable.of_bound hcont.aestronglyMeasurable
      (ρ₁.real Set.univ * ρ₂.real Set.univ) (Eventually.of_forall fun ξ ↦ ?_)
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (norm_charFun_le _) (norm_charFun_le _) (norm_nonneg _) (by positivity)
  have hC : (∫ p : ℝ × ℝ, charFun γ (p.1 - p.2) ∂(ρ₁.prod ρ₂)) =
      ∫ ξ : ℝ, charFun ρ₁ ξ * starRingEnd ℂ (charFun ρ₂ ξ) ∂γ := by
    have h1 : ∀ p : ℝ × ℝ, charFun γ (p.1 - p.2) = ∫ ξ : ℝ, Φ p ξ ∂γ := fun p ↦ by
      rw [charFun_apply_real]
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      dsimp only [Φ]
      congr 2
      push_cast
      ring
    simp_rw [h1]
    rw [integral_integral_swap hint_prod]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    have hsplit : ∀ p : ℝ × ℝ, Φ p ξ =
        Complex.exp ((p.1 : ℂ) * (ξ : ℂ) * Complex.I) *
          starRingEnd ℂ (Complex.exp ((p.2 : ℂ) * (ξ : ℂ) * Complex.I)) := fun p ↦ by
      dsimp only [Φ]
      rw [← Complex.exp_conj, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
        Complex.conj_I, ← Complex.exp_add]
      congr 1
      ring
    simp_rw [hsplit]
    rw [integral_prod_mul (f := fun x : ℝ ↦ Complex.exp ((x : ℂ) * (ξ : ℂ) * Complex.I))
        (g := fun y : ℝ ↦ starRingEnd ℂ (Complex.exp ((y : ℂ) * (ξ : ℂ) * Complex.I)))]
    have hcf₁ : ∫ x : ℝ, Complex.exp ((x : ℂ) * (ξ : ℂ) * Complex.I) ∂ρ₁ = charFun ρ₁ ξ := by
      rw [charFun_apply_real]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [mul_comm (ξ : ℂ) (x : ℂ)]
    have hcf₂ : ∫ y : ℝ, starRingEnd ℂ (Complex.exp ((y : ℂ) * (ξ : ℂ) * Complex.I)) ∂ρ₂ =
        starRingEnd ℂ (charFun ρ₂ ξ) := by
      rw [integral_conj, charFun_apply_real]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [mul_comm (ξ : ℂ) (y : ℂ)]
    rw [hcf₁, hcf₂]
  have hint_c : Integrable (fun p : ℝ × ℝ ↦ charFun γ (p.1 - p.2)) (ρ₁.prod ρ₂) := by
    refine Integrable.of_bound
      (continuous_charFun.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
      1 (Eventually.of_forall fun p ↦ ?_)
    have hle : Real.exp (-t * ((p.1 - p.2) / 4) ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ((p.1 - p.2) / 4)])
    have hnorm : ‖charFun γ (p.1 - p.2)‖ = Real.exp (-t * ((p.1 - p.2) / 4) ^ 2) := by
      rw [← hker p, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rwa [hnorm]
  calc ∫ p : ℝ × ℝ, Real.exp (-t * ((p.1 - p.2) / 4) ^ 2) ∂(ρ₁.prod ρ₂)
      = ∫ p : ℝ × ℝ, RCLike.re (charFun γ (p.1 - p.2)) ∂(ρ₁.prod ρ₂) := by
        refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
        exact hre_ker p
    _ = RCLike.re (∫ p : ℝ × ℝ, charFun γ (p.1 - p.2) ∂(ρ₁.prod ρ₂)) := integral_re hint_c
    _ = RCLike.re (∫ ξ : ℝ, charFun ρ₁ ξ * starRingEnd ℂ (charFun ρ₂ ξ) ∂γ) := by rw [hC]
    _ = ∫ ξ : ℝ, RCLike.re (charFun ρ₁ ξ * starRingEnd ℂ (charFun ρ₂ ξ)) ∂γ :=
        (integral_re hint_char_conj).symm

private lemma re_sub_conj_identity (a b : ℂ) :
    (a * starRingEnd ℂ a).re + (b * starRingEnd ℂ b).re -
        (a * starRingEnd ℂ b).re - (b * starRingEnd ℂ a).re = ‖a - b‖ ^ 2 := by
  have h1 : (a - b) * starRingEnd ℂ (a - b) =
      a * starRingEnd ℂ a + b * starRingEnd ℂ b - a * starRingEnd ℂ b - b * starRingEnd ℂ a := by
    rw [map_sub]; ring
  have h2 := congrArg Complex.re h1
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, Complex.sub_re,
    Complex.sub_re, Complex.add_re] at h2
  exact h2.symm

private lemma integral_energyFrullaniKernel_prod_eq_charFun (ρ₁ ρ₂ : Measure ℝ)
    [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] {t : ℝ} (ht : 0 < t) :
    ∫ p : ℝ × ℝ, energyFrullaniKernel p.1 p.2 t ∂(ρ₁.prod ρ₂) =
      t⁻¹ * ((∫ ξ : ℝ, (charFun ρ₁ ξ * starRingEnd ℂ (charFun ρ₂ ξ)).re
        ∂(gaussianReal 0 ⟨t / 8, by positivity⟩)) -
          Real.exp (-t) * (ρ₁.real Set.univ * ρ₂.real Set.univ)) := by
  dsimp only [energyFrullaniKernel]
  have hint1 : Integrable (fun p : ℝ × ℝ ↦ Real.exp (-t * ((p.1 - p.2) / 4) ^ 2))
      (ρ₁.prod ρ₂) := by
    refine Integrable.of_bound (by fun_prop : Measurable fun p : ℝ × ℝ ↦
      Real.exp (-t * ((p.1 - p.2) / 4) ^ 2)).aestronglyMeasurable 1
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ((p.1 - p.2) / 4)])
  rw [integral_const_mul, integral_sub hint1 (integrable_const _), integral_const, smul_eq_mul,
    prod_real_univ, integral_exp_neg_sub_sq_prod_eq_charFun ht, mul_comm _ (Real.exp (-t))]

private lemma energyFrullaniKernel_comb_eq_charFun_sq {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hmass_r : μ.real Set.univ = ν.real Set.univ)
    {t : ℝ} (ht : 0 < t) :
    (∫ p : ℝ × ℝ, energyFrullaniKernel p.1 p.2 t ∂(μ.prod μ)) +
      (∫ p : ℝ × ℝ, energyFrullaniKernel p.1 p.2 t ∂(ν.prod ν)) -
      (∫ p : ℝ × ℝ, energyFrullaniKernel p.1 p.2 t ∂(μ.prod ν)) -
      (∫ p : ℝ × ℝ, energyFrullaniKernel p.1 p.2 t ∂(ν.prod μ)) =
      t⁻¹ * ∫ ξ : ℝ, ‖charFun μ ξ - charFun ν ξ‖ ^ 2
        ∂(gaussianReal 0 ⟨t / 8, by positivity⟩) := by
  let v : ℝ≥0 := ⟨t / 8, by positivity⟩
  let γ : Measure ℝ := gaussianReal 0 v
  have hint_cf (ρ₁ ρ₂ : Measure ℝ) [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] :
      Integrable (fun ξ : ℝ ↦ (charFun ρ₁ ξ * starRingEnd ℂ (charFun ρ₂ ξ)).re) γ := by
    have hcont : Continuous fun ξ : ℝ ↦ (charFun ρ₁ ξ * starRingEnd ℂ (charFun ρ₂ ξ)).re :=
      Complex.continuous_re.comp
        (continuous_charFun.mul (Complex.continuous_conj.comp continuous_charFun))
    refine Integrable.of_bound hcont.aestronglyMeasurable
      (ρ₁.real Set.univ * ρ₂.real Set.univ) (Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |(charFun ρ₁ ξ * starRingEnd ℂ (charFun ρ₂ ξ)).re|
        ≤ ‖charFun ρ₁ ξ * starRingEnd ℂ (charFun ρ₂ ξ)‖ := Complex.abs_re_le_norm _
      _ ≤ ρ₁.real Set.univ * ρ₂.real Set.univ := by
          rw [norm_mul, Complex.norm_conj]
          exact mul_le_mul (norm_charFun_le _) (norm_charFun_le _)
            (norm_nonneg _) (by positivity)
  rw [integral_energyFrullaniKernel_prod_eq_charFun μ μ ht,
    integral_energyFrullaniKernel_prod_eq_charFun ν ν ht,
    integral_energyFrullaniKernel_prod_eq_charFun μ ν ht,
    integral_energyFrullaniKernel_prod_eq_charFun ν μ ht, hmass_r]
  change t⁻¹ * ((∫ ξ : ℝ, (charFun μ ξ * starRingEnd ℂ (charFun μ ξ)).re ∂γ) -
          Real.exp (-t) * (ν.real Set.univ * ν.real Set.univ)) +
        t⁻¹ * ((∫ ξ : ℝ, (charFun ν ξ * starRingEnd ℂ (charFun ν ξ)).re ∂γ) -
          Real.exp (-t) * (ν.real Set.univ * ν.real Set.univ)) -
        t⁻¹ * ((∫ ξ : ℝ, (charFun μ ξ * starRingEnd ℂ (charFun ν ξ)).re ∂γ) -
          Real.exp (-t) * (ν.real Set.univ * ν.real Set.univ)) -
        t⁻¹ * ((∫ ξ : ℝ, (charFun ν ξ * starRingEnd ℂ (charFun μ ξ)).re ∂γ) -
          Real.exp (-t) * (ν.real Set.univ * ν.real Set.univ)) =
      t⁻¹ * ∫ ξ : ℝ, ‖charFun μ ξ - charFun ν ξ‖ ^ 2 ∂γ
  have hsub_const :
      t⁻¹ * ((∫ ξ : ℝ, (charFun μ ξ * starRingEnd ℂ (charFun μ ξ)).re ∂γ) -
          Real.exp (-t) * (ν.real Set.univ * ν.real Set.univ)) +
        t⁻¹ * ((∫ ξ : ℝ, (charFun ν ξ * starRingEnd ℂ (charFun ν ξ)).re ∂γ) -
          Real.exp (-t) * (ν.real Set.univ * ν.real Set.univ)) -
        t⁻¹ * ((∫ ξ : ℝ, (charFun μ ξ * starRingEnd ℂ (charFun ν ξ)).re ∂γ) -
          Real.exp (-t) * (ν.real Set.univ * ν.real Set.univ)) -
        t⁻¹ * ((∫ ξ : ℝ, (charFun ν ξ * starRingEnd ℂ (charFun μ ξ)).re ∂γ) -
          Real.exp (-t) * (ν.real Set.univ * ν.real Set.univ)) =
      t⁻¹ * ((∫ ξ : ℝ, (charFun μ ξ * starRingEnd ℂ (charFun μ ξ)).re ∂γ) +
        (∫ ξ : ℝ, (charFun ν ξ * starRingEnd ℂ (charFun ν ξ)).re ∂γ) -
        (∫ ξ : ℝ, (charFun μ ξ * starRingEnd ℂ (charFun ν ξ)).re ∂γ) -
        (∫ ξ : ℝ, (charFun ν ξ * starRingEnd ℂ (charFun μ ξ)).re ∂γ)) := by ring
  rw [hsub_const]
  congr 1
  have hcongr : ∫ ξ : ℝ, ‖charFun μ ξ - charFun ν ξ‖ ^ 2 ∂γ =
      ∫ ξ : ℝ, ((charFun μ ξ * starRingEnd ℂ (charFun μ ξ)).re +
        (charFun ν ξ * starRingEnd ℂ (charFun ν ξ)).re -
        (charFun μ ξ * starRingEnd ℂ (charFun ν ξ)).re -
        (charFun ν ξ * starRingEnd ℂ (charFun μ ξ)).re) ∂γ :=
    integral_congr_ae (Eventually.of_forall fun ξ ↦
      (re_sub_conj_identity (charFun μ ξ) (charFun ν ξ)).symm)
  let g₁ : ℝ → ℝ := fun ξ ↦ (charFun μ ξ * starRingEnd ℂ (charFun μ ξ)).re
  let g₂ : ℝ → ℝ := fun ξ ↦ (charFun ν ξ * starRingEnd ℂ (charFun ν ξ)).re
  let g₃ : ℝ → ℝ := fun ξ ↦ (charFun μ ξ * starRingEnd ℂ (charFun ν ξ)).re
  let g₄ : ℝ → ℝ := fun ξ ↦ (charFun ν ξ * starRingEnd ℂ (charFun μ ξ)).re
  symm
  calc ∫ ξ : ℝ, ‖charFun μ ξ - charFun ν ξ‖ ^ 2 ∂γ
      = ∫ ξ : ℝ, (g₁ ξ + g₂ ξ - g₃ ξ - g₄ ξ) ∂γ := hcongr
    _ = (∫ ξ : ℝ, (g₁ ξ + g₂ ξ - g₃ ξ) ∂γ) - ∫ ξ : ℝ, g₄ ξ ∂γ :=
        integral_sub (((hint_cf μ μ).add (hint_cf ν ν)).sub (hint_cf μ ν)) (hint_cf ν μ)
    _ = ((∫ ξ : ℝ, (g₁ ξ + g₂ ξ) ∂γ) - ∫ ξ : ℝ, g₃ ξ ∂γ) - ∫ ξ : ℝ, g₄ ξ ∂γ := by
        congr 1
        exact integral_sub ((hint_cf μ μ).add (hint_cf ν ν)) (hint_cf μ ν)
    _ = (∫ ξ : ℝ, g₁ ξ ∂γ) + (∫ ξ : ℝ, g₂ ξ ∂γ) - (∫ ξ : ℝ, g₃ ξ ∂γ) -
          (∫ ξ : ℝ, g₄ ξ ∂γ) := by
        congr 2
        exact integral_add (hint_cf μ μ) (hint_cf ν ν)

/-- **Strict positive definiteness of logarithmic energy**
(`(ii)`):
if `μ, ν ≤ (cᵢ: ℝ≥0∞) • uniformMeasure (-1) 1`, `μ ≠ ν`, and `μ Set.univ = ν Set.univ`, then
`0 < logEnergy μ + logEnergy ν - 2 * logMutualEnergy μ ν`. -/
theorem logEnergy_add_sub_two_mul_pos {μ ν : Measure ℝ} {c₁ c₂ : ℝ≥0}
    (hμ : μ ≤ (c₁ : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1)
    (hν : ν ≤ (c₂ : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1)
    (hne : μ ≠ ν) (hmass : μ Set.univ = ν Set.univ) :
    0 < logEnergy μ + logEnergy ν - 2 * logMutualEnergy μ ν := by
  have : IsFiniteMeasure μ := isFiniteMeasure_of_le_smul_uniformMeasure hμ
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le_smul_uniformMeasure hν
  have hmass_r : μ.real Set.univ = ν.real Set.univ := by simp [measureReal_def, hmass]
  let F : Measure ℝ → Measure ℝ → ℝ → ℝ := fun ρ₁ ρ₂ t ↦
    ∫ p : ℝ × ℝ, energyFrullaniKernel p.1 p.2 t ∂(ρ₁.prod ρ₂)
  have hint_F {ρ₁ ρ₂ : Measure ℝ} {d₁ d₂ : ℝ≥0}
      (h₁ : ρ₁ ≤ (d₁ : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1)
      (h₂ : ρ₂ ≤ (d₂ : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1) :
      IntegrableOn (F ρ₁ ρ₂) (Ioi (0 : ℝ)) := by
    have : IsFiniteMeasure ρ₁ := isFiniteMeasure_of_le_smul_uniformMeasure h₁
    have : IsFiniteMeasure ρ₂ := isFiniteMeasure_of_le_smul_uniformMeasure h₂
    exact (integrable_energyFrullaniKernel_prod h₁ h₂).integral_prod_right
  have hint_comb : IntegrableOn
      (fun t : ℝ ↦ F μ μ t + F ν ν t - F μ ν t - F ν μ t) (Ioi (0 : ℝ)) :=
    (((hint_F hμ hμ).add (hint_F hν hν)).sub (hint_F hμ hν)).sub (hint_F hν hμ)
  have hval_comb : ∫ t in Ioi (0 : ℝ), (F μ μ t + F ν ν t - F μ ν t - F ν μ t) ∂volume =
      2 * (logEnergy μ + logEnergy ν - 2 * logMutualEnergy μ ν) := by
    have hsub₁ : IntegrableOn (fun t : ℝ ↦ F μ μ t + F ν ν t - F μ ν t) (Ioi (0 : ℝ)) :=
      ((hint_F hμ hμ).add (hint_F hν hν)).sub (hint_F hμ hν)
    have hadd₁ : IntegrableOn (fun t : ℝ ↦ F μ μ t + F ν ν t) (Ioi (0 : ℝ)) :=
      (hint_F hμ hμ).add (hint_F hν hν)
    calc ∫ t in Ioi (0 : ℝ), (F μ μ t + F ν ν t - F μ ν t - F ν μ t) ∂volume
        = (∫ t in Ioi (0 : ℝ), (F μ μ t + F ν ν t - F μ ν t) ∂volume) -
            ∫ t in Ioi (0 : ℝ), F ν μ t ∂volume := integral_sub hsub₁ (hint_F hν hμ)
      _ = (∫ t in Ioi (0 : ℝ), (F μ μ t + F ν ν t) ∂volume) -
            (∫ t in Ioi (0 : ℝ), F μ ν t ∂volume) -
            ∫ t in Ioi (0 : ℝ), F ν μ t ∂volume := by
          rw [integral_sub hadd₁ (hint_F hμ hν)]
      _ = (∫ t in Ioi (0 : ℝ), F μ μ t ∂volume) + (∫ t in Ioi (0 : ℝ), F ν ν t ∂volume) -
            (∫ t in Ioi (0 : ℝ), F μ ν t ∂volume) -
            (∫ t in Ioi (0 : ℝ), F ν μ t ∂volume) := by
          rw [integral_add (hint_F hμ hμ) (hint_F hν hν)]
      _ = 2 * (logEnergy μ + logEnergy ν - 2 * logMutualEnergy μ ν) := by
          have h1 := integral_energyFrullaniKernel_eq hμ hμ
          have h2 := integral_energyFrullaniKernel_eq hν hν
          have h3 := integral_energyFrullaniKernel_eq hμ hν
          have h4 := integral_energyFrullaniKernel_eq hν hμ
          change (∫ t in Ioi (0 : ℝ), F μ μ t ∂volume) + (∫ t in Ioi (0 : ℝ), F ν ν t ∂volume) -
              (∫ t in Ioi (0 : ℝ), F μ ν t ∂volume) - (∫ t in Ioi (0 : ℝ), F ν μ t ∂volume) =
            2 * (logEnergy μ + logEnergy ν - 2 * logMutualEnergy μ ν)
          rw [h1, h2, h3, h4, hmass_r, logEnergy_def, logEnergy_def, logMutualEnergy_comm hν hμ]
          ring
  have hcomb_eq {t : ℝ} (ht : 0 < t) :
      F μ μ t + F ν ν t - F μ ν t - F ν μ t =
        t⁻¹ * ∫ ξ : ℝ, ‖charFun μ ξ - charFun ν ξ‖ ^ 2
          ∂(gaussianReal 0 ⟨t / 8, by positivity⟩) :=
    energyFrullaniKernel_comb_eq_charFun_sq hmass_r ht
  have hnonneg : ∀ᵐ t : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      0 ≤ F μ μ t + F ν ν t - F μ ν t - F ν μ t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [hcomb_eq ht]
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt ht)) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hge : 0 ≤ logEnergy μ + logEnergy ν - 2 * logMutualEnergy μ ν := by
    have hnonneg_int : 0 ≤ ∫ t in Ioi (0 : ℝ), (F μ μ t + F ν ν t - F μ ν t - F ν μ t) ∂volume :=
      integral_nonneg_of_ae hnonneg
    linarith [hval_comb]
  by_contra hle
  push Not at hle
  have hzero_int : ∫ t in Ioi (0 : ℝ), (F μ μ t + F ν ν t - F μ ν t - F ν μ t) ∂volume = 0 := by
    linarith [hval_comb]
  have hae_zero :
      (fun t : ℝ ↦ F μ μ t + F ν ν t - F μ ν t - F ν μ t) =ᵐ[volume.restrict (Ioi 0)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg hint_comb).mp hzero_int
  have hae_imp : ∀ᵐ t : ℝ ∂volume, t ∈ Ioi (0 : ℝ) → F μ μ t + F ν ν t - F μ ν t - F ν μ t = 0 :=
    (ae_restrict_iff' measurableSet_Ioi).mp hae_zero
  have h_ex : ∃ t₀ ∈ Ioi (0 : ℝ), F μ μ t₀ + F ν ν t₀ - F μ ν t₀ - F ν μ t₀ = 0 := by
    by_contra hno
    push Not at hno
    have hset : {t : ℝ | ¬ (t ∈ Ioi (0 : ℝ) → F μ μ t + F ν ν t - F μ ν t - F ν μ t = 0)} =
        Ioi (0 : ℝ) := by
      ext t; simp only [Set.mem_ofPred_eq, not_imp]
      exact ⟨fun h ↦ h.1, fun ht ↦ ⟨ht, hno t ht⟩⟩
    have hzero : volume (Ioi (0 : ℝ)) = 0 := hset ▸ ae_iff.mp hae_imp
    rw [Real.volume_Ioi] at hzero
    exact ENNReal.top_ne_zero hzero
  obtain ⟨t₀, ht₀_mem, ht₀_zero⟩ := h_ex
  have ht₀_pos : 0 < t₀ := ht₀_mem
  rw [hcomb_eq ht₀_pos] at ht₀_zero
  have hint_zero : ∫ ξ : ℝ, ‖charFun μ ξ - charFun ν ξ‖ ^ 2
      ∂(gaussianReal 0 ⟨t₀ / 8, by positivity⟩) = 0 :=
    (mul_eq_zero.mp ht₀_zero).resolve_left (inv_ne_zero ht₀_pos.ne')
  let v₀ : ℝ≥0 := ⟨t₀ / 8, by positivity⟩
  have hv₀_ne : v₀ ≠ 0 := by
    intro h
    have : t₀ / 8 = 0 := congrArg NNReal.toReal h
    linarith
  have hcont_sq : Continuous fun ξ : ℝ ↦ ‖charFun μ ξ - charFun ν ξ‖ ^ 2 :=
    ((continuous_charFun.sub continuous_charFun).norm).pow 2
  have hint_sq : Integrable (fun ξ : ℝ ↦ ‖charFun μ ξ - charFun ν ξ‖ ^ 2) (gaussianReal 0 v₀) := by
    refine Integrable.of_bound hcont_sq.aestronglyMeasurable
      ((μ.real Set.univ + ν.real Set.univ) ^ 2) (Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hnb : ‖charFun μ ξ - charFun ν ξ‖ ≤ μ.real Set.univ + ν.real Set.univ :=
      (norm_sub_le _ _).trans (add_le_add (norm_charFun_le _) (norm_charFun_le _))
    exact pow_le_pow_left₀ (norm_nonneg _) hnb 2
  have hae_γ : (fun ξ : ℝ ↦ ‖charFun μ ξ - charFun ν ξ‖ ^ 2) =ᵐ[gaussianReal 0 v₀] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _) hint_sq).mp
      hint_zero
  have hae_vol : (fun ξ : ℝ ↦ ‖charFun μ ξ - charFun ν ξ‖ ^ 2) =ᵐ[volume] 0 :=
    (gaussianReal_absolutelyContinuous' 0 hv₀_ne).ae_eq hae_γ
  have hae_restr :
      (fun ξ : ℝ ↦ ‖charFun μ ξ - charFun ν ξ‖ ^ 2) =ᵐ[volume.restrict Set.univ] 0 := by
    rwa [Measure.restrict_univ]
  have hEqOn : EqOn (fun ξ : ℝ ↦ ‖charFun μ ξ - charFun ν ξ‖ ^ 2) 0 Set.univ :=
    Measure.eqOn_open_of_ae_eq hae_restr isOpen_univ hcont_sq.continuousOn continuousOn_const
  have hcf_eq : charFun μ = charFun ν := by
    ext ξ
    have h0 : ‖charFun μ ξ - charFun ν ξ‖ ^ 2 = 0 := hEqOn (Set.mem_univ ξ)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  exact hne (Measure.ext_of_charFun hcf_eq)

/-- Concrete witness for mutual logarithmic energy symmetry and strict positive definiteness,
comparing `uniformMeasure (-1) 1` and `uniformMeasure (-1 / 2) (1 / 2)`. -/
theorem logEnergy_strictPos_witness :
    logMutualEnergy (uniformMeasure (-1 : ℝ) 1) (uniformMeasure (-1 / 2 : ℝ) (1 / 2)) =
        logMutualEnergy (uniformMeasure (-1 / 2 : ℝ) (1 / 2)) (uniformMeasure (-1 : ℝ) 1) ∧
      0 < logEnergy (uniformMeasure (-1 : ℝ) 1) +
        logEnergy (uniformMeasure (-1 / 2 : ℝ) (1 / 2)) -
        2 * logMutualEnergy (uniformMeasure (-1 : ℝ) 1) (uniformMeasure (-1 / 2 : ℝ) (1 / 2)) := by
  let ν : Measure ℝ := uniformMeasure (-1 / 2 : ℝ) (1 / 2 : ℝ)
  have hν_eq : ν = volume.restrict (Icc (-1 / 2 : ℝ) (1 / 2)) := by
    simp only [ν]
    rw [uniformMeasure_eq_smul, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    norm_num
  have : IsProbabilityMeasure ν := isProbabilityMeasure_uniformMeasure (by norm_num)
  have : IsProbabilityMeasure (uniformMeasure (-1 : ℝ) 1) :=
    isProbabilityMeasure_uniformMeasure (by norm_num)
  have h2u : (2 : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1 = volume.restrict (Icc (-1 : ℝ) 1) := by
    rw [uniformMeasure_neg_one_one_eq_smul_Icc, ← mul_smul,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_smul]
  have hν_le : ν ≤ (2 : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1 := by
    rw [hν_eq, h2u]
    exact Measure.restrict_mono (Icc_subset_Icc (by norm_num) (by norm_num)) le_rfl
  have hmass : uniformMeasure (-1 : ℝ) 1 Set.univ = ν Set.univ := by simp
  have hμ_le : uniformMeasure (-1 : ℝ) 1 ≤ (2 : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1 := by
    intro s
    rw [_root_.smul_apply, smul_eq_mul]
    exact le_mul_of_one_le_left _root_.zero_le (by norm_num)
  have hne : uniformMeasure (-1 : ℝ) 1 ≠ ν := by
    intro heq
    have h0 : ν (Ioo (1 / 2 : ℝ) 1) = 0 := by
      rw [hν_eq, Measure.restrict_apply measurableSet_Ioo]
      have hdisj : Ioo (1 / 2 : ℝ) 1 ∩ Icc (-1 / 2 : ℝ) (1 / 2) = ∅ := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Icc, Set.mem_empty_iff_false,
          iff_false, not_and]; intro ht _; linarith [ht.1]
      rw [hdisj, measure_empty]
    have hpos : (0 : ℝ≥0∞) < uniformMeasure (-1 : ℝ) 1 (Ioo (1 / 2 : ℝ) 1) := by
      rw [uniformMeasure_neg_one_one_eq_smul_Icc, _root_.smul_apply,
        Measure.restrict_apply measurableSet_Ioo,
        show Ioo (1 / 2 : ℝ) 1 ∩ Icc (-1 : ℝ) 1 = Ioo (1 / 2 : ℝ) 1 by
          ext t; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Icc, and_iff_left_iff_imp]
          intro ht; exact ⟨by linarith [ht.1], ht.2.le⟩,
        Real.volume_Ioo]
      norm_num [smul_eq_mul]
    rw [heq] at hpos
    exact hpos.ne' h0
  exact ⟨logMutualEnergy_comm hμ_le hν_le, logEnergy_add_sub_two_mul_pos hμ_le hν_le hne hmass⟩

end MeasureTheory
