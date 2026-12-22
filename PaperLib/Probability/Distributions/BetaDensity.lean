/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OrthogonalPolynomials.SemiClassical.MonicOrthogonal
public import PaperLib.Probability.Distributions.FourParamBeta
public import TauCeti.Probability.Distributions.Affine

import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Four-Parameter Beta Density, Pearson Type I ODE Uniqueness, and Centered Moments

This module develops the Lebesgue probability density function, `withDensity` / `HasPDF` /
Radon–Nikodym theory, Pearson Type I differential equation characterization and uniqueness on
`(a, b)`, and centered `[-1, 1]` specialization for the four-parameter Beta distribution
`fourParamBetaMeasure p q a b`.

## Main declarations

- `ProbabilityTheory.fourParamBetaKernel`, `ProbabilityTheory.fourParamBetaPDFReal`,
  `ProbabilityTheory.fourParamBetaPDF`: unnormalized Beta kernel `(y - a)^(p - 1) * (b - y)^(q - 1)`
  and real / `ℝ≥0∞`-valued densities supported on `(a, b)`, together with boundary vanishing,
  nonnegativity, strict positivity, measurability, and affine-scaling relation to `betaPDFReal`.
- `ProbabilityTheory.fourParamBetaPDF_eq_affineDensity`,
  `ProbabilityTheory.fourParamBetaMeasure_eq_withDensity`,
  `ProbabilityTheory.fourParamBetaMeasure_eq_withDensity_ofReal`,
  `ProbabilityTheory.lintegral_fourParamBetaPDF_eq_one`,
  `ProbabilityTheory.integral_fourParamBetaPDFReal_eq_one`,
  `ProbabilityTheory.integral_Ioo_fourParamBetaPDFReal_eq_one`,
  `ProbabilityTheory.integrable_fourParamBetaPDFReal`,
  `ProbabilityTheory.hasPDF_of_hasLaw_fourParamBetaMeasure`,
  `ProbabilityTheory.pdf_eq_fourParamBetaPDF_of_hasLaw_fourParamBetaMeasure`,
  `ProbabilityTheory.rnDeriv_fourParamBetaMeasure`,
  `ProbabilityTheory.integrable_fourParamBetaMeasure_iff`,
  `ProbabilityTheory.integral_fourParamBetaMeasure_eq`: density presentation of
  `fourParamBetaMeasure`, `HasPDF`, Radon–Nikodym derivative, and Bochner integration transfer.
- `ProbabilityTheory.hasDerivAt_mul_fourParamBetaKernel`,
  `ProbabilityTheory.satisfiesPearsonEquation_fourParamBetaKernel`,
  `ProbabilityTheory.satisfiesPearsonEquation_fourParamBetaPDFReal`,
  `ProbabilityTheory.satisfiesPearsonEquation_smul_fourParamBetaPDFReal`,
  `ProbabilityTheory.exists_eq_mul_fourParamBetaKernel_of_satisfiesPearsonEquation`,
  `ProbabilityTheory.eqOn_Ioo_smul_fourParamBetaPDFReal_of_satisfiesPearsonEquation`: forward
  Pearson Type I differential equation and uniqueness on `(a, b)` via the integrating factor
  `(x - a) ^ p * (b - x) ^ q`.
- `ProbabilityTheory.fourParamBetaPDFReal_neg_one_one`,
  `ProbabilityTheory.fourParamBetaPDFReal_centered_inv`,
  `ProbabilityTheory.satisfiesPearsonEquation_fourParamBetaPDFReal_centered`,
  `ProbabilityTheory.eqOn_Ioo_smul_fourParamBetaPDFReal_centered_of_satisfiesPearsonEquation`,
  `ProbabilityTheory.integral_id_fourParamBetaMeasure_centered_inv`,
  `ProbabilityTheory.integral_sq_fourParamBetaMeasure_neg_one_one`,
  `ProbabilityTheory.integral_sq_fourParamBetaMeasure_centered_inv`: centered `[-1, 1]`
  normalization `4 ^ (1 / 2 - 1 / L) / B((1 + γ) / L, (1 - γ) / L)`, centered Pearson ODE
  uniqueness, and closed-form first and second moments.
- `ProbabilityTheory.fourParamBetaPDFReal_one_one_neg_one_one`,
  `ProbabilityTheory.integral_sq_fourParamBetaMeasure_one_one_neg_one_one`,
  `ProbabilityTheory.satisfiesPearsonEquation_fourParamBetaPDFReal_three_quarters`,
  `ProbabilityTheory.not_satisfiesPearsonEquation_const_one_neg_one_one`: positive and negative
  non-vacuity witnesses.

## References

* Giacomo Albi, Elisa Calzola, Giacomo Dimarco, Mattia Zanella, *Impact of opinion formation
  phenomena in epidemic dynamics: kinetic modeling on networks*, arXiv:2409.17669 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Four-parameter Beta kernel and densities -/

section Definitions

/-- Unnormalized four-parameter Beta kernel `(y - a) ^ (p - 1) * (b - y) ^ (q - 1)`. -/
noncomputable def fourParamBetaKernel (p q a b y : ℝ) : ℝ :=
  (y - a) ^ (p - 1) * (b - y) ^ (q - 1)

theorem fourParamBetaKernel_def (p q a b y : ℝ) :
    fourParamBetaKernel p q a b y = (y - a) ^ (p - 1) * (b - y) ^ (q - 1) := rfl

@[simp, grind =]
theorem fourParamBetaKernel_one_one (a b y : ℝ) :
    fourParamBetaKernel 1 1 a b y = 1 := by
  simp [fourParamBetaKernel_def]

@[simp, grind =]
theorem fourParamBetaKernel_zero_one (p q y : ℝ) :
    fourParamBetaKernel p q 0 1 y = y ^ (p - 1) * (1 - y) ^ (q - 1) := by
  simp [fourParamBetaKernel_def]

theorem fourParamBetaKernel_pos {p q a b y : ℝ} (hy : y ∈ Ioo a b) :
    0 < fourParamBetaKernel p q a b y := by
  rw [fourParamBetaKernel_def]
  exact mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hy.1) _)
    (Real.rpow_pos_of_pos (sub_pos.mpr hy.2) _)

/-- Real-valued probability density function of the four-parameter Beta distribution on `(a, b)`,
defined as `(y - a) ^ (p - 1) * (b - y) ^ (q - 1) / (beta p q * (b - a) ^ (p + q - 1))` on
`Ioo a b` and `0` elsewhere (in particular, `0` everywhere when `b ≤ a`). -/
noncomputable def fourParamBetaPDFReal (p q a b y : ℝ) : ℝ :=
  if a < y ∧ y < b then
    (y - a) ^ (p - 1) * (b - y) ^ (q - 1) / (beta p q * (b - a) ^ (p + q - 1))
  else
    0

theorem fourParamBetaPDFReal_def (p q a b y : ℝ) :
    fourParamBetaPDFReal p q a b y =
      if a < y ∧ y < b then
        (y - a) ^ (p - 1) * (b - y) ^ (q - 1) / (beta p q * (b - a) ^ (p + q - 1))
      else
        0 := rfl

/-- `ℝ≥0∞`-valued probability density function of the four-parameter Beta distribution. -/
noncomputable def fourParamBetaPDF (p q a b y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (fourParamBetaPDFReal p q a b y)

theorem fourParamBetaPDF_def (p q a b y : ℝ) :
    fourParamBetaPDF p q a b y = ENNReal.ofReal (fourParamBetaPDFReal p q a b y) := rfl

theorem fourParamBetaPDFReal_of_mem_Ioo {p q a b y : ℝ} (hy : y ∈ Ioo a b) :
    fourParamBetaPDFReal p q a b y =
      fourParamBetaKernel p q a b y / (beta p q * (b - a) ^ (p + q - 1)) := by
  rw [fourParamBetaPDFReal_def, fourParamBetaKernel_def, ite_eq_left ⟨hy.1, hy.2⟩]

@[simp, grind =]
theorem fourParamBetaPDFReal_eq_zero_of_le_left {p q a b y : ℝ} (hy : y ≤ a) :
    fourParamBetaPDFReal p q a b y = 0 := by
  rw [fourParamBetaPDFReal_def, ite_eq_right (fun h ↦ hy.not_gt h.1)]

@[simp, grind =]
theorem fourParamBetaPDFReal_eq_zero_of_right_le {p q a b y : ℝ} (hy : b ≤ y) :
    fourParamBetaPDFReal p q a b y = 0 := by
  rw [fourParamBetaPDFReal_def, ite_eq_right (fun h ↦ hy.not_gt h.2)]

@[simp, grind =]
theorem fourParamBetaPDFReal_eq_zero_of_le {p q a b y : ℝ} (hab : b ≤ a) :
    fourParamBetaPDFReal p q a b y = 0 := by
  rw [fourParamBetaPDFReal_def, ite_eq_right (fun h ↦ hab.not_gt (h.1.trans h.2))]

@[simp, grind =]
theorem fourParamBetaPDF_eq_zero_of_le_left {p q a b y : ℝ} (hy : y ≤ a) :
    fourParamBetaPDF p q a b y = 0 := by
  simp [fourParamBetaPDF_def, fourParamBetaPDFReal_eq_zero_of_le_left hy]

@[simp, grind =]
theorem fourParamBetaPDF_eq_zero_of_right_le {p q a b y : ℝ} (hy : b ≤ y) :
    fourParamBetaPDF p q a b y = 0 := by
  simp [fourParamBetaPDF_def, fourParamBetaPDFReal_eq_zero_of_right_le hy]

@[simp, grind =]
theorem fourParamBetaPDF_eq_zero_of_le {p q a b y : ℝ} (hab : b ≤ a) :
    fourParamBetaPDF p q a b y = 0 := by
  simp [fourParamBetaPDF_def, fourParamBetaPDFReal_eq_zero_of_le hab]

@[simp, grind =]
theorem fourParamBetaPDFReal_zero_one (p q y : ℝ) :
    fourParamBetaPDFReal p q 0 1 y = betaPDFReal p q y := by
  rw [fourParamBetaPDFReal_def, betaPDFReal]
  by_cases hy : 0 < y ∧ y < 1
  · simp [hy, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
  · simp [hy]

@[simp, grind =]
theorem fourParamBetaPDF_zero_one (p q y : ℝ) :
    fourParamBetaPDF p q 0 1 y = betaPDF p q y := by
  rw [fourParamBetaPDF_def, fourParamBetaPDFReal_zero_one, betaPDF]

/-- For `a < b`, the four-parameter Beta density is the affine rescaling
`|b - a|⁻¹ * betaPDFReal p q ((y - a) / (b - a))` of the standard Beta density. -/
theorem fourParamBetaPDFReal_eq_inv_span_mul_betaPDFReal {p q a b : ℝ} (hab : a < b) (y : ℝ) :
    fourParamBetaPDFReal p q a b y = |b - a|⁻¹ * betaPDFReal p q ((y - a) / (b - a)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [fourParamBetaPDFReal_def, betaPDFReal, abs_of_pos hba]
  have hiff : (a < y ∧ y < b) ↔ (0 < (y - a) / (b - a) ∧ (y - a) / (b - a) < 1) := by
    rw [lt_div_iff₀ hba, div_lt_one hba, zero_mul, sub_pos, sub_lt_sub_iff_right]
  by_cases hy : a < y ∧ y < b
  · have hy' : 0 < (y - a) / (b - a) ∧ (y - a) / (b - a) < 1 := hiff.mp hy
    rw [ite_eq_left hy, ite_eq_left hy']
    have h1 : 1 - (y - a) / (b - a) = (b - y) / (b - a) := by field_simp; ring
    have hpow : (b - a) * (b - a) ^ (p - 1) * (b - a) ^ (q - 1) = (b - a) ^ (p + q - 1) := by
      calc
        (b - a) * (b - a) ^ (p - 1) * (b - a) ^ (q - 1)
            = (b - a) ^ (1 : ℝ) * (b - a) ^ (p - 1) * (b - a) ^ (q - 1) := by
          rw [Real.rpow_one]
        _ = (b - a) ^ (1 + (p - 1) + (q - 1)) := by
          rw [Real.rpow_add hba, Real.rpow_add hba]
        _ = (b - a) ^ (p + q - 1) := by ring_nf
    rw [h1, Real.div_rpow (sub_nonneg.mpr hy.1.le) hba.le,
      Real.div_rpow (sub_nonneg.mpr hy.2.le) hba.le]
    calc
      (y - a) ^ (p - 1) * (b - y) ^ (q - 1) / (beta p q * (b - a) ^ (p + q - 1))
          = (y - a) ^ (p - 1) * (b - y) ^ (q - 1) *
              (beta p q * ((b - a) * (b - a) ^ (p - 1) * (b - a) ^ (q - 1)))⁻¹ := by
        rw [hpow, div_eq_mul_inv]
      _ = (b - a)⁻¹ * (1 / beta p q * ((y - a) ^ (p - 1) / (b - a) ^ (p - 1)) *
            ((b - y) ^ (q - 1) / (b - a) ^ (q - 1))) := by
        simp only [div_eq_mul_inv, mul_inv]
        ring
  · have hy' : ¬ (0 < (y - a) / (b - a) ∧ (y - a) / (b - a) < 1) := mt hiff.mpr hy
    rw [ite_eq_right hy, ite_eq_right hy', mul_zero]

/-- For positive shape parameters `0 < p` and `0 < q`, `fourParamBetaPDFReal` is strictly positive
on `(a, b)`. -/
theorem fourParamBetaPDFReal_pos {p q a b y : ℝ} (hp : 0 < p) (hq : 0 < q) (hy : y ∈ Ioo a b) :
    0 < fourParamBetaPDFReal p q a b y := by
  rw [fourParamBetaPDFReal_of_mem_Ioo hy]
  exact div_pos (fourParamBetaKernel_pos hy)
    (mul_pos (beta_pos hp hq) (Real.rpow_pos_of_pos (sub_pos.mpr (hy.1.trans hy.2)) _))

/-- For positive shape parameters `0 < p` and `0 < q`, `fourParamBetaPDFReal` is everywhere
nonnegative. -/
theorem fourParamBetaPDFReal_nonneg {p q a b : ℝ} (hp : 0 < p) (hq : 0 < q) (y : ℝ) :
    0 ≤ fourParamBetaPDFReal p q a b y := by
  by_cases hy : y ∈ Ioo a b
  · exact (fourParamBetaPDFReal_pos hp hq hy).le
  · rw [fourParamBetaPDFReal_def, ite_eq_right (by simpa [mem_Ioo] using hy)]

@[fun_prop]
theorem measurable_fourParamBetaKernel (p q a b : ℝ) :
    Measurable (fourParamBetaKernel p q a b) := by
  have h : fourParamBetaKernel p q a b = fun y ↦ (y - a) ^ (p - 1) * (b - y) ^ (q - 1) := rfl
  rw [h]
  fun_prop

@[fun_prop]
theorem measurable_fourParamBetaPDFReal (p q a b : ℝ) :
    Measurable (fourParamBetaPDFReal p q a b) := by
  have h : fourParamBetaPDFReal p q a b = (Ioo a b).indicator
      (fun y ↦ (y - a) ^ (p - 1) * (b - y) ^ (q - 1) /
        (beta p q * (b - a) ^ (p + q - 1))) := by
    funext y
    by_cases hy : y ∈ Ioo a b
    · rw [indicator_of_mem hy, fourParamBetaPDFReal_def, ite_eq_left ⟨hy.1, hy.2⟩]
    · rw [indicator_of_notMem hy, fourParamBetaPDFReal_def,
        ite_eq_right (by simpa [mem_Ioo] using hy)]
  rw [h]
  exact Measurable.indicator (by fun_prop) measurableSet_Ioo

@[fun_prop]
theorem stronglyMeasurable_fourParamBetaPDFReal (p q a b : ℝ) :
    StronglyMeasurable (fourParamBetaPDFReal p q a b) :=
  (measurable_fourParamBetaPDFReal p q a b).stronglyMeasurable

@[fun_prop]
theorem measurable_fourParamBetaPDF (p q a b : ℝ) :
    Measurable (fourParamBetaPDF p q a b) := by
  have h : fourParamBetaPDF p q a b = fun y ↦ ENNReal.ofReal (fourParamBetaPDFReal p q a b y) :=
    rfl
  rw [h]
  exact (measurable_fourParamBetaPDFReal p q a b).ennreal_ofReal

end Definitions

/-! ### Measure presentation, `HasPDF`, Radon–Nikodym derivative, and integration transfer -/

section DensityMeasure

/-- For `a < b`, `fourParamBetaPDF p q a b` is the affine transform of `betaPDF p q` under
`x ↦ a + (b - a) * x`. -/
theorem fourParamBetaPDF_eq_affineDensity (p q : ℝ) {a b : ℝ} (hab : a < b) :
    fourParamBetaPDF p q a b = TauCeti.Probability.affineDensity a (b - a) (betaPDF p q) := by
  funext y
  rw [fourParamBetaPDF_def, fourParamBetaPDFReal_eq_inv_span_mul_betaPDFReal hab,
    ENNReal.ofReal_mul (inv_nonneg.mpr (abs_nonneg _)), TauCeti.Probability.affineDensity_apply,
    betaPDF]

/-- For `a < b`, `fourParamBetaMeasure p q a b` equals
`volume.withDensity (fourParamBetaPDF p q a b)`. -/
theorem fourParamBetaMeasure_eq_withDensity (p q : ℝ) {a b : ℝ} (hab : a < b) :
    fourParamBetaMeasure p q a b = volume.withDensity (fourParamBetaPDF p q a b) := by
  rw [fourParamBetaMeasure_def, betaMeasure,
    TauCeti.Probability.map_affine_withDensity_volume _ (sub_ne_zero.mpr hab.ne'),
    fourParamBetaPDF_eq_affineDensity p q hab]

/-- Real-density presentation of `fourParamBetaMeasure p q a b` for `a < b`. -/
theorem fourParamBetaMeasure_eq_withDensity_ofReal (p q : ℝ) {a b : ℝ} (hab : a < b) :
    fourParamBetaMeasure p q a b =
      volume.withDensity fun y ↦ ENNReal.ofReal (fourParamBetaPDFReal p q a b y) :=
  fourParamBetaMeasure_eq_withDensity p q hab

/-- For `0 < p`, `0 < q`, and `a < b`, the `ℝ≥0∞`-valued four-parameter Beta density integrates to
`1` with respect to Lebesgue measure. -/
@[simp]
theorem lintegral_fourParamBetaPDF_eq_one {p q a b : ℝ} (hp : 0 < p) (hq : 0 < q) (hab : a < b) :
    ∫⁻ y, fourParamBetaPDF p q a b y = 1 := by
  have hprob : IsProbabilityMeasure (fourParamBetaMeasure p q a b) :=
    isProbabilityMeasure_fourParamBetaMeasure hp hq a b
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
    ← fourParamBetaMeasure_eq_withDensity p q hab, measure_univ]

/-- For `0 < p`, `0 < q`, and `a < b`, `fourParamBetaPDFReal p q a b` is Lebesgue integrable. -/
theorem integrable_fourParamBetaPDFReal {p q a b : ℝ} (hp : 0 < p) (hq : 0 < q) (hab : a < b) :
    Integrable (fourParamBetaPDFReal p q a b) := by
  have hprob : IsProbabilityMeasure (fourParamBetaMeasure p q a b) :=
    isProbabilityMeasure_fourParamBetaMeasure hp hq a b
  exact TauCeti.MeasureTheory.integrable_of_eq_withDensity
    (fourParamBetaMeasure_eq_withDensity_ofReal p q hab)
    (measurable_fourParamBetaPDFReal p q a b).aemeasurable
    (ae_of_all _ (fourParamBetaPDFReal_nonneg hp hq))

/-- For `0 < p`, `0 < q`, and `a < b`, the real four-parameter Beta density has Lebesgue integral
`1`. -/
theorem integral_fourParamBetaPDFReal_eq_one {p q a b : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hab : a < b) :
    ∫ y, fourParamBetaPDFReal p q a b y = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ (fourParamBetaPDFReal_nonneg hp hq))
    (stronglyMeasurable_fourParamBetaPDFReal p q a b).aestronglyMeasurable]
  simp only [← fourParamBetaPDF_def, lintegral_fourParamBetaPDF_eq_one hp hq hab,
    ENNReal.toReal_one]

/-- For `0 < p`, `0 < q`, and `a < b`, the real four-parameter Beta density integrates to `1` over
`Ioo a b`. -/
theorem integral_Ioo_fourParamBetaPDFReal_eq_one {p q a b : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hab : a < b) :
    ∫ y in Ioo a b, fourParamBetaPDFReal p q a b y = 1 := by
  have hind :
      (Ioo a b).indicator (fourParamBetaPDFReal p q a b) = fourParamBetaPDFReal p q a b := by
    funext y
    by_cases hy : y ∈ Ioo a b
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy, fourParamBetaPDFReal_def,
        ite_eq_right (by simpa [mem_Ioo] using hy)]
  rw [← integral_indicator measurableSet_Ioo, hind, integral_fourParamBetaPDFReal_eq_one hp hq hab]

section HasPDF

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}

/-- A random variable distributed as `fourParamBetaMeasure p q a b` with `a < b` has a Lebesgue
probability density function. -/
theorem hasPDF_of_hasLaw_fourParamBetaMeasure {p q a b : ℝ} (hab : a < b)
    (hX : HasLaw X (fourParamBetaMeasure p q a b) P) : HasPDF X P :=
  HasLaw.hasPDF
    (by rwa [← fourParamBetaMeasure_eq_withDensity p q hab])
    (measurable_fourParamBetaPDF p q a b).aemeasurable

/-- The canonical density of a random variable distributed as `fourParamBetaMeasure p q a b`
(`a < b`) agrees a.e. with `fourParamBetaPDF p q a b`. -/
theorem pdf_eq_fourParamBetaPDF_of_hasLaw_fourParamBetaMeasure {p q a b : ℝ} (hab : a < b)
    (hX : HasLaw X (fourParamBetaMeasure p q a b) P) :
    pdf X P =ᵐ[volume] fourParamBetaPDF p q a b :=
  HasLaw.pdf_eq
    (by rwa [← fourParamBetaMeasure_eq_withDensity p q hab])
    (measurable_fourParamBetaPDF p q a b).aemeasurable

end HasPDF

/-- For `a < b`, the Radon–Nikodym derivative of `fourParamBetaMeasure p q a b` with respect to
Lebesgue measure agrees a.e. with `fourParamBetaPDF p q a b`. -/
theorem rnDeriv_fourParamBetaMeasure (p q : ℝ) {a b : ℝ} (hab : a < b) :
    (fourParamBetaMeasure p q a b).rnDeriv volume =ᵐ[volume] fourParamBetaPDF p q a b := by
  rw [fourParamBetaMeasure_eq_withDensity p q hab]
  exact Measure.rnDeriv_withDensity volume (measurable_fourParamBetaPDF p q a b)

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Integrability transfer.** A function is integrable against `fourParamBetaMeasure p q a b`
(`0 < p`, `0 < q`, `a < b`) iff its `fourParamBetaPDFReal`-weighted version is Lebesgue
integrable. -/
theorem integrable_fourParamBetaMeasure_iff {p q a b : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hab : a < b) {g : ℝ → E} :
    Integrable g (fourParamBetaMeasure p q a b) ↔
      Integrable fun y ↦ fourParamBetaPDFReal p q a b y • g y := by
  rw [fourParamBetaMeasure_eq_withDensity_ofReal p q hab]
  exact TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff
    (measurable_fourParamBetaPDFReal p q a b).aemeasurable
    (ae_of_all _ (fourParamBetaPDFReal_nonneg hp hq))

/-- **Integral transfer.** Integration against `fourParamBetaMeasure p q a b` (`0 < p`, `0 < q`,
`a < b`) equals Lebesgue integration weighted by `fourParamBetaPDFReal p q a b`. -/
theorem integral_fourParamBetaMeasure_eq {p q a b : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hab : a < b) (g : ℝ → E) :
    ∫ y, g y ∂fourParamBetaMeasure p q a b = ∫ y, fourParamBetaPDFReal p q a b y • g y := by
  rw [fourParamBetaMeasure_eq_withDensity_ofReal p q hab]
  exact TauCeti.MeasureTheory.integral_withDensity_ofReal
    (measurable_fourParamBetaPDFReal p q a b).aemeasurable
    (ae_of_all _ (fourParamBetaPDFReal_nonneg hp hq)) g

end Transfer

end DensityMeasure

/-! ### Pearson Type I differential equation and uniqueness on `(a, b)` -/

section PearsonODE

private lemma hasDerivAt_integratingFactor {p q a b x : ℝ} (hxa : a < x) (hbx : x < b) :
    HasDerivAt (fun y ↦ (y - a) ^ p * (b - y) ^ q)
      (((p * b + q * a) - (p + q) * x) * fourParamBetaKernel p q a b x) x := by
  have h1 : HasDerivAt (fun y ↦ (y - a) ^ p) (1 * p * (x - a) ^ (p - 1)) x :=
    ((hasDerivAt_id x).sub_const a).rpow_const (Or.inl (sub_pos.mpr hxa).ne')
  have h2 : HasDerivAt (fun y ↦ (b - y) ^ q) ((-1) * q * (b - x) ^ (q - 1)) x :=
    ((hasDerivAt_id x).const_sub b).rpow_const (Or.inl (sub_pos.mpr hbx).ne')
  refine (h1.mul h2).congr_deriv ?_
  have hxa_pos : 0 < x - a := sub_pos.mpr hxa
  have hbx_pos : 0 < b - x := sub_pos.mpr hbx
  have hxp : (x - a) ^ p = (x - a) * (x - a) ^ (p - 1) := by
    conv_lhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add hxa_pos, Real.rpow_one]
  have hxq : (b - x) ^ q = (b - x) * (b - x) ^ (q - 1) := by
    conv_lhs => rw [show q = 1 + (q - 1) by ring, Real.rpow_add hbx_pos, Real.rpow_one]
  rw [fourParamBetaKernel_def, hxp, hxq]
  ring

private lemma mul_fourParamBetaKernel_eq {p q a b y : ℝ} (hy : y ∈ Ioo a b) :
    (y - a) * (b - y) * fourParamBetaKernel p q a b y = (y - a) ^ p * (b - y) ^ q := by
  have hya : 0 < y - a := sub_pos.mpr hy.1
  have hby : 0 < b - y := sub_pos.mpr hy.2
  rw [fourParamBetaKernel_def]
  calc
    (y - a) * (b - y) * ((y - a) ^ (p - 1) * (b - y) ^ (q - 1))
        = ((y - a) ^ (1 : ℝ) * (y - a) ^ (p - 1)) *
            ((b - y) ^ (1 : ℝ) * (b - y) ^ (q - 1)) := by
      rw [Real.rpow_one, Real.rpow_one]; ring
    _ = (y - a) ^ p * (b - y) ^ q := by
      rw [← Real.rpow_add hya, ← Real.rpow_add hby]
      congr 2 <;> ring

/-- Derivative identity for the Pearson Type I product `(y - a) * (b - y) * fourParamBetaKernel`
at any interior point `x ∈ (a, b)`. -/
theorem hasDerivAt_mul_fourParamBetaKernel (p q : ℝ) {a b x : ℝ} (hxa : a < x) (hbx : x < b) :
    HasDerivAt (fun y ↦ (y - a) * (b - y) * fourParamBetaKernel p q a b y)
      (((p * b + q * a) - (p + q) * x) * fourParamBetaKernel p q a b x) x := by
  refine (hasDerivAt_integratingFactor hxa hbx).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ⟨hxa, hbx⟩] with y hy
  exact mul_fourParamBetaKernel_eq hy

/-- `fourParamBetaKernel p q a b` satisfies the Pearson Type I differential equation on `Ioo a b`
with `σ x = (x - a) * (b - x)` and `τ x = (p * b + q * a) - (p + q) * x`. -/
theorem satisfiesPearsonEquation_fourParamBetaKernel (p q a b : ℝ) :
    Polynomial.SatisfiesPearsonEquation (Ioo a b) (fourParamBetaKernel p q a b)
      (fun x ↦ (x - a) * (b - x)) (fun x ↦ (p * b + q * a) - (p + q) * x) := by
  intro x hx
  exact hasDerivAt_mul_fourParamBetaKernel p q hx.1 hx.2

/-- `fourParamBetaPDFReal p q a b` satisfies the Pearson Type I differential equation on `Ioo a b`
with `σ x = (x - a) * (b - x)` and `τ x = (p * b + q * a) - (p + q) * x`. -/
theorem satisfiesPearsonEquation_fourParamBetaPDFReal (p q a b : ℝ) :
    Polynomial.SatisfiesPearsonEquation (Ioo a b) (fourParamBetaPDFReal p q a b)
      (fun x ↦ (x - a) * (b - x)) (fun x ↦ (p * b + q * a) - (p + q) * x) := by
  intro x hx
  let c : ℝ := beta p q * (b - a) ^ (p + q - 1)
  have hd : HasDerivAt (fun y : ℝ ↦ ((y - a) * (b - y) * fourParamBetaKernel p q a b y) / c)
      ((((p * b + q * a) - (p + q) * x) * fourParamBetaKernel p q a b x) / c) x :=
    (hasDerivAt_mul_fourParamBetaKernel p q hx.1 hx.2).div_const c
  refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    rw [fourParamBetaPDFReal_of_mem_Ioo hy]
    exact mul_div_assoc' ((y - a) * (b - y)) (fourParamBetaKernel p q a b y) c
  · rw [fourParamBetaPDFReal_of_mem_Ioo hx]
    exact mul_div_assoc _ (fourParamBetaKernel p q a b x) c

/-- Any scalar multiple `ρ * fourParamBetaPDFReal p q a b` satisfies the Pearson Type I differential
equation on `Ioo a b`. -/
theorem satisfiesPearsonEquation_smul_fourParamBetaPDFReal (ρ p q a b : ℝ) :
    Polynomial.SatisfiesPearsonEquation (Ioo a b) (fun y ↦ ρ * fourParamBetaPDFReal p q a b y)
      (fun x ↦ (x - a) * (b - x)) (fun x ↦ (p * b + q * a) - (p + q) * x) := by
  intro x hx
  have hd := (satisfiesPearsonEquation_fourParamBetaPDFReal p q a b x hx).const_mul ρ
  refine (hd.congr_of_eventuallyEq (.of_forall fun y ↦ by ring)).congr_deriv (by ring)

/-- **Uniqueness for the Pearson Type I ODE on `(a, b)` up to scaling.** Any solution `g` of
`((x - a)(b - x) g(x))' = ((p b + q a) - (p + q) x) g(x)` on `Ioo a b` is a constant multiple of
`fourParamBetaKernel p q a b` on `Ioo a b`, for arbitrary real parameters `p, q` and `a < b`. -/
theorem exists_eq_mul_fourParamBetaKernel_of_satisfiesPearsonEquation {p q a b : ℝ} {g : ℝ → ℝ}
    (hab : a < b)
    (hode : Polynomial.SatisfiesPearsonEquation (Ioo a b) g
      (fun x ↦ (x - a) * (b - x)) (fun x ↦ (p * b + q * a) - (p + q) * x)) :
    ∃ C : ℝ, ∀ x ∈ Ioo a b, g x = C * fourParamBetaKernel p q a b x := by
  let φ : ℝ → ℝ := fun y ↦ (y - a) ^ p * (b - y) ^ q
  let F : ℝ → ℝ := fun y ↦ (y - a) * (b - y) * g y / φ y
  have hF_deriv : ∀ x ∈ Ioo a b, HasDerivAt F 0 x := by
    intro x hx
    have hφ_pos : 0 < φ x :=
      mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hx.1) _)
        (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _)
    have hφ_deriv : HasDerivAt φ
        (((p * b + q * a) - (p + q) * x) * fourParamBetaKernel p q a b x) x :=
      hasDerivAt_integratingFactor hx.1 hx.2
    have hdiv := (hode x hx).div hφ_deriv hφ_pos.ne'
    refine hdiv.congr_deriv ?_
    have hker : (x - a) * (b - x) * fourParamBetaKernel p q a b x = φ x :=
      mul_fourParamBetaKernel_eq hx
    have hnum : ((p * b + q * a) - (p + q) * x) * g x * φ x -
        (x - a) * (b - x) * g x *
          (((p * b + q * a) - (p + q) * x) * fourParamBetaKernel p q a b x) = 0 := by
      calc
        ((p * b + q * a) - (p + q) * x) * g x * φ x -
            (x - a) * (b - x) * g x *
              (((p * b + q * a) - (p + q) * x) * fourParamBetaKernel p q a b x)
            = ((p * b + q * a) - (p + q) * x) * g x *
                (φ x - (x - a) * (b - x) * fourParamBetaKernel p q a b x) := by ring
        _ = 0 := by rw [hker, sub_self, mul_zero]
    rw [hnum, zero_div]
  have hF_diff : DifferentiableOn ℝ F (Ioo a b) :=
    fun x hx ↦ (hF_deriv x hx).differentiableAt.differentiableWithinAt
  have hF_zero : (Ioo a b).EqOn (deriv F) 0 :=
    fun x hx ↦ (hF_deriv x hx).deriv
  have hx₀ : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  refine ⟨F ((a + b) / 2), fun x hx ↦ ?_⟩
  have hFx : F x = F ((a + b) / 2) :=
    isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo a b).isPreconnected hF_diff hF_zero hx hx₀
  have hφ_pos : 0 < φ x :=
    mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hx.1) _)
      (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _)
  have hsig_ne : (x - a) * (b - x) ≠ 0 :=
    mul_ne_zero (sub_pos.mpr hx.1).ne' (sub_pos.mpr hx.2).ne'
  have hmul : (x - a) * (b - x) * g x =
      (x - a) * (b - x) * (F ((a + b) / 2) * fourParamBetaKernel p q a b x) := by
    calc
      (x - a) * (b - x) * g x = F x * φ x := by
        dsimp [F]; rw [div_mul_cancel₀ _ hφ_pos.ne']
      _ = F ((a + b) / 2) * φ x := by rw [hFx]
      _ = F ((a + b) / 2) * ((x - a) * (b - x) * fourParamBetaKernel p q a b x) := by
        rw [mul_fourParamBetaKernel_eq hx]
      _ = (x - a) * (b - x) * (F ((a + b) / 2) * fourParamBetaKernel p q a b x) := by ring
  exact mul_left_cancel₀ hsig_ne hmul

/-- **Mass-normalized uniqueness for the Pearson Type I ODE on `(a, b)`.** When `0 < p`, `0 < q`,
and `a < b`, any solution `g` of the Pearson Type I ODE on `Ioo a b` having mass
`∫ x in Ioo a b, g x = ρ` agrees everywhere on `Ioo a b` with `ρ * fourParamBetaPDFReal p q a b`. -/
theorem eqOn_Ioo_smul_fourParamBetaPDFReal_of_satisfiesPearsonEquation {p q a b ρ : ℝ} {g : ℝ → ℝ}
    (hp : 0 < p) (hq : 0 < q) (hab : a < b)
    (hode : Polynomial.SatisfiesPearsonEquation (Ioo a b) g
      (fun x ↦ (x - a) * (b - x)) (fun x ↦ (p * b + q * a) - (p + q) * x))
    (hmass : ∫ x in Ioo a b, g x = ρ) :
    ∀ x ∈ Ioo a b, g x = ρ * fourParamBetaPDFReal p q a b x := by
  obtain ⟨C, hC⟩ := exists_eq_mul_fourParamBetaKernel_of_satisfiesPearsonEquation hab hode
  let Z : ℝ := beta p q * (b - a) ^ (p + q - 1)
  have hC_pdf : ∀ x ∈ Ioo a b, g x = (C * Z) * fourParamBetaPDFReal p q a b x := by
    intro x hx
    rw [hC x hx, fourParamBetaPDFReal_of_mem_Ioo hx]
    have hb_ne : beta p q ≠ 0 := (beta_pos hp hq).ne'
    have hba_ne : (b - a) ^ (p + q - 1) ≠ 0 :=
      (Real.rpow_pos_of_pos (sub_pos.mpr hab) _).ne'
    dsimp [Z]
    field_simp [hb_ne, hba_ne]
  have hρ : ρ = C * Z := by
    calc
      ρ = ∫ x in Ioo a b, g x := hmass.symm
      _ = ∫ x in Ioo a b, (C * Z) * fourParamBetaPDFReal p q a b x :=
        setIntegral_congr_fun measurableSet_Ioo hC_pdf
      _ = (C * Z) * ∫ x in Ioo a b, fourParamBetaPDFReal p q a b x :=
        integral_const_mul (C * Z) _
      _ = C * Z := by rw [integral_Ioo_fourParamBetaPDFReal_eq_one hp hq hab, mul_one]
  intro x hx
  rw [hρ]
  exact hC_pdf x hx

end PearsonODE

/-! ### Centered `[-1, 1]` specialization and moments -/

section Centered

/-- Specialization of `fourParamBetaPDFReal` to the symmetric interval `(-1, 1)`. -/
theorem fourParamBetaPDFReal_neg_one_one (p q y : ℝ) :
    fourParamBetaPDFReal p q (-1) 1 y =
      if y ∈ Ioo (-1) 1 then
        (1 + y) ^ (p - 1) * (1 - y) ^ (q - 1) / (beta p q * (2 : ℝ) ^ (p + q - 1))
      else
        0 := by
  rw [fourParamBetaPDFReal_def]
  have hid1 : y - (-1 : ℝ) = 1 + y := by ring
  have hid2 : (1 : ℝ) - (-1 : ℝ) = 2 := by norm_num
  by_cases hy : y ∈ Ioo (-1 : ℝ) 1
  · rw [ite_eq_left ⟨hy.1, hy.2⟩, ite_eq_left hy, hid1, hid2]
  · have hy' : ¬ (-1 < y ∧ y < 1) := by simpa [mem_Ioo] using hy
    rw [ite_eq_right hy', ite_eq_right hy]

/-- Centered `[-1, 1]` Beta density in inverse-temperature / diffusivity parameterization
`p = (1 + γ) / L`, `q = (1 - γ) / L`, displaying the exact normalization constant
`4 ^ (1 / 2 - 1 / L) / beta ((1 + γ) / L) ((1 - γ) / L)`. -/
theorem fourParamBetaPDFReal_centered_inv (L γ y : ℝ) :
    fourParamBetaPDFReal ((1 + γ) / L) ((1 - γ) / L) (-1) 1 y =
      if y ∈ Ioo (-1) 1 then
        (4 : ℝ) ^ (1 / 2 - 1 / L) / beta ((1 + γ) / L) ((1 - γ) / L) *
          (1 + y) ^ ((1 + γ) / L - 1) * (1 - y) ^ ((1 - γ) / L - 1)
      else
        0 := by
  rw [fourParamBetaPDFReal_neg_one_one]
  by_cases hy : y ∈ Ioo (-1 : ℝ) 1
  · simp only [hy, ↓reduceIte]
    have hsum : (1 + γ) / L + (1 - γ) / L - 1 = 2 / L - 1 := by ring
    have hpow4 : (4 : ℝ) ^ (1 / 2 - 1 / L) = ((2 : ℝ) ^ (2 / L - 1))⁻¹ := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [h4, ← Real.rpow_mul two_pos.le, ← Real.rpow_neg two_pos.le]
      congr 1; ring
    rw [hsum, div_eq_mul_inv, mul_inv, hpow4]
    ring
  · simp [hy]

/-- Centered Pearson Type I differential equation for `fourParamBetaPDFReal` on `Ioo (-1) 1`:
`((1 - x ^ 2) w)' = (2 / L) * (γ - x) * w`. -/
theorem satisfiesPearsonEquation_fourParamBetaPDFReal_centered (L γ : ℝ) :
    Polynomial.SatisfiesPearsonEquation (Ioo (-1) 1)
      (fourParamBetaPDFReal ((1 + γ) / L) ((1 - γ) / L) (-1) 1)
      (fun x ↦ 1 - x ^ 2) (fun x ↦ (2 / L) * (γ - x)) := by
  have h := satisfiesPearsonEquation_fourParamBetaPDFReal ((1 + γ) / L) ((1 - γ) / L) (-1) 1
  have hsig : (fun x : ℝ ↦ (x - (-1)) * (1 - x)) = fun x ↦ 1 - x ^ 2 := by
    funext x; ring
  have htau : (fun x : ℝ ↦ ((1 + γ) / L * 1 + (1 - γ) / L * (-1)) -
      ((1 + γ) / L + (1 - γ) / L) * x) = fun x ↦ (2 / L) * (γ - x) := by
    funext x; ring
  simpa only [hsig, htau] using h

/-- **Centered `[-1, 1]` Pearson ODE uniqueness.** For `0 < L` and `|γ| < 1`, any solution `g` of
`((1 - x ^ 2) g(x))' = (2 / L) * (γ - x) * g(x)` on `Ioo (-1) 1` with mass
`∫ x in Ioo (-1) 1, g x = ρ` equals `ρ * fourParamBetaPDFReal ((1 + γ) / L) ((1 - γ) / L) (-1) 1`
on `Ioo (-1) 1`. -/
theorem eqOn_Ioo_smul_fourParamBetaPDFReal_centered_of_satisfiesPearsonEquation {L γ ρ : ℝ}
    {g : ℝ → ℝ} (hL : 0 < L) (hγ : |γ| < 1)
    (hode : Polynomial.SatisfiesPearsonEquation (Ioo (-1) 1) g
      (fun x ↦ 1 - x ^ 2) (fun x ↦ (2 / L) * (γ - x)))
    (hmass : ∫ x in Ioo (-1) 1, g x = ρ) :
    ∀ x ∈ Ioo (-1) 1,
      g x = ρ * fourParamBetaPDFReal ((1 + γ) / L) ((1 - γ) / L) (-1) 1 x := by
  obtain ⟨hγ_gt, hγ_lt⟩ := abs_lt.mp hγ
  have hp : 0 < (1 + γ) / L := div_pos (by linarith) hL
  have hq : 0 < (1 - γ) / L := div_pos (by linarith) hL
  have hode' : Polynomial.SatisfiesPearsonEquation (Ioo (-1) 1) g
      (fun x ↦ (x - (-1)) * (1 - x))
      (fun x ↦ ((1 + γ) / L * 1 + (1 - γ) / L * (-1)) -
        ((1 + γ) / L + (1 - γ) / L) * x) := by
    have hsig : (fun x : ℝ ↦ (x - (-1)) * (1 - x)) = fun x ↦ 1 - x ^ 2 := by
      funext x; ring
    have htau : (fun x : ℝ ↦ ((1 + γ) / L * 1 + (1 - γ) / L * (-1)) -
        ((1 + γ) / L + (1 - γ) / L) * x) = fun x ↦ (2 / L) * (γ - x) := by
      funext x; ring
    simpa only [hsig, htau] using hode
  exact eqOn_Ioo_smul_fourParamBetaPDFReal_of_satisfiesPearsonEquation hp hq (by norm_num)
    hode' hmass

/-- Mean of the centered inverse-parameterized Beta law
`fourParamBetaMeasure ((1 + γ) / L) ((1 - γ) / L) (-1) 1` is `γ` for `0 < L` and `|γ| < 1`. -/
theorem integral_id_fourParamBetaMeasure_centered_inv {L γ : ℝ} (hL : 0 < L) (hγ : |γ| < 1) :
    ∫ x, x ∂fourParamBetaMeasure ((1 + γ) / L) ((1 - γ) / L) (-1) 1 = γ := by
  obtain ⟨hγ_gt, hγ_lt⟩ := abs_lt.mp hγ
  have hp : 0 < (1 + γ) / L := div_pos (by linarith) hL
  have hq : 0 < (1 - γ) / L := div_pos (by linarith) hL
  rw [integral_id_fourParamBetaMeasure hp hq]
  field_simp [hL.ne']
  ring

/-- Second moment of `fourParamBetaMeasure p q (-1) 1` for positive shape parameters
`0 < p, 0 < q`. -/
theorem integral_sq_fourParamBetaMeasure_neg_one_one {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ∫ x, x ^ 2 ∂fourParamBetaMeasure p q (-1) 1 =
      (p + q + (p - q) ^ 2) / ((p + q) * (p + q + 1)) := by
  have hprob : IsProbabilityMeasure (fourParamBetaMeasure p q (-1) 1) :=
    isProbabilityMeasure_fourParamBetaMeasure hp hq (-1) 1
  have hmem : MemLp id 2 (fourParamBetaMeasure p q (-1) 1) :=
    memLp_of_bounded (ae_mem_Icc_fourParamBetaMeasure (by norm_num : (-1 : ℝ) ≤ 1))
      measurable_id.aestronglyMeasurable 2
  have hvar := variance_eq_sub hmem
  simp only [Pi.pow_apply, id_eq, variance_id_fourParamBetaMeasure hp hq,
    integral_id_fourParamBetaMeasure hp hq] at hvar
  have hpq : p + q ≠ 0 := (add_pos hp hq).ne'
  have hpq1 : p + q + 1 ≠ 0 := by linarith
  have hsq : ∫ x, x ^ 2 ∂fourParamBetaMeasure p q (-1) 1 =
      (1 - (-1 : ℝ)) ^ 2 * (p * q / ((p + q) ^ 2 * (p + q + 1))) +
        (-1 + (1 - (-1 : ℝ)) * (p / (p + q))) ^ 2 := by linarith
  rw [hsq]
  field_simp [hpq, hpq1]
  ring

/-- Second moment of the centered inverse-parameterized Beta law is `(L + 2 * γ ^ 2) / (2 + L)`
for `0 < L` and `|γ| < 1`. -/
theorem integral_sq_fourParamBetaMeasure_centered_inv {L γ : ℝ} (hL : 0 < L) (hγ : |γ| < 1) :
    ∫ x, x ^ 2 ∂fourParamBetaMeasure ((1 + γ) / L) ((1 - γ) / L) (-1) 1 =
      (L + 2 * γ ^ 2) / (2 + L) := by
  obtain ⟨hγ_gt, hγ_lt⟩ := abs_lt.mp hγ
  have hp : 0 < (1 + γ) / L := div_pos (by linarith) hL
  have hq : 0 < (1 - γ) / L := div_pos (by linarith) hL
  rw [integral_sq_fourParamBetaMeasure_neg_one_one hp hq]
  have hsum : (1 + γ) / L + (1 - γ) / L = 2 / L := by ring
  have hdiff : (1 + γ) / L - (1 - γ) / L = 2 * γ / L := by ring
  rw [hsum, hdiff]
  have hL2 : 2 + L ≠ 0 := by linarith
  field_simp [hL.ne', hL2]

end Centered

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Uniform witness: on `(-1, 1)`, `fourParamBetaPDFReal 1 1 (-1) 1 y = 1 / 2`. -/
theorem fourParamBetaPDFReal_one_one_neg_one_one {y : ℝ} (hy : y ∈ Ioo (-1) 1) :
    fourParamBetaPDFReal 1 1 (-1) 1 y = 1 / 2 := by
  rw [fourParamBetaPDFReal_neg_one_one, ite_eq_left hy, beta_one_right zero_le_one]
  norm_num

/-- Uniform second-moment witness: `∫ x, x ^ 2 ∂fourParamBetaMeasure 1 1 (-1) 1 = 1 / 3`. -/
theorem integral_sq_fourParamBetaMeasure_one_one_neg_one_one :
    ∫ x, x ^ 2 ∂fourParamBetaMeasure 1 1 (-1) 1 = 1 / 3 := by
  rw [integral_sq_fourParamBetaMeasure_neg_one_one one_pos one_pos]
  norm_num

/-- Positive Pearson ODE witness: `fourParamBetaPDFReal (3 / 4) (3 / 4) (-1) 1` satisfies
`((1 - x ^ 2) w)' = (3 / 2) * (0 - x) * w` on `Ioo (-1) 1`. -/
theorem satisfiesPearsonEquation_fourParamBetaPDFReal_three_quarters :
    Polynomial.SatisfiesPearsonEquation (Ioo (-1) 1)
      (fourParamBetaPDFReal (3 / 4) (3 / 4) (-1) 1)
      (fun x ↦ 1 - x ^ 2) (fun x ↦ (3 / 2 : ℝ) * (0 - x)) := by
  convert satisfiesPearsonEquation_fourParamBetaPDFReal_centered (4 / 3) 0 using 2 <;> norm_num

/-- Negative Pearson ODE witness: the constant weight `1` does not satisfy
`((1 - x ^ 2) w)' = (3 / 2) * (0 - x) * w` on `Ioo (-1) 1`. -/
theorem not_satisfiesPearsonEquation_const_one_neg_one_one :
    ¬ Polynomial.SatisfiesPearsonEquation (Ioo (-1) 1) (fun _ ↦ (1 : ℝ))
      (fun x ↦ 1 - x ^ 2) (fun x ↦ (3 / 2 : ℝ) * (0 - x)) := by
  intro hode
  have hx : (1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  have hd1 := hode (1 / 2) hx
  have hd2 : HasDerivAt (fun y : ℝ ↦ (1 - y ^ 2) * 1) (-1 : ℝ) (1 / 2) := by
    have h0 : HasDerivAt (fun y : ℝ ↦ (1 - y ^ 2) * 1) (-2 * (1 / 2)) (1 / 2) :=
      (((hasDerivAt_const (1 / 2 : ℝ) 1).sub (hasDerivAt_pow 2 (1 / 2))).mul_const 1
        ).congr_deriv (by ring)
    norm_num at h0
    simpa using h0
  have heq := hd1.unique hd2
  norm_num at heq

end Witnesses

end ProbabilityTheory

end
