/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Distributions.Exponential

import Mathlib.Probability.HasLaw
import Mathlib.Probability.Density
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Upper-Truncated Exponential Distributions and Two-Clock Competition

This module develops the upper-truncated exponential distribution on `(0, W)` with rate `r`,
defined by conditioning Mathlib's `expMeasure r` on `Set.Ioo 0 W`, together with its Lebesgue
density, normalization, expected value, entropy-form identity, truncated waiting-time expectation,
and two-clock exponential competition probabilities. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `ProbabilityTheory.truncExpPDFReal`: real-valued density of the upper-truncated exponential law
  on `(0, W)` with rate `r`.
* `ProbabilityTheory.truncExpPDF`: `ℝ≥0∞`-valued lift `ENNReal.ofReal (truncExpPDFReal r W x)`.
* `ProbabilityTheory.truncExpMeasure`: conditioned probability measure
  `(expMeasure r)[|Set.Ioo 0 W]`.

## Main results

* `ProbabilityTheory.expMeasure_Ioo_zero`, `ProbabilityTheory.expMeasure_Ioo_pos`,
  `ProbabilityTheory.isProbabilityMeasure_truncExpMeasure`,
  `ProbabilityTheory.truncExpMeasure_eq_withDensity`,
  `ProbabilityTheory.integral_truncExpPDFReal_eq_one`: interval mass of `(0, W)`, probability
  measure status, Lebesgue density presentation `volume.withDensity (truncExpPDF r W)`, and
  total integral `1` for `0 < r` and `0 < W`.
* `ProbabilityTheory.integral_mul_truncExpPDFReal`, `ProbabilityTheory.integral_id_truncExpMeasure`,
  `ProbabilityTheory.one_sub_exp_mul_integral_id_truncExpMeasure`: first moment
  `1 / r - W * Real.exp (-(r * W)) / (1 - Real.exp (-(r * W)))` and entropy-form identity
  `α * ∫ x, x ∂(truncExpMeasure r W) = (α + (1 - α) * Real.log (1 - α)) / r` for
  `α = 1 - Real.exp (-(r * W))`.
* `ProbabilityTheory.intervalIntegral_mul_exponentialPDFReal_add_setIntegral`,
  `ProbabilityTheory.integral_min_expMeasure_const`: split waiting-time integral and truncated
  expectation `∫ y, min y W ∂(expMeasure r) = (1 - Real.exp (-(r * W))) / r` for `0 < r` and
  `0 ≤ W`.
* `ProbabilityTheory.measureReal_fst_lt_snd_expMeasure`,
  `ProbabilityTheory.measureReal_fst_lt_snd_and_sub_le_expMeasure`: two-clock exponential
  competition probability `r₀ / (r₀ + r₁)` and windowed lead probability
  `(r₀ / (r₀ + r₁)) * (1 - Real.exp (-(r₁ * W)))`.
* `ProbabilityTheory.exists_truncExpMeasure_witnesses`: positive non-degenerate witnesses and
  boundary sharpness counterexamples.

## References

* N. L. Johnson, S. Kotz, and N. Balakrishnan, *Continuous Univariate Distributions, Vol. 1*,
  2nd ed., John Wiley & Sons, Inc., New York, 1994, Ch. 19 (Exponential Distributions),
  ISBN 0-471-58495-9.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Probability Theory and Stochastic
  Modelling **99**, Springer Nature Switzerland, 2021, Ch. 3 & Ch. 5,
  doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61871-1.
* Van Sy Mai, Richard J. La, Abdella Battou, Abderrahim Amlou, Cory Nunn, *On the Swapping
  Capacity of a Quantum Repeater*, arXiv:2608.11429 (2026) (source licensed under CC BY 4.0).

## Tags

exponential distribution, truncated exponential, conditional probability, competing clocks
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Upper-truncated exponential density and measure -/

section TruncatedExponentialDef

private lemma one_sub_exp_neg_mul_pos {r W : ℝ} (hr : 0 < r) (hW : 0 < W) :
    0 < 1 - Real.exp (-(r * W)) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hr hW)))

/-- Real-valued probability density function of the exponential distribution with rate `r`
upper-truncated to `(0, W)`. -/
@[expose]
def truncExpPDFReal (r W x : ℝ) : ℝ :=
  if 0 < x ∧ x < W then r * Real.exp (-(r * x)) / (1 - Real.exp (-(r * W))) else 0

/-- Extended nonnegative probability density function of the exponential distribution with rate `r`
upper-truncated to `(0, W)`. -/
@[expose]
def truncExpPDF (r W x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (truncExpPDFReal r W x)

/-- The upper-truncated exponential distribution on `(0, W)` with rate `r`, obtained by
conditioning `expMeasure r` on `Set.Ioo 0 W`. -/
@[expose]
def truncExpMeasure (r W : ℝ) : Measure ℝ :=
  (expMeasure r)[|Set.Ioo 0 W]

/-- Definitional unfolding of `truncExpPDFReal`. -/
lemma truncExpPDFReal_def (r W x : ℝ) :
    truncExpPDFReal r W x =
      if 0 < x ∧ x < W then r * Real.exp (-(r * x)) / (1 - Real.exp (-(r * W))) else 0 :=
  rfl

/-- Definitional unfolding of `truncExpPDF`. -/
lemma truncExpPDF_def (r W x : ℝ) :
    truncExpPDF r W x = ENNReal.ofReal (truncExpPDFReal r W x) :=
  rfl

/-- Definitional unfolding of `truncExpMeasure`. -/
lemma truncExpMeasure_def (r W : ℝ) :
    truncExpMeasure r W = (expMeasure r)[|Set.Ioo 0 W] :=
  rfl

/-- Pointwise evaluation of `truncExpPDFReal` on `Set.Ioo 0 W`. -/
@[simp]
lemma truncExpPDFReal_apply {r W x : ℝ} (hx : x ∈ Set.Ioo 0 W) :
    truncExpPDFReal r W x = r * Real.exp (-(r * x)) / (1 - Real.exp (-(r * W))) := by
  rw [Set.mem_Ioo] at hx
  rw [truncExpPDFReal_def, ite_eq_left hx]

/-- Pointwise vanishing of `truncExpPDFReal` outside `Set.Ioo 0 W`. -/
@[simp]
lemma truncExpPDFReal_of_not_mem {r W x : ℝ} (hx : x ∉ Set.Ioo 0 W) :
    truncExpPDFReal r W x = 0 := by
  rw [Set.mem_Ioo] at hx
  rw [truncExpPDFReal_def, ite_eq_right hx]

/-- `truncExpPDFReal` vanishes at nonpositive points. -/
lemma truncExpPDFReal_of_nonpos {r W x : ℝ} (hx : x ≤ 0) :
    truncExpPDFReal r W x = 0 :=
  truncExpPDFReal_of_not_mem fun h ↦ hx.not_gt h.1

/-- `truncExpPDFReal` vanishes at or above the upper truncation endpoint `W`. -/
lemma truncExpPDFReal_of_le {r W x : ℝ} (hx : W ≤ x) :
    truncExpPDFReal r W x = 0 :=
  truncExpPDFReal_of_not_mem fun h ↦ hx.not_gt h.2

/-- For `0 < r`, `truncExpPDFReal r W x` is everywhere nonnegative. -/
lemma truncExpPDFReal_nonneg {r W : ℝ} (hr : 0 < r) (x : ℝ) :
    0 ≤ truncExpPDFReal r W x := by
  rw [truncExpPDFReal_def]
  split_ifs with h
  · have hden : 0 < 1 - Real.exp (-(r * W)) :=
      one_sub_exp_neg_mul_pos hr (h.1.trans h.2)
    positivity
  · exact le_rfl

/-- For `0 < r` and `x ∈ Set.Ioo 0 W`, `truncExpPDFReal r W x` is strictly positive. -/
lemma truncExpPDFReal_pos {r W x : ℝ} (hr : 0 < r) (hx : x ∈ Set.Ioo 0 W) :
    0 < truncExpPDFReal r W x := by
  rw [truncExpPDFReal_apply hx]
  have hden : 0 < 1 - Real.exp (-(r * W)) :=
    one_sub_exp_neg_mul_pos hr (hx.1.trans hx.2)
  positivity

/-- `truncExpPDFReal r W` is Borel measurable. -/
@[fun_prop]
lemma measurable_truncExpPDFReal (r W : ℝ) : Measurable (truncExpPDFReal r W) := by
  refine Measurable.ite measurableSet_Ioo ?_ measurable_const
  fun_prop

/-- `truncExpPDFReal r W` is strongly measurable. -/
@[fun_prop]
lemma stronglyMeasurable_truncExpPDFReal (r W : ℝ) :
    StronglyMeasurable (truncExpPDFReal r W) :=
  (measurable_truncExpPDFReal r W).stronglyMeasurable

/-- `truncExpPDF r W` is measurable. -/
@[fun_prop]
lemma measurable_truncExpPDF (r W : ℝ) : Measurable (truncExpPDF r W) :=
  (measurable_truncExpPDFReal r W).ennreal_ofReal

/-- Pointwise evaluation of `truncExpPDF` on `Set.Ioo 0 W`. -/
@[simp]
lemma truncExpPDF_apply {r W x : ℝ} (hx : x ∈ Set.Ioo 0 W) :
    truncExpPDF r W x =
      ENNReal.ofReal (r * Real.exp (-(r * x)) / (1 - Real.exp (-(r * W)))) := by
  rw [truncExpPDF_def, truncExpPDFReal_apply hx]

/-- Pointwise vanishing of `truncExpPDF` outside `Set.Ioo 0 W`. -/
@[simp]
lemma truncExpPDF_of_not_mem {r W x : ℝ} (hx : x ∉ Set.Ioo 0 W) :
    truncExpPDF r W x = 0 := by
  rw [truncExpPDF_def, truncExpPDFReal_of_not_mem hx, ENNReal.ofReal_zero]

/-- Set evaluation of `truncExpMeasure r W`. -/
lemma truncExpMeasure_apply (r W : ℝ) (s : Set ℝ) :
    truncExpMeasure r W s =
      ((expMeasure r) (Set.Ioo 0 W))⁻¹ * (expMeasure r) (Set.Ioo 0 W ∩ s) := by
  rw [truncExpMeasure_def, cond_apply measurableSet_Ioo]

/-- For nonpositive upper cutoff `W ≤ 0`, `truncExpMeasure r W` is the zero measure. -/
@[simp]
lemma truncExpMeasure_of_nonpos {r W : ℝ} (hW : W ≤ 0) :
    truncExpMeasure r W = 0 := by
  rw [truncExpMeasure_def, Set.Ioo_eq_empty (by linarith), cond_empty]

/-- For nonpositive rate `r ≤ 0`, `truncExpMeasure r W` is the zero measure. -/
@[simp]
lemma truncExpMeasure_of_rate_nonpos {r W : ℝ} (hr : r ≤ 0) :
    truncExpMeasure r W = 0 := by
  rw [truncExpMeasure_def, expMeasure_of_nonpos hr]
  exact cond_eq_zero_of_meas_eq_zero rfl

/-- Almost every point under `truncExpMeasure r W` lies in `Set.Ioo 0 W`. -/
lemma ae_mem_Ioo_truncExpMeasure (r W : ℝ) :
    ∀ᵐ x ∂truncExpMeasure r W, x ∈ Set.Ioo 0 W := by
  rw [truncExpMeasure_def]
  exact ae_cond_mem measurableSet_Ioo

end TruncatedExponentialDef

/-! ### Interval mass, normalization, and Lebesgue density -/

section DensityAndNormalization

/-- For `0 < r` and `0 ≤ W`, the exponential measure of `Set.Ioo 0 W` equals
`ENNReal.ofReal (1 - Real.exp (-(r * W)))`. -/
theorem expMeasure_Ioo_zero {r W : ℝ} (hr : 0 < r) (hW : 0 ≤ W) :
    (expMeasure r) (Set.Ioo 0 W) = ENNReal.ofReal (1 - Real.exp (-(r * W))) := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hnull : (expMeasure r) {W} = 0 := measure_singleton W
  have hIoo : Set.Ioo (0 : ℝ) W = Set.Ioc 0 W \ {W} := by
    ext x
    simp only [Set.mem_Ioo, Set.mem_sdiff, Set.mem_Ioc, Set.mem_singleton_iff]
    constructor
    · intro h
      exact ⟨⟨h.1, h.2.le⟩, h.2.ne⟩
    · intro h
      exact ⟨h.1.1, lt_of_le_of_ne h.1.2 h.2⟩
  have hIoc : Set.Ioc (0 : ℝ) W = Set.Iic W \ Set.Iic 0 := by
    ext x
    simp only [Set.mem_Ioc, Set.mem_sdiff, Set.mem_Iic]
    constructor
    · intro h
      exact ⟨h.2, not_le.mpr h.1⟩
    · intro h
      exact ⟨lt_of_not_ge h.2, h.1⟩
  rw [hIoo, measure_sdiff_null hnull, hIoc,
    measure_sdiff (Set.Iic_subset_Iic.mpr hW)
      (measurableSet_Iic : MeasurableSet (Set.Iic (0 : ℝ))).nullMeasurableSet
      (measure_ne_top _ _),
    TauCeti.Probability.expMeasure_eq_withDensity r,
    withDensity_apply (exponentialPDF r) measurableSet_Iic,
    withDensity_apply (exponentialPDF r) measurableSet_Iic,
    lintegral_exponentialPDF_eq_antiDeriv hr W, lintegral_exponentialPDF_eq_antiDeriv hr 0,
    ite_eq_left hW, ite_eq_left le_rfl]
  simp

/-- For `0 < r` and `0 < W`, `(expMeasure r) (Set.Ioo 0 W)` is strictly positive. -/
theorem expMeasure_Ioo_pos {r W : ℝ} (hr : 0 < r) (hW : 0 < W) :
    0 < (expMeasure r) (Set.Ioo 0 W) := by
  rw [expMeasure_Ioo_zero hr hW.le, ENNReal.ofReal_pos, sub_pos, Real.exp_lt_one_iff]
  nlinarith

/-- For `0 < r` and `0 < W`, `(expMeasure r) (Set.Ioo 0 W)` is nonzero. -/
theorem expMeasure_Ioo_ne_zero {r W : ℝ} (hr : 0 < r) (hW : 0 < W) :
    (expMeasure r) (Set.Ioo 0 W) ≠ 0 :=
  (expMeasure_Ioo_pos hr hW).ne'

/-- For `0 < r` and `W : ℝ`, `(expMeasure r) (Set.Ioo 0 W)` is finite. -/
theorem expMeasure_Ioo_ne_top {r : ℝ} (hr : 0 < r) (W : ℝ) :
    (expMeasure r) (Set.Ioo 0 W) ≠ ⊤ := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  exact measure_ne_top (expMeasure r) (Set.Ioo 0 W)

/-- For `0 < r` and `0 < W`, `truncExpMeasure r W` is a probability measure. -/
theorem isProbabilityMeasure_truncExpMeasure {r W : ℝ} (hr : 0 < r) (hW : 0 < W) :
    IsProbabilityMeasure (truncExpMeasure r W) := by
  rw [truncExpMeasure_def]
  exact cond_isProbabilityMeasure_of_finite (expMeasure_Ioo_ne_zero hr hW)
    (expMeasure_Ioo_ne_top hr W)

/-- For `0 < r` and `0 < W`, `truncExpMeasure r W` has Lebesgue density `truncExpPDF r W`. -/
theorem truncExpMeasure_eq_withDensity {r W : ℝ} (hr : 0 < r) (hW : 0 < W) :
    truncExpMeasure r W = volume.withDensity (truncExpPDF r W) := by
  ext s hs
  have hden : 0 < 1 - Real.exp (-(r * W)) := one_sub_exp_neg_mul_pos hr hW
  rw [truncExpMeasure_apply, expMeasure_Ioo_zero hr hW.le,
    TauCeti.Probability.expMeasure_eq_withDensity r,
    withDensity_apply (exponentialPDF r) (measurableSet_Ioo.inter hs),
    withDensity_apply (truncExpPDF r W) hs, ← ENNReal.ofReal_inv_of_pos hden,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_indicator (measurableSet_Ioo.inter hs), ← lintegral_indicator hs]
  refine lintegral_congr fun x ↦ ?_
  by_cases hxs : x ∈ s
  · by_cases hxI : x ∈ Set.Ioo 0 W
    · rw [Set.indicator_of_mem (⟨hxI, hxs⟩ : x ∈ Set.Ioo 0 W ∩ s),
        Set.indicator_of_mem hxs, exponentialPDF_of_nonneg hxI.1.le,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hden.le), truncExpPDF_apply hxI]
      congr 1
      ring
    · have hnot : x ∉ Set.Ioo 0 W ∩ s := fun h ↦ hxI h.1
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_mem hxs, truncExpPDF_of_not_mem hxI]
  · have hnot : x ∉ Set.Ioo 0 W ∩ s := fun h ↦ hxs h.2
    rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hxs]

/-- For `0 < r` and `0 < W`, the `ℝ≥0∞`-valued truncated exponential density integrates to `1`. -/
theorem lintegral_truncExpPDF_eq_one {r W : ℝ} (hr : 0 < r) (hW : 0 < W) :
    ∫⁻ x, truncExpPDF r W x = 1 := by
  have hprob : IsProbabilityMeasure (truncExpMeasure r W) :=
    isProbabilityMeasure_truncExpMeasure hr hW
  calc
    ∫⁻ x, truncExpPDF r W x = (volume.withDensity (truncExpPDF r W)) Set.univ := by
      simp [withDensity_apply]
    _ = (truncExpMeasure r W) Set.univ := by
      rw [truncExpMeasure_eq_withDensity hr hW]
    _ = 1 := measure_univ

/-- For `0 < r` and `0 < W`, `truncExpPDFReal r W` is Lebesgue integrable on `ℝ`. -/
theorem integrable_truncExpPDFReal {r W : ℝ} (hr : 0 < r) (hW : 0 < W) :
    Integrable (truncExpPDFReal r W) := by
  have : IsProbabilityMeasure (truncExpMeasure r W) :=
    isProbabilityMeasure_truncExpMeasure hr hW
  exact TauCeti.MeasureTheory.integrable_of_eq_withDensity
    (truncExpMeasure_eq_withDensity hr hW)
    (measurable_truncExpPDFReal r W).aemeasurable
    (ae_of_all _ (truncExpPDFReal_nonneg hr))

/-- For `0 < r` and `0 < W`, the real-valued truncated exponential density integrates to `1`. -/
theorem integral_truncExpPDFReal_eq_one {r W : ℝ} (hr : 0 < r) (hW : 0 < W) :
    ∫ x, truncExpPDFReal r W x = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (truncExpPDFReal_nonneg hr))
    (measurable_truncExpPDFReal r W).aestronglyMeasurable]
  change (∫⁻ x, truncExpPDF r W x).toReal = 1
  rw [lintegral_truncExpPDF_eq_one hr hW, ENNReal.toReal_one]

end DensityAndNormalization

/-! ### Expected value and entropy-form identity -/

section MomentsAndEntropy

private lemma intervalIntegral_id_mul_exp_neg {r W : ℝ} (hr : 0 < r) :
    ∫ x in (0 : ℝ)..W, x * (r * Real.exp (-(r * x))) =
      (1 - Real.exp (-(r * W))) / r - W * Real.exp (-(r * W)) := by
  let F : ℝ → ℝ := fun x ↦ -(x + 1 / r) * Real.exp (-(r * x))
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) W,
      HasDerivAt F (x * (r * Real.exp (-(r * x)))) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ ↦ -(y + 1 / r)) (-1) x :=
      ((hasDerivAt_id x).add_const (1 / r)).neg
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-(r * y)))
        (Real.exp (-(r * x)) * (-r)) x := by
      simpa [neg_mul] using ((hasDerivAt_id x).const_mul (-r)).exp
    convert h1.mul h2 using 1
    have hr0 : r ≠ 0 := hr.ne'
    field_simp
    ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ x * (r * Real.exp (-(r * x)))) volume 0 W :=
    (by fun_prop : Continuous fun x : ℝ ↦ x * (r * Real.exp (-(r * x)))).intervalIntegrable 0 W
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  have hr0 : r ≠ 0 := hr.ne'
  simp only [zero_add, mul_zero, neg_zero, Real.exp_zero, mul_one]
  field_simp
  ring

/-- For `0 < r` and `0 < W`, `x ↦ x * truncExpPDFReal r W x` is Lebesgue integrable on `ℝ`. -/
theorem integrable_mul_truncExpPDFReal {r W : ℝ} (hr : 0 < r) (hW : 0 < W) :
    Integrable (fun x : ℝ ↦ x * truncExpPDFReal r W x) := by
  refine Integrable.mono ((integrable_truncExpPDFReal hr hW).const_mul W)
    ((measurable_id.mul (measurable_truncExpPDFReal r W)).aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  by_cases hx : x ∈ Set.Ioo 0 W
  · have hnn : 0 ≤ truncExpPDFReal r W x := truncExpPDFReal_nonneg hr x
    rw [abs_of_nonneg (mul_nonneg hx.1.le hnn),
      abs_of_nonneg (mul_nonneg hW.le hnn)]
    exact mul_le_mul_of_nonneg_right hx.2.le hnn
  · rw [truncExpPDFReal_of_not_mem hx, mul_zero, mul_zero]

/-- For `0 < r` and `0 < W`, the density-weighted first-moment integral equals
`1 / r - W * Real.exp (-(r * W)) / (1 - Real.exp (-(r * W)))`. -/
theorem integral_mul_truncExpPDFReal {r W : ℝ} (hr : 0 < r) (hW : 0 < W) :
    ∫ x, x * truncExpPDFReal r W x =
      1 / r - W * Real.exp (-(r * W)) / (1 - Real.exp (-(r * W))) := by
  let c : ℝ := (1 - Real.exp (-(r * W)))⁻¹
  have hfun : (fun x : ℝ ↦ x * truncExpPDFReal r W x) =
      (Set.Ioo (0 : ℝ) W).indicator
        (fun x : ℝ ↦ c * (x * (r * Real.exp (-(r * x))))) := by
    funext x
    by_cases hx : x ∈ Set.Ioo 0 W
    · rw [Set.indicator_of_mem hx, truncExpPDFReal_apply hx]
      dsimp only [c]
      ring
    · rw [Set.indicator_of_notMem hx, truncExpPDFReal_of_not_mem hx, mul_zero]
  rw [hfun, integral_indicator measurableSet_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hW.le,
    intervalIntegral.integral_const_mul, intervalIntegral_id_mul_exp_neg hr]
  have hden : 1 - Real.exp (-(r * W)) ≠ 0 := (one_sub_exp_neg_mul_pos hr hW).ne'
  dsimp only [c]
  field_simp

/-- For `0 < r` and `0 < W`, the identity function is integrable under `truncExpMeasure r W`. -/
theorem integrable_id_truncExpMeasure {r W : ℝ} (hr : 0 < r) (hW : 0 < W) :
    Integrable (fun x : ℝ ↦ x) (truncExpMeasure r W) := by
  have hpdf : truncExpPDF r W = fun x ↦ ENNReal.ofReal (truncExpPDFReal r W x) := rfl
  rw [truncExpMeasure_eq_withDensity hr hW, hpdf,
    TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff
      (measurable_truncExpPDFReal r W).aemeasurable
      (ae_of_all _ (truncExpPDFReal_nonneg hr))]
  simpa only [smul_eq_mul, mul_comm] using integrable_mul_truncExpPDFReal hr hW

/-- For `0 < r` and `0 < W`, the expected value of `truncExpMeasure r W` equals
`1 / r - W * Real.exp (-(r * W)) / (1 - Real.exp (-(r * W)))`. -/
theorem integral_id_truncExpMeasure {r W : ℝ} (hr : 0 < r) (hW : 0 < W) :
    ∫ x, x ∂(truncExpMeasure r W) =
      1 / r - W * Real.exp (-(r * W)) / (1 - Real.exp (-(r * W))) := by
  have hpdf : truncExpPDF r W = fun x ↦ ENNReal.ofReal (truncExpPDFReal r W x) := rfl
  rw [truncExpMeasure_eq_withDensity hr hW, hpdf,
    TauCeti.MeasureTheory.integral_withDensity_ofReal
      (measurable_truncExpPDFReal r W).aemeasurable
      (ae_of_all _ (truncExpPDFReal_nonneg hr))]
  simpa only [smul_eq_mul, mul_comm] using integral_mul_truncExpPDFReal hr hW

/-- Entropy-form identity for the truncated exponential mean: for `0 < r` and `0 < W`, letting
`α = 1 - Real.exp (-(r * W))`,
`α * (∫ x, x ∂(truncExpMeasure r W)) = (α + (1 - α) * Real.log (1 - α)) / r`. -/
theorem one_sub_exp_mul_integral_id_truncExpMeasure {r W : ℝ} (hr : 0 < r) (hW : 0 < W) :
    let α := 1 - Real.exp (-(r * W))
    α * (∫ x, x ∂(truncExpMeasure r W)) = (α + (1 - α) * Real.log (1 - α)) / r := by
  intro α
  rw [integral_id_truncExpMeasure hr hW]
  have h1α : 1 - α = Real.exp (-(r * W)) := by
    dsimp only [α]
    ring
  have hα : α ≠ 0 := (one_sub_exp_neg_mul_pos hr hW).ne'
  have hr0 : r ≠ 0 := hr.ne'
  rw [h1α, Real.log_exp]
  change α * (1 / r - W * Real.exp (-(r * W)) / α) =
    (α + Real.exp (-(r * W)) * -(r * W)) / r
  rw [mul_sub, mul_div_cancel₀ _ hα]
  field_simp [hr0]
  ring

end MomentsAndEntropy

/-! ### Truncated waiting times and two-clock exponential competition -/

section WaitingTimeAndCompetition

/-- Split waiting-time integral identity for the exponential density: for `0 < r` and `W : ℝ`,
`(∫ y in (0 : ℝ)..W, y * (r * Real.exp (-(r * y)))) +`
`(∫ y in Set.Ioi W, W * (r * Real.exp (-(r * y)))) = (1 - Real.exp (-(r * W))) / r`. -/
theorem intervalIntegral_mul_exponentialPDFReal_add_setIntegral {r W : ℝ}
    (hr : 0 < r) :
    (∫ y in (0 : ℝ)..W, y * (r * Real.exp (-(r * y)))) +
      (∫ y in Set.Ioi W, W * (r * Real.exp (-(r * y)))) =
        (1 - Real.exp (-(r * W))) / r := by
  have hcont : ContinuousWithinAt (fun z : ℝ ↦ -Real.exp (-(r * z))) (Set.Ici W) W :=
    (by fun_prop : Continuous fun z : ℝ ↦ -Real.exp (-(r * z))).continuousWithinAt
  have hderiv : ∀ y ∈ Set.Ioi W,
      HasDerivAt (fun z : ℝ ↦ -Real.exp (-(r * z))) (r * Real.exp (-(r * y))) y :=
    fun _ _ ↦ hasDerivAt_neg_exp_mul_exp
  have hint : IntegrableOn (fun y : ℝ ↦ r * Real.exp (-(r * y))) (Set.Ioi W) := by
    rw [IntegrableOn]
    simpa only [neg_mul] using (exp_neg_integrableOn_Ioi W hr).const_mul r
  have htend : Filter.Tendsto (fun z : ℝ ↦ -Real.exp (-(r * z))) Filter.atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hr))).neg
  have hIoi : ∫ y in Set.Ioi W, r * Real.exp (-(r * y)) = Real.exp (-(r * W)) := by
    simpa using integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htend
  rw [integral_const_mul, hIoi, intervalIntegral_id_mul_exp_neg hr]
  ring

/-- For `0 < r` and `W : ℝ`, `y ↦ min y W` is integrable under `expMeasure r`. -/
theorem integrable_min_expMeasure_const {r : ℝ} (hr : 0 < r) (W : ℝ) :
    Integrable (fun y : ℝ ↦ min y W) (expMeasure r) := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hid : Integrable (fun y : ℝ ↦ y) (expMeasure r) := by
    simpa using TauCeti.Probability.integrable_pow_expMeasure hr 1
  refine Integrable.mono (hid.norm.add (integrable_const |W|))
    ((measurable_id.min measurable_const).aestronglyMeasurable)
    (ae_of_all _ fun y ↦ ?_)
  rw [Pi.add_apply, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg (abs_nonneg y) (abs_nonneg W))]
  have h1 : min y W ≤ |y| + |W| :=
    (min_le_left y W).trans ((le_abs_self y).trans (le_add_of_nonneg_right (abs_nonneg W)))
  have h2 : -(|y| + |W|) ≤ min y W :=
    le_min (by linarith [neg_abs_le y, abs_nonneg W])
      (by linarith [neg_abs_le W, abs_nonneg y])
  exact abs_le.mpr ⟨h2, h1⟩

/-- Truncated waiting-time expectation under `expMeasure r`: for `0 < r` and `0 ≤ W`,
`∫ y, min y W ∂(expMeasure r) = (1 - Real.exp (-(r * W))) / r`. -/
theorem integral_min_expMeasure_const {r W : ℝ} (hr : 0 < r) (hW : 0 ≤ W) :
    ∫ y, min y W ∂(expMeasure r) = (1 - Real.exp (-(r * W))) / r := by
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr (fun y : ℝ ↦ min y W)]
  have hintIoi :
      IntegrableOn (fun y : ℝ ↦ (r * Real.exp (-(r * y))) • min y W) (Set.Ioi 0) :=
    (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hr
      (fun y : ℝ ↦ min y W)).mp (integrable_min_expMeasure_const hr W)
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 W ∪ Set.Ioi W := by
    ext y
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hy
      rcases le_or_gt y W with hyW | hyW
      · exact Or.inl ⟨hy, hyW⟩
      · exact Or.inr hyW
    · rintro (⟨hy, _⟩ | hy)
      · exact hy
      · exact hW.trans_lt hy
  rw [hsplit, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hintIoi.mono_set (hsplit ▸ Set.subset_union_left))
    (hintIoi.mono_set (hsplit ▸ Set.subset_union_right))]
  have h1 : ∫ y in Set.Ioc (0 : ℝ) W, (r * Real.exp (-(r * y))) • min y W =
      ∫ y in (0 : ℝ)..W, y * (r * Real.exp (-(r * y))) := by
    rw [intervalIntegral.integral_of_le hW]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
    rw [smul_eq_mul, min_eq_left hy.2, mul_comm]
  have h2 : ∫ y in Set.Ioi W, (r * Real.exp (-(r * y))) • min y W =
      ∫ y in Set.Ioi W, W * (r * Real.exp (-(r * y))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    rw [smul_eq_mul, min_eq_right hy.le, mul_comm]
  rw [h1, h2]
  exact intervalIntegral_mul_exponentialPDFReal_add_setIntegral hr

private lemma lintegral_exp_neg_mul_expMeasure {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-(r₁ * x))) ∂(expMeasure r₀) =
      ENNReal.ofReal (r₀ / (r₀ + r₁)) := by
  have hlt : -r₁ < r₀ := by linarith
  have hint : Integrable (fun x : ℝ ↦ Real.exp (-(r₁ * x))) (expMeasure r₀) := by
    simpa only [neg_mul] using
      (TauCeti.Probability.integrable_exp_mul_expMeasure_iff hr₀).2 hlt
  have hmgf : ∫ x : ℝ, Real.exp (-(r₁ * x)) ∂(expMeasure r₀) = r₀ / (r₀ + r₁) := by
    have h := TauCeti.Probability.mgf_id_expMeasure hr₀ hlt
    change ∫ x : ℝ, Real.exp (-r₁ * x) ∂(expMeasure r₀) = r₀ / (r₀ - -r₁) at h
    simpa only [neg_mul, sub_neg_eq_add] using h
  rw [← hmgf]
  exact (ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).symm

/-- Two-clock exponential competition probability: for `0 < r₀` and `0 < r₁`,
`((expMeasure r₀).prod (expMeasure r₁)).real {p : ℝ × ℝ | p.1 < p.2} = r₀ / (r₀ + r₁)`. -/
theorem measureReal_fst_lt_snd_expMeasure {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) :
    ((expMeasure r₀).prod (expMeasure r₁)).real {p : ℝ × ℝ | p.1 < p.2} =
      r₀ / (r₀ + r₁) := by
  have : IsProbabilityMeasure (expMeasure r₀) := isProbabilityMeasure_expMeasure hr₀
  have : IsProbabilityMeasure (expMeasure r₁) := isProbabilityMeasure_expMeasure hr₁
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
    measurableSet_lt measurable_fst measurable_snd
  rw [measureReal_def, Measure.prod_apply hm]
  have hae : (fun x : ℝ ↦
      (expMeasure r₁) (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 < p.2})) =ᵐ[expMeasure r₀]
      fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-(r₁ * x))) := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure r₀] with x hx
    change (expMeasure r₁) (Set.Ioi x) = ENNReal.ofReal (Real.exp (-(r₁ * x)))
    rw [TauCeti.Probability.measure_Ioi_expMeasure hr₁ x, ite_eq_left hx.le]
  rw [lintegral_congr_ae hae, lintegral_exp_neg_mul_expMeasure hr₀ hr₁,
    ENNReal.toReal_ofReal (by positivity)]

/-- Windowed two-clock exponential competition probability: for `0 < r₀`, `0 < r₁`, and `0 ≤ W`,
`((expMeasure r₀).prod (expMeasure r₁)).real {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 - p.1 ≤ W} =`
`(r₀ / (r₀ + r₁)) * (1 - Real.exp (-(r₁ * W)))`. -/
theorem measureReal_fst_lt_snd_and_sub_le_expMeasure {r₀ r₁ W : ℝ}
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hW : 0 ≤ W) :
    ((expMeasure r₀).prod (expMeasure r₁)).real {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 - p.1 ≤ W} =
      (r₀ / (r₀ + r₁)) * (1 - Real.exp (-(r₁ * W))) := by
  have : IsProbabilityMeasure (expMeasure r₀) := isProbabilityMeasure_expMeasure hr₀
  have : IsProbabilityMeasure (expMeasure r₁) := isProbabilityMeasure_expMeasure hr₁
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 - p.1 ≤ W} :=
    (measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_le (measurable_snd.sub measurable_fst) measurable_const)
  rw [measureReal_def, Measure.prod_apply hm]
  have hae : (fun x : ℝ ↦
      (expMeasure r₁) (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 - p.1 ≤ W})) =ᵐ[
      expMeasure r₀]
      fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-(r₁ * x))) *
        ENNReal.ofReal (1 - Real.exp (-(r₁ * W))) := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure r₀] with x hx
    have hset : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 - p.1 ≤ W} =
        Set.Ioi x \ Set.Ioi (x + W) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_Ioi, not_lt]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by linarith⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by linarith⟩
    rw [hset, measure_sdiff (Set.Ioi_subset_Ioi (le_add_of_nonneg_right hW))
      (measurableSet_Ioi : MeasurableSet (Set.Ioi (x + W))).nullMeasurableSet
      (measure_ne_top _ _),
      TauCeti.Probability.measure_Ioi_expMeasure hr₁ x,
      TauCeti.Probability.measure_Ioi_expMeasure hr₁ (x + W),
      ite_eq_left hx.le, ite_eq_left (add_nonneg hx.le hW),
      ← ENNReal.ofReal_sub _ (Real.exp_nonneg _),
      ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    congr 1
    have hexp : -(r₁ * (x + W)) = -(r₁ * x) + -(r₁ * W) := by ring
    rw [hexp, Real.exp_add]
    ring
  rw [lintegral_congr_ae hae, lintegral_mul_const _ (by fun_prop),
    lintegral_exp_neg_mul_expMeasure hr₀ hr₁, ← ENNReal.ofReal_mul (by positivity)]
  have hnonneg : 0 ≤ (r₀ / (r₀ + r₁)) * (1 - Real.exp (-(r₁ * W))) := by
    refine mul_nonneg (by positivity) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr ?_))
    nlinarith
  exact ENNReal.toReal_ofReal hnonneg

end WaitingTimeAndCompetition

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive non-degenerate witnesses and boundary sharpness counterexamples for
`truncExpMeasure`, `truncExpPDFReal`, truncated waiting times, and two-clock competition:
1. At `r = 1, W = 1`, `truncExpMeasure 1 1` is a probability measure with strictly positive
   interior density at `1 / 2`, unit density integral, mean strictly less than `1`, and zero
   density at the boundary points `0` and `1`.
2. For asymmetric rates `(r₀, r₁) = (1, 2)` and window `W = 1`, the competition probabilities
   equal `1 / 3` and `(1 / 3) * (1 - Real.exp (-2))`.
3. Sharpness: `truncExpMeasure 1 0` and `truncExpMeasure 0 1` fail `IsProbabilityMeasure`, and
   at `W = -1 < 0` the identity `∫ y, min y W ∂(expMeasure 1) = (1 - Real.exp (-(1 * W))) / 1`
   fails. -/
theorem exists_truncExpMeasure_witnesses :
    ∃ r W : ℝ, 0 < r ∧ 0 < W ∧
      IsProbabilityMeasure (truncExpMeasure r W) ∧
      0 < truncExpPDFReal r W (W / 2) ∧
      truncExpPDFReal r W 0 = 0 ∧
      truncExpPDFReal r W W = 0 ∧
      ∫ x, truncExpPDFReal r W x = 1 ∧
      ∫ x, x ∂(truncExpMeasure r W) < 1 / r ∧
      ((expMeasure 1).prod (expMeasure 2)).real {p : ℝ × ℝ | p.1 < p.2} = 1 / 3 ∧
      ((expMeasure 1).prod (expMeasure 2)).real {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 - p.1 ≤ 1} =
        (1 / 3) * (1 - Real.exp (-2)) ∧
      ¬ IsProbabilityMeasure (truncExpMeasure r 0) ∧
      ¬ IsProbabilityMeasure (truncExpMeasure 0 W) ∧
      ∫ y, min y (-1) ∂(expMeasure 1) ≠ (1 - Real.exp (-(1 * (-1)))) / 1 := by
  refine ⟨1, 1, one_pos, one_pos, isProbabilityMeasure_truncExpMeasure one_pos one_pos,
    truncExpPDFReal_pos one_pos ⟨by norm_num, by norm_num⟩,
    truncExpPDFReal_of_nonpos le_rfl, truncExpPDFReal_of_le le_rfl,
    integral_truncExpPDFReal_eq_one one_pos one_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [integral_id_truncExpMeasure one_pos one_pos]
    have hden : 0 < 1 - Real.exp (-(1 * 1)) := one_sub_exp_neg_mul_pos one_pos one_pos
    have hpos : 0 < 1 * Real.exp (-(1 * 1)) / (1 - Real.exp (-(1 * 1))) :=
      div_pos (by positivity) hden
    linarith
  · rw [measureReal_fst_lt_snd_expMeasure one_pos (by norm_num)]
    norm_num
  · rw [measureReal_fst_lt_snd_and_sub_le_expMeasure one_pos (by norm_num) zero_le_one]
    norm_num
  · intro hprob
    have h1 : (truncExpMeasure 1 0) Set.univ = 1 := hprob.measure_univ
    rw [truncExpMeasure_of_nonpos le_rfl] at h1
    simp at h1
  · intro hprob
    have h1 : (truncExpMeasure 0 1) Set.univ = 1 := hprob.measure_univ
    rw [truncExpMeasure_of_rate_nonpos le_rfl] at h1
    simp at h1
  · have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    have hae : (fun y : ℝ ↦ min y (-1)) =ᵐ[expMeasure 1] fun _ : ℝ ↦ (-1 : ℝ) := by
      filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with y hy
      exact min_eq_right (by linarith)
    rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hexp : (2 : ℝ) < Real.exp 1 := by
      have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
      linarith
    have hneg : -(-1 : ℝ) = 1 := by norm_num
    rw [hneg, div_one]
    linarith

end Witnesses

end ProbabilityTheory
