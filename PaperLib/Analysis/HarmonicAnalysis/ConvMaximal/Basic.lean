/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Group.RadialFunction
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.Semicontinuity.Defs
public import TauCeti.MeasureTheory.Integral.MaximalFunction

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Convolution-Type Maximal Operators: Definitions, Equivariance, Semicontinuity, and Sublinearity

This module develops the general theory of convolution-type maximal operators associated to an
integrable kernel $\varphi : E \to \mathbb{R}$ on a finite-dimensional real normed space $E$
equipped with an additive Haar measure $\mu$.

For $t > 0$, the $L^1$-preserving dilation of $\varphi$ is
$$\varphi_t(x) := t^{-d}\,\varphi(t^{-1} x), \qquad d = \dim_{\mathbb{R}} E.$$
The unsigned and signed convolution-type maximal operators are defined respectively in
$\mathbb{R}_{\ge 0}^\infty$ and $\overline{\mathbb{R}}$ (with `.toReal` projections) by
$$M_\varphi f(x) := \sup_{t > 0} \int_E \|f(y)\|\,\varphi_t(x - y)\,\mathrm{d}\mu(y), \qquad
  M_\varphi^{\mathrm{s}} g(x) := \sup_{t > 0} \int_E g(y)\,\varphi_t(x - y)\,\mathrm{d}\mu(y).$$
When $\varphi = \mu(B(0, 1))^{-1} \mathbf{1}_{B(0, 1)}$, these specialize exactly to the centered
Hardy–Littlewood maximal operator `TauCeti.maximalFunction` and its signed counterpart
`PaperLib.MeasureTheory.eSignedMaximal`.

## Main declarations

* `PaperLib.MeasureTheory.convDilate`: $L^1$-normalized kernel dilation
  $t^{-d}\varphi(t^{-1}x)$ with integral preservation (`integral_convDilate`,
  `lintegral_ofReal_convDilate`), integrability (`integrable_convDilate`), and semigroup
  composition (`convDilate_convDilate`).
* `PaperLib.MeasureTheory.IsRadiallyDecreasing`,
  `PaperLib.MeasureTheory.IsDecreasingAwayFromZero`: radial monotonicity predicates complementing
  `Function.IsRadial`, together with closure properties and nontrivial positive and negative
  witnesses.
* `PaperLib.MeasureTheory.eConvMaximal`, `PaperLib.MeasureTheory.convMaximal`,
  `PaperLib.MeasureTheory.eSignedConvMaximal`, `PaperLib.MeasureTheory.signedConvMaximal`,
  `PaperLib.MeasureTheory.eSignedMaximal`, `PaperLib.MeasureTheory.signedMaximal`: extended and
  real-valued convolution-type and signed Hardy–Littlewood maximal operators.
* `PaperLib.MeasureTheory.eConvMaximal_indicator_ball_eq_maximalFunction`,
  `PaperLib.MeasureTheory.eSignedConvMaximal_indicator_ball_eq_eSignedMaximal`: exact
  specialization to the centered Hardy–Littlewood maximal operators.
* Translation, dilation, reflection, and linear-isometry equivariance
  (`eConvMaximal_comp_add_right`, `eConvMaximal_comp_smul`, `eConvMaximal_comp_neg`,
  `eConvMaximal_comp_linearIsometryEquiv`, `isRadial_eConvMaximal`, `isRadial_convMaximal`).
* Lower semicontinuity (`lowerSemicontinuous_eConvMaximal`,
  `lowerSemicontinuous_eSignedConvMaximal`).
* Sublinearity of signed maximal operators (`eSignedConvMaximal_add_le`,
  `signedConvMaximal_sub_le`, `neg_signedConvMaximal_neg_sub_le_sub`).

## References

* Emanuel Carneiro, Julian Weigt, *On the variation and asymptotics of maximal functions*,
  arXiv:2610.18544 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

/-! ### Kernel dilation -/

section ConvDilate

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The $L^1$-normalized dilation of a real-valued kernel `φ` on a real vector space `E` at scale
`t : ℝ`, defined by `convDilate φ t x = (t ^ finrank ℝ E)⁻¹ * φ (t⁻¹ • x)`. -/
noncomputable def convDilate (φ : E → ℝ) (t : ℝ) (x : E) : ℝ :=
  (t ^ finrank ℝ E)⁻¹ * φ (t⁻¹ • x)

theorem convDilate_def (φ : E → ℝ) (t : ℝ) :
    convDilate φ t = fun x ↦ (t ^ finrank ℝ E)⁻¹ * φ (t⁻¹ • x) := by rfl

@[grind =]
theorem convDilate_apply (φ : E → ℝ) (t : ℝ) (x : E) :
    convDilate φ t x = (t ^ finrank ℝ E)⁻¹ * φ (t⁻¹ • x) := by rfl

@[simp, grind =]
theorem convDilate_one (φ : E → ℝ) : convDilate φ 1 = φ := by
  ext x; simp [convDilate_apply]

/-- Dilation preserves nonnegativity of a kernel at positive scales. -/
theorem convDilate_nonneg {φ : E → ℝ} (hφ : ∀ x, 0 ≤ φ x) {t : ℝ} (ht : 0 < t) (x : E) :
    0 ≤ convDilate φ t x :=
  mul_nonneg (inv_nonneg.mpr (pow_nonneg ht.le _)) (hφ _)

/-- Dilation is multiplicative in scales: `(φ_s)_t = φ_{t * s}`. -/
theorem convDilate_convDilate (φ : E → ℝ) (s t : ℝ) :
    convDilate (convDilate φ s) t = convDilate φ (t * s) := by
  ext x
  rw [convDilate_apply, convDilate_apply, convDilate_apply, smul_smul, ← mul_inv, mul_comm s t,
    ← mul_assoc, ← mul_inv, ← mul_pow]

end ConvDilate

section ConvDilateHaar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Dilating a kernel by `t > 0` preserves its Bochner integral against any additive Haar
measure. -/
theorem integral_convDilate (μ : Measure E) [μ.IsAddHaarMeasure] (φ : E → ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ x, convDilate φ t x ∂μ = ∫ x, φ x ∂μ := by
  simp_rw [convDilate_apply]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg μ φ ht.le,
    smul_eq_mul, inv_mul_cancel_left₀ (pow_pos ht _).ne']

/-- Dilating an integrable kernel by `t > 0` yields an integrable kernel against any additive Haar
measure. -/
theorem integrable_convDilate {φ : E → ℝ} (hφ : Integrable φ μ) {t : ℝ} (ht : 0 < t) :
    Integrable (convDilate φ t) μ := by
  simpa only [convDilate_def] using
    (hφ.comp_smul (inv_ne_zero ht.ne')).const_mul (t ^ finrank ℝ E)⁻¹

/-- Dilating a kernel by `t > 0` preserves the lower Lebesgue integral of its positive part
`ENNReal.ofReal ∘ convDilate φ t` against any additive Haar measure. -/
theorem lintegral_ofReal_convDilate (μ : Measure E) [μ.IsAddHaarMeasure] (φ : E → ℝ) {t : ℝ}
    (ht : 0 < t) :
    ∫⁻ x, ENNReal.ofReal (convDilate φ t x) ∂μ = ∫⁻ x, ENNReal.ofReal (φ x) ∂μ := by
  have hpos : 0 < t ^ finrank ℝ E := pow_pos ht _
  have hconv : (fun x ↦ ENNReal.ofReal (convDilate φ t x)) =
      fun x ↦ ENNReal.ofReal (t ^ finrank ℝ E)⁻¹ * ENNReal.ofReal (φ (t⁻¹ • x)) := by
    ext x
    rw [convDilate_apply, ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le)]
  rw [hconv, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    Measure.lintegral_comp_inv_smul μ (fun x ↦ ENNReal.ofReal (φ x)) ht.ne',
    abs_of_pos hpos, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le),
    inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one, one_mul]

/-- The dilated normalized indicator of the unit ball is the normalized indicator of the ball of
radius `t`. -/
theorem convDilate_indicator_ball_one {t : ℝ} (ht : 0 < t) (x : E) :
    convDilate ((μ.real (ball (0 : E) 1))⁻¹ • (ball (0 : E) 1).indicator (1 : E → ℝ)) t x =
      (μ.real (ball (0 : E) t))⁻¹ * (ball (0 : E) t).indicator (1 : E → ℝ) x := by
  rw [convDilate_apply, Pi.smul_apply, smul_eq_mul, Measure.addHaar_real_ball_of_pos μ 0 ht,
    mul_inv, mul_assoc]
  congr 2
  by_cases hx : x ∈ ball (0 : E) t
  · have hx' : t⁻¹ • x ∈ ball (0 : E) 1 := by
      rw [mem_ball_zero_iff] at hx ⊢
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
      exact (inv_mul_lt_one₀ ht).mpr hx
    rw [indicator_of_mem hx', indicator_of_mem hx, Pi.one_apply, Pi.one_apply]
  · have hx' : t⁻¹ • x ∉ ball (0 : E) 1 := by
      rw [mem_ball_zero_iff] at hx ⊢
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
      exact fun h ↦ hx ((inv_mul_lt_one₀ ht).mp h)
    rw [indicator_of_notMem hx', indicator_of_notMem hx]

end ConvDilateHaar

/-! ### Radial decreasing predicates and witnesses -/

section RadialDecreasing

variable {E : Type*}

/-- A function `φ : E → ℝ` on a space with a norm is *radially decreasing* if `‖x‖ ≤ ‖y‖` implies
`φ y ≤ φ x`. In particular it is radial (`Function.IsRadial`). -/
def IsRadiallyDecreasing [Norm E] (φ : E → ℝ) : Prop :=
  ∀ ⦃x y : E⦄, ‖x‖ ≤ ‖y‖ → φ y ≤ φ x

theorem isRadiallyDecreasing_def [Norm E] (φ : E → ℝ) :
    IsRadiallyDecreasing φ ↔ ∀ ⦃x y : E⦄, ‖x‖ ≤ ‖y‖ → φ y ≤ φ x := Iff.rfl

/-- A function `φ : ℝ → ℝ` is *decreasing away from zero* if it is antitone on `[0, ∞)` and
monotone on `(-∞, 0]`. It need not be even. -/
def IsDecreasingAwayFromZero (φ : ℝ → ℝ) : Prop :=
  AntitoneOn φ (Ici 0) ∧ MonotoneOn φ (Iic 0)

theorem isDecreasingAwayFromZero_def (φ : ℝ → ℝ) :
    IsDecreasingAwayFromZero φ ↔ AntitoneOn φ (Ici 0) ∧ MonotoneOn φ (Iic 0) := Iff.rfl

/-- Every radially decreasing function is radial (`Function.IsRadial`). -/
theorem IsRadiallyDecreasing.isRadial [Norm E] {φ : E → ℝ} (hφ : IsRadiallyDecreasing φ) :
    φ.IsRadial :=
  (Function.isRadial_def φ).mpr fun hxy ↦
    le_antisymm (hφ hxy.ge) (hφ hxy.le)

/-- Positive dilations preserve the radially decreasing property. -/
theorem IsRadiallyDecreasing.convDilate [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} (hφ : IsRadiallyDecreasing φ) {t : ℝ} (ht : 0 < t) :
    IsRadiallyDecreasing (convDilate φ t) := by
  intro x y hxy
  rw [convDilate_apply, convDilate_apply]
  refine mul_le_mul_of_nonneg_left (hφ ?_) (inv_nonneg.mpr (pow_nonneg ht.le _))
  rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
  exact mul_le_mul_of_nonneg_left hxy (inv_nonneg.mpr ht.le)

/-- A nonnegative scalar multiple of the indicator of a centered open ball is radially
decreasing. -/
theorem IsRadiallyDecreasing.indicator_ball [SeminormedAddCommGroup E] (r : ℝ) {c : ℝ}
    (hc : 0 ≤ c) :
    IsRadiallyDecreasing ((ball (0 : E) r).indicator fun _ ↦ c) := by
  intro x y hxy
  by_cases hy : y ∈ ball (0 : E) r
  · have hx : x ∈ ball (0 : E) r := by
      rw [mem_ball_zero_iff] at hy ⊢
      exact hxy.trans_lt hy
    rw [indicator_of_mem hy, indicator_of_mem hx]
  · rw [indicator_of_notMem hy]
    by_cases hx : x ∈ ball (0 : E) r
    · rw [indicator_of_mem hx]; exact hc
    · rw [indicator_of_notMem hx]

/-- Every radially decreasing function on `ℝ` is decreasing away from zero. -/
theorem IsRadiallyDecreasing.isDecreasingAwayFromZero {φ : ℝ → ℝ}
    (hφ : IsRadiallyDecreasing φ) : IsDecreasingAwayFromZero φ := by
  refine ⟨fun x hx y hy hxy ↦ hφ ?_, fun x hx y hy hxy ↦ hφ ?_⟩
  · simpa [Real.norm_eq_abs, abs_of_nonneg hx, abs_of_nonneg hy] using hxy
  · simpa [Real.norm_eq_abs, abs_of_nonpos hx, abs_of_nonpos hy] using hxy

/-- Non-vacuity witness: on any normed space, the indicator of the unit ball is radially
decreasing. -/
theorem exists_isRadiallyDecreasing [SeminormedAddCommGroup E] :
    ∃ φ : E → ℝ, IsRadiallyDecreasing φ :=
  ⟨(ball (0 : E) 1).indicator 1, IsRadiallyDecreasing.indicator_ball 1 zero_le_one⟩

/-- Non-tautology witness: on any nontrivial normed space, the norm function `‖·‖` is not
radially decreasing. -/
theorem exists_not_isRadiallyDecreasing [NormedAddCommGroup E] [Nontrivial E] :
    ∃ φ : E → ℝ, ¬ IsRadiallyDecreasing φ := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  refine ⟨fun y ↦ ‖y‖, fun h ↦ ?_⟩
  have hle : ‖x‖ ≤ ‖(0 : E)‖ := h (by simp [norm_nonneg])
  simp only [norm_zero] at hle
  exact hx (norm_le_zero_iff.mp hle)

/-- Positive non-even witness for `IsDecreasingAwayFromZero`: the asymmetric step function
`Icc 0 1 |-> 1` is decreasing away from zero, yet not radial (hence not radially decreasing). -/
theorem isDecreasingAwayFromZero_indicator_Icc_zero_one :
    IsDecreasingAwayFromZero ((Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ)) := by
  refine ⟨fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · by_cases hy1 : y ≤ 1
    · have hmemy : y ∈ Icc (0 : ℝ) 1 := ⟨hy, hy1⟩
      have hmemx : x ∈ Icc (0 : ℝ) 1 := ⟨hx, hxy.trans hy1⟩
      rw [indicator_of_mem hmemy, indicator_of_mem hmemx, Pi.one_apply, Pi.one_apply]
    · rw [indicator_of_notMem (fun h : y ∈ Icc (0 : ℝ) 1 ↦ hy1 h.2)]
      exact indicator_nonneg (fun _ _ ↦ zero_le_one) x
  · by_cases hx0 : x = 0
    · have hy0 : y = 0 := le_antisymm hy (hx0 ▸ hxy)
      rw [hx0, hy0]
    · rw [indicator_of_notMem (fun h : x ∈ Icc (0 : ℝ) 1 ↦ hx0 (le_antisymm hx h.1))]
      exact indicator_nonneg (fun _ _ ↦ zero_le_one) y

/-- The asymmetric indicator of `[0, 1]` is decreasing away from zero but not radially
decreasing. -/
theorem not_isRadiallyDecreasing_indicator_Icc_zero_one :
    ¬ IsRadiallyDecreasing ((Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ)) := fun h ↦ by
  have h1 : ((Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ)) 1 ≤
      ((Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ)) (-1) := h (by simp)
  norm_num [indicator_of_mem, indicator_of_notMem] at h1

/-- Non-tautology witness: the identity function on `ℝ` is not decreasing away from zero. -/
theorem not_isDecreasingAwayFromZero_id : ¬ IsDecreasingAwayFromZero (id : ℝ → ℝ) := fun h ↦ by
  linarith [show (1 : ℝ) ≤ 0 from h.1 (le_refl 0) zero_le_one zero_le_one]

end RadialDecreasing

/-! ### Convolution-type and signed maximal operators -/

section ConvMaxDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- The extended nonnegative convolution-type maximal operator associated to a kernel `φ : E → ℝ`
and measure `μ`:
`eConvMaximal μ φ f x = ⨆ t > 0, ∫⁻ y, ‖f y‖ₑ * ENNReal.ofReal (convDilate φ t (x - y)) ∂μ`. -/
noncomputable def eConvMaximal (μ : Measure E) (φ : E → ℝ) (f : E → ℝ) (x : E) : ℝ≥0∞ :=
  ⨆ t : {t : ℝ // 0 < t}, ∫⁻ y, ‖f y‖ₑ * ENNReal.ofReal (convDilate φ t.val (x - y)) ∂μ

theorem eConvMaximal_def (μ : Measure E) (φ : E → ℝ) (f : E → ℝ) (x : E) :
    eConvMaximal μ φ f x =
      ⨆ t : {t : ℝ // 0 < t}, ∫⁻ y, ‖f y‖ₑ * ENNReal.ofReal (convDilate φ t.val (x - y)) ∂μ := by
  rfl

/-- The real-valued convolution-type maximal operator, obtained by projecting `eConvMaximal` via
`ENNReal.toReal`. -/
noncomputable def convMaximal (μ : Measure E) (φ : E → ℝ) (f : E → ℝ) (x : E) : ℝ :=
  (eConvMaximal μ φ f x).toReal

theorem convMaximal_def (μ : Measure E) (φ : E → ℝ) (f : E → ℝ) (x : E) :
    convMaximal μ φ f x = (eConvMaximal μ φ f x).toReal := by rfl

/-- The extended-real signed convolution-type maximal operator (without absolute value inside):
`eSignedConvMaximal μ φ g x = ⨆ t > 0, ((∫ y, g y * convDilate φ t (x - y) ∂μ : ℝ) : EReal)`. -/
noncomputable def eSignedConvMaximal (μ : Measure E) (φ : E → ℝ) (g : E → ℝ) (x : E) : EReal :=
  ⨆ t : {t : ℝ // 0 < t}, ((∫ y, g y * convDilate φ t.val (x - y) ∂μ : ℝ) : EReal)

theorem eSignedConvMaximal_def (μ : Measure E) (φ : E → ℝ) (g : E → ℝ) (x : E) :
    eSignedConvMaximal μ φ g x =
      ⨆ t : {t : ℝ // 0 < t}, ((∫ y, g y * convDilate φ t.val (x - y) ∂μ : ℝ) : EReal) := by
  rfl

/-- The real-valued signed convolution-type maximal operator, obtained by projecting
`eSignedConvMaximal` via `EReal.toReal`. -/
noncomputable def signedConvMaximal (μ : Measure E) (φ : E → ℝ) (g : E → ℝ) (x : E) : ℝ :=
  (eSignedConvMaximal μ φ g x).toReal

theorem signedConvMaximal_def (μ : Measure E) (φ : E → ℝ) (g : E → ℝ) (x : E) :
    signedConvMaximal μ φ g x = (eSignedConvMaximal μ φ g x).toReal := by rfl

end ConvMaxDefs

section SignedMaxDefs

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]

/-- The extended-real centered signed Hardy–Littlewood maximal operator:
`eSignedMaximal μ g x = ⨆ r > 0, ((⨍ y in ball x r, g y ∂μ : ℝ) : EReal)`. -/
noncomputable def eSignedMaximal (μ : Measure E) (g : E → ℝ) (x : E) : EReal :=
  ⨆ r : {r : ℝ // 0 < r}, ((⨍ y in ball x r.val, g y ∂μ : ℝ) : EReal)

theorem eSignedMaximal_def (μ : Measure E) (g : E → ℝ) (x : E) :
    eSignedMaximal μ g x =
      ⨆ r : {r : ℝ // 0 < r}, ((⨍ y in ball x r.val, g y ∂μ : ℝ) : EReal) := by
  rfl

/-- The real-valued centered signed Hardy–Littlewood maximal operator, obtained by projecting
`eSignedMaximal` via `EReal.toReal`. -/
noncomputable def signedMaximal (μ : Measure E) (g : E → ℝ) (x : E) : ℝ :=
  (eSignedMaximal μ g x).toReal

theorem signedMaximal_def (μ : Measure E) (g : E → ℝ) (x : E) :
    signedMaximal μ g x = (eSignedMaximal μ g x).toReal := by rfl

/-- Every positive-radius ball average is bounded above by `eSignedMaximal`. -/
theorem setAverage_le_eSignedMaximal {μ : Measure E} {g : E → ℝ} {x : E} {r : ℝ} (hr : 0 < r) :
    ((⨍ y in ball x r, g y ∂μ : ℝ) : EReal) ≤ eSignedMaximal μ g x :=
  le_iSup (fun s : {s : ℝ // 0 < s} ↦ ((⨍ y in ball x s.val, g y ∂μ : ℝ) : EReal)) ⟨r, hr⟩

/-- Upper bound elimination rule for `eSignedMaximal`. -/
theorem eSignedMaximal_le {μ : Measure E} {g : E → ℝ} {x : E} {b : EReal}
    (h : ∀ r > 0, ((⨍ y in ball x r, g y ∂μ : ℝ) : EReal) ≤ b) :
    eSignedMaximal μ g x ≤ b :=
  iSup_le fun ⟨r, hr⟩ ↦ h r hr

/-- `eSignedMaximal` depends on `g` only up to almost-everywhere equality. -/
theorem eSignedMaximal_congr_ae {μ : Measure E} {g₁ g₂ : E → ℝ} {x : E} (h : g₁ =ᵐ[μ] g₂) :
    eSignedMaximal μ g₁ x = eSignedMaximal μ g₂ x := by
  simp only [eSignedMaximal_def]
  refine iSup_congr fun ⟨r, _⟩ ↦ congrArg ((↑) : ℝ → EReal) ?_
  exact average_congr (ae_restrict_of_ae h)

end SignedMaxDefs

/-! ### Introduction, elimination, and basic properties -/

section BasicProps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {μ : Measure E} {φ : E → ℝ} {f g f₁ f₂ g₁ g₂ : E → ℝ} {x : E} {t : ℝ} {a : ℝ≥0∞} {b : EReal}

/-- Every positive-scale convolution integral is bounded above by `eConvMaximal`. -/
theorem lintegral_mul_convDilate_le_eConvMaximal (ht : 0 < t) :
    ∫⁻ y, ‖f y‖ₑ * ENNReal.ofReal (convDilate φ t (x - y)) ∂μ ≤ eConvMaximal μ φ f x :=
  le_iSup (fun s : {s : ℝ // 0 < s} ↦
    ∫⁻ y, ‖f y‖ₑ * ENNReal.ofReal (convDilate φ s.val (x - y)) ∂μ) ⟨t, ht⟩

/-- Upper bound elimination rule for `eConvMaximal`. -/
theorem eConvMaximal_le (h : ∀ t > 0,
    ∫⁻ y, ‖f y‖ₑ * ENNReal.ofReal (convDilate φ t (x - y)) ∂μ ≤ a) :
    eConvMaximal μ φ f x ≤ a :=
  iSup_le fun ⟨t, ht⟩ ↦ h t ht

/-- Strict lower bound characterization for `eConvMaximal`. -/
theorem lt_eConvMaximal_iff :
    a < eConvMaximal μ φ f x ↔
      ∃ t > 0, a < ∫⁻ y, ‖f y‖ₑ * ENNReal.ofReal (convDilate φ t (x - y)) ∂μ := by
  rw [eConvMaximal_def, lt_iSup_iff]
  exact ⟨fun ⟨⟨t, ht⟩, hlt⟩ ↦ ⟨t, ht, hlt⟩, fun ⟨t, ht, hlt⟩ ↦ ⟨⟨t, ht⟩, hlt⟩⟩

/-- Every positive-scale signed convolution integral is bounded above by `eSignedConvMaximal`. -/
theorem integral_mul_convDilate_le_eSignedConvMaximal (ht : 0 < t) :
    ((∫ y, g y * convDilate φ t (x - y) ∂μ : ℝ) : EReal) ≤ eSignedConvMaximal μ φ g x :=
  le_iSup (fun s : {s : ℝ // 0 < s} ↦
    ((∫ y, g y * convDilate φ s.val (x - y) ∂μ : ℝ) : EReal)) ⟨t, ht⟩

/-- Upper bound elimination rule for `eSignedConvMaximal`. -/
theorem eSignedConvMaximal_le (h : ∀ t > 0,
    ((∫ y, g y * convDilate φ t (x - y) ∂μ : ℝ) : EReal) ≤ b) :
    eSignedConvMaximal μ φ g x ≤ b :=
  iSup_le fun ⟨t, ht⟩ ↦ h t ht

/-- `eConvMaximal` is monotone in `‖f‖ₑ` almost everywhere. -/
theorem eConvMaximal_mono_ae (h : ∀ᵐ y ∂μ, ‖f₁ y‖ₑ ≤ ‖f₂ y‖ₑ) :
    eConvMaximal μ φ f₁ x ≤ eConvMaximal μ φ f₂ x :=
  eConvMaximal_le fun _ ht ↦
    (lintegral_mono_ae (h.mono fun _ hy ↦ mul_le_mul_left hy _)).trans
      (lintegral_mul_convDilate_le_eConvMaximal ht)

/-- `eConvMaximal` depends on `f` only through `‖f‖ₑ` almost everywhere. -/
theorem eConvMaximal_congr_ae (h : ∀ᵐ y ∂μ, ‖f₁ y‖ₑ = ‖f₂ y‖ₑ) :
    eConvMaximal μ φ f₁ x = eConvMaximal μ φ f₂ x :=
  le_antisymm (eConvMaximal_mono_ae (h.mono fun _ hy ↦ hy.le))
    (eConvMaximal_mono_ae (h.mono fun _ hy ↦ hy.ge))

/-- `convMaximal` depends on `f` only through `‖f‖ₑ` almost everywhere. -/
theorem convMaximal_congr_ae (h : ∀ᵐ y ∂μ, ‖f₁ y‖ₑ = ‖f₂ y‖ₑ) :
    convMaximal μ φ f₁ x = convMaximal μ φ f₂ x := by
  simp only [convMaximal_def, eConvMaximal_congr_ae h]

/-- Replacing `f` by `|f|` does not change `eConvMaximal`. -/
@[simp]
theorem eConvMaximal_abs (μ : Measure E) (φ : E → ℝ) (f : E → ℝ) (x : E) :
    eConvMaximal μ φ (fun y ↦ |f y|) x = eConvMaximal μ φ f x :=
  eConvMaximal_congr_ae (.of_forall fun y ↦ by simp [Real.eNorm_eq_ofReal_abs])

/-- Replacing `f` by `|f|` does not change `convMaximal`. -/
@[simp]
theorem convMaximal_abs (μ : Measure E) (φ : E → ℝ) (f : E → ℝ) (x : E) :
    convMaximal μ φ (fun y ↦ |f y|) x = convMaximal μ φ f x := by
  simp only [convMaximal_def, eConvMaximal_abs]

/-- `convMaximal` is everywhere nonnegative. -/
theorem convMaximal_nonneg (μ : Measure E) (φ : E → ℝ) (f : E → ℝ) (x : E) :
    0 ≤ convMaximal μ φ f x :=
  ENNReal.toReal_nonneg

/-- `eSignedConvMaximal` depends on `g` only up to almost-everywhere equality. -/
theorem eSignedConvMaximal_congr_ae (h : g₁ =ᵐ[μ] g₂) :
    eSignedConvMaximal μ φ g₁ x = eSignedConvMaximal μ φ g₂ x := by
  simp only [eSignedConvMaximal_def]
  refine iSup_congr fun ⟨_, _⟩ ↦ congrArg ((↑) : ℝ → EReal) (integral_congr_ae ?_)
  exact h.mono fun _ hy ↦ by dsimp only; rw [hy]

end BasicProps

/-! ### Haar-measure bounds, specialization to Hardy–Littlewood, and equivariance -/

section Translation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Translation equivariance of `eConvMaximal`. -/
theorem eConvMaximal_comp_add_right (μ : Measure E) [μ.IsAddHaarMeasure] (φ f : E → ℝ) (a x : E) :
    eConvMaximal μ φ (fun y ↦ f (y + a)) x = eConvMaximal μ φ f (x + a) := by
  rw [eConvMaximal_def, eConvMaximal_def]
  refine iSup_congr fun ⟨t, _⟩ ↦ ?_
  have hsub (y : E) : x + a - (y + a) = x - y := by abel
  simpa only [hsub] using
    (lintegral_add_right_eq_self (μ := μ)
      (fun y ↦ ‖f y‖ₑ * ENNReal.ofReal (convDilate φ t (x + a - y))) a)

/-- Translation equivariance of `convMaximal`. -/
theorem convMaximal_comp_add_right (μ : Measure E) [μ.IsAddHaarMeasure] (φ f : E → ℝ) (a x : E) :
    convMaximal μ φ (fun y ↦ f (y + a)) x = convMaximal μ φ f (x + a) := by
  simp only [convMaximal_def, eConvMaximal_comp_add_right]

end Translation

section HaarProps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- $L^\infty$ bound for `eConvMaximal`: if `φ ≥ 0` has integral `1`, then
`eConvMaximal μ φ f x ≤ eLpNormEssSup f μ`. -/
theorem eConvMaximal_le_eLpNormEssSup {φ : E → ℝ} (hφ_nn : ∀ y, 0 ≤ φ y)
    (hφ_int : Integrable φ μ) (hφ_one : ∫ y, φ y ∂μ = 1) (f : E → ℝ) (x : E) :
    eConvMaximal μ φ f x ≤ eLpNormEssSup f μ := by
  rcases eq_or_ne (eLpNormEssSup f μ) ⊤ with htop | hfin
  · rw [htop]; exact le_top
  refine eConvMaximal_le fun t ht ↦ ?_
  calc ∫⁻ y, ‖f y‖ₑ * ENNReal.ofReal (convDilate φ t (x - y)) ∂μ
      ≤ ∫⁻ y, eLpNormEssSup f μ * ENNReal.ofReal (convDilate φ t (x - y)) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with y hy
        exact mul_le_mul_left hy _
    _ = eLpNormEssSup f μ * ∫⁻ y, ENNReal.ofReal (convDilate φ t (x - y)) ∂μ :=
        lintegral_const_mul' _ _ hfin
    _ = eLpNormEssSup f μ := by
        rw [lintegral_sub_left_eq_self (fun z ↦ ENNReal.ofReal (convDilate φ t z)) x,
          lintegral_ofReal_convDilate μ φ ht,
          ← ofReal_integral_eq_lintegral_ofReal hφ_int (.of_forall hφ_nn),
          hφ_one, ENNReal.ofReal_one, mul_one]

/-- Direct bound on a fixed-scale convolution lintegral of an a.e. bounded function. -/
private lemma lintegral_mul_convDilate_le_const {φ : E → ℝ} (hφ_nn : ∀ y, 0 ≤ φ y)
    (hφ_int : Integrable φ μ) (hφ_one : ∫ y, φ y ∂μ = 1) {f : E → ℝ} {C : ℝ}
    (hf : ∀ᵐ y ∂μ, ‖f y‖ ≤ C) {t : ℝ} (ht : 0 < t) (x : E) :
    ∫⁻ y, ‖f y‖ₑ * ENNReal.ofReal (convDilate φ t (x - y)) ∂μ ≤ ENNReal.ofReal C := by
  calc ∫⁻ y, ‖f y‖ₑ * ENNReal.ofReal (convDilate φ t (x - y)) ∂μ
      ≤ ∫⁻ y, ENNReal.ofReal C * ENNReal.ofReal (convDilate φ t (x - y)) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hf] with y hy
        refine mul_le_mul_left ?_ _
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal hy
    _ = ENNReal.ofReal C * ∫⁻ y, ENNReal.ofReal (convDilate φ t (x - y)) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal C := by
        rw [lintegral_sub_left_eq_self (fun z ↦ ENNReal.ofReal (convDilate φ t z)) x,
          lintegral_ofReal_convDilate μ φ ht,
          ← ofReal_integral_eq_lintegral_ofReal hφ_int (.of_forall hφ_nn),
          hφ_one, ENNReal.ofReal_one, mul_one]

/-- If `‖f‖ ≤ 1` almost everywhere and `φ ≥ 0` has integral `1`, then `convMaximal μ φ f x ≤ 1`. -/
theorem convMaximal_le_one {φ : E → ℝ} (hφ_nn : ∀ y, 0 ≤ φ y) (hφ_int : Integrable φ μ)
    (hφ_one : ∫ y, φ y ∂μ = 1) {f : E → ℝ} (hf : ∀ᵐ y ∂μ, ‖f y‖ ≤ 1) (x : E) :
    convMaximal μ φ f x ≤ 1 := by
  have hle : eConvMaximal μ φ f x ≤ 1 :=
    eConvMaximal_le fun t ht ↦ by
      simpa using lintegral_mul_convDilate_le_const hφ_nn hφ_int hφ_one hf ht x
  rw [convMaximal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)

/-- For a bounded nonnegative measurable function `f`, the unsigned and signed convolution maximal
operators agree: `convMaximal μ φ f x = signedConvMaximal μ φ f x`. -/
theorem convMaximal_eq_signedConvMaximal {φ : E → ℝ} (hφ_nn : ∀ y, 0 ≤ φ y)
    (hφ_int : Integrable φ μ) {f : E → ℝ} (hf_meas : AEStronglyMeasurable f μ)
    (hf_nn : ∀ᵐ y ∂μ, 0 ≤ f y) {C : ℝ} (hf_bdd : ∀ᵐ y ∂μ, ‖f y‖ ≤ C) (x : E) :
    convMaximal μ φ f x = signedConvMaximal μ φ f x := by
  have hint (t : ℝ) (ht : 0 < t) :
      Integrable (fun y ↦ f y * convDilate φ t (x - y)) μ := by
    have hdil : Integrable (fun y ↦ convDilate φ t (x - y)) μ :=
      (integrable_convDilate hφ_int ht).comp_sub_left x
    refine (hdil.const_mul C).mono' (hf_meas.mul hdil.aestronglyMeasurable) ?_
    filter_upwards [hf_bdd] with y hy
    rw [norm_mul, Real.norm_of_nonneg (convDilate_nonneg hφ_nn ht _)]
    exact mul_le_mul_of_nonneg_right hy (convDilate_nonneg hφ_nn ht _)
  have heq (t : ℝ) (ht : 0 < t) :
      ∫⁻ y, ‖f y‖ₑ * ENNReal.ofReal (convDilate φ t (x - y)) ∂μ =
        ENNReal.ofReal (∫ y, f y * convDilate φ t (x - y) ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hint t ht)]
    · refine lintegral_congr_ae ?_
      filter_upwards [hf_nn] with y hy
      rw [ENNReal.ofReal_mul hy, Real.eNorm_eq_ofReal hy]
    · filter_upwards [hf_nn] with y hy
      exact mul_nonneg hy (convDilate_nonneg hφ_nn ht _)
  have he_eq : (eConvMaximal μ φ f x : EReal) = eSignedConvMaximal μ φ f x := by
    refine le_antisymm ?_ ?_
    · have hle_signed : ∀ t > 0,
          ((∫⁻ y, ‖f y‖ₑ * ENNReal.ofReal (convDilate φ t (x - y)) ∂μ : ℝ≥0∞) : EReal) ≤
            eSignedConvMaximal μ φ f x := by
        intro t ht
        have hnn : 0 ≤ ∫ y, f y * convDilate φ t (x - y) ∂μ :=
          integral_nonneg_of_ae (hf_nn.mono fun y hy ↦ mul_nonneg hy (convDilate_nonneg hφ_nn ht _))
        rw [heq t ht, EReal.coe_ennreal_ofReal, max_eq_left hnn]
        exact integral_mul_convDilate_le_eSignedConvMaximal ht
      cases hval : eSignedConvMaximal μ φ f x with
      | bot =>
        have h1 := integral_mul_convDilate_le_eSignedConvMaximal (μ := μ) (φ := φ) (g := f)
          (x := x) one_pos
        rw [hval] at h1
        exact absurd (le_bot_iff.mp h1) (EReal.coe_ne_bot _)
      | top => exact le_top
      | coe r =>
        have hr0 : 0 ≤ r := by
          have h1 := hle_signed 1 one_pos; rw [hval] at h1
          exact EReal.coe_le_coe_iff.mp ((EReal.coe_ennreal_nonneg _).trans h1)
        have hr_eq : ((ENNReal.ofReal r : ℝ≥0∞) : EReal) = (r : EReal) := by
          rw [EReal.coe_ennreal_ofReal, max_eq_left hr0]
        rw [← hr_eq, EReal.coe_ennreal_le_coe_ennreal_iff]
        refine eConvMaximal_le fun t ht ↦ ?_
        have h1 := hle_signed t ht
        rwa [hval, ← hr_eq, EReal.coe_ennreal_le_coe_ennreal_iff] at h1
    · refine eSignedConvMaximal_le fun t ht ↦ ?_
      have hnn : 0 ≤ ∫ y, f y * convDilate φ t (x - y) ∂μ :=
        integral_nonneg_of_ae (hf_nn.mono fun y hy ↦ mul_nonneg hy (convDilate_nonneg hφ_nn ht _))
      rw [show ((∫ y, f y * convDilate φ t (x - y) ∂μ : ℝ) : EReal) =
          ((∫⁻ y, ‖f y‖ₑ * ENNReal.ofReal (convDilate φ t (x - y)) ∂μ : ℝ≥0∞) : EReal) by
          rw [heq t ht, EReal.coe_ennreal_ofReal, max_eq_left hnn],
        EReal.coe_ennreal_le_coe_ennreal_iff]
      exact lintegral_mul_convDilate_le_eConvMaximal ht
  rw [convMaximal_def, signedConvMaximal_def, ← he_eq]
  exact EReal.toReal_coe_ennreal.symm

/-- Exact specialization of `eConvMaximal` to the centered Hardy–Littlewood maximal operator
`TauCeti.maximalFunction` when `φ = (μ.real (ball 0 1))⁻¹ • (ball 0 1).indicator 1`. -/
theorem eConvMaximal_indicator_ball_eq_maximalFunction (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : E → ℝ) (x : E) :
    eConvMaximal μ ((μ.real (ball (0 : E) 1))⁻¹ • (ball (0 : E) 1).indicator 1) f x =
      TauCeti.maximalFunction μ f x := by
  rw [eConvMaximal_def, TauCeti.maximalFunction_def, iSup_subtype']
  refine iSup_congr fun ⟨t, ht⟩ ↦ ?_
  have hball_pos : 0 < μ (ball x t) := measure_ball_pos μ x ht
  have hball_fin : μ (ball x t) ≠ ⊤ := measure_ball_lt_top.ne
  have hball_real_eq : μ.real (ball (0 : E) t) = μ.real (ball x t) := by
    simp [measureReal_def, μ.addHaar_ball_center x]
  have hfun : (fun y ↦ ‖f y‖ₑ * ENNReal.ofReal (convDilate
      ((μ.real (ball (0 : E) 1))⁻¹ • (ball (0 : E) 1).indicator (1 : E → ℝ)) t (x - y))) =
      fun y ↦ (μ (ball x t))⁻¹ * (ball x t).indicator (fun y ↦ ‖f y‖ₑ) y := by
    ext y
    rw [convDilate_indicator_ball_one ht, hball_real_eq]
    have hmem : x - y ∈ ball (0 : E) t ↔ y ∈ ball x t := by
      simp [mem_ball, dist_eq_norm, norm_sub_rev]
    by_cases hy : y ∈ ball x t
    · rw [indicator_of_mem (hmem.mpr hy), indicator_of_mem hy, Pi.one_apply, mul_one,
        measureReal_def, ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hball_pos.ne' hball_fin),
        ENNReal.ofReal_toReal hball_fin, mul_comm]
    · rw [indicator_of_notMem (fun h ↦ hy (hmem.mp h)), indicator_of_notMem hy,
        mul_zero, ENNReal.ofReal_zero, mul_zero, mul_zero]
  rw [hfun, lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hball_pos.ne'),
    lintegral_indicator measurableSet_ball, setLAverage_eq, div_eq_mul_inv, mul_comm]

/-- Exact specialization of `eSignedConvMaximal` to `eSignedMaximal` when
`φ = (μ.real (ball 0 1))⁻¹ • (ball 0 1).indicator 1`. -/
theorem eSignedConvMaximal_indicator_ball_eq_eSignedMaximal (μ : Measure E) [μ.IsAddHaarMeasure]
    (g : E → ℝ) (x : E) :
    eSignedConvMaximal μ ((μ.real (ball (0 : E) 1))⁻¹ • (ball (0 : E) 1).indicator 1) g x =
      eSignedMaximal μ g x := by
  rw [eSignedConvMaximal_def, eSignedMaximal_def]
  refine iSup_congr fun ⟨t, ht⟩ ↦ congrArg ((↑) : ℝ → EReal) ?_
  have hball_real_eq : μ.real (ball (0 : E) t) = μ.real (ball x t) := by
    simp [measureReal_def, μ.addHaar_ball_center x]
  have hfun : (fun y ↦ g y * convDilate
      ((μ.real (ball (0 : E) 1))⁻¹ • (ball (0 : E) 1).indicator (1 : E → ℝ)) t (x - y)) =
      fun y ↦ (μ.real (ball x t))⁻¹ * (ball x t).indicator g y := by
    ext y
    rw [convDilate_indicator_ball_one ht, hball_real_eq]
    have hmem : x - y ∈ ball (0 : E) t ↔ y ∈ ball x t := by
      simp [mem_ball, dist_eq_norm, norm_sub_rev]
    by_cases hy : y ∈ ball x t
    · rw [indicator_of_mem (hmem.mpr hy), indicator_of_mem hy, Pi.one_apply, mul_one, mul_comm]
    · rw [indicator_of_notMem (fun h ↦ hy (hmem.mp h)), indicator_of_notMem hy,
        mul_zero, mul_zero]
  rw [hfun, integral_const_mul, integral_indicator measurableSet_ball, setAverage_eq, smul_eq_mul]

/-- Positive dilation equivariance of `eConvMaximal`. -/
theorem eConvMaximal_comp_smul (μ : Measure E) [μ.IsAddHaarMeasure] (φ f : E → ℝ)
    {c : ℝ} (hc : 0 < c) (x : E) :
    eConvMaximal μ φ (fun y ↦ f (c • y)) x = eConvMaximal μ φ f (c • x) := by
  have heq (t : ℝ) (ht : 0 < t) :
      ∫⁻ y, ‖f (c • y)‖ₑ * ENNReal.ofReal (convDilate φ t (x - y)) ∂μ =
        ∫⁻ z, ‖f z‖ₑ * ENNReal.ofReal (convDilate φ (c * t) (c • x - z)) ∂μ := by
    have hc_pow : 0 < c ^ finrank ℝ E := pow_pos hc _
    have hsubst := Measure.lintegral_comp_smul μ
      (fun z ↦ ‖f z‖ₑ * ENNReal.ofReal (convDilate φ (c * t) (c • x - z))) hc.ne'
    have hfun : (fun y ↦ ‖f (c • y)‖ₑ * ENNReal.ofReal (convDilate φ t (x - y))) =
        fun y ↦ ENNReal.ofReal (c ^ finrank ℝ E) *
          (‖f (c • y)‖ₑ * ENNReal.ofReal (convDilate φ (c * t) (c • x - c • y))) := by
      ext y
      have hscal : (c * t)⁻¹ • (c • x - c • y) = t⁻¹ • (x - y) := by
        rw [← smul_sub, smul_smul, mul_inv, mul_comm c⁻¹ t⁻¹, mul_assoc, inv_mul_cancel₀ hc.ne',
          mul_one]
      rw [convDilate_apply, convDilate_apply, hscal, mul_pow, mul_inv,
        ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hc_pow.le)
          (inv_nonneg.mpr (pow_nonneg ht.le _))),
        ENNReal.ofReal_mul (inv_nonneg.mpr hc_pow.le),
        ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg ht.le _))]
      calc ‖f (c • y)‖ₑ *
              (ENNReal.ofReal (t ^ finrank ℝ E)⁻¹ * ENNReal.ofReal (φ (t⁻¹ • (x - y))))
          = (ENNReal.ofReal (c ^ finrank ℝ E) * ENNReal.ofReal (c ^ finrank ℝ E)⁻¹) *
              (‖f (c • y)‖ₑ *
                (ENNReal.ofReal (t ^ finrank ℝ E)⁻¹ * ENNReal.ofReal (φ (t⁻¹ • (x - y))))) := by
            rw [← ENNReal.ofReal_mul hc_pow.le, mul_inv_cancel₀ hc_pow.ne',
              ENNReal.ofReal_one, one_mul]
        _ = ENNReal.ofReal (c ^ finrank ℝ E) *
              (‖f (c • y)‖ₑ *
                (ENNReal.ofReal (c ^ finrank ℝ E)⁻¹ * ENNReal.ofReal (t ^ finrank ℝ E)⁻¹ *
                  ENNReal.ofReal (φ (t⁻¹ • (x - y))))) := by ring
    rw [hfun, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hsubst,
      abs_of_pos (inv_pos.mpr hc_pow), ← mul_assoc, ← ENNReal.ofReal_mul hc_pow.le,
      mul_inv_cancel₀ hc_pow.ne', ENNReal.ofReal_one, one_mul]
  refine le_antisymm (eConvMaximal_le fun t ht ↦ ?_) (eConvMaximal_le fun s hs ↦ ?_)
  · rw [heq t ht]
    exact lintegral_mul_convDilate_le_eConvMaximal (mul_pos hc ht)
  · have hct : c * (c⁻¹ * s) = s := mul_inv_cancel_left₀ hc.ne' s
    rw [← hct, ← heq (c⁻¹ * s) (mul_pos (inv_pos.mpr hc) hs)]
    exact lintegral_mul_convDilate_le_eConvMaximal (mul_pos (inv_pos.mpr hc) hs)

/-- Positive dilation equivariance of `convMaximal`. -/
theorem convMaximal_comp_smul (μ : Measure E) [μ.IsAddHaarMeasure] (φ f : E → ℝ)
    {c : ℝ} (hc : 0 < c) (x : E) :
    convMaximal μ φ (fun y ↦ f (c • y)) x = convMaximal μ φ f (c • x) := by
  simp only [convMaximal_def, eConvMaximal_comp_smul μ φ f hc]

/-- Reflection equivariance of `eConvMaximal` for even kernels. -/
theorem eConvMaximal_comp_neg (μ : Measure E) [μ.IsAddHaarMeasure] {φ : E → ℝ}
    (hφ : φ.Even) (f : E → ℝ) (x : E) :
    eConvMaximal μ φ (fun y ↦ f (-y)) x = eConvMaximal μ φ f (-x) := by
  rw [eConvMaximal_def, eConvMaximal_def]
  refine iSup_congr fun ⟨t, _⟩ ↦ ?_
  have heven (y : E) : convDilate φ t (x - y) = convDilate φ t (-x - (-y)) := by
    rw [convDilate_apply, convDilate_apply]
    have harg : t⁻¹ • (-x - (-y)) = -(t⁻¹ • (x - y)) := by
      rw [← smul_neg]; congr 1; abel
    rw [harg, hφ (t⁻¹ • (x - y))]
  simp_rw [heven]
  exact lintegral_neg_eq_self (μ := μ)
    (fun z ↦ ‖f z‖ₑ * ENNReal.ofReal (convDilate φ t (-x - z)))

/-- Reflection equivariance of `convMaximal` for even kernels. -/
theorem convMaximal_comp_neg (μ : Measure E) [μ.IsAddHaarMeasure] {φ : E → ℝ}
    (hφ : φ.Even) (f : E → ℝ) (x : E) :
    convMaximal μ φ (fun y ↦ f (-y)) x = convMaximal μ φ f (-x) := by
  simp only [convMaximal_def, eConvMaximal_comp_neg μ hφ]

end HaarProps

section InnerProductEquivariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Every linear isometry equivalence of a finite-dimensional real inner product space preserves
every additive Haar measure `μ`. -/
private lemma linearIsometryEquiv_measurePreserving_addHaar (μ : Measure E) [μ.IsAddHaarMeasure]
    (U : E ≃ₗᵢ[ℝ] E) : MeasurePreserving U μ μ := by
  refine ⟨U.continuous.measurable, ?_⟩
  conv_lhs => rw [Measure.isAddLeftInvariant_eq_smul μ volume]
  rw [Measure.map_smul _ U.continuous.measurable.aemeasurable, U.measurePreserving.map_eq,
    ← Measure.isAddLeftInvariant_eq_smul μ volume]

/-- Linear isometry equivariance of `eConvMaximal` for radial kernels. -/
theorem eConvMaximal_comp_linearIsometryEquiv (μ : Measure E) [μ.IsAddHaarMeasure]
    {φ : E → ℝ} (hφ : φ.IsRadial) (U : E ≃ₗᵢ[ℝ] E) (f : E → ℝ) (x : E) :
    eConvMaximal μ φ (f ∘ U) x = eConvMaximal μ φ f (U x) := by
  rw [eConvMaximal_def, eConvMaximal_def]
  refine iSup_congr fun ⟨t, _⟩ ↦ ?_
  have hmp := linearIsometryEquiv_measurePreserving_addHaar μ U
  have hrad (y : E) : convDilate φ t (x - y) = convDilate φ t (U x - U y) := by
    rw [convDilate_apply, convDilate_apply]
    congr 1
    apply (Function.isRadial_def φ).mp hφ
    rw [← map_sub, ← map_smul, LinearIsometryEquiv.norm_map]
  simp_rw [Function.comp_apply, hrad]
  exact hmp.lintegral_comp_emb U.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun z ↦ ‖f z‖ₑ * ENNReal.ofReal (convDilate φ t (U x - z)))

/-- If both `f` and `φ` are radial, then `eConvMaximal μ φ f` is radial. -/
theorem isRadial_eConvMaximal (μ : Measure E) [μ.IsAddHaarMeasure]
    {φ f : E → ℝ} (hφ : φ.IsRadial) (hf : f.IsRadial) :
    (eConvMaximal μ φ f).IsRadial := by
  rw [Function.isRadial_iff_comp_linearIsometryEquiv]
  intro U
  ext x
  rw [Function.comp_apply, ← eConvMaximal_comp_linearIsometryEquiv μ hφ U f x,
    hf.comp_isometry U.isometry (map_zero U)]

/-- If both `f` and `φ` are radial, then `convMaximal μ φ f` is radial. -/
theorem isRadial_convMaximal (μ : Measure E) [μ.IsAddHaarMeasure]
    {φ f : E → ℝ} (hφ : φ.IsRadial) (hf : f.IsRadial) :
    (convMaximal μ φ f).IsRadial :=
  (isRadial_eConvMaximal μ hφ hf).comp_right (g := ENNReal.toReal)

end InnerProductEquivariance

/-! ### Lower semicontinuity and sublinearity -/

section SemicontinuityAndSublinearity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- For a bounded a.e. strongly measurable function `g` and an integrable kernel `k`, the
convolution `x ↦ ∫ y, g y * k (x - y) ∂μ` is continuous. -/
private lemma continuous_integral_mul_sub {k g : E → ℝ} (hk : Integrable k μ)
    (hg_meas : AEStronglyMeasurable g μ) {C : ℝ} (hC : 0 ≤ C) (hg_bdd : ∀ᵐ y ∂μ, ‖g y‖ ≤ C) :
    Continuous fun x : E ↦ ∫ y, g y * k (x - y) ∂μ := by
  have hint (x : E) : Integrable (fun y ↦ g y * k (x - y)) μ := by
    have hk' : Integrable (fun y ↦ k (x - y)) μ := hk.comp_sub_left x
    refine (hk'.norm.const_mul C).mono' (hg_meas.mul hk'.aestronglyMeasurable) ?_
    filter_upwards [hg_bdd] with y hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
  have hk_neg : Integrable (fun z ↦ k (-z)) μ := hk.comp_neg
  rw [continuous_iff_continuousAt]
  intro x₀
  have hcont_trans : Continuous fun x : E ↦ ∫ y, ‖k (-(y - x)) - k (-(y - x₀))‖ ∂μ :=
    hk_neg.continuous_integral_norm_translate_sub x₀
  have h0 : (∫ y, ‖k (-(y - x₀)) - k (-(y - x₀))‖ ∂μ) = 0 := by simp
  have htend : Tendsto (fun x : E ↦ C * ∫ y, ‖k (x - y) - k (x₀ - y)‖ ∂μ) (𝓝 x₀) (𝓝 0) := by
    have h1 : Tendsto (fun x : E ↦ C * ∫ y, ‖k (-(y - x)) - k (-(y - x₀))‖ ∂μ) (𝓝 x₀)
        (𝓝 (C * ∫ y, ‖k (-(y - x₀)) - k (-(y - x₀))‖ ∂μ)) :=
      (continuous_const.mul hcont_trans).tendsto x₀
    rw [h0, mul_zero] at h1
    refine h1.congr fun x ↦ ?_
    congr 1
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    have harg1 : -(y - x) = x - y := by abel
    have harg2 : -(y - x₀) = x₀ - y := by abel
    dsimp only
    rw [harg1, harg2]
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhds_nhds.mp htend ε hε
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  have hdiff : ‖(∫ y, g y * k (x - y) ∂μ) - ∫ y, g y * k (x₀ - y) ∂μ‖ ≤
      C * ∫ y, ‖k (x - y) - k (x₀ - y)‖ ∂μ := by
    rw [← integral_sub (hint x) (hint x₀)]
    calc ‖∫ y, (g y * k (x - y) - g y * k (x₀ - y)) ∂μ‖
        ≤ ∫ y, ‖g y * k (x - y) - g y * k (x₀ - y)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, C * ‖k (x - y) - k (x₀ - y)‖ ∂μ := by
          refine integral_mono_ae ((hint x).sub (hint x₀)).norm
            (((hk.comp_sub_left x).sub (hk.comp_sub_left x₀)).norm.const_mul C) ?_
          filter_upwards [hg_bdd] with y hy
          rw [← mul_sub, norm_mul]
          exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
      _ = C * ∫ y, ‖k (x - y) - k (x₀ - y)‖ ∂μ := integral_const_mul C _
  have hnonneg : 0 ≤ C * ∫ y, ‖k (x - y) - k (x₀ - y)‖ ∂μ :=
    mul_nonneg hC (integral_nonneg fun _ ↦ norm_nonneg _)
  have hlt : C * ∫ y, ‖k (x - y) - k (x₀ - y)‖ ∂μ < ε := by
    have h := hball hx
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at h
    exact h
  exact lt_of_le_of_lt (by simpa [Real.dist_eq] using hdiff) hlt

/-- Lower semicontinuity of `eConvMaximal` for any nonnegative integrable kernel `φ` and any
a.e. measurable `f`. -/
theorem lowerSemicontinuous_eConvMaximal {φ : E → ℝ} (hφ_nn : ∀ y, 0 ≤ φ y)
    (hφ_int : Integrable φ μ) {f : E → ℝ} (hf : AEMeasurable f μ) :
    LowerSemicontinuous (eConvMaximal μ φ f) := by
  rw [show eConvMaximal μ φ f = fun x ↦ ⨆ t : {t : ℝ // 0 < t},
      ∫⁻ y, ‖f y‖ₑ * ENNReal.ofReal (convDilate φ t.val (x - y)) ∂μ from rfl]
  refine lowerSemicontinuous_iSup fun ⟨t, ht⟩ ↦ ?_
  -- Truncate `|f|` from below by `min |f| n` and use monotone convergence to write each fixed-scale
  -- lintegral as a supremum of continuous functions.
  let fn : ℕ → E → ℝ := fun n y ↦ min |f y| (n : ℝ)
  have hconv_eq (x : E) :
      ∫⁻ y, ‖f y‖ₑ * ENNReal.ofReal (convDilate φ t (x - y)) ∂μ =
        ⨆ n : ℕ, ENNReal.ofReal (∫ y, fn n y * convDilate φ t (x - y) ∂μ) := by
    have hdil : Integrable (fun y ↦ convDilate φ t (x - y)) μ :=
      (integrable_convDilate hφ_int ht).comp_sub_left x
    have hfn_meas (n : ℕ) : AEStronglyMeasurable (fn n) μ :=
      (hf.norm.min aemeasurable_const).aestronglyMeasurable
    have hfn_nn (n : ℕ) (y : E) : 0 ≤ fn n y := le_min (abs_nonneg _) (Nat.cast_nonneg n)
    have hfn_bdd (n : ℕ) (y : E) : ‖fn n y‖ ≤ (n : ℝ) := by
      rw [Real.norm_of_nonneg (hfn_nn n y)]
      exact min_le_right _ _
    have hfn_int (n : ℕ) : Integrable (fun y ↦ fn n y * convDilate φ t (x - y)) μ := by
      refine (hdil.const_mul (n : ℝ)).mono' ((hfn_meas n).mul hdil.aestronglyMeasurable)
        (.of_forall fun y ↦ ?_)
      rw [norm_mul, Real.norm_of_nonneg (convDilate_nonneg hφ_nn ht _)]
      exact mul_le_mul_of_nonneg_right (hfn_bdd n y) (convDilate_nonneg hφ_nn ht _)
    have hterm (n : ℕ) :
        ENNReal.ofReal (∫ y, fn n y * convDilate φ t (x - y) ∂μ) =
          ∫⁻ y, ENNReal.ofReal (fn n y) * ENNReal.ofReal (convDilate φ t (x - y)) ∂μ := by
      rw [ofReal_integral_eq_lintegral_ofReal (hfn_int n)
        (.of_forall fun y ↦ mul_nonneg (hfn_nn n y) (convDilate_nonneg hφ_nn ht _))]
      exact lintegral_congr fun y ↦ ENNReal.ofReal_mul (hfn_nn n y)
    simp_rw [hterm]
    rw [← lintegral_iSup']
    · refine lintegral_congr fun y ↦ ?_
      rw [← ENNReal.iSup_mul]
      congr 1
      rw [Real.eNorm_eq_ofReal_abs]
      refine le_antisymm ?_ (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _))
      obtain ⟨n, hn⟩ := exists_nat_ge |f y|
      exact le_iSup_of_le n (by rw [show fn n y = |f y| from min_eq_left hn])
    · intro n
      exact ((hfn_meas n).aemeasurable.ennreal_ofReal).mul
        hdil.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    · exact .of_forall fun y m n hmn ↦
        mul_le_mul_left (ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hmn))) _
  simp_rw [hconv_eq]
  refine lowerSemicontinuous_iSup fun n ↦ ?_
  have hcont : Continuous fun x : E ↦ ∫ y, fn n y * convDilate φ t (x - y) ∂μ :=
    continuous_integral_mul_sub (integrable_convDilate hφ_int ht)
      (hf.norm.min aemeasurable_const).aestronglyMeasurable (Nat.cast_nonneg n)
      (.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (le_min (abs_nonneg _) (Nat.cast_nonneg n))]
        exact min_le_right _ _)
  exact (ENNReal.continuous_ofReal.comp hcont).lowerSemicontinuous

/-- Lower semicontinuity of `eSignedConvMaximal` for any integrable kernel `φ` and any bounded
a.e. strongly measurable function `g`. -/
theorem lowerSemicontinuous_eSignedConvMaximal {φ : E → ℝ} (hφ_int : Integrable φ μ)
    {g : E → ℝ} (hg_meas : AEStronglyMeasurable g μ) {C : ℝ} (hC : 0 ≤ C)
    (hg_bdd : ∀ᵐ y ∂μ, ‖g y‖ ≤ C) :
    LowerSemicontinuous (eSignedConvMaximal μ φ g) := by
  rw [show eSignedConvMaximal μ φ g = fun x ↦ ⨆ t : {t : ℝ // 0 < t},
      ((∫ y, g y * convDilate φ t.val (x - y) ∂μ : ℝ) : EReal) from rfl]
  refine lowerSemicontinuous_iSup fun ⟨t, ht⟩ ↦ ?_
  have hcont : Continuous fun x : E ↦ ∫ y, g y * convDilate φ t (x - y) ∂μ :=
    continuous_integral_mul_sub (integrable_convDilate hφ_int ht) hg_meas hC hg_bdd
  exact (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous

/-- Subadditivity of `eSignedConvMaximal` for bounded a.e. strongly measurable functions. -/
theorem eSignedConvMaximal_add_le {φ : E → ℝ} (hφ_nn : ∀ y, 0 ≤ φ y) (hφ_int : Integrable φ μ)
    {g₁ g₂ : E → ℝ} (hg₁ : AEStronglyMeasurable g₁ μ) (hg₂ : AEStronglyMeasurable g₂ μ)
    {C₁ C₂ : ℝ} (hb₁ : ∀ᵐ y ∂μ, ‖g₁ y‖ ≤ C₁) (hb₂ : ∀ᵐ y ∂μ, ‖g₂ y‖ ≤ C₂) (x : E) :
    eSignedConvMaximal μ φ (g₁ + g₂) x ≤
      eSignedConvMaximal μ φ g₁ x + eSignedConvMaximal μ φ g₂ x := by
  refine eSignedConvMaximal_le fun t ht ↦ ?_
  have hdil : Integrable (fun y ↦ convDilate φ t (x - y)) μ :=
    (integrable_convDilate hφ_int ht).comp_sub_left x
  have hint_of {g : E → ℝ} {C : ℝ} (hg : AEStronglyMeasurable g μ) (hb : ∀ᵐ y ∂μ, ‖g y‖ ≤ C) :
      Integrable (fun y ↦ g y * convDilate φ t (x - y)) μ :=
    (hdil.const_mul C).mono' (hg.mul hdil.aestronglyMeasurable) (hb.mono fun y hy ↦ by
      rw [norm_mul, Real.norm_of_nonneg (convDilate_nonneg hφ_nn ht _)]
      exact mul_le_mul_of_nonneg_right hy (convDilate_nonneg hφ_nn ht _))
  have hsplit : ∫ y, (g₁ + g₂) y * convDilate φ t (x - y) ∂μ =
      (∫ y, g₁ y * convDilate φ t (x - y) ∂μ) + ∫ y, g₂ y * convDilate φ t (x - y) ∂μ := by
    simp_rw [Pi.add_apply, add_mul]
    exact integral_add (hint_of hg₁ hb₁) (hint_of hg₂ hb₂)
  rw [hsplit, EReal.coe_add]
  exact add_le_add (integral_mul_convDilate_le_eSignedConvMaximal ht)
    (integral_mul_convDilate_le_eSignedConvMaximal ht)

/-- Helper: `eSignedConvMaximal` of a bounded function against a nonnegative integrable kernel is
finite (neither `⊥` nor `⊤`). -/
private lemma eSignedConvMaximal_ne_bot_ne_top {φ : E → ℝ} (hφ_nn : ∀ y, 0 ≤ φ y)
    (hφ_int : Integrable φ μ) {g : E → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ᵐ y ∂μ, ‖g y‖ ≤ C) (x : E) :
    eSignedConvMaximal μ φ g x ≠ ⊥ ∧ eSignedConvMaximal μ φ g x ≠ ⊤ := by
  have hne_bot : eSignedConvMaximal μ φ g x ≠ ⊥ := by
    intro hbot
    have hle := integral_mul_convDilate_le_eSignedConvMaximal (μ := μ) (φ := φ) (g := g)
      (x := x) one_pos
    rw [hbot] at hle
    exact EReal.coe_ne_bot _ (le_bot_iff.mp hle)
  have hne_top : eSignedConvMaximal μ φ g x ≠ ⊤ := by
    have hle : eSignedConvMaximal μ φ g x ≤ ((C * ∫ y, φ y ∂μ : ℝ) : EReal) := by
      refine eSignedConvMaximal_le fun t ht ↦ ?_
      rw [EReal.coe_le_coe_iff]
      by_cases hint : Integrable (fun y ↦ g y * convDilate φ t (x - y)) μ
      · have hdil : Integrable (fun y ↦ convDilate φ t (x - y)) μ :=
          (integrable_convDilate hφ_int ht).comp_sub_left x
        calc ∫ y, g y * convDilate φ t (x - y) ∂μ
            ≤ ∫ y, C * convDilate φ t (x - y) ∂μ := by
              refine integral_mono_ae hint (hdil.const_mul C) ?_
              filter_upwards [hb] with y hy
              exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hy)
                (convDilate_nonneg hφ_nn ht _)
          _ = C * ∫ y, φ y ∂μ := by
              rw [integral_const_mul, integral_sub_left_eq_self (convDilate φ t) μ x,
                integral_convDilate μ φ ht]
      · rw [integral_undef hint]
        exact mul_nonneg hC (integral_nonneg hφ_nn)
    exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hle
  exact ⟨hne_bot, hne_top⟩

/-- Difference upper bound for `signedConvMaximal`:
`signedConvMaximal μ φ g₁ x - signedConvMaximal μ φ g₂ x ≤ signedConvMaximal μ φ (g₁ - g₂) x`. -/
theorem signedConvMaximal_sub_le {φ : E → ℝ} (hφ_nn : ∀ y, 0 ≤ φ y) (hφ_int : Integrable φ μ)
    {g₁ g₂ : E → ℝ} (hg₁ : AEStronglyMeasurable g₁ μ) (hg₂ : AEStronglyMeasurable g₂ μ)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hb₁ : ∀ᵐ y ∂μ, ‖g₁ y‖ ≤ C₁) (hb₂ : ∀ᵐ y ∂μ, ‖g₂ y‖ ≤ C₂) (x : E) :
    signedConvMaximal μ φ g₁ x - signedConvMaximal μ φ g₂ x ≤
      signedConvMaximal μ φ (g₁ - g₂) x := by
  have hb_diff : ∀ᵐ y ∂μ, ‖(g₁ - g₂) y‖ ≤ C₁ + C₂ := by
    filter_upwards [hb₁, hb₂] with y h1 h2
    exact (norm_sub_le (g₁ y) (g₂ y)).trans (add_le_add h1 h2)
  have hsub := eSignedConvMaximal_add_le hφ_nn hφ_int (hg₁.sub hg₂) hg₂ hb_diff hb₂ x
  have heq : (g₁ - g₂) + g₂ = g₁ := sub_add_cancel g₁ g₂
  rw [heq] at hsub
  have hf1 := eSignedConvMaximal_ne_bot_ne_top hφ_nn hφ_int hC₁ hb₁ x
  have hf2 := eSignedConvMaximal_ne_bot_ne_top hφ_nn hφ_int hC₂ hb₂ x
  have hfd := eSignedConvMaximal_ne_bot_ne_top hφ_nn hφ_int (add_nonneg hC₁ hC₂) hb_diff x
  have hreal : (eSignedConvMaximal μ φ g₁ x).toReal ≤
      (eSignedConvMaximal μ φ (g₁ - g₂) x).toReal + (eSignedConvMaximal μ φ g₂ x).toReal := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_toReal hf1.2 hf1.1,
      EReal.coe_toReal hfd.2 hfd.1, EReal.coe_toReal hf2.2 hf2.1]
    exact hsub
  rw [signedConvMaximal_def, signedConvMaximal_def, signedConvMaximal_def]
  linarith

/-- Two-sided sublinearity lower bound for `signedConvMaximal`:
`-signedConvMaximal μ φ (-(g₁ - g₂)) x ≤
  signedConvMaximal μ φ g₁ x - signedConvMaximal μ φ g₂ x`. -/
theorem neg_signedConvMaximal_neg_sub_le_sub {φ : E → ℝ} (hφ_nn : ∀ y, 0 ≤ φ y)
    (hφ_int : Integrable φ μ)
    {g₁ g₂ : E → ℝ} (hg₁ : AEStronglyMeasurable g₁ μ) (hg₂ : AEStronglyMeasurable g₂ μ)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hb₁ : ∀ᵐ y ∂μ, ‖g₁ y‖ ≤ C₁) (hb₂ : ∀ᵐ y ∂μ, ‖g₂ y‖ ≤ C₂) (x : E) :
    -signedConvMaximal μ φ (-(g₁ - g₂)) x ≤
      signedConvMaximal μ φ g₁ x - signedConvMaximal μ φ g₂ x := by
  have h := signedConvMaximal_sub_le hφ_nn hφ_int hg₂ hg₁ hC₂ hC₁ hb₂ hb₁ x
  have hneg : -(g₁ - g₂) = g₂ - g₁ := neg_sub g₁ g₂
  rw [hneg]
  linarith

end SemicontinuityAndSublinearity

end PaperLib.MeasureTheory
