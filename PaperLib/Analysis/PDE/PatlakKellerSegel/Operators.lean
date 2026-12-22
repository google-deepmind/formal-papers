/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.HeatKernel.PlanarLaplace
public import PaperLib.Analysis.PDE.HeatKernel.Smoothing

import TauCeti.Analysis.PDE.HeatKernel.Bounds

/-!
# Planar Chemotactic Drift and Divergence-Heat Operators

This module defines the planar Newtonian drift kernel, chemoattractant gradient convolution, and
integrated-by-parts divergence-heat propagator underlying the two-dimensional parabolic–elliptic
Patlak–Keller–Segel chemotaxis system on `EuclideanSpace ℝ (Fin 2)`:
$$\partial_t n = \Delta n - \nabla \cdot (n \nabla c), \qquad (-\Delta) c = n.$$

## Main declarations

* `PatlakKellerSegel.planarDriftKernel`: the planar Newtonian gradient kernel
  $-(2\pi \|x\|^2)^{-1} x$ for $-\Delta c = n$ (`0` at `0`), with symmetry, norm, measurability,
  and off-origin continuity lemmas (`planarDriftKernel_zero`, `planarDriftKernel_neg`,
  `norm_planarDriftKernel`, `measurable_planarDriftKernel`, `continuousOn_planarDriftKernel`).
* `PatlakKellerSegel.chemotacticGrad`: the chemoattractant gradient
  $\nabla c(x) = \int_{\mathbb{R}^2} u(y)\, \mathrm{planarDriftKernel}(x - y)\,\mathrm{d}y$,
  with zero evaluation and translation covariance (`chemotacticGrad_zero_fun`,
  `chemotacticGrad_translate`).
* `PatlakKellerSegel.heatDivConvolution`: the integrated-by-parts divergence-heat operator
  $e^{\tau\Delta} \nabla \cdot F(x) = \int_{\mathbb{R}^2} D K_\tau(x - y)(F(y))\,\mathrm{d}y$,
  with zero evaluation, inner-product formula, and translation covariance
  (`heatDivConvolution_zero_fun`, `heatDivConvolution_eq_integral_inner`,
  `heatDivConvolution_translate`).
* `PatlakKellerSegel.norm_fderiv_heatKernel_le`,
  `PatlakKellerSegel.norm_fderiv_heatKernel_sub_le`,
  `PatlakKellerSegel.norm_heatDivConvolution_le`,
  `PatlakKellerSegel.integrable_fderiv_heatKernel_sub`,
  `PatlakKellerSegel.memLp_fderiv_heatKernel`,
  `PatlakKellerSegel.integrable_fderiv_heatKernel_sub_of_memLp`:
  pointwise Gaussian gradient bounds, $(4\pi\tau^{3/2})^{-1}\|F\|_{L^1}$ estimate for
  `heatDivConvolution`, $L^{q'}$ membership of `fderiv ℝ (heatKernel τ)`, and $L^1$/$L^q$
  integrability of `y ↦ fderiv ℝ (heatKernel τ) (x - y) (F y)`.

## References

* Patrick Maheux, *Upper bounds for the blow-up time of the 2-D parabolic-elliptic
  Patlak-Keller-Segel model of chemotaxis*, arXiv:2306.07076 (2023) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

namespace PatlakKellerSegel

open Filter MeasureTheory Module Real Set Topology TauCeti
open scoped Convolution ENNReal InnerProductSpace NNReal

/-! ### Chemotactic Drift Kernel and Divergence-Heat Convolution -/

section Operators

/-- Planar Newtonian gradient kernel `-(2 * π * ‖x‖ ^ 2)⁻¹ • x` on `EuclideanSpace ℝ (Fin 2)`
satisfying `∇(-(2π)⁻¹ log ‖x‖) = planarDriftKernel x` away from `0` (and `0` at `0`). -/
def planarDriftKernel (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (-(2 * π * ‖x‖ ^ 2)⁻¹) • x

theorem planarDriftKernel_def (x : EuclideanSpace ℝ (Fin 2)) :
    planarDriftKernel x = (-(2 * π * ‖x‖ ^ 2)⁻¹) • x := by rfl

@[simp, grind =]
theorem planarDriftKernel_zero : planarDriftKernel 0 = 0 := by
  simp [planarDriftKernel]

@[simp, grind =]
theorem planarDriftKernel_neg (x : EuclideanSpace ℝ (Fin 2)) :
    planarDriftKernel (-x) = -planarDriftKernel x := by
  simp [planarDriftKernel, norm_neg, smul_neg]

/-- Norm of `planarDriftKernel x` for `x ≠ 0`: `(2 * π * ‖x‖)⁻¹`. -/
theorem norm_planarDriftKernel {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ‖planarDriftKernel x‖ = (2 * π * ‖x‖)⁻¹ := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [planarDriftKernel, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (inv_nonneg.mpr (by positivity))]
  have hpi : π ≠ 0 := pi_ne_zero
  have hxne : ‖x‖ ≠ 0 := hxpos.ne'
  field_simp

/-- Measurability of `planarDriftKernel`. -/
theorem measurable_planarDriftKernel : Measurable planarDriftKernel := by
  unfold planarDriftKernel
  fun_prop

/-- Continuity of `planarDriftKernel` away from the origin. -/
theorem continuousOn_planarDriftKernel :
    ContinuousOn planarDriftKernel {(0 : EuclideanSpace ℝ (Fin 2))}ᶜ := by
  have hf : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ -(2 * π * ‖x‖ ^ 2)⁻¹)
      {(0 : EuclideanSpace ℝ (Fin 2))}ᶜ := by
    refine ContinuousOn.neg ?_
    refine ContinuousOn.inv₀
      (continuous_const.mul (continuous_norm.pow 2)).continuousOn ?_
    intro x hx
    have hxne : x ≠ 0 := by simpa using hx
    have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hxne
    positivity
  exact hf.smul continuousOn_id

/-- Chemoattractant gradient `∇c(x) = -(2π)⁻¹ ∫ ((x - y) / ‖x - y‖²) u(y) dy` associated to
`(-Δ) c = u` on `EuclideanSpace ℝ (Fin 2)`. -/
def chemotacticGrad (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ∫ y : EuclideanSpace ℝ (Fin 2), u y • planarDriftKernel (x - y)

theorem chemotacticGrad_def (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    chemotacticGrad u x =
      ∫ y : EuclideanSpace ℝ (Fin 2), u y • planarDriftKernel (x - y) := by rfl

@[simp, grind =]
theorem chemotacticGrad_zero_fun (x : EuclideanSpace ℝ (Fin 2)) :
    chemotacticGrad (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 := by
  simp [chemotacticGrad]

/-- Spatial translation covariance of `chemotacticGrad`. -/
theorem chemotacticGrad_translate (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z₀ x : EuclideanSpace ℝ (Fin 2)) :
    chemotacticGrad (fun y ↦ u (y + z₀)) x = chemotacticGrad u (x + z₀) := by
  unfold chemotacticGrad
  have heq :
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ u (y + z₀) • planarDriftKernel (x - y)) =
        fun y ↦ u (y + z₀) • planarDriftKernel ((x + z₀) - (y + z₀)) := by
    ext y
    rw [add_sub_add_right_eq_sub]
  rw [heq,
    integral_add_right_eq_self
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ u y • planarDriftKernel ((x + z₀) - y)) z₀]

/-- Weak/integrated-by-parts formulation of the divergence-heat operator `e^{τΔ} (div F)(x)`:
`∫ y, fderiv ℝ (heatKernel τ) (x - y) (F y)` for `τ > 0`. -/
def heatDivConvolution (τ : ℝ)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ y : EuclideanSpace ℝ (Fin 2), fderiv ℝ (heatKernel τ) (x - y) (F y)

theorem heatDivConvolution_def (τ : ℝ)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    heatDivConvolution τ F x =
      ∫ y : EuclideanSpace ℝ (Fin 2), fderiv ℝ (heatKernel τ) (x - y) (F y) := by rfl

@[simp, grind =]
theorem heatDivConvolution_zero_fun (τ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    heatDivConvolution τ (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x = 0 := by
  simp [heatDivConvolution]

/-- Explicit inner-product expression of `heatDivConvolution τ F x` for `0 < τ`. -/
theorem heatDivConvolution_eq_integral_inner {τ : ℝ} (hτ : 0 < τ)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    heatDivConvolution τ F x =
      ∫ y : EuclideanSpace ℝ (Fin 2),
        -(2 * τ)⁻¹ * heatKernel τ (x - y) * ⟪x - y, F y⟫_ℝ := by
  unfold heatDivConvolution
  congr 1
  ext y
  exact fderiv_heatKernel_apply hτ (x - y) (F y)

/-- Spatial translation covariance of `heatDivConvolution`. -/
theorem heatDivConvolution_translate (τ : ℝ)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (z₀ x : EuclideanSpace ℝ (Fin 2)) :
    heatDivConvolution τ (fun y ↦ F (y + z₀)) x = heatDivConvolution τ F (x + z₀) := by
  unfold heatDivConvolution
  have heq :
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ (heatKernel τ) (x - y) (F (y + z₀))) =
        fun y ↦ fderiv ℝ (heatKernel τ) ((x + z₀) - (y + z₀)) (F (y + z₀)) := by
    ext y
    rw [add_sub_add_right_eq_sub]
  rw [heq,
    integral_add_right_eq_self
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ (heatKernel τ) ((x + z₀) - y) (F y)) z₀]

/-- Pointwise operator-norm bound on the spatial Fréchet derivative of the planar heat kernel for
`0 < τ`: `‖fderiv ℝ (heatKernel τ) w‖ ≤ (4 * π * τ ^ (3 / 2 : ℝ))⁻¹`. -/
theorem norm_fderiv_heatKernel_le {τ : ℝ} (hτ : 0 < τ) (w : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ (heatKernel τ) w‖ ≤ (4 * π * τ ^ (3 / 2 : ℝ))⁻¹ := by
  have hbound := TauCeti.norm_fderiv_heatKernel_le hτ w
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  simp only [hdim, Nat.cast_ofNat] at hbound
  have h4π : (4 * π) ^ (-(2 : ℝ) / 2) = (4 * π)⁻¹ := by norm_num [rpow_neg_one]
  have hτpow : τ ^ (-((2 : ℝ) + 1) / 2) = (τ ^ (3 / 2 : ℝ))⁻¹ := by
    rw [show -((2 : ℝ) + 1) / 2 = -(3 / 2 : ℝ) by norm_num, rpow_neg hτ.le]
  have hexp1 : exp (-(1 / 2 : ℝ)) ≤ 1 := exp_le_one_iff.mpr (by norm_num)
  have hexp2 : exp (-‖w‖ ^ 2 / (8 * τ)) ≤ 1 :=
    exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity))
  rw [h4π, hτpow] at hbound
  calc ‖fderiv ℝ (heatKernel τ) w‖
      ≤ (4 * π)⁻¹ * exp (-(1 / 2 : ℝ)) * (τ ^ (3 / 2 : ℝ))⁻¹ * exp (-‖w‖ ^ 2 / (8 * τ)) := hbound
    _ ≤ (4 * π)⁻¹ * 1 * (τ ^ (3 / 2 : ℝ))⁻¹ * 1 := by gcongr
    _ = (4 * π * τ ^ (3 / 2 : ℝ))⁻¹ := by rw [mul_one, mul_one, ← mul_inv]

/-- Pointwise norm bound for `fderiv ℝ (heatKernel τ) (x - y) (F y)` at `0 < τ` against
`(4 * π * τ ^ (3 / 2 : ℝ))⁻¹ * ‖F y‖`. -/
theorem norm_fderiv_heatKernel_sub_le {τ : ℝ} (hτ : 0 < τ)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ (heatKernel τ) (x - y) (F y)‖ ≤ (4 * π * τ ^ (3 / 2 : ℝ))⁻¹ * ‖F y‖ :=
  (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (PatlakKellerSegel.norm_fderiv_heatKernel_le hτ (x - y))
      (norm_nonneg _))

/-- For `0 < τ`, if `F` is integrable on `EuclideanSpace ℝ (Fin 2)`, then
`y ↦ fderiv ℝ (heatKernel τ) (x - y) (F y)` is integrable at every `x`. -/
theorem integrable_fderiv_heatKernel_sub {τ : ℝ} (hτ : 0 < τ)
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hF : Integrable F)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Integrable fun y : EuclideanSpace ℝ (Fin 2) ↦
      fderiv ℝ (heatKernel τ) (x - y) (F y) := by
  refine (hF.norm.const_mul ((4 * π * τ ^ (3 / 2 : ℝ))⁻¹)).mono' ?_ ?_
  · exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂
      (((contDiff_heatKernel (k := 1) τ).continuous_fderiv one_ne_zero).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
      hF.aestronglyMeasurable
  · filter_upwards with y
    exact norm_fderiv_heatKernel_sub_le hτ F x y

/-- Pointwise `L¹ → L∞` operator estimate for `heatDivConvolution τ` when `0 < τ` and
`Integrable F`: `‖heatDivConvolution τ F x‖ ≤ (4 * π * τ ^ (3 / 2 : ℝ))⁻¹ * ∫ y, ‖F y‖`. -/
theorem norm_heatDivConvolution_le {τ : ℝ} (hτ : 0 < τ)
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hF : Integrable F)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖heatDivConvolution τ F x‖ ≤
      (4 * π * τ ^ (3 / 2 : ℝ))⁻¹ * ∫ y : EuclideanSpace ℝ (Fin 2), ‖F y‖ := by
  rw [heatDivConvolution_def]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ y : EuclideanSpace ℝ (Fin 2), ‖fderiv ℝ (heatKernel τ) (x - y) (F y)‖
      ≤ ∫ y : EuclideanSpace ℝ (Fin 2), (4 * π * τ ^ (3 / 2 : ℝ))⁻¹ * ‖F y‖ :=
        integral_mono (integrable_fderiv_heatKernel_sub hτ hF x).norm
          (hF.norm.const_mul _) (fun y ↦ norm_fderiv_heatKernel_sub_le hτ F x y)
    _ = (4 * π * τ ^ (3 / 2 : ℝ))⁻¹ * ∫ y : EuclideanSpace ℝ (Fin 2), ‖F y‖ :=
        integral_const_mul _ _

/-- For `0 < τ` and any `1 ≤ q'`, `y ↦ fderiv ℝ (heatKernel τ) y` belongs to `L^{q'}` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem memLp_fderiv_heatKernel {τ : ℝ} (hτ : 0 < τ) {q' : ℝ≥0∞} (hq' : 1 ≤ q') :
    MemLp (fun y : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ (heatKernel τ) y) q' volume := by
  refine (memLp_iteratedFDeriv_heatKernel hτ 1 (zero_lt_one.trans_le hq').ne').of_le
    ((contDiff_heatKernel (k := 1) τ).continuous_fderiv one_ne_zero).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [norm_iteratedFDeriv_one]

/-- For `0 < τ` and any `1 ≤ q`, if `MemLp F q volume` on `EuclideanSpace ℝ (Fin 2)`, then
`y ↦ fderiv ℝ (heatKernel τ) (x - y) (F y)` is integrable at every `x`. -/
theorem integrable_fderiv_heatKernel_sub_of_memLp {τ : ℝ} (hτ : 0 < τ) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hF : MemLp F q volume)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Integrable fun y : EuclideanSpace ℝ (Fin 2) ↦
      fderiv ℝ (heatKernel τ) (x - y) (F y) := by
  have hconj : q.HolderConjugate q.conjExponent := ENNReal.HolderConjugate.conjExponent hq
  have hconj' : q.conjExponent.HolderConjugate q := hconj.symm
  have hq' : 1 ≤ q.conjExponent := ENNReal.HolderConjugate.one_le q.conjExponent q
  have hker := memLp_fderiv_heatKernel hτ hq'
  have hint := (ConvolutionExists.of_memLp_memLp
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
    hker hF x).integrable.comp_sub_left x
  simpa only [ContinuousLinearMap.id_apply, sub_sub_cancel] using hint

end Operators

end PatlakKellerSegel

end
